"""Draw fresh AG News streams, excluding the two preceding studies."""

import csv
import random
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import cast

import numpy as np
from horizons.stream import partition, prefixes
from qkv.train import digest
from transfer.collect import check
from transfer.target import Item, pack, read_batch, select


def prior(news: Path, old: Path) -> set[tuple[int, ...]]:
    scripts = Path(__file__).parents[1]
    with (scripts / "transfer/results/target.csv").open() as f:
        records = list(csv.DictReader(f))
    first = {r["seed"]: r["train"] for r in records}
    first["held"] = records[0]["test"]
    stamps = [(news / name, 256 if name == "held" else 128, value) for name, value in first.items()]
    with (scripts / "horizons/results/streams.csv").open() as f:
        stamps.extend(
            (old / r["name"], int(r["count"]) // 4, r["digest"]) for r in csv.DictReader(f)
        )
    used: set[tuple[int, ...]] = set()
    for path, quota, expected in stamps:
        data = read_batch(path.with_suffix(".npz"), quota)
        if digest(data) != expected:
            raise ValueError("Wrong prior sample")
        used.update(prefixes(data))
    if len(used) != 11264:
        raise ValueError("Missing exclusion data")
    return used


def prepare(base: Path, root: Path, previous: Path, dest: Path) -> None:
    import pyarrow.parquet as pq
    from precision.capture import Encoder, LocalLoader
    from transformers import AutoTokenizer

    check(root, "news")
    used = prior(root / "news", previous / "streams")
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        base / "14", local_files_only=True, trust_remote_code=False
    )

    def draw(part: str, quota: int, size: int) -> list[Item]:
        with pq.ParquetFile(root / "news" / f"{part}.parquet") as f:
            table = f.read(columns=["text", "label"])
            texts: Sequence[object] = table["text"].to_pylist()
            labels: Sequence[object] = table["label"].to_pylist()
        ids: list[tuple[int, ...]] = []
        ys: list[int] = []
        for idx in random.Random(9450 + quota).sample(range(len(texts)), size):
            text, label = texts[idx], labels[idx]
            if not isinstance(text, str) or not isinstance(label, int):
                raise ValueError("Invalid AG News row")
            ids.append(tuple(tok.encode(text, add_special_tokens=False, verbose=False)))
            ys.append(label)
        if set(ys) != set(range(4)):
            raise ValueError("Expected four classes")
        return select(ids, ys, quota, used)

    with (dest / "inputs.csv").open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["name", "count", "digest"])

        def save(name: str, items: list[Item], seed: int) -> None:
            random.Random(seed).shuffle(items)
            x, n, y = pack(items)
            with (dest / f"{name}.npz").open("xb") as z:
                np.savez(z, x=x.numpy(), n=n.numpy(), y=y.numpy())
            out.writerow([name, len(items), digest((x, n, y))])

        save("test", draw("test", 256, 4096), 9500)
        blocks = partition(draw("train", 1920, 14000), 8, 208, 32)
        for i in range(8):
            save(f"train{61 + i}", blocks[2 * i], 9600 + i)
            save(f"cal{61 + i}", blocks[2 * i + 1], 9700 + i)
    if len(used) != 11264 + 1024 + 960 * 8:
        raise ValueError("Overlapping input prefixes")
    print(len(used), "unique prefixes including earlier studies")


if __name__ == "__main__":
    prepare(*(Path(s) for s in sys.argv[1:]))
