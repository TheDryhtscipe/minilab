"""Coverage and safe loading of the two additional checkpoint layouts."""

from pathlib import Path
from unittest import TestCase

from collect import hashes, sites


def test_model_layouts() -> None:
    a, b = sites("neo"), sites("qwen")
    assert len(a) == len(b) == 12
    assert a["11_qkv"] == [f"transformer.h.11.attn.attention.{k}_proj" for k in "qkv"]
    assert a["6_out"] == ["transformer.h.6.attn.attention.out_proj"]
    assert b["23_up"] == ["model.layers.23.mlp.up_proj"]
    assert b["12_down"] == ["model.layers.12.mlp.down_proj"]
    assert len(b["0_qkv"]) == 3


def test_hashes_reject_config_drift(tmp_path: Path) -> None:
    (tmp_path / "config.json").write_bytes(b"abc")
    expected = {"config.json": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"}
    assert hashes(tmp_path, expected) == 1
    (tmp_path / "config.json").write_bytes(b"abcd")
    with TestCase().assertRaisesRegex(ValueError, "config.json"):
        hashes(tmp_path, expected)


def test_stress_layout() -> None:
    assert sites("stress") == {"0_down": ["transformer.h.0.mlp.c_proj"]}
