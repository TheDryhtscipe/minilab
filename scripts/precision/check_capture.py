"""Offline trace sanity check using a synthetic linear map in the capture environment."""

import torch
from capture import Tape

layer = torch.nn.Linear(2, 1, bias=False)
with torch.no_grad():
    layer.weight.copy_(torch.tensor([[2.0, -3.0]]))
tape = Tape(layer)
for v in (2.0, 3.0):
    layer(torch.tensor([[[1.0, v]]])).square().sum().backward()
    tape.save()
    layer.zero_grad()
x, w, g = tape.arrays()
assert x.tolist() == [[1.0, 2.0], [1.0, 3.0]]
assert w.tolist() == [[2.0], [-3.0]]
assert g.tolist() == [[-8.0], [-14.0]]
