# Native fixed-start separator revision

**Source only; UNCOMPILED.** The original DFA API defines every starting state as Fin state0. The equality between the two starts is therefore definitional, established locally by `rfl`.

The revision removes the redundant caller hypothesis 和 renames the validity endpoint to `separator_valid_for_native_DFA`. The other three public statements 和 the coverage construction remain unchanged. The previous exact source 和 its source/API review remain preserved. This strengthens the usable statement without changing the underlying original DFA type.

The source still constructs finite canonical false-Rc 和 false-transition lists to separate a true-but-unreachable reference cell. No reference forward-row/CutSupport premise, numeric allocator, encoder, candidate assignment, CNF equivalence or P196 resolution is claimed.
