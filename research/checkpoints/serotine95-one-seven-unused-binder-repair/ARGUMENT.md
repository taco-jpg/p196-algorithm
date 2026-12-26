# OneSeven private unused-binder repair

The saved current compilation reports an unused `hx` at line 115:19 of `one_seven_second_scalar`. This candidate inserts exactly one ASCII underscore, changing `(hx : x ≤ 18)` to `(_hx : x ≤ 18)` in that private declaration. The bound `x ≤ 18` remains an explicit hypothesis.

The private proof never names this binder. Its complete proof text, all other proof bodies, the other eleven complete declarations, imports, options and axiom-print commands remain byte-identical. The private theorem's callers are positional, with no named `hx :=` argument. The entire public declaration and paired full audit are preserved, including all eleven public arguments and both carry-list premises.

This is a source-only linter repair. The saved failed run and its accepted/unattempted partition are retained separately. No compilation, replay, original acquisition or independent mathematical diagnostic is rerun, and this candidate has no native acceptance claim. An independent source/API review is required before any later candidate selects this corrected pair.
