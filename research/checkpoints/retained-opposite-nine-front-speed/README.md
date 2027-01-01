# Full-pair retained opposite-nine front obstruction

**Scope:** an actual finite decimal orbit cannot retain the specified P12/P53 opposite-nine exterior at any fixed cut forever. This is neither a decimal Lychrel existence theorem nor a proof about literal 196 without the retention hypotheses.

The existing original certificate `P196.MovingWall.P12WireNoGo.no_sustained_wire` gives a front-speed obstruction for full reflected-pair sequences. `FullPairP53.lean` proves the missing real finite-center instantiation. For a persistent P12-sign opposite-nine cut, the first non-nine reflected pair to its right is at or before half width: in odd width the true central coefficient is even; in even width uninterrupted nine pairs would transport the opposite carries to a cut at which the two carries are literally identical. Therefore the first departure is always finite, every six-column window in the existing front certificate is valid on the full pair list once width is at least 12, and the first departure cannot retreat because old opposite-nine cells emit nine in the true clock. The certified speed then overtakes half width.

The theorem `Fusion196.FullPairP53.no_persistent_opp` assumes only the exact calendar, sign, actual fixed-cut nine and preceding growth-nine properties, positive seed and minimum width. Interior/collar length, number of stocks, and their later evolution are unrestricted. In particular, a finite-cap periodicity premise is **not** needed. Switching exterior or breaking the wire is not excluded.

Original providers (unchanged main paths):
- `lean/P196/MovingWall/P12WireNoGo.lean` Git blob `e8c6777c3d102a18237e93d7ac9ff49b6c4080ea`.
- `lean/P196/MovingWall/NineWireCore.lean` Git blob `af823627531cd044b79d26c44ab7074d20fc57dc`.
- `lean/P196/MovingWall/Norm.lean` Git blob `203c63f589de6ea67c56d32361c3022cf8e2a3cb`.
- `lean/P196/LatticeBand/Pairs.lean` Git blob `65a9800298aaf48cac42f67e7834adf37f5e8058`.

Exact source `f12592b2566873baefe654a96ada8b256c11718d`. Native Lean 4.19.0 warnings-as-errors and independent root strict compile plus official kernel replay both passed; endpoint axioms are only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, or `native_decide`. See verification receipt.