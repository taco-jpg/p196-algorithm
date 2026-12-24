# Conserved affine graph classification and finite guard theorem

**LEAN-VERIFIED.** REPORT_215 §6 graph classification and (35)/(36), with actual ordinary-return corollaries.
Every cycle edge is a unit column preserving its positive weight; cycles are closed permutation components.
Every r-edge path ends cyclic, every transient matrix row vanishes from power r, and transient affine coordinates stabilize by time r.
The actual powers satisfy `A^(t+p)=A^t` for `t>=r` and every common cycle period p; a positive common period is constructed.
The defined affine orbit has drift `D=sum_{j=r}^{r+p-1} A^j b` and the exact all-time residue formula.
Arbitrary signed guards hold forever iff they hold for `t<r+p` and every row of `G D` is nonnegative.
Ordinary UniformReturn families supply matrix conservation through actual decimal widths; finite certified guards recover all sampled numeric iterates.
All three source control examples are proved for all time; a transient-feeding example distinguishes general drift from original cycle offsets.
Scope: all finite dimensions and integral offsets; no assumed graph periodicity, stride, or future guard sequence.
Companion coverage: [PaperPermutationReturns](permutation-phases-guards-and-cycle-drifts.md) proves least individual cycle lengths, the sharper permutation-only phase window and cycle-drift iff. A least global order/LCM computation remains outside both packages.
Lean: `lean/P196/Periodic/AffineReturns/AffineDynamics/`; registry: `lean/registry.d/periodic/affine-returns/affine-dynamics/AffineDynamics.json`; details: `reports/dynamics/affine-returns/conserved-graph-and-finite-guards.md`.
