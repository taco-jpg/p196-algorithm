# PaperZeroPartnerReset
**LEAN-VERIFIED:** the exact zero-partner overflow followed by a one-carry nongrowth step forces coefficient zero, in every base b >= 2.
**LEAN-VERIFIED:** every q subsequent nongrowth steps satisfy x_q <= 2^(q+1)-2, excluding carry one for b >= 2^(q+1).
**LEAN-VERIFIED:** for every q >= 1, actual transducer paths at b = 2^(q+1)-1 attain the bound and the final carry one; the reset pattern itself is realizable at every b >= 2.
Source: `reports/Agent16F2ZeroPartnerReset.md`; original note `results/Agent16F2ZeroPartnerReset.md`.
Semantics: existing `MultiCounterJunction.TStep`, with all required port bits explicit.
Code: `lean/P196/CarryPreimageTransducers/ZeroPartnerReset/{Reset,Sharpness}.lean`; endpoints: `lean/registry.d/PaperZeroPartnerReset.json`.
No all-r graph exhaustiveness, decimal Lychrel certificate, or statement about the orbit of 196 is claimed.
