# Fourteen/six growing return profiles

Status: SOURCE_ONLY_UNCOMPILED. Exact source8059b9f2bfc8a3765fe28a076dfd41ab585a6e48, full13 endpoint FourteenSixGrowingReturnProfiles.fourteen_six_growing_return_profiles. Author source comparison194/12; native compilation 和 independent review remain pending.

Let q_j denote a column, l_j its ordinary carry 和 b_j its reflected carry. Admissibility gives
10 l_(j+1) <= q_j+l_j <= 10 l_(j+1)+9,
10 b_j <= q_j+b_(j+1) <= 10 b_j+9,
with all carries in {0,1}. For the growing Q-to-S map,
s_j+10(l_(j+1)+b_(j-1)) = q_j+q_(j-1)+l_j+b_j.
The source reuses the literal Foundation-derived balance 和 constraint helpers from4d074; their closed independent source review is d5097344425e04576faac2e9e63b06b1bb572eda.

The assumptions q_(i-2)=14 和 s_(i-2)=6 force Q lower_(i-1)=Q reflected_(i-2)=1 和 S lower_(i-1)=S reflected_(i-2)=0. Each permitted q_(i-1) is9,17,or18, so Q lower_i=1. The preceding balance reduces to
s_(i-1)+20=q_(i-1)+15+Q reflected_(i-1).

For q_(i-1)=9 和 q_i in{1,2}, Q reflected_i=Q reflected_(i-1)=Q lower_(i+1)=0. The two balances give s_(i-1)=4 和 s_i=q_i+10. The S ordinary carries at i/i+1 are0/1; reflected carries at i-1/i are0/1. Both choices q_i=1/2 remain.

For q_(i-1)=17 和 q_i=18, Q reflected_(i-1)=Q reflected_i=Q lower_(i+1)=1. The balances give s_(i-1)=13 和 s_i=17. The S ordinary carries at i/i+1 和 reflected carries at i-1/i are all1.

For q_(i-1)=18 和 q_i=9, write t=Q reflected_i=Q reflected_(i+1). Q lower_(i+1)=Q reflected_(i-1)=1. The balances give s_(i-1)=14 和 s_i=8+t, S lower_i=1, S lower_(i+1)=t, S reflected_(i-1)=1. If t=0, s_i=8 和 S reflected_i=0. If t=1, s_i=9 和 S reflected_i=S reflected_(i+1); their shared value is free.

The 35 author certificates use affine equalities 和 remainders between0and9 to verify the exact integer quotients. They are source-level mathematical checks, not Lean elaboration. No S growth, later-column guard, stronger room, admissible-array realization or original196 occurrence is asserted. The intended actual attachment must derive the14/6 inlet 和 all correlations from its existing original24 context.

One author checker failed because an arithmetic-expression parser was applied to complete typed Lean binders. The checker now compares the full binder text after whitespace normalization. Source 和 audit bytes did not change; the failed checker, input, failure 和 exact correction are retained.
