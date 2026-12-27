# Older high-column bounds and an incomplete DATA correction

All five Lean endpoints are SOURCE_ONLY_UNCOMPILED. The actual older-port extraction remains unfinished. Current module OlderHighAdjacentBounds has full arities10/21/12/11/15.

The growing successor balance gives W_(i+1)+backX_i<=B+10 from X_i<=B+9 backX_i. For three SAME nongrowing maps W->V->S->M, the local conditions W_i<=14, lowW_i=0, lowV_i=1, and reflectedW_i=reflectedV_i=1 force W_i in{9,14}, V_i=9, S_i=0, M_i<=2. This is three_nongrowing_outputs_from_small_high_pair. The bound14 is deliberate; W14 can also map to V9.

For a nongrowing S->M map with lowS_i=backS_i=0 and M_i=9, the current S coefficient is4, next lowS is0 and next backS is1. Consequently M_(i+1)<=17. Separately, a growing matched M->K map with M_i=3+9 backM_i and next reflectedK1 forces M_(i+1)>=6.

## Precise concern in previous incomplete DATA

The four seventh profiles in input a7b931067787cfdf32faec943f285cf5f248db28 / preservation435c5706 were explicitly DATA-only. Their X_base7 values1,2,2,3 appear one too small. Source33125dac exposes the upstream growing_four_nine_cut: lowX6=0,backX6=1,backOutputX5=0. Conditional on its listed W6=2/3 rows, X6=12/13 and lowX7=1. The growing equation at7 is
W7 = outputX7 + (X6-10) + backX7.
For the listed W7=5,6,7,8, the matched X7 bases are therefore2,3,3,4. Independent author confirmation and actual-history extraction are pending.

The new full15 endpoint growing_matched_next_of_previous_and_output formalizes exactly this reconstruction: if X_i=10+a, lowX_(i+1)=1, backX_i=1, W_(i+1)=a+b+1 and2<=b<=4, then X_(i+1)=b+9 backX_(i+1) and its outgoing low carry equals that reflected carry. Instantiations(a,b)=(2,2),(2,3),(3,3),(3,4) give the four proposed corrected bases. This does not assert the upstream profiles without proving them.

No current high27/ray/actual24 source depends on the incomplete DATA. Do not use its old joined counts as established restrictions; preserve its original files and error history. No old producer was rerun.

## Intended actual consequences

If the actual M6=12 older profiles supply lowW8=0/backW8=1 and lowV8=1/backV8=1 with corrected matched X7 base3 or4, then W8<=14, hence M8<=2. The SAME high frame requires M8>=6, a contradiction. This would remove M6=12 from all high F7 cases, not merely F17.

For the remaining M6=3,M7=3 profile, lowS8=backS8=0 and M8=9 would imply M9<=17. The high17 zero-arm class K8=13 has M9=18 in the saved local table. Its exclusion still requires the exact same-profile extraction and a Lean statement for those high17 zero-arm ports.

The forward-only following-column exploration678bc466 permits every F9=0..18 and does not supply an exclusion. All19456 new assignments and every surviving compact boundary record are preserved. This negative result redirects work toward the older SAME-history conditions.
