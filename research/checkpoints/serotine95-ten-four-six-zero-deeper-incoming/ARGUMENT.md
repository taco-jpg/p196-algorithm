# Deeper [10,4,6,0] arm — actual source checkpoint

Status: SOURCE_ONLY_NATIVE_PENDING. No compiler, checker, imported audit, or native acceptance has occurred for these files. The three public proof scripts are candidates, not established Lean results. The separate OpenObligations file contains proposition definitions, not proved assertions.

## Scope and ownership

R134 owns the first incoming edge for the three surviving u=0 words. This lane owns only the deeper [10,4,6,0] arm. The current original196 conjecture remains unresolved. No arbitrary-seed search or broad prefix census was performed.

For the first-edge NG alternative [5,2,3,0], the new conditional profile scripts retain the actual low and reflected carries of the same predecessor:
- NG output [5,2,3,0] gives predecessor [2,11,1,0], low cuts [0,0,1,0,0], reflected cuts [0,1,0,0,0].
- NG output [2,11,1,0] gives predecessor [1,5,10,9], low cuts [0,0,0,1,1], reflected cuts [0,0,1,1,1].
- G output [1,5,10,9] gives predecessor [10,4+9u,6+9v,3+9w], low cuts [0,1,u,v,w], reflected cuts [1,u,v,w,H], with u,v,w,H actual reflected carries and each at most one.

The NG scalar relation is
  x<=18, a,b<=1, a=(x+lo)/10, hi=(x+b)/10,
  y+10(a+hi)=2x+lo+b.
The G positive-column relation is
  y_i=(p_i+c_i)%10+(p_(i-1)+h_i)%10,
with h_i=(p_i+h_(i+1))/10.
The source proves the conditional profiles from these exact Foundation equations. It does not replace carries by unrelated free bits.

## Existing clock suppliers to reuse

The first further edge is NG by the accepted public growing_five_two_impossible theorem, source25137efc804f29b5b1fdb1571764fd975dac8db3. R179's separately authored two_incoming_two_eleven_clock, corrected sourcef4de3950ad419966cf4a3fd31883364412727d14, genuine peer40618380328bbea0a8316159cf978448aefb1345, supplies the next NG/G clock pair and is source-reviewed/native-pending in issue505 comment8070813629. Those generic clock results are not reauthored or imported in this Foundation-only candidate.

After joining R134's SAME canonical first-edge witness and the clock suppliers, the proposed time chain is a at k, [5,2,3,0] at k-1, [2,11,1,0] at k-2, [1,5,10,9] at k-3, and the affine predecessor at k-4. Width is preserved along the three NG edges; the oldest G edge adds one digit. For source35's k=t-17, the oldest row is t-21. This canonical/orbit composition is not yet formalized here.

## Important limitation

The affine fourth entry is 3+9w. Neither an order among u,v,w nor an image obstruction follows from these conditional profiles. The earlier zero/nine-tail exclusion cannot simply be reused for the changed fourth entry. The alternate first-edge G parent [9,14,10,9] is preserved only as explicit open Lean propositions. No actual196 exclusion is claimed.

## Helper provenance and concrete pending work

The NgCell, folded emission, and high-transition wrappers reuse exact source text from b8b60322ee787e9fb18410cbf6d6335858724a0c. That whole module subsequently failed compilation; reuse is not acceptance. The known growing_head width failure is corrected here by the explicit Nat.succ_le_of_lt ha.1 proof. All mathematical dependencies of these scripts are the accepted Foundation APIs. The new modular scalar proofs split bounded carry bits before omega.

Pending: independent source/API review, strict compilation and same-object replay, full imported audit, and the SAME canonical ancestor composition with the separately owned clock/first-edge suppliers. No sorry, admit, or added axiom is present. Root's accepted first-module object preservation now takes execution priority; this checkpoint prevents loss of the actual research work.
