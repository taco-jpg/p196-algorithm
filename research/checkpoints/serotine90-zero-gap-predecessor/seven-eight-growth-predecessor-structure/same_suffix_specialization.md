# Direct SAME-witness specialization of GrowthPredecessorStructure

Status: bounded contract derivation only; no new Lean theorem or proof execution.

## Exact sources

- New complete structure source:4cba851af47ea82567d074609074f0504035416d, with independent full source/API reviewaa3bbdea7f67b411b34a1376800af1b8b042752b. Native acceptance is pending.
- Retained suffix source:67079aa508f704ddc540269ace965429949d290b. Its source/API review isee598c3e926d63297149cb5bfecdafe68b74030c; its future acceptance must not be inferred from that review.
- Supplied positive growth collision:ae322ac6facf0d4157caf788e949417123605d7c.

## Small reusable contract

Inputs are the SAME p,q,j,v with v=j+7, one actual complete growth edge from admissible predecessor width2*v-1 to q of width2*v, and SeventhBoundarySourceSuffix q j v. More explicitly:

  Admissible(2*v-1)p;
  carry p(2*v-1)=1;
  forall i<2*v, nextColumns p(2*v-1)i=q i;
  q(j+2)=7+9*carry q(j+3);
  q(j+3)=5; q(j+4)=9; q(j+5)=13;
  q(j+6)=2+9*carry q v;
  v=j+7.

No independent target admissibility, target carry bounds, modulo3 premise, or additional inlet choices are needed: the new physical structure endpoint derives target admissibility and bounds from the complete actual edge.

## Exact endpoint substitution

Set k=v-1=j+6. Then k>=4,2*k+1=2*v-1,2*k+2=2*v, and:

| Structure index | Existing suffix index |
|---|---|
| k-4 | j+2 |
| k-3 | j+3 |
| k-2 | j+4 |
| k-1 | j+5 |
| k | j+6 |
| k+1 | v |

Apply physical_growth_correlated_suffix_predecessor_structure p q k to the supplied complete finite edge and the five suffix fields. The immediate output is:

  carry q(j+3)+carry q v=1;
  GrowthPredecessorSupport p(v-1)(carry q(j+3))(carry q v).

The only possible target windows are therefore [16,5,9,13,2] or [7,5,9,13,11]. The first carries the rigid actual precursor shape; the second carries the regular-or-exceptional actual precursor shape. This is a necessary classification, not a universal growth exclusion.

## Reuse of the existing full physical family

The point endpoint physical_f8_seventh_boundary_suffix already yields exactly SeventhBoundarySourceSuffix for the SAME q,L,j,v under its retained original physical assumptions, L=2*v,v=j+7,F8 and exit10. Its full wrapper preserves the original SAME-v record and appends that conditional suffix. A future consumer can append the new growth-conditional complementarity/support to that record without choosing a new centre witness or repeating the suffix proof.

The following-nine premise used by the existing continuation remains required in this route. Neither the new precursor theorem nor the suffix theorem proves it. The new general precursor theorem itself is independent of that history and can be used whenever its exact finite window and growth edge are supplied.

## Earlier ancestry distinction

An arbitrary admissible q does not provide a predecessor. Even when an original actual-orbit parent gives an earlier canonical row, its actual terminal carry still chooses between width2*v-1 growth and width2*v nongrowth. This specialization is conditional on the actual growth branch. It does not exclude the nongrowth branch or infer actual196 occurrence of either known model.

The already supplied positive central-eleven model has target selectors t0/c1 and precursor r6. It remains in the second branch. The old t0/c0 obstruction is only one excluded branch; the new source also excludes t1/c1 and supplies the retained shapes for both surviving branches.

## Dependency and activity boundary

The smallest direct composition uses the public Suffix and GrowthPredecessorStructure modules. This note creates neither a duplicate actual88 wrapper nor a standalone reproof. Root controls ownership and any later source allocation. Immutable source reads and exact index algebra only; native/ref/payload/search0.
