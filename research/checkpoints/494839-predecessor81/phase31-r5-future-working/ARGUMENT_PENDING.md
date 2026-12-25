# Candidate shared31-to36 fifth profile and R5 refinement

Status: MANUAL_MATHEMATICAL_ARGUMENT_FULL_LEAN_ADAPTER_PENDING

## Shared original-row necessity

Inputs are original caps, b0/80/160, actual31.take5=[8,10,10,9,13], and actual36 fifth15. Existing b711 gives actualH31(5)=0; width>=6 is an existing caps consequence.

Let D=Q31[5], X=Q32[5], Y=Q33[4], Z=Q34[4], T=Q35[4]. The actual forward equations suggest exactly four correlated tuples:
(D,H31(6),X,Y,H33(5),Z,T,H35(5))
in[(1,0,3,10,1,1,7,0),(3,1,8,15,0,10,7,0),
   (5,1,12,10,1,1,7,0),(8,0,17,15,0,10,7,0)].

H31(5)=0 fixes Q32.take5=[18,1,2,0,7]. The moving32 prefix yields Q33.take4=[10,3,2,7] for either actual H32(5) bit. Its fifth output is at least7.

Writing K=Q34[3], stationary33 gives K=14+H33(4), so K=14 or15, and Z=Y%10+(Y+H33(5))%10. Stationary34 gives Q35.take4=[6,8,11,K%10+5], whose low carry into fifth is1 for both K values.

The phase35 target15 equation forces T=7 or17 with H35(5)=0. The phase34 equation has a high summand at most6, so T<=15 and T=7. Its inverse gives K14 with Z2/11, or K15 with Z1/10. ActualH33(4)=0 and Y>=7 exclude the K14 case. The same-row recurrence then forces (Y,H33(5),Z)=(10,1,1) or(15,0,10).

Moving32 inverts Y10/15 to paired X3/12 or8/17. Stationary31 with its actual zero carry gives the displayed four D/H31(6) pairs. Every ninth-coefficient crossing must be retained in the Lean source.

The reviewed07891 cut removes the D8 option when the original30 sixth is18, as it is in the R5 seventh27=4 case. This does not exclude every R5 branch.

## Further R5 seventh27=2, H27(7)=1 candidate

Under the R5 history, Q26.take7=[17,5,1,12,3,2,0], Q27.take7=[14,13,6,4,6,5,2]. If H27(7)=1 and actual36 fifth15, the shared profile selects:
Q28 seventh5, Q29 sixth6/H29(6)=1, Q30 sixth13,
Q31 sixth3/H31(6)=1, Q32 sixth8, Q33 fifth15/H33(5)=0.

Original26 stationary clock1 with seventh0 bounds original27 eighth C<=10. ActualH27(7)=1 then forces C9/H27(8)1 or C10; stationary27 gives original28 eighth B9 or0/1. Moving28 with preceding seventh5 gives original29 seventh A14/15 or5/6. ActualH29(6)=1 removes A5/6, leaving A14/15.

Stationary29 gives original30 seventh S8/9/10/11. Actual30 clock1 with preceding sixth13 gives original31 seventh V in{12,3,4,5,6}. ActualH31(6)=1 selects V12. Stationary31 then gives original32 seventh4/5. Moving32, with preceding sixth8 and low carry0, gives original33 sixth12/13, contradicting actualH33(5)=0.

If the complete original-row adapters confirm these arguments, actual36 fifth15 narrows the R5 seventh27 profiles to:
- seventh27=2, H27(7)=0, Q31 sixth1/H31(6)=0;
- seventh27=3, H27(7)=0, Q31 sixth5/H31(6)=1;
- seventh27=6, H27(7)=1, Q31 sixth1/H31(6)=0.
All retain H29(6)=1, Q33 fifth10/H33(5)=1, Q34 fifth1, Q35 fifth7/H35(5)=0.

These are manual candidate deductions, not source-reviewed theorems. No program, census, solver, compiler, replay, archive, object-key or ref action was used. Native26 final integration retains priority.
