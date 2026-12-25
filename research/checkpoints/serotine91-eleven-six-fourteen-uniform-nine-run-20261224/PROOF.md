# Conditional SAME-row nine run 和 first four exit

Status: SOURCE_ONLY_UNCOMPILED. No native proof, original intake, inverse query, orbit query, or finite-state census was executed.

## Exact state

The supplied coefficient functions a, e, u stay fixed throughout. Their admissible widths satisfy E=A+1 和 L=E+1. The two supplied pointwise agreements are the actual growth outputs A→E 和 E→U. The U→T→R→Q successors are always the same nextColumns functions, with the three terminal nongrowth bits equal to zero.

At a position i, NineRunState records k∈{4,5}, A_i=k+9b with b=carry a(A-i), AL_(i+1)=b, E_i=9, EL_(i+1)=0, EB_i=EB_(i+1)=1, 和 the actual next-index outgoing state (UL,UB,TL,TB,RL,RB)=(1,0,0,1,0,1). All bits are expressions on the supplied rows.

## One-step argument

Put j=i+1, with j<A. The copied growth identity gives
E_j+10b=output(A,j)+k+9b+AB_j.
Consequently E_j≤15, using k≤5, output≤9 和 AB_j≤1. The actual reflected E equation at j, whose left bit is 1, gives E_j≥9.

The E→U growth identity uses E_i=9 和 both actual reflected E bits equal to 1. It gives U_j=output(E,j). The low E bit at j is zero. Thus E_j∈[9,15] yields U_j≤5 or U_j=9. The byte-exact reviewed physical_right_one_nine helper uses the actual outgoing six-bit state to reduce this to U_j∈{4,9}. It retains T_j=R_j=Q_j=9, next reflected bits (0,1,1), next low T/R bits zero, 和 the correlated next low U bit.

If U_j=9, the same E column equation forces E_j=9 和 EL_(j+1)=0. Its reflected equation forces EB_(j+1)=1. Write c=AB_j 和 p=AL_(j+1). Combining the A column equation with the growth identity gives
A_j+c=(9-k)+10p.
The actual reflected equation is c=(A_j+AB_(j+1))/10. The scalar proof splits only the actual binary c. It yields p=c 和 A_j=(9-k)+9c. Hence the next state has phase 9-k, which exchanges 4 和 5. No replacement bits or rows are introduced.

## Finite run theorem

Natural-number induction uses the same row functions, widths, terminal bits, pointwise growth agreements, 和 initial state. For every room bound i+n<A, either all n inspected coefficients are nine with all n profiles retained, or a first index j<n has U_(i+j+1)=4. That exit retains the state immediately before it, every earlier nine coefficient, 和 every outgoing profile through the exit. The phase is the explicit recursion alternatingPhase k 0=k, alternatingPhase k(n+1)=9-alternatingPhase k n.

The four branch has next low U bit zero, so it does not satisfy the next NineRunState, which requires that bit to be one. No unconditional nine tail or finite-width contradiction is asserted.

## Closed LOCAL witness

The additional theorem proves one finite scalar diagram with U13=4, U14=7, Q13=9, Q14=0. Its 84 named groups contain only the displayed coefficient bounds, binary bounds, two low/reflected column equations per row, four growth edges, five nongrowth edges, displayed W smallness, 和 the Q14 local cover. The exact assignment is retained in LOCAL_ASSIGNMENT.json. The proof unfolds the finite conjunction before decide.

No width, Admissible function, canonical decimal word, orbit, or global actual196 realization is constructed by this witness. It only documents the failure of an unconditional conclusion from the displayed local equations after the four exit. Additional predecessor or exit information is necessary for a global contradiction.

## Reuse 和 scope

The only project import is ElevenSixFourteenReflectedExitTransport. The two growth/reflection adapters are copied byte-exact from the previously reviewed FiveNineContinuation source. The physical_right_one_nine helper is copied byte-exact from the independently reviewed Future13 source. Existing actual-parent statements are neither changed nor replaced. Root retains Q11=4 actual coupling; Direct retains the generic previous4 cover.

The full3 imported audit expands NineRunState, OutgoingNineProfile, 和 the local finite diagram. Only the arithmetic alternatingPhase function remains named. The source package includes a portable generator; its execution writes source text only and does not invoke Lean.
