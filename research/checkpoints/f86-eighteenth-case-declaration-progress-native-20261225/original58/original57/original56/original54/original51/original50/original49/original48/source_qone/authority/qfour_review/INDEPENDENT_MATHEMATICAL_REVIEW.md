# Independent mathematical source review

Candidate: `6c44fec9d1baad3df710c7dfd6630799070f1a36`.
Source: `draft/OuterElevenTenEightSeventeenQFourTwelfthSupport.lean.txt`.
Status: **PASS_UNCOMPILED**. This is a source/API review; no Lean, finite history model, native stage, controller or provider original was executed.

## Result and scope

The theorem keeps the original 17 binders, 14 premises and five conclusion implications. It retains the entire NineteenSupport result. Under the additional conclusion condition `Q9 = 4`, it retains the complete NinePlateau result and restricts `(U10,U11,Q11,carry U(L-12),carry T(L-12),carry R(L-12))` to:

| U10 | U11 | Q11 | U cut | T cut | R cut |
|---:|---:|---:|---:|---:|---:|
| 17 | 4 | 4 | 1 | 0 | 1 |
| 17 | 5 | 9 | 0 | 1 | 0 |
| 17 | 5 | 13 | 1 | 1 | 0 |
| 17 | 6 | 9 | 1 | 0 | 0 |
| 17 | 6 | 18 | 0 | 1 | 1 |
| 18 | 7 | 4 | 0 | 0 | 1 |
| 18 | 8 | 13 | 0 | 1 | 0 |
| 18 | 8 | 18 | 1 | 1 | 1 |

No additional Nineteen row is deleted. This is a necessary conditional restriction, not a witness-realizability result.

## Proof obligations reviewed

### M01 — qFourTwelfthRows, QFourTwelfthSupport, q_four_filter, q_four_cases

The output is literal membership in eight six-tuples. Structural filtering of the existing nineteen rows at Q9 = 4 leaves exactly (17,4,5,0) and (18,4,14,1). The first conjunct of NineteenSupport supplies membership; the other prior conjuncts remain in the final result. The rfl filter is closed list reduction, not a new history enumeration.

### M02 — width_twelve

Admissibility, Q0 = 11, Q9 = 4 and L >= 10 exclude L = 10 by reflected symmetry. If L = 11, Q10 = Q0 = 11 contradicts Q10 in {5,14}. Therefore L >= 12 is derived; it is not added to the public telescope. Every use of index 11 and reflected L-12 then has the required finite-width bound.

### M03 — small_carry, large_carry, first_six_bounds, second_six_bounds, nine_emission, nine_join

These local arithmetic lemmas use only nonnegative bounded digits/carry bits. The divisions are by the fixed positive numeral 10. In nine_join, r = 10+b and q = (r+1)%10 + (r+c)%10 give q = 1+2*b+c; q = 4 with b,c <= 1 forces b = c = 1 and r = 11. No existence or row-realizability conclusion is introduced.

### M04 — prefix_links

The proof derives all low and reflected cuts from the SAME U,T,R,Q rows under the original nongrowth carries. U6=3, U7=4, U8=9, U9=17 and the accepted U reflected cut at L-10 yield T7=T8=9, T9=15 and R7=R8=9. Q9=4 then fixes the actual T/R reflected cuts at L-10 to 1 and R9=11. Q7=Q8=0 is derived from those same emissions. No independent witness or independently chosen cut is joined.

### M05 — tenth_cuts

With low U/T/R carries at 10 equal to 1, the two old cases determine the actual reflected cuts at L-11. U10=17,Q10=5 gives (Ucut,Tcut,Rcut)=(0,1,0), T10=15,R10=12. U10=18,Q10=14 gives (0,1,1), T10=17,R10=16. These values also force all three low carries at 11 to 1.

### M06 — high_pair_small

Two consecutive actual nongrowing emissions with reflected quotient 1 and terminal small value restrict the first column to {9,14,15,16,17}. The x=9 case is isolated; for x>=10, rewriting the two moduli by subtraction reduces the remaining implication to bounded linear arithmetic. The next reflected bits remain the supplied bits throughout.

### M07 — growing_ports

The growth delay is tied to Q10 and the actual quotient a=(Q11+b)/10. For Q10=5 the previous restriction on B11 permits Q11 in {4,9,13,18}; for Q10=14 it permits {4,13,18}. The proof retains the q bounds, carry bit bounds and quotient equation, rather than combining marginal supports.

### M08 — scalar_ports17

The actual U/T/R reflected cut pattern (0,1,0) and the common low carry 1 give five possible six-tuples. The x=9 and T11=9 boundary cases are excluded before reducing to v=2*x+1+a, w+20=2*v+1+b. The w=9 branch is retained separately; it gives the row (17,6,9,1,0,0). The other four rows follow from the small-w emission and the explicit Q11 support. Relevant quotient equations are cleared only after their linear consequences have been derived.

### M09 — scalar_ports18

The actual cut pattern (0,1,1) gives x<=8, v>=10 and w>=10; the exceptional 9 cases contradict the supplied Q11 support. The retained equations imply q+53=8*x+4*a+2*b+c. The three allowed q values give exactly (18,7,4,0,0,1), (18,8,13,0,1,0), (18,8,18,1,1,1). This is a symbolic scalar implication using the SAME row cuts, with no model execution.

### M10 — zero_emission_small, future_ports

For the actual B=nextColumns Q L, C=nextColumns B (L+1), D=nextColumns C (L+1), Q7=Q8=0 and Q9=4 give B8=0,B9=4 and B10=9 in both retained cases. The proof derives low B/C carries at 11 equal to 0, then applies high_pair_small to the actual B11,C11,D11. All reflected indices use width L+1, including (L+1)-12 and (L+1)-11. The existing plateau supplies the previous high cuts, while actual D11<=9 comes from the original palindrome transport.

### M11 — physical_twelfth

This composition introduces no new history. It constructs actual cuts at L-11 and L-12 from the supplied admissible U,T,R,Q, obtains the two branch-specific cut patterns, transports the actual row-11 recurrences and emissions, and applies the appropriate scalar lemma to the future-derived Q11 cover. The returned tuple uses U11,Q11 and the exact U/T/R carries at L-12.

### M12 — seven_index, actual_growing_data

Both declarations are byte-identical copies from the reviewed pending Twenty source. The latter transports the original canonical d at time t through the SAME three nongrowth steps and one growth step to canonical B, then uses the SAME final h0,h1,h2 and hpal(t+7) to obtain the small D row. Their current copied declarations remain new, uncompiled proof text; they are not described as imported accepted theorems.

### M13 — actual196_0001000_ten_eight_seventeen_q_four_twelfth_support

The original seventeen arguments and all five branch implications are passed unchanged to Nineteen and accepted Eight17/EightContinuation. The existing Nineteen result and entire plateau are retained before deriving the new condition. The public result adds no width, age, predecessor or carry hypothesis. The accepted continuation witnesses are discarded, not mixed with another existential history. No row occurrence, full-word realizability or global contradiction is claimed.

## Type, API and dependency evidence

The independent DATA checker authenticates every current body, the full source and literal audit types, the exact two-span type strengthening, all eight new tuples, all nineteen retained tuples, all plateau fields, both copied proof bodies, 21 API headers and seven definition bodies. The graph is independently reconstructed from 47 complete source texts: 44 accepted inputs, two explicit pending inputs and this new module; it has 83 project edges and five Std edges. All original accepted input/provider/runtime records are unchanged.

The full literal audit expands NineteenSupport, NinePlateau and the new tuple predicate. Its telescope is byte-identical to the theorem's original telescope. It applies the exact public endpoint with the same seventeen arguments and prints that endpoint's axioms. It has not run.

## Qualifications

Twenty and Nineteen remain admission-pending in the frozen candidate. The separate report that their jobs succeeded is preserved as a report, not promoted to source/object admission. Root must supply any later exact admission independently. Current proof elaboration, final axiom output and resource fit are unmeasured. Source/API approval does not authorize native execution or controller activation.

The reviewer previously supplied the genuine Twenty and Nineteen source reviews and authored other adjacent source/control work. Cap authored this current theorem. This review did not alter its source, audit or metadata, and its 691 author checks were not used as the independent verdict.
