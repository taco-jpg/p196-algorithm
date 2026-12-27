# TwoFiveUpperEven: one actual incoming step

## Result and status

The sole public endpoint `P196.Actual196NongrowthAdjacency.TwoFiveUpperEvenIncomingProfile.actual196_two_five_upper_even_incoming_profile` has thirteen explicit arguments. It starts with the supplied canonical representation of `orbit 196 k`, positive `k`, width `W >= 4`, two bits `b,c`, and exactly the three current columns `[2,5+b,12+3*b+c]`. No fourth column, earlier-row assumption, Global theorem, or additional positive clock is required.

It returns `W >= 5` and one SAME canonical predecessor `r` at `k-1`. The complete admissibility certificate, predecessor lower width, `nextWidth = W`, and every column of the representation join are retained. All incoming modes and the surviving small-width cases are explicit. This is a necessary profile, not a claim of occurrence or an impossible-prefix theorem.

The source and literal audit were published together at `84af5329357bcefa8e71d78747aa441cb09a8307`. The candidate imports Foundation only. Author static checks are 178 PASS / 0; these are text, source-reuse, API, provenance, and publication checks. They are not Lean parsing, elaboration, kernel checking, replay, or independent review. Those native stages remain pending. P196 remains UNDECIDED.

Root supplied the preliminary target and branch proposal. R134 independently checked its equations and small-width implications and authored this implementation. This packet does not claim independent discovery. The two reused OneFiveSix private helpers also have R134 historical authorship, disclosed separately from their subsequently accepted exact source.

## Current width and actual predecessor

If W were four, the actual current row's column symmetry equates its second and third sums. The resulting equality `5+b = 12+3*b+c` is impossible for bits. This establishes W at least five before applying the accepted actual-predecessor helper, whose own premise is W at least five. There is no circular width strengthening.

The helper constructs the canonical actual predecessor once, at k minus one. Its uniqueness-based complete column join supplies the three local emitted columns. All subsequent arithmetic applies to that same row and width. The total carry is a bit: total zero gives the nongrowing branch and L=W; otherwise total one gives the growing branch and L+1=W.

## Nongrowing branch

The accepted generic `ng_zero_zero` directly handles the first emitted sum two and then the second emitted sum five plus b. It gives old outer column one, low carry one zero, first reflected carry zero, old second two plus b, low carry two zero, and reflected carry two one minus b.

Only the b=0,c=0 third cell is new arithmetic: `NgCell x 0 1 12 a z` forces x=16, a=1, z=0. For b=0,c=1, the accepted exact `ng_four_third` is applied at its literal parameters one,one, giving the target thirteen. For b=1, the accepted generic zero-zero theorem is applied directly at fifteen and sixteen. No accepted scalar proof is reconstructed for these three old cells.

Combining the four cases gives:
- prefix `[1,2+b,16-9*b+b*c]`;
- low cuts `[0,0,0,1-b]`;
- reflected cuts `[0,0,1-b,(b+c)%2]`.

At L=5, the reflected third cut is exactly the same carry index two as the low second cut. Its parity expression must therefore be zero, forcing c=b. Both bit corners (0,0) and (1,1) remain. At L=6, the reflected third cut and low third cut are the same index three; equality forces c=1. No width-five case is discarded without a same-index argument.

## Growing branch

The accepted growing-head theorem at output two gives old head eleven and low carry one equal to one. Let u,v,t denote the first, second, and third reflected carry bits of the SAME predecessor.

The first reflected quotient is retained:
`u = (oldSecond+v)/10`.
Together with the second emission, it gives `oldSecond = 3+b+9*u`. The output-five case b=0 is a new scalar. For b=1, the reflected contribution with eleven is converted, by splitting u, to the already accepted OneFiveSix second scalar with head ten and target five. The old scalar is directly applied. The accepted affine low-carry theorem at base 3+b then identifies low carry two with u.

The third-cell proof keeps both quotient equations:
`low3 = (oldThird+u)/10` and `v = (oldThird+t)/10`.
The new emitted sum is twelve plus three b plus c. Its complete scalar cover forces b=0 and preserves four correlated alternatives.

| Current c | Predecessor prefix | Low cuts | Reflected cuts | Additional width conditions |
|---|---|---|---|---|
| 0 | [11,3,9] | [0,1,0,0] | [1,0,0,0] | L >= 6 |
| 0 | [11,3,18] | [0,1,0,1] | [1,0,1,t] | t <= 1; L=5 implies t=0; L=6 implies t=1 |
| 0 | [11,12,18] | [0,1,1,1] | [1,1,1,t] | t <= 1; L=5 implies t=1; L=6 implies t=1 |
| 1 | [11,3,9] | [0,1,0,0] | [1,0,1,1] | L >= 7 |

The two occurrences of [11,3,9] have different reflected cuts and must remain distinct. The two old-third-eighteen cases retain the still-free third reflected bit t, subject only to the specified overlaps. No reflected carry is silently set to zero.

Every listed source second differs from its third, so L=4 contradicts symmetry of the SAME predecessor. This supplies common L at least five in the growing mode. The first c=0 case has odd central third nine at L=5, contradicting admissibility's center parity. For c=1, L=5 identifies reflected cut three with low cut two, while L=6 identifies it with low cut three; both yield the explicitly typed contradiction zero equals one. The remaining branches retain L=5 and L=6 with their exact cut identities.

## Reuse and dependencies

Thirteen complete private declarations are byte-identical to saved accepted sources: ten generic representation/carry helpers from SixteenNineNineFivePredecessorProfile, two private arithmetic helpers from OneFiveSixAffineIncomingProfile, and one exact third-cell helper from repaired FourElevenThirteenAffineIncomingProfile. The complete source origins and saved original acceptance records are in REUSE_AND_DEPENDENCY_BINDINGS and AUTHOR_INPUTS. Saved original receipts report 531/0, 429/0, and 633/0 respectively, and each selected donor source digest matches its accepted record.

Those public theorem interfaces were inspected. Their current heads, clocks, or fourth-column premises do not supply this target. No accepted public endpoint is copied privately. The candidate directly imports only Foundation, and uses its established public representation, carry, symmetry, and admissibility APIs. There is no new donor object import.

## Bounded new diagnostics and reproducibility

Exactly one new-only diagnostic execution checked three uncovered scalar cells: target-twelve nongrowth (76 assignments, one antecedent), target-five growing second (76 assignments, four antecedents), and the new growing third cell (1,216 assignments, six antecedents). The total is 1,368 assignments, eleven antecedents, zero failures. Its code and complete witnesses are saved; the latch is CLOSED1.

The reproducible author checker does not execute this diagnostic. It authenticates the saved diagnostic code and result, candidate source/audit, literal donors, saved acceptance text, caller maps, complete assembly, every retained branch/overlap, ownership qualification, and actual source publication. It performs no Lean, native, accepted-proof, original-log, original-artifact, binary, intake, or ref operation.

The original bounded occupancy check read all 201 returned issue505 comments across three pages and three bounded code searches. The existing R134 comment 8086959716 was updated and fully read back. The absence statement is scoped to those observations. Root's current THREE cohort and R126's [2,16,11] obstruction lane remain unchanged.
