# Short folded-prefix obstruction [1, 10, 3]

## Exact statements

The generic endpoint takes p, L, Admissible L p, L>=3, plus the three equations nextColumns p L i=forbiddenPrefix i for i<3. The actual196 endpoint takes k,d,W, a canonical representation of orbit196 k, W>=4, plus the same three folded-column equations. Both conclude False. There is no added clock, time, center, residue, terminal-window, or digit-splitting premise.

This is submitted Lean source with full imported audits, pending native elaboration. It is distinct from the accepted27-column obstruction 和 the unformalized central-state criterion. It does not establish a generic nine-history exclusion.

## Nongrowth

Let x=p0 和 y=carry p(L-1). Admissibility gives x>0. The SAME reflected carry transition with terminal carry0 gives (x+y)/10=0. Therefore x+y<10, x<10, 和 the first folded emission is x mod10+(x+y)mod10=2x+y>=2. This contradicts output1.

The source obtains the equations from accepted folded_carry_transition 和 folded_emission_no_overflow. The scalar lemma needs no separate upper bound on y.

## Growth

The accepted outer overflow equation gives q0+10*carry p1=p0+1. Output q0=1, positivity p0>0, 和 carry p1<=1 imply p0=10 和 carry p1=1.

Set x=p1, b=carry p(L-1), c=carry p(L-2). Accepted bounds give x<=18 和 b,c<=1. The SAME reflected transition gives (x+c)/10=b. The SAME second emission gives
(x+1)mod10+(10+b)mod10=10.
Since (10+b)mod10=b, the residue bound forces b=1. The reflected transition excludes x=8; the remaining case is x=18. The complete bounded scalar possibilities are (18,1,0) 和 (18,1,1).

Symmetry then gives p(L-2)=18. The third growing output contains (18+carry p(L-2))mod10, which is8 or9. Its other summand is nonnegative, so the total cannot be3.

The source explicitly normalizes L-1-1=L-2 before transporting the reflected carry equation. It makes no distinctness assumption about mirrored columns, so L=3 is covered.

## Clock exhaustion

Admissibility supplies carry p L<=1. The public theorem splits carry p L=0 versus its complement, deriving carry p L=1 in the latter case. Both clocks are covered without adding a caller premise.

## SAME canonical actual196 transport

The private same_canonical_columns helper is copied byte-for-byte from accepted43fa. It uses fixed-width value_injective on the two canonical digit functions 和 applies equality at both reflected indices.

The actual-row wrapper is the accepted43fa template with five textual substitutions: two theorem names, 28<=W to4<=W, prefix range i<27 to i<3, 和 derived predecessor bound27<=L to3<=L. REUSE_AND_CONSTRUCTION.json contains the entire before/after bodies 和 executed inverse.

At k=0, numeric196_width_bounds0 和 decimalLength_of_canonical identify the canonical width with L satisfying2*L<=7. This contradicts W>=4. No decision procedure evaluates the well-founded decimalLength definition.

At k+1, positivity supplies a canonical predecessor e,L. Let p=columnSum e L. Accepted representation_next gives a canonical successor f of width nextWidth p L 和 its exact nextColumns representation. Canonical length uniqueness identifies W with that width; nextWidth p L<=L+1 gives L>=3. Fixed-width value injectivity transports the three columns from the given d to this SAME f. The generic theorem then applies to this actual predecessor p,L.

## Evidence 和 scope

Only P196.Foundations.LychrelDigitSums is imported. FOUNDATION_APIS.json pins its actual218799-byte source 和 nine complete used API signatures. No accepted theorem is independently reproved.

The source contains two public theorems, seven private theorem boundaries, one literal prefix definition, no holes, no native_decide, no new axioms, no disabled linters, 和 unchanged resource options. Both audit examples repeat full public types 和 apply all five or six arguments. Source 和 audit print complete ordered FQNs.

The author executed53 static identity/API/reuse checks 和150 bounded scalar assignments or carry-bit cases. These JavaScript diagnostics are not Lean acceptance. Both complete paired source/audit readbacks passed. Independent source review is delegated to incoming_repair_gate; root owns future native activation.
