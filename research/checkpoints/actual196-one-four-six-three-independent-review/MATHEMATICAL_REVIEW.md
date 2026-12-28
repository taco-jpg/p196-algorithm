# Independent source review: OneFourSixThreeIncoming

## Result and scope

The complete current source and imported audit support SOURCE_API_PASS_NATIVE_PENDING. No source correction is requested. This is a mathematical and interface review of the exact source core e5178b0bb24f28cd2aa0376d715c7c251f118151, not a Lean parsing, kernel, or native-acceptance result. The three public endpoints were read in full, including all proof bodies and complete nested conclusions. The current source is [OneFourSixThreeIncoming.lean.txt](https://github.com/taco-jpg/p196-algorithm/blob/e5178b0bb24f28cd2aa0376d715c7c251f118151/research/checkpoints/serotine134-one-four-six-three-incoming/sources/OneFourSixThreeIncoming.lean.txt).

The first endpoint covers an actual canonical orbit row with first four folded column sums [1,4,6,3] and width W at least 9. The second adds the carry of that same current row at W-4 equal to1. The third inserts the second result into one existing nongrowing branch of the complete [9,14,10,12] history. It preserves both inherited growing alternatives.

The reviewer did not author this current module or its [9,14,10,12] parent, and supplied no consultation on the new current proof. R134 is the current source author. Root authored the parent and supplied a limited confirmation of the conditional width-nine argument after R134's derivation; that consultation is not counted as this whole review. Earlier runtime, receiver and unrelated P196 source work by this reviewer remains a distinct role.

## Established helpers and exact import boundary

Only Foundation and NineFourteenTenTwelveReturnFrontier are Lean imports. Fifteen private declarations are whole-byte copies of the separately reviewed fourth-two template. These include the paired nongrowing cell, growing head and delayed emission equations, the canonical predecessor bridge, affine low-carry calculation and numeric width-clock bound. The shared beginning of the growing profile is also exactly the declared 1,755-byte donor prefix. Its current final fourth-cell argument is new.

The parent source has a whole source/API review at 8eea2c7c471b88a78f63b95f86435bc1453ea8a8, sealed 551dfd2de8c5e667dfd8e0bbf20d7de666462532. The template's whole review is dc36fe59405350e06058b5b1bbf558f5241bf993. Their complete current source bodies, API statements and reports were read and their identities verified. Their old checkers, scalar diagnostics and proofs were not executed. Their source-only status is preserved. In particular, no fourth-two public theorem is used as an inverse for fourth-three.

The actual predecessor bridge constructs one canonical predecessor at k-1, proves its Admissible record, relates its nextWidth to W and retains every successor-column equality for i<W. Canonical uniqueness is used to identify the represented successor with the supplied orbit row. This prevents a merely local carry solution from being promoted into an orbit occurrence.

## Why the predecessor must grow

The incoming row's leading column is1. If its actual predecessor were nongrowing, the first paired cell would have both outside input carries zero. The literal ng_zero_zero result gives its outer column equal to floor(1/2)=0. Admissible requires a positive outer column, so this case is impossible.

The bounded final carry is therefore1. The exact nextWidth equation becomes L+1=W for the same predecessor p. Since W>=9, L>=8. The growing-head equation supplies p0=10 and low carry1=1. The established second and third scalar lemmas, applied to that same array, supply p1=3+9b and p2=3+9c. The two low-carry transitions then give low carries2 and3 equal to b and c.

The names b,c,e,f denote the actual reflected carries at L-1,L-2,L-3,L-4. Their bounds come from carry_bounded on those positions. They are not four unconstrained replacement witnesses.

## New fourth-column scalar

Write x for p3. The premises are x<=18, binary c,e,f, the reflected quotient
e=floor((x+f)/10), and the exact output equation

    (x+c)%10 + (3+9c+e)%10 = 3.

The conclusion is x=9e, e<=c, e<=f, and floor((x+c)/10)=e. A direct algebraic check preserves the residue boundary:

- If e=0, its quotient gives x+f<=9, hence x<=9. With c=0 the delayed residue is3, so x%10=0 and x=0. With c=1 the delayed residue is2, so (x+1)%10=1; the same range again gives x=0. Both inequalities e<=c and e<=f hold, and the low quotient is0.
- If e=1 and c=0, the delayed residue alone is4, already larger than output3. Thus c=1. The delayed residue is then3, so (x+1)%10=0. As1<=x+1<=19, x=9. The reflected quotient1=floor((9+f)/10), with f<=1, forces f=1. The low quotient is floor((9+1)/10)=1.

Thus the x=9 case is retained exactly in the e=1,c=f=1 arm. The e=0 arm retains b,c,f without an unwarranted extra restriction. This is direct algebra, not a replayed scalar enumeration.

The Lean proof splits the actual bounded c,e,f parameters, retains both quotient and emission hypotheses, and proves all four conjuncts. Its application uses p3 and the actual L-2,L-3,L-4 reflected carries from the same predecessor. The computed low quotient feeds the actual folded_carry_transition at column3. The resulting complete ports are

    columns [10,3+9b,3+9c,9e]
    low     [0,1,b,c,e]
    high    [1,b,c,e,f].

When L=8, the high position L-4 equals4. The already-proved low carry4=e gives f=e. This overlap is recorded explicitly in the general incoming endpoint.

## Conditional exclusion of width nine

The general theorem alone does not assert W>=10. The retained endpoint needs the additional condition carry(current,W-4)=1 on the same supplied current row.

Assume W=9 in that endpoint. The exact width relation gives L=8. Admissible symmetry at predecessor column3 gives p3=p4. Since p3=9e and low carry4=e, the growing emission at predecessor position4 is

    (9e+e)%10 + (9e+e)%10 = 0,

for either binary e. The complete successor join at i=4 therefore makes the current central column sum zero.

Independently, the current prefix [1,4,6,3] has low carry4=0: the four successive low carry quotients are all zero. Its central column sum0 then forces low carry5=0. But at W=9, the retained condition at W-4 is precisely carry5=1. The contradiction excludes width9.

The source's center lemma uses symmetry of an even-width predecessor and the same central carry in both emitted residues. It does not treat mirrored central positions independently. Zero is consistent with the odd current row's even central-column requirement; parity alone would not exclude W=9. The retained high carry is therefore essential, and the two public endpoints correctly keep that distinction.

It follows that W>=10 and L>=9. The established canonical bound 2W<=k+7 then gives k>=13. Every inequality concerns the actual current canonical row, not a new local realization.

## Exact parent extension and same witnesses

The parent contract is 3,921 raw UTF-8 bytes. The new composed contract is 4,935 bytes. A single 1,014-byte insertion at the existing nongrowing r branch recovers the entire parent statement in both directions. The original initial growing alternative and the later growing alternative are unchanged in full, including their column/carry vectors, width7 parity conditions and width8 carry overlaps.

The parent supplies p at k-1, q at k-2 and r at k-3, with all canonical and Admissible records, nextWidth equations and full emitted-column joins. Only the branch in which the same r has [1,4,6,3], width M=W>=9, low00000 and high00001 is strengthened.

The proof extracts the existing last reflected carry from hhighR and calls the retained endpoint at (k-3), M, r. It does not construct another r or exchange an existential witness. The result gives the next predecessor s at (k-3)-1, and the explicit natural-subtraction identity rewrites this clock to k-4. The canonical record and strict clock inequality are rewritten together.

The inherited r witness remains in the conclusion with every old field. The added s witness retains Canonical, Admissible, N>=9, N+1=M, growing carry1, exact nextWidth and all joins back to that same r for i<M. Its b,c,e,f are the same array's bounded reflected carries. The inequality13<=k-3 yields original k>=16; the strict inequality k-4<k-3 is retained.

The new final family remains conditional. The proof does not exclude either parent growing branch, assert that a displayed row occurs, establish a global rank descent, or resolve P196.

## Full API, admission format and source compatibility

Independent extraction reconstructs all four full/raw maps from the source declarations and the complete audit examples:

| Endpoint suffix | Raw bytes | Trimmed bytes | Explicit arguments |
| --- | ---: | ---: | ---: |
| actual196_one_four_six_three_incoming |1157|1151|9|
| actual196_one_four_six_three_retained_incoming |1230|1224|10|
| actual196_nine_fourteen_ten_twelve_deeper_nongrowing_frontier |4935|4929|9|

The raw source and audit type strings are byte-identical, including separator whitespace. Calls pass every argument in the declared order. Both files contain exactly three fully qualified axiom-print commands. No axiom output was observed because no Lean process was invoked.

The source and audit contain no sorry, admit, sorryAx, opaque/axiom declaration, unsafe extension, native_decide, by_contra, norm_num, or linter-disabling option. New binary equality cases act on ordinary scalar parameters. The center and carry arguments were read in full. This lexical and proof-body inspection does not claim compiler success.

The standard report uses exact commit-string source_origin and audit_origin aliases, complete source/audit paths and all byte/SHA/Git pins, numeric explicit_imported_types=3, and the standard endpoint-map representation. The author's 293 checks are attributed separately and were not replayed. The fresh independent checker verifies current custody, complete API reconstruction, literal helper identity, exact parent inverse and the concrete proof-structure obligations; mathematical reasoning is recorded above. Native compilation, actual axiom inspection and eventual downstream import closure remain future gates.
