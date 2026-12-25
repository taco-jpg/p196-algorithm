# Zero-four history with an actual immediate predecessor

Status: SOURCE_ONLY_UNCOMPILED. The source, complete imported type example, 和 axiom-print command are prepared; no compiler, replay, imported audit, enumeration, inverse search, or native mathematical process has run for this new module.

## Exact contract

The sole endpoint is
`P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor.same_history_with_predecessor`.

Its only independently supplied word 和 width are an admissible P of width K, with K >= 4. The theorem type itself defines:

```lean
let U := nextColumns P K
let L := nextWidth P K
```

Thus neither U nor L can be substituted independently. The remaining premises are exactly the previous SAME-history frame: U, T(U), 和 R(U) have zero terminal carries; Q(U)(0)=11; U(1)=7; U(2)=10 or11; Q(U)(1)=0 和 Q(U)(2)=4. The actual Q then grows to A, A 和 B do not grow, 和 the actual third successor S satisfies S(2)<=9. The complete imported audit repeats every premise, let-binding, 和 conclusion.

The result retains the original predecessor facts:

```text
carry P K = 1
P(0)=10
P(1)=6 or15
P(2)=13
P(3)=9
carry P (K-4)=0
```

It also gives the exact literal tuple:

```text
(U(3), Q(U)(3), carry U (L-4), carry T(U) (L-4), carry R(U) (L-4))
  = (3,14,1,1,0)
```

## Reused source dependencies

Only the following two modules are directly imported. Both remain uncompiled source dependencies, with completed independent source reviews; those reviews are not native acceptance.

- `ZeroFourPastFutureFourth`, source SHA256 `f7d8ff864477fd9ba2c80ff00c6225f0218a93423869b735f7d0491c0189c8e3`, supplies the four literal necessary tuples 和 the forced U(2)=10.
- `ZeroFourImmediatePredecessor`, source SHA256 `6ed8ad0fc72cd2f8b5d935d29ab6ee03076ac2d85db39c00a4289ee24b36b558`, supplies the original predecessor profile when its actual successor begins 1,7,10 和 has fourth coefficient at most3.

The accepted `OuterElevenSupport.outer_chain` is reused transitively to obtain U(0)=1 from the same three nongrowth steps 和 Q(0)=11. Foundation's accepted admissibility transport, carry recursion, reflected transition, delayed digit, 和 overflow/nongrowth emissions are reused unchanged.

## New column-4 elimination

Foundation's `admissible_next` first establishes admissibility of the literal U at its literal width L. The next-width definition gives L>=4. The past/future theorem then gives U(2)=10, U(3) in {1,2,3}, 和 its four actual tuples. Support's U(0)=1 allows direct application of the immediate-predecessor theorem to P itself.

That theorem forces U(3)=3 和 the predecessor profile above. The first two tuples, with U(3)=1 or2, are thereby impossible. The new argument eliminates the remaining Q(3)=9 tuple as follows.

1. K=4 would give P(0)=P(3) by original admissibility symmetry, contradicting 10 versus9. Therefore K>=5, 和 the actual growing width is L=K+1. All subsequent column-4 calls are within their original source widths.
2. P(0)=10 gives low carry at1 equal to1. P(1)=6 or15 和 P(2)=13 give low carry at3 equal to1; P(3)=9 then gives low carry at4 equal to1.
3. The accepted `folded_delay_update` at original column3, with `carry P (K-4)=0`, makes the delayed reflected digit exactly9. The original overflow emission at column4 is therefore
   `U(4)=(P(4)+1)%10+9`,
   so U(4)>=9.
4. In the Q(3)=9 tuple, `carry U (L-4)=0`. The original reflected transition at column4 says
   `0=(U(4)+carry U (L-5))/10`.
   Combined with U(4)>=9, it forces U(4)=9 和 `carry U (L-5)=0`.
5. The actual prefix U(0..3)=1,7,10,3 gives low carry at4 equal to0. The original nongrowth emission U->T therefore gives T(4)=18.
6. The same Q(3)=9 tuple also requires `carry T (L-4)=0`. Its original reflected transition at column4 would then assert
   `0=(18+carry T (L-5))/10`,
   which is impossible for a natural carry.

The fourth tuple is therefore the sole remaining necessary case. The new scalar helpers isolate the short arithmetic implications. The physical helpers keep all source functions 和 carry indices literal; the final proof applies them to the same U 和 L defined from P.

## Boundaries 和 qualifications

The proof explicitly derives K>=5 before using original P column4. Its delayed digit uses `K-1-3=K-4`; the later U/T reflected transitions use `L-1-4=L-5`. It does not infer width equality from function equality: L is initially defined as `nextWidth P K`, 和 L=K+1 is obtained only after the actual terminal carry is proved to be1.

The theorem gives a necessary profile. It does not claim that the surviving tuple is realizable, that the earlier explicit Q(3)=14 control realizes this longer history, or that P belongs to the 196 orbit. No final-palindrome assumption, actual196 exclusion, previous table regeneration, or independent inverse census is asserted. The already reviewed predecessor 和 past/future files are unchanged. This consumer remains a separate source-only module outside any frozen native scope.
