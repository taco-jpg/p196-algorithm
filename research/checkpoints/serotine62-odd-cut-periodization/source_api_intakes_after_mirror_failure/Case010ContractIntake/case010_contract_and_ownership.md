# Case010: exact source contracts 和 current ownership

Status: bounded source/API/ownership intake only. No competing proof, claim, numerical search, native stage, workflow, or ref action.

## Conclusion

No genuinely unassigned direct composition was identified. R5's current issue481 comment8049791547, updated 2026-12-25T00:26:39Z, explicitly takes the missing full-word growing F->G followed by nongrowing G->H, with H canonical width12 和 exact paired word [6,12,16,11,0,13,13,0,11,16,12,6]. R93 owns the structural inverse/clock lane, the existing F->G->H->P higher-time consumer, 和 the distinct width9/10/11 refinements. This current R5 amendment postdates manager83's recorded case010 relevance delta, so the missing edge is no longer an unallocated research opportunity.

This does not establish the missing edge or an actual196 application. It establishes who is already working on the exact obligation. No62 source was authored.

## Exact accepted clock contract actually read

File: P196/Actual196NongrowthAdjacency/SixTwelveSeventeenAncestryClock.lean.
Source Git1ad85c565cd17a85cc3d4dc8f2131b4a0009b5a1,8282B/SHA c24bd6893d00d5374f5578d1fac3577adc9ae96f48e7da234ce406a700511edf.
Original acceptance is reported in run51689750488, permanentc9bb4479b3d6e4a8849c92b9e37824234ed99101. The original source's UNCOMPILED banner predates that acceptance; this intake does not rerun or independently re-audit its original receipts.

```lean
theorem numeric_positive_time_two_step_clock
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    let q := columnSum d L
    let W := nextWidth q L
    let r := nextColumns q L
    let N := nextWidth r W
    let s := nextColumns r W
    3 ≤ N → s 0 = 6 → (s 1 = 12 ∨ s 1 = 17) →
      ((carry q L = 1 ∧ carry r W = 0) ∨
       (carry q L = 0 ∧ carry r W = 1)) ∧
      (s 1 = 17 → carry r W = 0 ∧ carry q L = 1)
```

For the named window F->G->H, q is F, r is G, 和 s is H. The positivity premise concerns the actual source time of F, not merely the integer F>0, 和 not the later G or H time. A label shift cannot create a canonical predecessor.

The source directly imports the existing R91 OuterOneSupport. Its positive-time bound is an essential proof input; it is not an accidental numerical convention.

## Exact inverse contract actually read

File: P196/Actual196NongrowthAdjacency/GrowingThirteenPredecessor.lean.
Source Git9cfefa2df26ae1d80dd786c38b9e2b2b27e69a1d,12799B/SHA47591567b354a9242b4cfa896de0f6504abaea2d43c7812b92ce1d1856a6879d.
Original acceptance is reported in run51688637893, permanentd3e2375d9854df6227728084fae5e2092d5abb46.

`four_column_inverse` assumes Admissible L q, a,b,c<=1, 和 nextColumns q L prefix[13,5+9a,5+9b,3+9c]. It concludes L>=7, carry q L=0, nextWidth q L=L, prefix[6,12+5a,12+4b-10a,1+10b+(4+a)c], all eight exact low/reflected carry equations, 和 the conditional width7/8 restrictions. In the actual Lean type the third-coefficient equality is q2+10*a=12+4*b, retaining Nat arithmetic exactly.

`numeric_after_three_growing_thirteen_predecessor` takes positive ordinary seed n, t>=3, a supplied canonical P=orbit n(t-2), bit bounds 和 that P prefix. It returns canonical H=orbit n(t-3), the SAME nextWidth/nextColumns join to P for every bounded coefficient, L=W, 和 all17 H-profile clauses. It does not construct an arbitrary new F or replace any actual row.

For bits010, these formulas identify H prefix[6,12,16,11]. This is a source substitution into an existing profile, not a fresh case enumeration.

## R5's exact existing control

File: Clock0100111000NongrowthPredecessor.lean.
Public endpoint:
`P196.Actual196NongrowthAdjacency.Clock0100111000NongrowthPredecessor.nongrowing_predecessor_control`.

Exact source at a73bb658c411a63726edd0d7c3a55c07a873d2ad:
7116B/SHA113939aad6eff54e7693829a0571445786c7f22c97f8ef2b954b83288fae8797,
Gita1b7ec4996b4b9815575f1bfd7e20cfa496f9d6f.
The full source was read. It remains source-reviewed/native-pending in the observed owner comment.

The theorem retains G=234353352431, H=368606705863, P=737114312726, G>0,11|G, both initial canonical width12 rows, step G=H, the entire H word, step H=P, all12 literal states/widths, the complete00100111000 clock, every earlier nonpalindrome, final palindrome11, 和 the exact positive-tail identity to the original accepted control.

Those local times are G0,H1,P2. Its two initial zero carries are the G->H 和 H->P edges. The clock producer above concerns F->G 和 G->H instead. The control does not supply F->G or place F at positive time. Even a new ordinary F at seed-time0 would not by relabeling supply the producer's ht>=1; an actual higher-time window or a genuine earlier canonical predecessor would still be needed for that application.

## Existing full consumer 和 evidence boundary

R93's two current comments name the previously independently reviewed F->G->H->P source by prefix109bed2b, with t>=6, all actual joins/widths 和17 H-profile clauses. They keep this consumer in the same structural lane. Combining the reported H time t-3 with its two earlier rows gives G at t-4 和 F at t-5; t>=6 is precisely enough for F's positive source time. This time correspondence is an API comparison, not an independently checked complete type of109bed2b.

The comments/report do not provide109bed2b's full blob identifier or full Lean declaration. One lookup treating that prefix as a commit returned no such commit. No source identity, theorem name, import, or completed application was invented. The exact complete consumer type therefore remains unverified by this intake; its existence/ownership is reported from R93's original current comments. That limitation does not make it unowned.

Current ownership:
- R5: exact width12 case010 whole-word feasibility, now explicitly including growing F->G before nongrowing G->H.
- R93/root: structural nongrowing/clock10 refinement; its ancestry_consumer: growing half; both within the already owned F->G->H->P lane.
- R93: distinct width9 middle-column proof 和 current width10/11 compatibility.
- R91: accepted outer-one support 和 existing ancestry dependencies.
-10/58/87/79: existing actual196 routing/frontier roles remain unchanged; no new caller assignment is inferred.

The concrete outstanding result is a SAME-word feasibility witness or obstruction for R5's already assigned full F->G->H condition, followed by the existing owner's positive-time/actual196 composition if its exact hypotheses can be met. No extra62 wrapper, duplicate search, or claim is justified by this intake.

## Read evidence

- [Manager83 current issue](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8045095231), updated 2026-12-25T00:29:23Z.
- [Exact manager relevance delta](https://github.com/taco-jpg/p196-algorithm/blob/3ed378cda87005c5367db1087188589a57db490a/reports/research/Serotine5RankCertificate/51652895996_1/manager83-review/management_v13/case010_relevance_delta.json).
- [R93 clock/consumer statement](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8050106967), updated 2026-12-25T00:24:28Z.
- [R93 inverse/ownership statement](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8050044136).
- [R5 exact control 和 NEW F->G continuation](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8049791547), updated 2026-12-25T00:26:39Z.
- [Actual R5 source](https://github.com/taco-jpg/p196-algorithm/blob/a73bb658c411a63726edd0d7c3a55c07a873d2ad/research/checkpoints/serotine5-clock0100111000/dependent-source-packet/P196/Actual196NongrowthAdjacency/Clock0100111000NongrowthPredecessor.lean.txt).

All source bodies/current comments are retained in this intake. No original Lean proof or control was recomputed.
