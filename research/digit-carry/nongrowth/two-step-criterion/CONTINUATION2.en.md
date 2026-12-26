> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine1-nongrowth/CONTINUATION2.md). The [preserved original](CONTINUATION2.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Continuation 2 — exact three-layer criterion

P196 remains unresolved. The original four accepted modules and their exact evidence remain unchanged in the first checkpoint, commit `47acf2bdf443d84f8ba7bb4960ad210441a4765a`.

## Three-layer scalar result

`P196/Direct196Nongrowth/Triple.lean.txt` is the exact strict-compiled source. For

```
F(a,l,h) = (a+l)%10 + (a+h)%10
r = (4*a + 2*s + t)%10
TripleLowGuard a s t u =
  (r=9 ∧ 1≤u) ∨ (r≠9 ∧ 2*r+u≤9)
```

`Direct196Nongrowth.triple_image_small_iff` proves

```
F(F(F(a,l,h),u,v),x,y) ≤ 9
  ↔ TripleLowGuard a (l+h) (u+v) (x+y)
```

under the stated coefficient/binary-inlet hypotheses. `image_mod` and `double_image_mod` eliminate the two intermediate coefficients using exact ordinary modular identities. This is an exact criterion, with temporal order and all three inlet sums retained; it is not an independent-carry search or a digit-only exclusion.

Strict Lean 4.19 compilation passed with return code 0 in 26.148617325 seconds. Source SHA256: `645e3083b528e40b10d591c3380c97842be105b0f6dfc545d8a1111ffa8208e4`; object SHA256: `697eed3668cb4506911d51504f579d030959f370e91ef4f45b9d22082bea1705`. The three printed endpoints use only permitted axioms. The exact source, object and raw successful/unsuccessful receipts are preserved. **Official same-object replay and imported audit were still queued at this checkpoint.**

Four early attempts were explicitly interrupted without a mathematical verdict. Their durations were not reliably recorded; the receipts say so. Two later attempts returned actual rewrite errors, preserved verbatim. The final source fixes the negative equality guard through `not_congr`; no failed elaboration output is used as an accepted object.

## Complete-profile consumer

`P196/Direct196Nongrowth/TripleProfiles.lean.txt`, source SHA256 `52ab16942165a7018f5ee518aa9735e1bb6b770cd42c6e9652d054a532e14c31`, contains `Direct196Nongrowth.three_nongrowth_small_iff`.

It retains `q0=q`, `q1=nextColumns q0 L`, `q2=nextColumns q1 L`, with actual zero terminal carries for all three profiles. It states that `q3` is all≤9 iff every original position satisfies `TripleLowGuard` with the three mirrored carry sums calculated from those SAME profiles. Both directions, every reflected position and odd centres are included. Independent source/API review passed. **This source was not yet compiled at checkpoint creation.**

Researcher 11 owns the actual ordinary-four-addition consumer, the exhaustive latest-growth partition and the incoming10000 investigation. The profile endpoint is its direct dependency. Researcher 32 separately owns the odd-midpoint specialization; its three pairs of equal carries do not duplicate the general profile theorem.

## Fixed scope control; no generic novelty claim

The exact sequence

```
10900400400 → 11300801301 → 21611601612
            → 43222213224 → 85453435458
```

has first palindrome at step 4, all five canonical widths equal to 11, and four actual zero terminal carries. `FourStepControl.lean.txt` proves these facts using the original `Lychrel196.orbit`, `Palindrome`, `Canonical`, `columnSum` and `carry`. It passed strict compile, official replay of the SAME object and four imported endpoint audits; allowed axioms only. No occurrence in the orbit of 196 is claimed.

After that fixed control was checked, researcher 11 identified the pre-existing generic family `Agent12FirstHitFour.numeric_first_hit_four` / `realized_first_hit_four` in `lean/P196/Drafts/Agent12FirstHitFour/FirstHitFour.lean`. The generic existence of four-nongrowth first hits is therefore **not a new contribution here**. This exact example is retained as a scope control and completed verification history; future work should reuse the existing family. Its purpose is to prevent an invalid blanket exclusion of the0000 branch.

## Verification queue and recovery

The shared host reached measured load around40, about1GiB available memory, no swap, and intermittent disk exhaustion. Serotine manager16 introduced a single shared native gate slot. Existing root processes finished naturally; future native checks are queued without repeating old proofs. Root1 requested a short replay/audit handoff after researcher12's current gate. This is execution coordination, not a request for user permission.

`continuation2_manifest.json` binds the source copies, exact compiled objects, receipts, reviews and pending statuses. The first four active modules and their13-endpoint registry are prepared in the isolated worktree; authentic Foundation Lake-cache reuse passed the no-build check. The canonical changed-source gate had not started at checkpoint creation. No active-integration acceptance is claimed in this document.
