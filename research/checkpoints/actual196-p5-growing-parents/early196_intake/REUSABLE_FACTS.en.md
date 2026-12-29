# Early196 reuse intake

Role: `/root/research_intake`. Status: read-only inspection of existing accepted Lean sources and existing object caches. This intake executed zero Lean compiler/checker runs, numeric orbit computations, or finite-prefix replays. `SOURCE_OBJECT_INTAKE.json` binds every inspected source and observed object path/hash.

## Preferred existing theorem: universal196 width bound

The already accepted module `P196.Foundations.LychrelDigitSums` contains:

```lean
DecimalWidthGrowth.numeric196_width_bounds (K : Nat) :
  ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
    K+11 ≤ 4*W ∧ 2*W ≤ K+7
```

Source: `/workspace/scratch/b18db2e8ff6b/repo/lean/P196/Foundations/LychrelDigitSums.lean`, SHA256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`.

Its accepted object is already available at all three inspected cache locations:

- `/workspace/scratch/03204fd2f5d1/o11-native/objects/P196/Foundations/LychrelDigitSums.olean`
- `/workspace/scratch/p196-387-I-six-J-native-v110/objects/P196/Foundations/LychrelDigitSums.olean`
- `/workspace/scratch/b18db2e8ff6b/repo/lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean`

Each observed object has13922984 bytes and SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. The current P5 proof modules already use this provider.

### Existing transport APIs

`P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction` provides:

```lean
DecimalPrefixObstruction.canonical_columns_agree
    (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical n e W) :
  L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i

DecimalPrefixObstruction.prefix_width_ge_five
    (q : Nat → Nat) (L a b c : Nat)
    (ha : Admissible L q) (hp : Prefix q L a b c)
    (hac : a ≠ c) (hbc : b ≠ c) : 5 ≤ L
```

Here `Prefix q L a b c` is exactly `3 ≤ L ∧ q 0=a ∧ q 1=b ∧ q 2=c`. `NormalizationBridge.canonical_admissible` in the Foundation module supplies admissibility of `columnSum d L` from the supplied canonical representation. Its central-column clause is `∀ i, i<L → i=L-1-i → q i % 2=0`.

The PrefixObstruction object is present in the `o11-native/objects` and `p196-387-I-six-J-native-v110/objects` caches, at module path `P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.olean`. Both observed objects have967728 bytes and SHA256 `d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92`.

### New specialization handed to the authors

This is an adapter proposal, not a new result compiled by this intake. For a supplied canonical row at time `t<5`, apply `numeric196_width_bounds t` and canonical width uniqueness to obtain `2*L≤t+7`, hence `L≤5`. A proposed `[5,4,15]` prefix gives `L≥5` using the existing prefix-width theorem. At `L=5`, index2 is the center; its coefficient15 violates the existing even-center clause. Thus the proposed prefix needs width at least6, excluding all early times0..4 through the universal width bound.

This reuse route avoids rebuilding any finite numeric or folded orbit certificate. Root and `/root/lean_environment` received the exact existing theorem/API handoff; new specialization verification belongs to their P5-prefix module.

## Existing exact finite witnesses

### Numeric times1–3

The same cached Foundation object exports:

```lean
Lychrel196.first_steps :
  orbit 196 1 = 887 ∧ orbit 196 2 = 1675 ∧ orbit 196 3 = 7436
```

Time0 is the defining base of `orbit`. This endpoint does not itself provide time4 or a canonical digit witness for each listed integer.

### Checked folded chain

`P196.FoldedDFAMonitor.FortyFourStateLowerBound.Orbit` defines `Fusion196.firstWords` and exports:

```lean
Fusion196.initial_check :
  checkForwardChain ⟨[7], some 18⟩ firstWords = true

Fusion196.initial_accept {N : Nat} (M : DFA N)
    (hc : Closed M) (hseed : M.accepts ⟨[7], some 18⟩) :
  ∀ w ∈ (⟨[7], some 18⟩ : Word) :: firstWords, M.accepts w
```

The inspected checked-chain entries begin:

| Chain position | Pair list | Center |
| ---: | --- | --- |
| 0, explicit seed | `[7]` | `some 18` |
| 1, first stored successor | `[15]` | `some 16` |
| 2 | `[6,13]` | `none` |
| 3 | `[13,7]` | `none` |
| 4 | `[4,11]` | `some 14` |

The stored list starts at the first successor, not time0. Its declaration is `Fusion196.firstWords`; the Loops module imports it rather than defining a distinct `Fusion196.Loops.firstWords` declaration.

Existing objects:

- `/workspace/scratch/b18db2e8ff6b/repo/lean/.lake/build/lib/lean/P196/FoldedDFAMonitor/FortyFourStateLowerBound/Orbit.olean` —269904 bytes.
- `/workspace/scratch/b18db2e8ff6b/repo/lean/.lake/build/lib/lean/P196/FoldedDFAMonitor/ForcedTransitionCollisions/Loops.olean` —540912 bytes.
- `/workspace/scratch/b18db2e8ff6b/repo/lean/.lake/build/lib/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.olean` —280296 bytes.

The Core module's `checkForwardChain` recursively records `Ready w`, `stepWord w=v`, and the remaining chain. `ready_admissible` and `ready_fold` connect each Ready word to the existing column semantics. `initial_accept` is a DFA-acceptance consequence; it is not an indexed numeric canonical-orbit theorem. No direct indexed canonical witness adapter for these four stored successors was found in these inspected endpoints.

### Archived arithmetic chain through time4

The source module `P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks` contains:

```lean
Agent104.DFASafety.TwentyStateLowerBound.positive_arithmetic_checked :
  checkArithmeticChain 196 archivePositiveIntegers.tail = true
```

`archivePositiveIntegers` begins `[196,887,1675,7436,13783,...]`. `checkArithmeticChain` in `FinitePrefixCertificate.Certificate` records the exact ordinary-decimal step equalities. Its source signature is available, but objects for Checks, its Data module, and Certificate were absent from the three inspected cache roots. This intake did not rebuild them. The already available universal-width route therefore needs fewer dependencies and avoids restoring this larger finite certificate.
