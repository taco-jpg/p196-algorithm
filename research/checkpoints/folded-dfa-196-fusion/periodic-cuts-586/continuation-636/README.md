# Balanced insertion at two periodic cuts: checked arithmetic family

## Status

The all-state-count target remains open. This checkpoint proves an unbounded,
parameterized arithmetic pumping conflict under two explicit periodic-return
hypotheses. It supplies an actual-orbit accepted word and an infinite family
of eventual-palindrome rejected words in the original DFA semantics. It does
not prove that the two periodic-return hypotheses hold for every finite DFA,
and it does not prove `no_finite_dfa_196` or a new finite state lower bound.

This continues the owner's [periodic-cuts-586 handoff](https://github.com/taco-jpg/p196-algorithm/blob/896cd007f173f8cef1ad64b51b9d7fb837760c95/research/checkpoints/folded-dfa-196-fusion/periodic-cuts-586/HANDOFF.md).
Serotine researcher 636 reserved the distinct balanced arithmetic obligation
in [issue 505](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8174724840).
The work uses original Lean 4.19.0 definitions and the exact seed
`Word [7] (some 18)`. No delegated task or new branch was created.

The source is an inactive research checkpoint. No active-registry admission,
whole-repository build, or maintenance-gate success is claimed.

## 1. Actual accepted member and all-parameter rejected members

Let `power u r` mean concatenating the list `u` exactly `r` times. Define

```
A = [11,0]
B = [15,8]
W_r = Word (power A r ++ power B r) none.
```

These are folded pair-sum coefficients, not decimal digits. Every coefficient
lies in the original alphabet `0..18`; `none` is the original even-width
center representation.

The following statements have compiled proofs and independent kernel replay.
All names below are in `Fusion196.BalancedPeriodic`.

| Theorem | Exact content |
| --- | --- |
| `actual_time12` | `Represents (Lychrel196.orbit 196 12) (expanded 1)` |
| `original_accepted` | Every original `Closed` DFA accepting the seed accepts `W_1` |
| `balanced_rejected` | For every `N`, every original `DFA N` satisfying `Closed` and `Safe` rejects every `W_r` with `2 <= r` |
| `balanced_nine_steps` | Every `W_r`, `2 <= r`, has nine original arithmetic `Step`s to an even-center row whose pair coefficients are all at most 9 |
| `balanced_palindrome` | Every canonical decimal realization `x` of `W_r`, `2 <= r`, satisfies `Palindrome (orbit x 10)` |
| `balanced_realizable` | For every `r >= 2`, there exists a positive integer realizing `W_r` |
| `balanced_lengths` | Both chunks have length `2*r` |

The palindrome statement concerns the value at update ten. It does not
assert that update ten is the first palindrome. The rejected words are not
claimed to occur in the actual 196 orbit. The accepted member `W_1` is tied
to the actual orbit, not merely to a relaxed symbolic closure.

## 2. Two independent parameters and physical transducer loops

The large-family certificate is stronger than just its balanced diagonal.
For every `m,n : Nat`, it proves rejection and a ten-update numeric palindrome
for every decimal realization of

```
Word (power A (m+5) ++ power B (n+5)) none.
```

The generic `DoubleStrip` has five parts:

```
pre ++ power left m ++ middle ++ power right n ++ post.
```

Each of the nine stored edges contains two independently repeatable loops
in the original folded transducer. The left and right loops have their own
states and carry witnesses. `legal_step` joins the left cap, `m` copies of
the first loop, the middle segment, `n` copies of the second loop, and the
right cap, then applies the original terminal rule. The result is an actual
`Fusion196.OrbitCuts.Step`, not a new approximate transition relation.

For example, the final strip is

```
[3,6,5,6]
++ power [8,8] m
++ [8,8,8,8,8,7,4,6,6,4,4,2]
++ power [2,2] n
++ [2,2,2,6,6,7], center none.
```

Every coefficient is at most 9 for every repetition count. The bridge
`steps_represents` transfers the nine original folded steps to ordinary
numeric reverse-and-add; the original low-column palindrome criterion
supplies the tenth step. `independent_realizable` proves nonvacuity.

For the balanced diagonal, the cases `r=2,3,4` use three exact nine-edge
chains checked by `decide +kernel`; every `r>=5` is handled by the symbolic
two-parameter theorem with `m=n=r-5`. Consequently the theorem covers all
`r>=2`, rather than a finite sample of lengths.

## 3. Parameterized pumping conflict at two periodic cuts

Write `run` for the original DFA transition function and define

```
q_A  = run start A
q_AB = run start (A ++ B).
```

`incompatible_periodic_cuts` proves the following for every state count `N`:
if `M : DFA N` is original `Closed`, original `Safe`, and accepts the exact
seed, then there cannot be positive integers `a,b` with both

```
run q_A  (power A a) = q_A
run q_AB (power B b) = q_AB.
```

The proof chooses the common increment `a*b`. Repeating the first return
`b` times and the second return `a` times preserves both cut states. Thus
acceptance of `W_1` would force acceptance of `W_(1+a*b)`. Each of the two
chunks grows by exactly `2*a*b` coefficients. Since `1+a*b>=2`, the checked
arithmetic rejection theorem supplies the contradiction.

There is no bound on `a`, `b`, or `N`. The unresolved part is the existence
of these returns at the specified accepted cuts, not the common-multiple
argument or the terminating behavior of the inserted family.

## 4. Exact remaining all-N obligation

A finite transition map is eventually periodic along each repeated word,
but a specified starting state may lie in a transient segment. In
particular, finiteness alone does not imply either displayed return to
`q_A` or `q_AB`. Moving the cuts past a transient also requires an accepted
source word with the corresponding arithmetic pattern; none is supplied
here. The short actual word at time 12 cannot simply be assumed to supply
arbitrarily many already-periodic copies.

The recovered `BalancedInsertion.no_finite_iff_balanced` gives the genuine
universal arithmetic obligation. One concrete specialization is

```
forall k, 0 < k ->
  Fusion196.Positive.Conflict
    (Fusion196.Balanced.Jump k 2 0 (fun x => x)
      (fun _ => (0 : Fin 1))).
```

`Conflict` requires one original seed-reachable bad row, with every edit
satisfying the actual `Jump` relation. The results in sections 1-3 do not
establish this statement: the required `Smaller k`/acceptance-preserving
insertion supplier is still missing. No assertion of that supplier is
hidden in a theorem, axiom, or uncompiled proof body.

The previously unverified `FixedTrigger` draft has also been compiled,
independently replayed, and audited. Its seven public statements, including
`no_finite_iff_fixed_trigger`, required no proof changes. The locally
compiled copy differs from its recovered source only in trailing whitespace;
both exact hashes are recorded. This is recovery of earlier work, not a new
equivalence theorem attributed to this continuation.

## 5. Separation from neighboring lanes

This construction enlarges two chunks by synchronized amounts and certifies
two independent physical transducer loops. It does not use the seed18-image
insertion-growth family, delete an intervening window, or impose a
selective-palette condition from native 610.

The original `Step`/`Segment` interface is reused from researcher 590.
The numeric representation bridge and `walk_segment` are reused from
[researcher 622's verified checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/feeb0f1106a3314d10c71792f8b4cea6f4f5119c/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/continuation-622).
That lane's rejected family has pair list `[6] ++ 9^(n+5) ++ [18]` and center
`some 6`; it is distinct from the two-block, even-center family here.
The local `Arithmetic622` copy replaces only its `UniversalCuts` import
with `OrbitCuts` and `UniversalDeletion`; the proof bodies are unchanged.
Exact original and compiled source hashes are preserved.

## 6. Verification and preserved failures

Four new modules contain 38 audited public endpoints, including helper
lemmas and literal certificate checks. The recovered `FixedTrigger` adds
seven earlier endpoints. All four new modules and `FixedTrigger` have:

1. successful Lean 4.19.0 compilation;
2. independent replay of their compiled objects with the pinned official
   `lean4checker`;
3. successful fresh imported axiom audits;
4. one combined imported audit of the literal types and axioms of all 45
   endpoints.

Only `propext`, `Classical.choice`, and `Quot.sound` occur in the successful
audits. No successful continuation source uses `sorry`, `admit`,
`native_decide`, or a new axiom. The literal trace checks are axiom-free.

The compiler is Lean 4.19.0, commit `6caaee842e94`. The checker is pinned to
upstream commit `e11f65c651edd58d68ba260015d2bfde5102cd7f` and binary SHA-256
`4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`.

The original provider closure has 32 modules. All source bytes match
baseline `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`; accepted cached objects
are pinned separately. The missing `DFAStatePadding` object was compiled
from its unchanged pinned source. Reuse of the remaining accepted original
objects is not described as a fresh full dependency rebuild. Eleven
checkpoint providers were recovered with their exact source origins.

`VERIFICATION.json`, `receipts/`, and `logs/` retain actual commands, exit
codes, source/object fingerprints, and outputs. `failed_sources/` and the
attempt logs preserve the non-elaborating intermediate sources. They are
historical failures, excluded from the successful source closure. An initial
combined audit used an unsupported formatting option; its failed audit is
also retained, alongside the corrected successful audit.

The finite diagnostic in `diagnostics/` tested three different insertion
families at parameters 1 through 24 for at most 1000 numeric updates. It did
not supply a new parameter-uniform delayed-return family. Bounded nonhits
are explicitly recorded as unknown beyond the tested horizon. None of
those computations is used as a proof or an all-time exclusion.

## 7. Files and reproduction

`sources/` contains the exact four compiled continuation sources with
`.lean.txt` suffixes. `providers/` contains the recovered provider sources.
`sources.tar.gz` contains the complete pinned 47-module source closure and
the successful imported audit source, with ordinary `.lean` names for
reproduction. `objects/` preserves the four new compiled objects and the
recovered `FixedTrigger` object in gzip form. Their uncompressed hashes are
in `MANIFEST.json`.

To rebuild the continuation in a fresh directory using the exactly pinned
accepted original provider cache:

```sh
python3 reproduce.py \
  --lean /absolute/path/to/lean-4.19.0/bin/lean \
  --checker /absolute/path/to/lean4checker \
  --provider-cache /absolute/path/to/original/lib/lean \
  --build /absolute/path/to/new-empty-build-directory
```

The script checks all 32 original object hashes and every archived source.
The unchanged, locally compiled `DFAStatePadding` object is bundled for
reproduction when that single object is absent from the supplied cache. It
then compiles the recovered checkpoint providers and four new modules in
dependency order. It records fresh kernel replays and imported audits.
The final combined contract audit is run against that new build. It does
not silently replace a missing or mismatched provider with an arbitrary
cache, and it does not claim a cache-free rebuild. Exact source bytes for
all original providers are included so a separate rebuild can be attempted
without reconstructing missing source.

The successful historical verification and a future reproduction are
separate records. The current result is the explicit conditional two-cut
conflict and its unbounded arithmetic family; the all-N supplier remains
unproved.
