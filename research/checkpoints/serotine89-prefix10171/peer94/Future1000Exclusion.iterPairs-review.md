# Static contract review: first Future1000Exclusion theorem

## Result 和 exact scope

**No concrete binding, width-shift, accepted-consumer argument mismatch,
or FullClock interface mismatch was found.** The previously uninspected
FullClock header has now been compared with the consumer 和 the first
expected-audit proposition. This is static source review, not Lean
compilation or kernel acceptance. Researcher94 retains native ownership.

The root supplied original source blob prefix `695d46e5`. The inspected
artifact is `Future1000Exclusion.original.lean.txt`, SHA256:

```text
d384946191bd0b0ddc29258e78f93ef9a2b539ab2fab92ef2e3f4c1e088a414a
```

This review covers only:

- The private source declaration `iterPairs_physical_step`.
- `Direct196TenSeventeenOne.Future1000Exclusion.iterPairs_six_step_fourth_not_eight`.

The interface-only follow-up additionally checks the header of
`Direct196TenSeventeenOne.iterPairs_six_step_full_clock` 和 the first
example in `FullClock.expected-audit.lean.txt`. Its producer proof body
和 transitive dependencies were not reviewed or reproved.

The later canonical, numeric-time, future-palindrome, 和 actual196
declarations are outside this review. Other agents retain those scopes.
No dependency was reproved, no Lean source was changed or authored, 和 no
native proof process or external tool/publication was used.

## Inspected dependency contracts

The following exact source snapshots were read only for the contracts
used by this proof:

| Source | SHA256 |
| --- | --- |
| Accepted Foundation | `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57` |
| PrefixObstruction | `16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da` |
| Researcher89 Consumer signature source | `eef0a50c8b212156096ae66fe852ef0beff652f511263e99b5dba20eddd9db7f` |
| Researcher89 PhysicalTransport signature source | `19c626fedf31702ac33e034f0308a0a398a2a5aebf48682315763206f7970d6c` |
| Previously reviewed FourColumnCoupling | `0e0992de11b8ba369bc6764bbcdd81272c96ddbb3340b3428527aa2b7884bc3f` |
| FullClock original source, first header only | `66716032849fff47daef8bbae307458205fd072313d9eba219a683e754b73a6c` |
| FullClock expected audit, first proposition only | `696007e35b11724dcc60f4f846b81a1404380a1c4a9f7b226a85dd9393f27437` |

The accepted researcher89 statements were reused as supplied; their proofs
were not reverified. The source headers on older signature snapshots do
not override the acceptance metadata already supplied by the root.

## Closed interface boundary: FullClock

The supplied exact producer is `FullClock.original.lean.txt`, 11846 bytes,
blob `2389188157443d8c2aaf3f3120b29252b40c9c95`, with the SHA256 recorded
above. The first public declaration is in namespace
`Direct196TenSeventeenOne`, so the consumer's unqualified identifier in
its nested `Future1000Exclusion` namespace selects the intended parent
declaration. The source header's outer parameters are exactly `q,L,ha,hp`.

The header's parameter/result proposition is text-identical to the first
expected-audit example after whitespace normalization. That audit applies
the fully qualified declaration with all four outer parameters explicitly
named `(q := q) (L := L) (ha := ha) (hp := hp)`, matching the consumer's
positional call below. This text comparison did not run Lean or credit
the uncompiled audit as a completed gate.

```lean
obtain ⟨_, hcB, hcC, hcD, hcE, hcF,
    hbranches, hpC, hpD, hpE, hpF⟩ :=
  iterPairs_six_step_full_clock q L ha hp
```

The declared right-associated conjunction matches all eleven components
of this destructuring:

| Consumer binding | Exact declared component |
| --- | --- |
| `_` | `carry q L = 0` |
| `hcB` | Actual time-one terminal carry = 1 |
| `hcC` | Actual time-two terminal carry = 0 |
| `hcD` | Actual time-three terminal carry = 0 |
| `hcE` | Actual time-four terminal carry = 1 |
| `hcF` | Actual time-five terminal carry = 0 |
| `hbranches` | The correlated two-branch disjunction below |
| `hpC` | Actual time-two prefix (3,10,16) |
| `hpD` | Actual time-three prefix (7,1,13) |
| `hpE` | Actual time-four prefix (14,3,7) |
| `hpF` | Actual time-five prefix (5,8,10) |

The branch order 和 discarded metadata are now confirmed exactly:

```lean
(((Prefix q L 6 3 9 ∨ Prefix q L 6 3 14) ∧
   Prefix (iterPairs q L 1).2 (iterPairs q L 1).1 12 7 9) ∨
 (Prefix q L 6 8 9 ∧
   Prefix (iterPairs q L 1).2 (iterPairs q L 1).1 12 16 18))
```

Thus the first `⟨_, hpB⟩` case receives the exact (12,7,9) B prefix used by
the accepted researcher89 consumer. The second receives the exact
(12,16,18) B prefix used by FourColumnCoupling. Both refer to original time
one of the same `iterPairs q L`; the discarded metadata remains correlated
with the original time-zero q. Discarding that metadata 和 `carry q L=0`
does not change or weaken the remaining bound prefixes/carries.

The previously open interface questions are closed. The producer proof
body, its transitive dependency closure, 和 native acceptance remain
outside this interface-only check 和 pending under researcher94.

## Same-history state 和 width ledger

Let `S(k) = iterPairs q L k`. The main proof uses the following exact
aliases; there is no existential choice of a replacement row:

| Row | Original time | Row definition | Physical width |
| --- | --- | --- | --- |
| B | 1 | `S(1).2` | `W = S(1).1` |
| C | 2 | `S(2).2` | `W+1` |
| D | 3 | `S(3).2` | `W+1` |
| E | 4 | `S(4).2` | `W+1` |
| F | 5 | `S(5).2` | `W+2` |
| Q | 6 | `S(6).2` | `W+2` |

The proof establishes `hW2` through `hW6` from the actual terminal carries
using `nextWidth`. The successive changes are +1,0,0,+1,0. The original
initial width `L` is never substituted for `W`; no premise `W=L` is needed
by this consumer. This avoids dependence on the discarded initial clock.

`haB` 和 `haCraw` come from `iterPairs_admissible` at original times 1 和 2.
The subsequent normalized C admissibility 和 carries `c0,d0,e1,f0` use
only the corresponding width equalities. Every row remains the same
function while its width expression is rewritten.

## Private physical-step adapter

The inspected predicate is:

```lean
PhysicalStep q r W N :=
  N = nextWidth q W ∧ ∀ i, i < N → r i = nextColumns q W i
```

The Foundation recurrence is:

```lean
iterPairs q L (k + 1) =
  let prev := iterPairs q L k
  (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)
```

Thus the adapter proof `⟨rfl, fun _ _ => rfl⟩` matches both components of
the predicate definitionally, even for variable `k`. It requires no new
mathematical axiom or independent row-equality premise. Admissibility is
not part of this narrow predicate; the main theorem supplies it from the
actual initial admissible state.

The main proof applies the adapter at k=1,2,3,4,5. Rewriting source 和
target widths by the matching `hW` facts yields `pBC,pCD,pDE,pEF,pFQ` with
the five required physical edges. No edge skips or repeats a time.

## Production of the SAME C3 != 9 fact

The call is to the accepted declaration:

`P196.Prefix10171.Branch1279.physical_nine_fourth_third_zero`.

Its positional arguments match as follows:

| Consumer parameter | Supplied value |
| --- | --- |
| Five rows | C,D,E,F,Q at original times 2,3,4,5,6 |
| Base width | W+1 |
| Width bound | `3 < W+1`, from `hCwidth` 和 `hW2` |
| Initial admissibility | `haC : Admissible (W+1) C` |
| Four edges | pCD,pDE,pEF,pFQ |
| Four terminal carries | c0,d0,e1,f0 = 0,0,1,0 |
| C prefix coefficients | `hpC.2` |
| Fourth coefficient premise | The local assumption `hC3 : C 3 = 9` |
| D/E/F prefix coefficients | `hpD.2`, `hpE.2`, `hpF.2` |

At base width W+1, the required larger width is `(W+1)+1`, definitionally
equal to W+2. `Prefix` includes a width bound followed by the three
coefficient equalities, so each `.2` projection has exactly the expected
conjunction type. The actual C prefix 和 admissibility yield a width at
least five, sufficient for the fourth column.

The accepted result concludes `Q 2 = 0`. The original target prefix
supplies `hQ2 : Q 2 = 1` through `hp.2.2.2`. Their contradiction proves
`hCnot9 : C 3 != 9` for this precise row. No C3!=9 premise is newly assumed.
The hypothesis about Q's fourth coefficient is not used to establish it.

## First B branch: accepted 1279 consumer

In the first alternative, the call to
`P196.Prefix10171.Branch1279.no_physical_1279_chain` supplies:

- B,C,D,E,F,Q and base width W.
- `hpB.1 : 3<=W` 和 `haB`.
- All five physical edges in chronological order.
- Actual clock values b1,c0,d0,e1,f0 = 1,0,0,1,0.
- Prefix coefficient conjunctions `hpB.2` through `hpF.2`.
- The same target `hQ2 : Q 2 = 1`.

The inspected signature agrees with that argument order. The stronger
small-width exclusion stays inside the already accepted consumer. The
main proof does not need to reprove it.

## Second B branch: exact rebasing to FourColumnCoupling

The second alternative invokes:

`Direct196TenSeventeenOne.FourColumnCoupling.no_iterPairs_five_step_b_branch_future_eight`.

Its source is B at width W, rather than the original time-zero q at L.
Because B 和 W are the row/width projections of `S(1)`, the fixed-numeral
histories reduce definitionally as follows:

| Coupling-local time | Original time | Row |
| --- | --- | --- |
| 0 | 1 | B |
| 1 | 2 | C |
| 2 | 3 | D |
| 3 | 4 | E |
| 4 | 5 | F |
| 5 | 6 | Q |

For the literal times used here, unfolding the same transparent
`iterPairs` recurrence identifies both the functions 和 their widths.
No general theorem asserting definitional equality at an arbitrary
variable time is being assumed.

Consequently, the original `hpC,hpD,hpE,hpF,hp` are precisely the coupling
prefix hypotheses at local times 1 through 5; the raw `hcB` through `hcF`
are its actual five source carries. The derived `hCnot9` is the coupling's
local-time-one fourth exclusion. The original `hfuture` at time six is
the coupling's local-time-five disjunction. All arguments refer to the
same complete trajectory, including any nonphysical function tails.

This rebasing is the relevant shift: the final row remains original time
six, not original time five. The source does not need an extensional
replacement of C/D/E/F/Q or a fresh canonical representative here.

## Review boundary

No concrete fix to the inspected adapter, theorem body, or FullClock
interface is requested. The exact declaration, returned tuple, branch
ordering, namespace, 和 first expected-audit proposition have now been
checked. The mathematical proof of FullClock, its transitive dependencies,
the FutureFourth producer, the numeric/time transfer, import-closure
validation, 和 native compilation remain outside this review.

The main theorem's stated result is a fourth-coefficient exclusion at
folded time six under the target prefix. It does not itself assert a
palindrome exclusion for every future history or resolve P196.
