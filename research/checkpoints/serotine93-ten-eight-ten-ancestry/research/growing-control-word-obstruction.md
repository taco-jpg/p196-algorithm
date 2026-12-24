# Exact width-12 Growing2 word: positive-time obstruction

Status: **complete Lean source draft; UNCOMPILED**. No native process or ref mutation was performed for this packet. Root93 owns the finite gate. The accepted dependency proofs were reused.

## Frozen packet

| Artifact | Git blob | Bytes | SHA256 |
|---|---|---:|---|
| GrowingControlWordObstruction.lean.txt | 3e111e524b0afa733aedbfdf11160ae597b40d23 | 9725 | a1663579df349adf9c248fc2f7d57374a27fb4d3207ce9cbff1348d854ffc885 |
| GrowingControlWordObstruction.lean audit | 067d5b8df68da0979615d6feca3b72a1e6201d65 | 923 | dd3cf0c8d2ee8337ec15e82c612984b19fbe6670c8797e330599dd84c89c14f3 |

Both blobs were fetched back with exact text equality.

Public endpoint:

```lean
P196.Actual196NongrowthAdjacency.GrowingControlWordObstruction.numeric_positive_time_excludes_growing_control_word
```

Its complete intended type is:

```lean
∀ (n t : Nat) (_hn : 0 < n) (_ht : 1 ≤ t)
  (d : Nat → Nat) (_hd : Canonical (orbit n t) d 12),
  (List.range 12).map (columnSum d 12) ≠
    [13, 5, 5, 3, 2, 7, 7, 2, 3, 5, 5, 13]
```

This quantifies over every canonical realization of the entire paired word. It is stronger than observing that the single decimal seed 555327000008 has no predecessor. It does not exclude the general growing branch with head 13,(5/14),(5/14),(3/12).

## Exact shared-carry argument

Let q be the admissible paired coefficients of an actual predecessor, with width L. Let c_j = carry q j, the single recursively defined physical carry function. Assume nextWidth q L = 12, with output paired word as displayed above.

If c_L = 1, the accepted outer equation gives

```text
13 + 10*c_1 = q_0 + 1,
c_1 = q_0/10.
```

The decimal remainder would have to equal 12, contradicting q_0 % 10 < 10. Thus the predecessor must be nongrowing. Its width is exactly L = 12, with c_0 = c_12 = 0.

At folded column i, the accepted backward transition 和 nongrowth emission give

```text
c_(12-i) = (q_i + c_(11-i))/10,
output_i = (q_i + c_i)%10 + (q_i + c_(11-i))%10.
```

All q_i are at most 18. Every actual carry is at most 1. These constraints force:

| i | output_i | incoming low c_i | incoming high c_(12-i) | q_i | next low c_(i+1) | next high c_(11-i) |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 13 | 0 | 0 | 6 | 0 | 1 |
| 1 | 5 | 0 | 1 | 12 | 1 | 1 |
| 2 | 5 | 1 | 1 | 12 | 1 | 0 |
| 3 | 3 | 1 | 0 | 1 | 0 | 0 |
| 4 | 2 | 0 | 0 | 1 | 0 | 0 |
| 5 | 7 | 0 | 0 | 3 | 0 | 1 |

The last row assigns both entries to **the same physical index 6**. Forward recursion gives c_6 = 0. The reflected scan gives c_6 = 1. This is the contradiction.

The source does not introduce independent endpoint carry variables. It uses carry q 6 on both sides. Every reflected index is reduced at the fixed physical width 12. Width is derived from the actual nextWidth identity, rather than supplied separately for a free row.

The five odd-output scalar implications are closed finite propositions over Fin 19 × Fin 2, proved in the draft by kernel-reducible `decide`. Column 4 directly reuses the already accepted `DecimalPrefixObstruction.even_no_overflow_inverse`; its proof is not reconstructed. An exact static evaluation of these six fixed local implications found the unique rows displayed above. That calculation is supplemental evidence, not a Lean receipt.

## Same-history numeric transport

The public proof selects canonical digits for the actual positive number orbit n (t-1), using canonical_exists 和 orbit_positive. The accepted representation_next constructs the actual successor at the actual nextWidth. The identity t-1+1=t follows from t≥1.

The accepted canonical_columns_agree identifies that successor with the caller's canonical width-12 row. This derives the exact width join 和 every in-width coefficient equality. The raw contradiction is applied to those transported first six entries. No arbitrary predecessor, irrelevant infinite tail equality, independent port, or original196 membership assertion is substituted.

## Exact accepted dependencies

Direct import:

```lean
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
```

Transitive closure contains only Foundation 和 PrefixObstruction:

| Module | Source SHA256 | Object SHA256 | Original accepted key |
|---|---|---|---|
| P196.Foundations.LychrelDigitSums | ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57 | a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4 | 24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7 |
| P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction | 16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da | d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92 | f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9 |

The existing IncomingFourNineTenEight gate manifest already carries these exact sources, objects, traces, original evidence assertions. Reuse those accepted inputs without rebuilding or replaying them.

## Verification boundary 和 significance

There is one public endpoint, one fully expanded imported type check, one axiom directive. The audit keeps `#check (` on one line 和 the complete `#print axioms FULL.NAME` on one line. Its unused proposition binders have underscore names. Static source inspection found no sorry, admit, unjustified axiom declaration, or native_decide.

The remaining obligation is actual strict Lean compilation, same-object official replay, imported full-type audit. No compiler receipt exists for this packet yet.

This specifically blocks prepending any actual reverse-and-add edge to the exact full paired word used to start Growing2. The original Growing2 control retains its literal validity. It cannot establish that this particular paired word occurs after positive time in an ordinary orbit. Other full words in the generic growing branch remain unresolved by this result.

Root93 recorded this exact scope as preliminary in issue481 comment8047396404. The frozen49 integration packet remains unchanged. No P196 verdict follows from this one word obstruction.
