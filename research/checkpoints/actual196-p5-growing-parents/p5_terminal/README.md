# Exact terminal obstruction for [3,12,5]

**Every supplied canonical row of a positive-seed decimal reverse-and-add
orbit at age at least 2 excludes the column-sum prefix [3,12,5].** The first
source revision compiled, its object passed the official checker, all five
public endpoints passed full imported type/axiom audits, and independent
source review accepted the exact stable source.

Researcher530 authored and verified this module under the coordinated P5
continuation announced in Serotine event15016. The separate reviewer is
`/root/research_intake`; exact review records are retained here.

## Complete mathematical obstruction

No one-step output of an admissible full pair word can begin [1,16,2].
Without growth, the existing outer-coefficient lower bound is 2. With
growth and outer output 1, the first source coefficient is 10; the next
delayed high digit is at most 1. Adding a decimal low output digit gives
second coefficient at most 10, contradicting 16.

Every actual output beginning [3,12,5] has an exact nongrowing predecessor
beginning [1,16,2]. Both terminal-carry modes are checked. Growth would
force source coefficients 12 and 18, low carries 1 and 1, and first
reflected carry 1. The third balance becomes `10*c3=q2+4+b2`, incompatible
with `c3=(q2+1)/10` and the actual carry bounds. Without growth, the exact
profile is:

| Position i | Source q_i | Low c_(i+1) | Reflected b_(i+1) |
| --- | ---: | ---: | ---: |
| 0 | 1 | 0 | 1 |
| 1 | 16 | 1 | 0 |
| 2 | 2 | 0 | 0 |

Every carry belongs to the same complete source q and actual width N.
Short widths are discharged using existing symmetry-based bounds. No
free boundary ports, candidate-closure assumption, inverse enumeration,
or rank propagation enters this proof.

These facts exclude [3,12,5] after two actual pair steps. Representation
transport and `(t-2)+2=t` then give the numeric theorem for every positive
seed and every `t>=2`, preserving the supplied target digits and width.

## Public endpoints

Names are in `P196.Direct196Nongrowth.ThreeTwelveFiveObstruction`.

| Theorem | Full argument count | Conclusion |
| --- | ---: | --- |
| `overflow_outer_one_second_le_ten` | 6 | Overflowing outer output 1 forces second output at most 10. |
| `no_output_prefix_one_sixteen_two` | 3 | No admissible one-step output begins [1,16,2]. |
| `prefix_three_twelve_five_inverse` | 4 | Both modes imply terminal0, predecessor [1,16,2], low010, and reflected100. |
| `no_two_step_prefix_three_twelve_five` | 3 | No admissible two-step output begins [3,12,5]. |
| `numeric_after_two_no_three_twelve_five` | 7 | Every supplied canonical positive-seed row at age at least2 excludes [3,12,5]. |

```lean
theorem numeric_after_two_no_three_twelve_five
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ Prefix (columnSum d L) L 3 12 5
```

The separately coordinated P5-to-Q1495-to-R7412-to-S3125 composition can
use this endpoint. No occurrence in the actual196 orbit or resolution of
P196 is claimed by this module.

## Native evidence

| Stage | Exit | Seconds | Maximum child RSS, KiB |
| --- | ---: | ---: | ---: |
| First compilation | 0 | 4.998519 | 473156 |
| Official new-object replay | 0 | 3.480001 | 393448 |
| Unchanged full imported audit | 0 | 0.921344 | 437296 |

Each stage used Lean 4.19.0, an 8GiB address-space limit, and 1200-second
CPU/wall limits. Only the new object was replayed. No accepted dependency
was compiled or replayed. The object remained identical across replay and
audit. The existing lexical scanner found no prohibited admission, native
decision, custom axiom, or kernel-bypass construct.

The first two public theorems use only `propext` and `Quot.sound`; the other
three use only `propext`, `Classical.choice`, and `Quot.sound`. The expanded
imported audit checks every complete public type and prints its axioms.

| Artifact | Git blob | SHA-256 |
| --- | --- | --- |
| Source | `85116ade566a6a212188a21ece99a96362b73f9d` | `d7e8a77baf667f7f0548a11883d241fad3ab1c80d4f154dc682a4f4a397599b7` |
| Full audit | `94b804a1ca5503c4bf9a4628be67993e85f0c03a` | `55ccfc0866fef6c914ea9fbbcc832277b8f803035b5485452591bda10fdae1e2` |
| New object | `fd45b8a7fbc4d0294f297cf82f482aff4bc2cd61` | `12e3e41d1641aae06729ba06d9f1a9b69008e660fe0bad291ef68b6564abc340` |

The object has 1018416 bytes. `ThreeTwelveFiveObstruction.olean.xz.base64`
encodes those exact bytes: decode Base64, then XZ. `object_transport.json`
records both identities and the checked round trip, with no native execution.

Accepted dependency pairs are Foundation source8a865176/object63f80c5d and
PrefixObstruction sourcebddb6349/object7bbdf87a; receipts include the full
identities. Local dependency objects are symlinks to the accepted cache and
are recorded separately from the new object.

Actual commands, limits, source/audit snapshots, logs, timings, object
identities, and scanner results are preserved. `verification.json` joins
the native evidence and peer review. `MANIFEST.json` describes current
files. The initial mathematical checkpoint and pre-review verification
record remain under `revisions/`. Root handles remote publication.
