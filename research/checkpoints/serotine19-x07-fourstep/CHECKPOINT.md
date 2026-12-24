# Serotine19 — original X07 four-addition bridges

**P196 remains unresolved. This checkpoint supplies no infinite decimal orbit.**

The complete original four-addition composition remains **pending at this freeze**.
`snapshot_manifest.json` records every frozen source, object, original input,
receipt, log hash, 和 stage-specific status. The source baseline is
`3e3757be5e37c68f3c5969d482793356edcdb380`. Only the frozen hashes describe this
checkpoint; live working files may subsequently advance.

## Mathematical target 和 completed components

The original report uses alternating signed blocks, positive parts, 和 a
midpoint adjustment modulo nine. With `S(n) = n + reverse10(n)`, the intended
complete original-source statements are:

| Family | Source exponent | Four-addition endpoint |
| --- | --- | --- |
| A | `h = 9 + 10*m` | `S^4((10^h-1)*q_m) = (10^(h+1)-1)*(71*10^(h-1)-6)` |
| B | `h = 13 + 22*m` | `S^4((10^h-1)*q_m) = (10^(h+1)-1)*(221*10^(h-2)-12)` |

The source guard, complete ordinary decimal semantics, actual `1010` growth
clock, midpoint, 和 nonpalindromicity of phases `0..4` remain part of that target.
A finite bridge does not prove indefinite repetition of its endpoint.

| Frozen component | Verification status | Scope |
| --- | --- | --- |
| `Templates` | Strict compile 和 official object replay passed; definitions only | Four literal template families cover both parities of each original parameter. |
| `Dynamics` | Strict compile, same-object official replay, 和 separate imported audit passed | All-counter carry transitions, three further additions from row zero, 和 nonpalindromicity of the four integer phases. |
| `Source` | Strict compile, same-object official replay, 和 separate imported audit passed | The original positive-part construction gives one canonical digit word, exact pairword, repunit factorization, residue-two quotient guard, width, 和 source nonpalindromicity. |
| `Terminal` | Strict compile, same-object official replay, 和 sixteen-endpoint imported audit passed | All-width terminal formulas, quotient bounds/residue, 和 four terminal template bindings; imported axioms only `propext` 和 `Quot.sound`. |
| `Words`, `Shapes`, `Entrances`, `Renewal` | **Source only; pending for these hashes** | Original alternating-word induction, source/template equality, ordinary first addition, 和 complete four-addition statements. |
| `SourceNoReturn` | **Source only; pending for this hash** | Intended original-time-eight no-larger-repunit factor 和 nonpalindromicity through time eight, using the endpoint result below. |

`Source` retains the same constructed integer throughout. For a coefficient
half `B` bounded by 18, its midpoint is
`8 - ((positive(B).sum + negative(B).sum) % 9)`, the paper's least residue of the
integer difference modulo nine. The actual heads 16 和 14 yield source digit
pairs beginning/ending with 7/9 和 5/9. There is no truncated-negative remainder
assumption. The tracked report, 14-edge/28-edge JSON certificates, 和 Python
verifier retain their original Git blob identities 和 SHA256 hashes in the
manifest; those existing files are not duplicated. No old graph census or
orbit-survival search was rerun.

## Verified A-endpoint continuation 和 factor obstruction

`endpoint_factor/` contains six accepted modules: `EndpointFactorRigidity`,
`NoLargerFactor`, `LeadingResidue`, `EndpointAContinuation`, `EndpointANoReturn`,
和 `EndpointAMinimal`. Their exact source/object pairs 和 compiler/replay logs
are bound by `endpoint_factor/endpoint-verification.json`, SHA256
`62331e9f8523c84b36012ddfe10ee44ef49adce43a11965515d76c7f87a86221`.
All six compile/replay pairs passed. A physical importing audit checks 21
endpoints, observing only `propext`, `Classical.choice`, 和 `Quot.sound`.
No canonical repository changed-source gate has run. The earlier two-module
`local-verification.json` 和 audit remain historical evidence; their objects
are reused without duplication.

The generic result addresses numerical divisibility of `a*X^2+b*X+c`, with
`X=10^r`, by a larger repunit. Under its explicit coefficient bounds 和
`64*B^2<X`, it forces the stated affine-factor alternative or the `b=0`
exceptional form. Its consumer preserves the nonzero-middle-coefficient premise
和 every required root exclusion.

The actual ordinary A-endpoint polynomial binding is now verified. For `r>=7`,
`X=10^r`, 和 `E=(10^(r+2)-1)*(71*10^r-6)`, it proves:

```text
orbit 10 E 4 + 704 = 178200*X*X + 69707*X.
```

All ordinary phases `0..4` from `E` are nonpalindromic. For `r>=13`, the fourth
value has no positive factorization `(10^k-1)*q` for `k>r+2`. Exact finite
checks 和 a bound for all larger exponents handle the remaining published
minimum `r=8`. The final theorem
`X07EndpointAContinuation.a_family_all_fourth_no_larger_repunit` therefore
covers every `m>=0`, `k>10+10*m`, 和 `q>0`:

```text
orbit 10 ((10^(10+10*m)-1)*(71*10^(8+10*m)-6)) 4
  != (10^k-1)*q.
```

This is a new formalized theorem in this packet. Its relationship to prior
first/second-divisor results is documented by the coordinating research review;
no irreducible novelty claim is required here. No B-endpoint continuation
package is included. This single-time A-endpoint obstruction excludes neither
later returns nor all possible bridge families. The original-source bridge
composition 和 its intended time-eight consumer remain pending independently.

## Verification provenance 和 recovery

`source_runtime_receipt.json` pins the source baseline, import order, old module
hashes, runtime location, checker, 和 accepted Foundation object.
`toolchain_receipt.json` records compiler/checker binary hashes 和 installation
provenance. `dependency_recovery/` contains unchanged-source reconstruction
commands, actual successful gates, 和 unsuccessful attempts. Environment recovery
receives no new mathematical-result credit.

The four accepted bridge objects live under `objects/P196/X07FourStep/`.
The six endpoint objects live under `endpoint_factor/objects/`. These ten
exact objects total **4,577,496 bytes**. `endpoint_factor/RECOVERY.md` records
the flat endpoint import hierarchy 和 restoration instructions. No old dependency
objects are duplicated. All Lean source snapshots use inert `.lean.txt` names;
there are no active `.lean` files inside the checkpoint. The earlier
`SourceAudit.lean` was renamed without changing its bytes, so its historical
execution receipt correctly preserves its original path.

## Failed attempts 和 unresolved obligations

The first three `Source` attempts failed on list simplification or rewriting;
all exact source bytes 和 logs survive, including `new_gates/` copies. Attempt
four passed. The old `Step` recovery first terminated with code -9 和 empty
output, then rejected unsupported `-M512` before elaboration. Its successful
recovery used one thread, asynchronous elaboration disabled, 和 a 2 GiB address
cap, followed by official replay. No mathematical error or specific termination
cause is inferred from empty output.

`Terminal.attempt01` failed on a missing theorem import. Its receipt, errors,
和 source hash survive, but the earlier source bytes were not retained.
`Terminal.attempt02` used the accepted source bytes while its imported Foundation
object was unavailable. The initial stdin-mode Terminal audit was unaccepted;
the later physical-file audit passed against the same object at sixteen endpoints.

Earlier combined `Entrances` attempts 和 failed `Words` induction are saved with
actual diagnostics. The controlled-simp `Words` revision remains pending; the
preceding source bytes survive in `new_gates/`. `SourceNoReturn` also remains
pending after its proof-only exponent-equality repair. The five pending modules
must finish the exact original-parameter/template equality 和 ordinary composition
before their full bridge/time-eight conclusions can be treated as established.
Existing independent source/specification reviews apply only to their recorded
hashes.

`endpoint_factor/diagnostics/` preserves two failed compiler logs 和 two research
helpers. They are not acceptance evidence. Compiler-generated `sorryAx`
inventories in failed logs describe failed intermediate elaboration, not the
accepted six source/object pairs. No unavailable failed-source bytes or acceptance
for the helper snapshots are claimed. Even a successful finite composition still
leaves the all-time recurrence obligation unresolved.

## Publication boundary

This packaging refresh used source copying, receipt inspection, 和 byte hashing.
It made no Git mutations, staging changes, commits, branch changes, pushes,
publication, compiler runs, replays, or imported audit launches. Root owns review
和 publication of the frozen paths. Runtime credentials 和 transient Python
cache files are excluded. No active source was promoted or canonical gate claimed.
