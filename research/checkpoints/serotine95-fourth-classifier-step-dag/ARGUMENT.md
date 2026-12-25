# Classifier repair by one-step certificates

Status: source-only; Lean compilation, same-object replay 和 imported audit remain pending. P196 remains unresolved. This packet replaces only the private proof section 和 the public proof body of the existing scalar classifier.

## Preserved claim

The paired source/audit snapshot is 051997372e4669e5eeb0d57a1669ccb0127ab0ed. The complete213-byte public type is unchanged:

```lean
(x : Fin 19) (code : Fin 512) (u : Nat)
    (h : candidate x.val code.val = some u) :
    (x.val = 2 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 9) ∧
    (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9)
```

The imports, options, Quad, cut, step, withPrefix, candidate, public header, complete639-byte audit, axiom query 和 namespace suffix are byte-identical to the failed source atf664df8308e897bc5a5caf875e601ccd333ce494. SOURCE_DELTA.json supplies exactly two full before/after replacements 和 inverse instructions. There is no physical-word realization, converse, original196 entry or proof of P196 assertion.

## Actual obstruction

Run51774203779/job160058524586 started only the first classifier compilation. It ended after1199.537723234 seconds at the existing aggregate limit, with returncode-9 following signal15 interruption 和 an empty compiler log. All four new objects remained null. No declaration-level hotspot was measured. The earlier608 kernel blocks each evaluated sixteen complete candidate inputs. This replacement changes that proof mechanism; no speedup has yet been measured 和 no resource limit is changed.

## Local certificates

For edges0 through5, hop_k combines exactly one original step with the original next-row prefix guard. For edges6 through8 it is exactly the original step. The clock is010100100; rows0 through6 have the guarded triples (7,4,9), (14,8,18), (5,13,17), (11,7,16), (2,9,14), (5,9,9), (11,9,9).

Each certificate states hop_k literalQuad bit = some literalQuad or none, proved by rfl. Its reduction covers one literal transition 和 at most one prefix check. Identical physical quadruple/bit inputs share a certificate even when their initial x differs. There are272 distinct local certificates. None calls candidate on a closed input.

## Indexed invariants

Head_k x q retains the initial coefficient x 和 the current quadruple q. Head0 has exactly19 constructors for x=0,...,18. Each of the six head transition proofs eliminates its indexed row proof 和 considers both b=0/b=1. A none certificate contradicts the supplied successful transition. A some certificate identifies that same returned row by Option.some.inj; the exact next constructor then applies. The head-state counts are19,19,20,36,38,52,28.

Every Head6 constructor has x in{2,4,6,8,9}. head_finish proves this explicit disjunction 和 constructs Tail6 q.d q. Thus the retained value is the fourth coordinate of the SAME row6. Only after proving initial support does the tail representation discard x.

Tail_k u q retains that stored row6 value through rows6,...,9. Tail-state counts are10,11,22,44. All three tail transitions preserve u. The entire graph covers454 binary cases:331 successful local edges 和123 impossible edges. It is generated data, not an external assumption: the source proves initial coverage, every transition 和 terminal support.

## Full terminal guard

Of44 terminal constructors,16 have all four coordinates at most9. Their retained u is explicitly one of4,5,6,7,9. Every other constructor has a coordinate above9. Its branch projects that SAME coordinate from the full four-coordinate hypothesis 和 contradicts the closed numeral inequality. The original terminal guard is preserved; no saved accepted-input list or marginal replacement is assumed.

## Composition

run0,...,run9 retain the same code. Each wrapper exposes one hop bind. In particular run5 passes the successful row6 fourth coordinate into run6. candidate_runs unfolds only these wrappers 和 uses Option.bind_assoc to identify the original candidate. The symbolic simplification does not unfold step or withPrefix.

cut_binary uses the unchanged modulo2 definition 和 Nat.mod_lt. Its only omega call proves the elementary binary disjunction. Each of nine continuation soundness proofs applies Option.bind_eq_some once, preserving the actual intermediate row, then invokes the corresponding local closure theorem 和 the next opaque soundness theorem. run9_sound handles the original terminal guard 和 the returned-value equality.

The public proof rewrites its hypothesis through candidate_runs 和 calls run0_sound with the Fin19 initial-state theorem. Private support definitions unfold to the unchanged disjunctions. The continuation proof works for any natural code; the public Fin512 restriction is nevertheless preserved exactly.

## Reproduction 和 validation

generate_step_dag.mjs constructs unique local states/edges. It contains no complete-candidate evaluator 和 no Fin512 loop. It emits the entire Lean source, unchanged audit, STEP_DAG.json, reversible patches 和 static validation report without invoking Lean or a checker. The generation 和 exact reproduction each evaluated272 one-hop certificates; neither evaluated a complete candidate.

The actual generator reproduction matched the saved graph 和 source byte-for-byte.118 executed checks cover both whole-source reconstruction directions, all literal certificate declarations, all constructor inventories, both bits at every state, correlated target indices, row6-value retention, terminal projections, the nine one-bind calls, unchanged options 和 the full audit type. These checks are source-generation evidence; they are not Lean compilation or kernel acceptance.

API_BINDINGS.json records the actual Lean4.19 primary source hashes/signatures. ORIGINAL_FAILURE_BINDING.json links the actual empty-log failure without relabeling it as acceptance. The accepted SixRecurrenceSupport import remains byte-identical; the new proof calls no new project theorem. All old objects, native controllers, workflows, archives 和 limits remain untouched.

An independently authored narrow structural review at e2256167a1e62104cce4904fbc0e41f0f37d2ce9 checks the Option/Fin wiring, all454 indexed branches,28 head/tail links 和44 terminal logical cases. It explicitly does not recompute the272 arithmetic certificates or replace the root's whole-source review. Root alone owns the subsequent native gate.
