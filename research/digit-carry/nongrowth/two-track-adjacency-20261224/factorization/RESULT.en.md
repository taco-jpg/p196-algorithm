> **English reading copy.** This is a translated presentation of [the preserved source](RESULT.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Exact neutral-run factorization at every positive length

Local acceptance: strict Lean4.19 compilation, official replay of the SAME
compiled object, and imported endpoint audit all passed. This extension reuses
the frozen NineRuns source/object published at f3bce8d90d8e3bae045966eab1ca76d7a777d4be.
It does not modify the earlier proofs or repeat their finite table computation.

For any positive n and product states p,q, `nine_positive_chain_iff` identifies
`edgeB 9 p q = true` with existence of a state sequence v satisfying v(0)=p,
v(n)=q, and every one of its n consecutive edges labelled9. The constructive
direction `nine_chain_expand` uses the existing two-edge factorization
inductively. The converse uses the accepted arbitrary-length contraction.

`nine_flanks_run_iff` then proves the same108-pair table exactly characterizes
existence of a coherent finite product path labelled x,9^n,y for every n>0.
Both flank interfaces are the same v(0),v(n). This closes the explicit
all-length finite-converse obligation. The intermediate state sequence is
only a witness in the finite product relation; no ordinary integer realization,
physical-cap existence, unrestricted word sufficiency, or P196 verdict follows.

Source:3fed75e0ac05b8ab9fe87e293a4cbf088c9043185a6a752b2ba825d985981d02.
Object:10ce1b420aea02a123ddfd94040bffd53ce916d3ea5efc66abf6bb1f5e41c76e.
Strict attempt02 exited0 in1.200671025s. Official replay01 exited0
in2.896294362s with object identity unchanged. Imported audit01 exited0
in16.029299295s; all three exact endpoints use only propext,
Classical.choice and Quot.sound. `manifest.json` binds every actual command,
resource limit, source/object identity, raw log and exact dependency pair.

Strict attempt01 used a2GB process address-space limit and exited137 in18.412346011s,
with an empty log and no output object. Its cause is not established. The
unchanged source was retried within the repository's8GB maximum and passed;
the failed attempt remains preserved without acceptance credit. The existing
strict compiler, official replay, axiom policy and dependency acceptance rules
were retained.
