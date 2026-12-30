> **English reading copy.** The exact frozen original remains at [publication.md](publication.md) (SHA-256 366b5690f5f1d0557ed0851cf4ee7c8bd4fb9668109a140cb5f3e8c0f5281ecd). This line-preserving copy translates only conversational substitutions; all proof code, logs, mathematical scope, and recorded outcomes remain unchanged.

## Checked original-Q c14 subcase exclusion

The exact consumer `P196.N228ClosingPrefix85.Phase48TwelveTwelveThirteenExclusion` passed Lean 4.19.0 in one local leaf invocation: exit **0**, **1.6255477449994942 seconds**, one clean public axiom audit. All **117 dependency objects** were reused with exact identities; dependency rebuilds were **0**.

For the same `Q`, `N228Construction.First228 Q`, and independent `k : Fin 3`, the phase59 prefix `9,11` together with the phase50 prefix `11,12,14` excludes the phase48 prefix `12,12,13`. All supplied tails remain arbitrary. The proof projects the actual phase45 word `8,4,3,9,10` from the checked producer’s 63-conjunct chain, then applies the checked original-Q phase45 exclusion.

This establishes the specific correlated `12,12,13` subcase. Source17’s broader six-combination scope remains distinct from the stronger three-source reduction, which has not yet been separately checked. P196 remains unresolved.

### Exact source

- Source Git blob: `87c3b8d42c01089bde941c9368238174052b6c0f`
- SHA256: `10db9c35473ec7038ff72ba1d81ba751d9cd78d43504fdf6607897d5424c9b69`
- UTF-8 bytes: **1440**

```lean
import P196.N228ClosingPrefix85.Phase47FourteenFourthChain
import P196.N228ClosingPrefix85.Phase45No843910

namespace N228ClosingPrefix85

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- This correlated c14 subcase is impossible on each independent original lap.
The three original prefix hypotheses remain explicit. The proof uses the actual
phase45 word supplied by the complete 63-conjunct chain; it adds no width bound,
no equality between laps, and no independent choice of suffix carries. -/
theorem first228_phase59_prefix911_prefix111214_no_prefix121213
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) : False := by
  obtain ⟨a,b,c,d,e,E,X,Y,Z,W,F,hchain⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_phase45_fifth_source
      Q h k T R S h59 h50word h48word
  -- Outer conjunct 55 is the exact phase45 equality, after all preserved facts.
  have h45 : Q ((76*k.val+197)%228)=8::4::3::9::10::F :=
    hchain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact first228_phase45_no_prefix843910 Q h k F h45

#print axioms first228_phase59_prefix911_prefix111214_no_prefix121213
end N228ClosingPrefix85
```

### Complete raw compiler output

- Log Git blob: `af39ce4f78f4afac5ef56e1f31b7bcf5fa0f725d`
- SHA256: `eee8b9e7c27141e1bd82a6c926dc9dfdc80afc3d9d69416f123fc6e1d8cd0fbf`
- Bytes: **139**

```text
'N228ClosingPrefix85.first228_phase59_prefix911_prefix111214_no_prefix121213' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Evidence and scope

- Source/API review: `b8638bf7fadb573eee856394b574722dbad58fb3` (661 checks), with the unchanged producer API rebound through `a8f0ce79b8d026f28016f2f0cf9b4fdf8f2cd54c`.
- Final runtime review and slot release: `16dadf2c727251791b7ddf187c668a1b2d878a36` (625 checks).
- Unique intent: `e30a40845dee471739cbeab37088dd0b48d5d15b`; one driver dispatch, session3439, collected exit0.
- Exact completed outcome: `f6eab25432029f2aebaaaa5298212a9ac2d84cea` / SHA256 `7d0ad9f88eec00460c9397bde055a5d1221fb67ba2f87ee2405bb39f1d7b8fcd`.
- All123 immutable raw records: `8c02ef6fb4a2425c14f2aab7891f1a1d240659cd` / SHA256 `7075a55bac03e67d039457cd0e845dbd6ccdf16e42ec503f0fd784f6dfc8728c`.
- Emitted object: **148600 bytes**, SHA256 `b1aef17aa5809efa0cded13199e326a90ea352dacb6ca05c0058595a4ed5a8c5`.
- Exact resources: 8GiB address space, 1200 CPU seconds, 1200 wall seconds, one compiler thread. No timeout occurred.
- Checked dependencies: [repaired full72 source and raw log](https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8105425902), [No45 source and raw log](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8104106756).
- Local Lean checking is established. This record does not assign remote canonical/artifact acceptance to the two locally checked leaves. Every prior failed source/run remains preserved.
