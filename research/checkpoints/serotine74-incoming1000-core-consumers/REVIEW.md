# Incoming1000 core continuation: bounded source intake

Status: source/API review complete; every new module remains uncompiled. Existing source files, active registries 和 remote state were left unchanged. The exact imported-type audit is a detached proposal outside the verified build.

## Frozen local inputs

| Module suffix | SHA256 | Bytes | Public endpoints |
| --- | --- | ---: | ---: |
| Incoming1000CoreThree | 676194c821218d5f247cb15b0b74c56b85e6585f9bf5c803b354b97c0f0e4016 | 15197 | 7 |
| Incoming1000CoreThreePhase | 5184e9c9a9ee7a7196ba385603f5ccfe2e78b2e3e0f040f81b3307d69577b067 | 6756 | 6 |
| Incoming1000CoreTwo | 33bfc6cc55a63fc613bfb7df51db14f8103496c4c146d1c5f51cae0c5eca02d1 | 10954 | 5 |
| Incoming1000CoreTwoPhase | 0f0657c3fcc71715110471dd781d324734257eaa54ec2710a3ac4f99faa87505 | 7852 | 5 |

The packet therefore has **23 public endpoints**. CoreThreePhase has six, including its shared generic value_mod9_wordSum lemma. Full paths, all endpoint names 和 signature hashes are in source_intake.json.

## Mathematical interface review

No blocking mathematical gap was identified in the supplied four arguments. The finite decision proofs themselves still require actual elaboration 和 kernel replay.

CoreTwo retains the original odd width 2*k+3, its even center x=q(k+1), the actual inlet q(k)/10, post width 2*k+4, both physical central labels 和 one reflection-fixed midpoint state. The two adjacent edgeB premises use that same midpoint. Its surviving alternatives remain original center8 with post pair16,16, or original center16 with post pair15,15; both force odd k. The canonical wrapper correctly uses FullWordPath.canonical_incoming1000_iff in its reverse direction 和 closed_path_sound on the same overflowing row.

CoreThree retains original width 2*k+4, original central pair x,x, post width 2*k+5 和 reflection in both temporal carry layers. The physical theorem keeps the alternatives9,16,9 and15,14,15. Its actual196 consumer extends the first branch's original nine prefix to k+1, reindexes the same width using 2*(k+1)+2=2*k+4, 和 invokes the existing single-center exclusion at the unchanged target time t+4. The surviving actual196 branch has odd k, original central pair7 or16, 和 post core15,14,15.

The phase sources retain every coefficient in the full symmetric post row. CoreTwo gives sum18*k+2*a+2, hence residues7 for a=16 和5 for a=15. CoreThree gives18*k+46, hence residue1. step_eq_word_value applies to the original overflowing successor, so these are residues of orbit196(t+2), while the hypothetical palindrome remains at t+4. The imported absolute modulo99 table projects modulo9 to phases[7,5,1,2,4,8]. The necessary incoming phases are respectively4,5,0 modulo6. The initial t=0 branch is handled explicitly by the supplied old residue theorem or the conclusion itself.

The exact current APIs for next_eq_emission, original_prefix_alternates, NineBoundary, canonical_three_nongrowth_small, the single-center exclusion, full-word path soundness, wordSum shift/split/reflection, step_eq_word_value 和 power_congr were checked against local dependency sources. No independent local path, replacement predecessor, hidden first-hit assumption, or shifted palindrome clock was introduced.

## Technical issues 和 remaining native evidence

The current CoreThree source replaces the previous unavailable by_contra tactic with by_cases. The current CoreThreePhase source replaces the unavailable Nat.pow_mod name with already-imported P196.OrbitPowerResidues.Arithmetic.power_congr. Comparing current sources with the preserved pre-repair snapshots confirms that every public declaration header 和 every import is byte-identical. These are compatibility repairs, with unchanged mathematical interfaces.

Some mathematical notes 和 independent reviews still name the old46596b99/9f385b9e hashes. The current source-status, phase-source-status 和 future-publisher-intake files match676194c8/5184e9c9. Their six-endpoint phase count must be retained. No additional definite source-level API error was found by this static audit. Finite decide cost, elaboration, dependent proof-term rewrites 和 complete axiom closure remain unverified until the native gate.

ImportedCoreInterfaces.lean.txt contains23 anonymous exact-type assignments to the imported declarations 和23 fully qualified #print axioms commands. Every type comes from the pinned public signature; no original proof body is copied. It is a source-only audit proposal, with no claim of compilation. The expected repository axiom allowance remains propext, Classical.choice 和 Quot.sound.

These conditional restrictions leave the phase0/core3 和 phase4/5/core2 cases open. They also supply no theorem that every hypothetical actual196 palindrome has one of these boundary geometries. Those are global P196 obligations, rather than missing hypotheses in the intended conditional statements.

## Operations

Native invocations0; kernel replays0; original source edits0; remote writes0; new coordination claims0; new numerical experiments0. Root74 handles current remote pins, ownership 和 any publisher handoff. No new gate was launched or proposed as already authorized.
