# Accepted A frontier comparison — root58 minimum-width candidate

Decision: SUBSUMED FOR THE INTENDED FIRST-HIT FRONTIER IMPROVEMENT. No new Lean proof or native verification was performed. The conditional triple-605 arithmetic remains a source-only observation; it is not new accepted mathematics.

## Exact accepted theorem

Source: lean/P196/Direct196Overflow/FirstHitUniformFrontier.lean at614f8647ae17176217b39e77d8bf352e30c2a010.
Git blob29e4ec9397d68832c2ad061bd0e2f355fd5bc2c4; 4707 bytes; SHA256ffca48c1d9270e9a1629cb80b976096d98a6c4cb33376f265613257bc1a8560a.
Exact local copy: /tmp/r58_A_uniform_intake/FirstHitUniformFrontier.lean.txt.

The accepted endpoint is:

    Direct196Overflow.FirstHitUniformFrontier.actual_first_hit_overflow_uniform_frontier_all_times
      (t L : Nat) (d : Nat → Nat)
      (hcan : Canonical (orbit 196 t) d L)
      (hc : DecimalDigits.carry (columnSum d L) L = 1)
      (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
      (hpal : Palindrome (orbit 196 (t + 1))) :
      UniformFrontier t L d

No explicit late-time hypothesis is needed; the accepted clock theorem derives it. The companion endpoint at lines51–83 takes105≤t explicitly.

UniformFrontier, lines16–49, retains ONE current row d 和 its SAME canonical predecessors e at t−1/widthL/nongrowth 和 f at t−2/widthL−1/growth. Its A alternative has m≥4, b∈{0,11}, current target prefix, 和 all original carry/row restrictions. Each of the four b0 predecessor rows [14,14,0] ++ 0^m ++ [5,5], [5,14], [14,5], [14,14] carries2*m+13≤L. The b11 alternative also carries2*m+13≤L. The nonfull-B alternative remains separate 和 unchanged in this theorem.

Thus the intended first-hit A(b0) boundary L=2*m+9 is already beyond the accepted frontier. A new weaker minimum-width lemma does not improve first-hit coverage. If a future consumer compares an externally supplied A prefix with the existential frontier witness, the SAME gap parameter must be identified using the exact current prefix; existential m must not silently be equated with a supplied parameter.

Scope distinction: this frontier assumes current overflow 和 an actual first palindromic successor. It does not alone imply exclusion of the same prefix at every positive orbit time without those premises. No such stronger-scope theorem is asserted here, 和 root instructed no A extension.

## Original predecessor interface

Exact ZeroGap196Strong source at the same commit, blob5503f29dbed759705e966c45db32c060f1ab0415; SHA2563a730006baf93f7f1340348baec1af14f88834357a719cb19699633b296e177c.

previous_A_prefix assumes0<t, current Canonical(orbit196t)dL, b∈{0,11}, m+5≤L, 和 current target prefix. It supplies the SAME canonical predecessor at t−1 with widthL, zero terminal carry, source m10 for b0 or source m15 for b11, 和 the original width alternatives. Therefore the conditional review's time/width interpretation was correct: the triple-605 paired-word value would equal orbit196t, not the preceding value.

The exact definitions are ZeroGapA.target m b = 11::0::11::(replicate m0++[11,b]) 和 ZeroGapA.source m a = 5::10::5::(replicate m0++[5,a]). The already accepted ZeroGapAValue source handles the distinct complete exception L=m+6; it does not itself state the candidate L=2*m+9 formula.

All five retrieved source files were saved beside the report 和 byte-hashed against its source_modules_sha256. Every source matched exactly.

## Actual acceptance evidence

Run51655072609, attempt1, source614f8647ae17176217b39e77d8bf352e30c2a010; job159670315885: completed SUCCESS.

The original compact verification artifact17796707094 was downloaded once for read-only intake:
- ZIP:291499 bytes; SHA2569212717eb6e0054a9d394f8165fa8b8b3e9f5b60ab707ae31736813483c6bb49.
- x07.json:774942 bytes; SHA256b37c73e5faf18bfa3b3bad65c7465ae18ef26f40862b0b825f41bd70777d1bfc.
- x07.log:5166 bytes; SHA256e926bf4f4b6bc5fee9b1e330cbe0685d36a11bd47c09b2090cee8383bedbac80.
- x07-accepted-restore.json:2171 bytes; SHA25621b9dc6665b813a0ba0766959a06e0d86cc532d70af11bae3109e0cf24b2f0f1.

The actual report says passed with errors=[], build returncode0/13 selected modules, official kernel replay passed with7 fresh requests/6 unchanged accepted/0 incomplete, 和46 imported endpoint audits. Both uniform-frontier endpoints are explicitly present with axioms onlypropext, Classical.choice, Quot.sound. Accepted FirstHitUniformFrontier replay key:100fcc4de6f54c2c5a6d6f4bfeef5749a8c0777e04c55db32534745b7a837d0f.

This review did not repeat any proof stage or inspect/replay the whole dependency closure. The original26.9MB dependency archive was not downloaded. The compact original report, raw verifier log, source hashes, selected audit entries, 和 actual workflow status provide the acceptance binding requested for the comparison. No strict-warning mode beyond the recorded official gate is claimed.

Original evidence already published by the original owner: f21b5d0739061168bcee04233f05854442a89c44 under calculation/direct196_odd_overflow_5c8c/verification/uniform2_51655072609/, as relayed by root from issue8039177500 和8043734395. This reviewer did not independently reread that evidence commit, because the original actual artifact was directly available.

## Attribution 和 retained files

Mathematical ownership remains the original direct196_odd_overflow_5c8c author/publisher. The commit/workflow actor is sodium-qed; that Git account is not a distinct mathematical-authorship claim. Comment8044735581 is addressed TO researcher13 和 does not transfer authorship to13. Root's current ownership read also reserves the later A ancestry, even-A boundary, 和 global-tail continuations for their existing owners.

Local intake directory: /tmp/r58_A_uniform_intake/.
Selected actual receipt summary: selected_actual_receipt.json,5987 bytes, SHA2569289b8d9550355a8b9719601a88599a811a3b2e745c0cbe21ca5de9e6abf147a.
The complete original compact ZIP/report/log 和 five exact source files are retained there. The earlier conditional precomparison review is separately retained at /tmp/r58_nonfull_a_zero_minimum_width_review_precomparison.md. Root owns claim disposition 和 external feedback.
