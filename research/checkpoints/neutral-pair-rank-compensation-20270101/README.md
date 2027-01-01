# Neutral-pair rank compensation — 2027-01-01

Status: **Lean-checked conditional reembedding and one-clock safety; not an existence proof.** No numerical horizon extension or paid compute.

The exact signed integer effect of editing a disjoint physical mirrored digit pair at index i in width W is (after-before)g_i where g_i=10^i-10^(W-1-i). The mirror sum is unchanged, hence so is the actual original Lychrel196.step. The endpoints and true center are fixed. The algebraic identity 10*g_(i+1)-g_i=99*10^i supplies independent corrections: when m divides 10^p-1, weights at positions congruent modulo p agree modulo m. A Group uses a negative edit of magnitude k at rank r and ten positive edits of magnitude k at rank r+1, with independently chosen k<=9. Its signed change is congruent to 99*k*10^r modulo m. The periodGroup geometry is neg=r+p and pos=r+1+p*(t+2), t=0..9, for r<p. The complete physical theorem explicitly requires all edits to be valid in the same baseline word and pairwise disjoint; it allows extra independent valid disjoint edits with their exact signed contribution. Thus heterogeneous payloads do not require a palindromic support or an equal-amplitude scalar orbit.

The safe theorem assumes an odd folded digit sum and a folded sum strictly greater than 9 and unequal to 11. The original palindrome characterization proves nonpalindromicity of both source representatives and their actual common next value. The neutral-stock counterexample is quantified over every positive h: the physical word consisting of h nines followed by h zeros is nonpalindromic but its actual successor is palindromic. A same-next representative is NOT a freely chosen next state of the orbit. Replenishment of the valid disjoint stock and safety guards along the actual orbit, and a closed induction from one finite seed, are not proved.

Prior work inspected at indexed commit 0e0df0cc482b8f801498c379ea53d72d7099f20e: signed-multipacket-adaptive-crop-20270101/README.md, VALUATION-LOCKING.md; asymmetric-multilayer-overlap-rank-20270101/README.md; factor-modulus-skip/overlap-factor-reembedding.md. This lane isolates an explicit modular group correction and its physical safety interface. Issue #966 direct read returned 404.

## Reproducibility and limits

Exact checked source: ResidueReembedding.lean.txt, source commit 9f960ec4fb7a3ed03c6fc97443ba82a431e1ecae, Git blob 4c655f85b44a25cb96af6701c2e1b5a0b9a540d2, SHA256 7b8d019274fa9de39b67a81df224b7d9df39fa6f3fa2b93c56dc786b0027f024. GitHub readback matched the local Git blob.

Official Lean 4.19.0 Linux archive SHA256 6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe; executable SHA256 92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023. Recovered from existing user Library, no paid compute. Original repository foundation blob 8a865176625283648a8a20dd2411ed77670eb0a2. Full-module rebuild exceeded execution limit; the local import was compiled from exact dependency prefix (original lines 1–220 and 262–904, followed immediately by "end DecimalDigits" and newline). All imported definitions and bridges are unchanged, and the omitted declarations are unrelated to this proof. Prefix SHA256 cf7a0e0f735fd796a3dcc2906d6dafbc8222c760a651e3834c00929f89319bc0; prefix olean SHA256 99a2d5dc568b71afaa5ee8fbef103d3240f390e01a7748508d16fa395ec60ba5. This is local source compilation against the exact dependency prefix, not a full repository build or full registry integration.

Replay: create P196/Foundations/LychrelDigitSums.lean from the stated original blob and prefix, run `LEAN_PATH=. lean -o P196/Foundations/LychrelDigitSums.olean P196/Foundations/LychrelDigitSums.lean`, copy source to ResidueReembedding.lean, run `LEAN_PATH=. lean -o ResidueReembedding.olean ResidueReembedding.lean`.

Actual successful compilation output:
```
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
'P196.ResidueReembedding.execute_same_next' depends on axioms: [propext, Quot.sound]
'P196.ResidueReembedding.weight_period_multiple' depends on axioms: [propext, Quot.sound]
'P196.ResidueReembedding.physical_multi_rank_compensation' depends on axioms: [propext, Classical.choice, Quot.sound]
'P196.ResidueReembedding.periodGroup_good' depends on axioms: [propext, Quot.sound]
'P196.ResidueReembedding.safe_physical_multi_rank_compensation' depends on axioms: [propext, Classical.choice, Quot.sound]
'P196.ResidueReembedding.neutral_stock_not_inductive' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Output object SHA256 d15026d55ce3e181fda002f9fedbbf947dc879fc357203d468008dee88f4cbfe. No custom axioms, sorry, admit or native_decide in checked source. No scheduled tasks or task slots touched.
