# NonfullA b0 minimum-width review — pre-comparison checkpoint

Claim under review: p196-nonfull-a-zero-minimum-width-mod3-r58/fence1, root58 Serotine3026.

Status: CONDITIONAL SOURCE-ONLY ARGUMENT. No Lean source was written, compiled, replayed, or audited for this candidate. No new GitHub call occurred after root's rate-limit instruction. Exact accepted previous_A_prefix / ZeroGapAValue / ZeroGap196Strong source interfaces were not available to this reviewer. Local rg failed with exec-server “No such file or directory” despite explicit cwd 和 /bin/bash. The full review is therefore preserved in cloud store for root's later checkpoint.

## Arithmetic 和 reflection

Suppose q is the SAME complete paired-column word of a canonical predecessor of width L=2*m+9. Assume its actual prefix is [5,10,5] ++ replicate m 0 ++ [5,10], 和 q(i)=q(L−1−i) for i<L.

That prefix reaches the unique centre at i=m+4. Reflection determines:

    q = [5,10,5] ++ 0^m ++ [5,10,5] ++ 0^m ++ [5,10,5]

on the complete interval i<L. The three blocks start at0, m+3, 和2*m+6. Their positional value is605 each; hence with R=10^(m+3),

    value q L = 605*(1+R+R^2).

The zero intervals are empty when m=0; the three blocks remain disjoint. No unspecified centre or tail is left at this exact width. This argument does not apply unchanged to wider L.

Since10≡1 mod3, R≡1 mod3 和 the displayed value is divisible by3.

## Actual numeric/time boundary

q consists of paired digit sums, NOT canonical decimal digits. The displayed value is the ACTUAL NEXT number step(predecessor), not generally the predecessor itself. The accepted FoldedDecimal.step_eq_word_value is the direct transport:

    theorem step_eq_word_value (n : Nat) (d q : Nat → Nat) (L : Nat)
        (hcan : Canonical n d L)
        (hrep : ∀ i, i < L → columnSum d L i = q i) :
        Lychrel196.step n = DecimalDigits.value q L

The exact Canonical definition supplies positive width, digit bounds, positive lead, 和 value d L=n. The theorem retains the final carry by using DecimalDigits.value_output; it does not assume no overflow.

If previous_A_prefix supplies this canonical predecessor at t−1, the resulting divisible number is orbit196 t, using 0<t 和 (t−1)+1=t. A version at t instead would contradict orbit196(t+1). This time distinction must be checked against the actual previous_A_prefix type before any adapter is asserted.

## Existing accepted foundation APIs

Retained exact source: lean/P196/Foundations/LychrelDigitSums.lean at216b46a46ecfc410fa95f0f99741a4a9fa682d10, blob8a865176625283648a8a20dd2411ed77670eb0a2.

- DecimalDigits.columnSum_symmetric, lines534–538.
- DecimalDigits.value_add, lines572–578.
- DecimalDigits.value_output, lines582–594.
- DecimalDigits.Canonical, lines907–908.
- DecimalDigits.orbit_positive, lines966–972.
- FoldedDecimal.step_eq_word_value, lines1557–1563.
- Lychrel196.reverse10_mod9, lines154–156.
- Lychrel196.step_mod9, lines159–161.
- Lychrel196.orbit, lines126–128.

The accepted step_mod9 implies the ordinary mod3 doubling rule. Starting from196≡1 mod3 gives nonzero residues at every iterate. An exact already-accepted orbit-mod3/nonzero-mod9 endpoint was not located in the retained foundation file. Any dedicated endpoint elsewhere should be reused once its source is available.

## Concrete duplication concern

Retained issue481 comment8044735581 explicitly reports that the repaired A uniform-width gate at614f8647ae17176217b39e77d8bf352e30c2a010, run51655072609, passed its proof step 和 gives every surviving A tail L≥2*m+13. Its combined-frontier continuation is:

    4551c5c72900371d797ffdad9cb0ab93e728e19d
    calculation/direct196_odd_overflow_5c8c/drafts/FirstHitCombinedFrontier.lean
    SHA256 bb11dbf5917c0a126337443be213525aebd3d2453ba25cc100ead0e39b07e7f0

The combined endpoints uniform_frontier_strict_B, actual_first_hit_overflow_combined_frontier, 和 the all-times wrapper are explicitly UNCOMPILED in that comment. The A-only result is separately reported accepted. The comment does not give its exact module/endpoint type. Thus no duplicate verdict follows without comparing the original A convention 和 all hypotheses. If it covers root58's SAME NonfullA b0 branch, its stronger width lower bound already excludes L=2*m+9.

Retained manager79 comment8045108663 says StrongEntryFrontier has seven global elimination families A(b0),A(b11),strict nonfullB, 和 nongrowth k1/k2/k3/k4. This wording alone may enumerate residual families; it does NOT establish a theorem excluding all A(b0). It is not used as a duplicate verdict.

Both complete relevant comment excerpts were sent to root. Root paused the periodic helper before new proof source/native work; the helper confirmed that no .lean draft, acceptance claim, native call, or GitHub call exists. Exact source comparison remains with root. This checkpoint preserves the conditional arithmetic argument without presenting it as new accepted or nonduplicated mathematics.

