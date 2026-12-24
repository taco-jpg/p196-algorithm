# Reuse audit: an equal-inlet neutral channel

Baseline audited: f0226331937874c910faa84d6bf48c4f426e94a3.
The new phase66 observation is computational evidence owned by runtime_audit; it is not promoted here to a proved reached trajectory.

## Existing complete statements

1. lean/P196/V3NeutralChannel/Transport.lean:
   V3NeutralChannel.low_normalization, high_normalization 和 junction_exits already quantify over independent actual e,d<=1. Their statements do not require e+d=1. The later odd_middle/even_middle 和 raw wrappers specialize the central sum to9 using that opposition premise.

2. lean/P196/PaperRunRewrite/Local.lean:
   PaperRunRewrite.neutral_sum, run_fold 和 run_bonds already give the exact neutral output18-9*(e+d), including0 和18. The two side bits are retained. Source run lengths are positive; singleton cases are included.

3. lean/P196/PaperRunRewrite/Scans.lean 和 Bonds.lean:
   two_sided_fold 和 two_sided_bonds concatenate the full finite-run contributions with actual complete-suffix carries. exact_run_rewrite uses the actual final overflow to select the complete whole-word output. It retains every interface 和 both overflow endpoints. Ordinary.ordinary_run_rewrite connects the literal canonical pair word to the original Lychrel196.step.

4. lean/P196/AbsorbingBand/Absorb.lean:
   AbsorbingBand.norm_replicate_absorb is the same Agent120.Neutral.norm API as V3. For any s<=18,s!=9, it produces the entering digit(s+e)%10, followed by a constant tail digit(s+reset(s))%10; reset(s) is0 below10 和1 otherwise. In particular18 normalizes to8+e followed by nines, with exit1;0 normalizes to e followed by zeros, with exit0.

5. lean/P196/PaperMultiBand/Ordinary.lean:
   PaperMultiBand.stepWord_source gives the exact complete nested scalar-band word transition, allowing extreme labels0 和18 和 arbitrary bounded finite blocks/center. ordinary_source_step supplies its literal ordinary pair-word specialization. A V3 full word with junction A++18^m++R can be regrouped as ONE paired scalar-band layer: outer block B_t++U_t^outer++A, center R++V_t^inner++C_t++reverse(V_t^inner)++reverse(R), symbol18. This is a change of formal interface, not a new bulk law; the source-word equality 和 ordinary representation must still be supplied exactly.

6. lean/P196/PaperBandBudgets/Neutral.lean:
   neutral_extreme_core proves that an actual admissible nine-band with equal reflected entering carries produces an extreme core0 or18. At m positive actual steps its protected interval is[a+m,b+overflows(m)-m), when nonempty. Thus the guaranteed core length is(b-a)-2m+overflows(m). Future survival of an unbounded nine channel is not implied.

7. lean/P196/PaperUniformCycles/Step.lean:
   nine_zero 和 nine_eighteen prove the two bulk edges for either overflow alignment, while uniform_step_iff gives the complete scalar classification. These are actual cyclic bulk relations; by themselves they do not supply finite V3 interfaces.

## An earlier identical limitation is already documented

V3MovingCarryFailure.Left.phase14_equal_inlets proves both actual channel inlets0 in a previous repaired V3 branch. phase14_normalizations already shows both normalized protected runs remain literal nines there. Its report explicitly stops the opposed-nine wrapper, with 没有 claim about subsequent ordinary evolution. The phase66 observation is a new reached source for this existing limitation.

## Sharp missing V3 interface 和 supplied draft

For actual e=lowCarry(t,A) 和 d=highCarry(t,R), the next nine-run coefficient is

  c=9*(1-e)+9*(1-d).

Odd phases preserve its run length; even phases spend one source coefficient in the shifted finite boundary. The full RIGHT normalization uses e itself. In particular the fixed opposed abbreviation capIn=1-d is invalid when e=d. At66, both are0; using capNext would incorrectly choose low inlet1.

UnopposedChannel.lean, blob ad57f850f256c233231af3bb21e71b876e444e51, supplies a new uncompiled same-normalizer wrapper for the complete original mwNextJ equation. It reuses the existing low/high normalizations, junction exits 和 raw splice theorems. even_zero_inlets gives the exact18 output with actual capEven inlet0.

AbsorbingChannel.lean, blob a05f058b39c1fe177ea3a223acef36eef7278dc8, supplies an uncompiled full V3 finite-interface wrapper around the existing absorbing-run normalization. For odd phases, an18^(q+2) source has central output18^q 和 boundary coefficients17+actualLow(A),17+actualHigh(R). For even phases,18^(q+1) gives18^q with its two entering digits assigned to the shifted finite interfaces. The original LEFT port remains explicit where required; the RIGHT port is computed from the complete cap.

No baseline source was modified. Root owns compilation, replay 和 publication. 没有 independent gate was started.

## Scope of the remaining obstruction

The exact ordinary addition has not failed when the nine representation changes to18. The cap dynamics must change with the band normalization. These wrappers make that transition explicit, but they do not supply a sustainable return, an indefinite band reserve, or all-time nonpalindromicity.

ExtremeUniformIsolation10.Main contains AuditE.unique_pred_zero 和 unique_pred_top for CLOSED position-automaton histories, for every overflow word. Those established cycle restrictions must not be applied to an arbitrary nonclosed finite trace. Neither the equal-inlet transition nor a persistent protected extreme interior resolves P196.
