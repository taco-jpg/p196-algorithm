import P196.Boundaries.V3Junctions.FiniteReturnBridge.PhaseFacts
import P196.Bands.Nested.Step
import P196.Boundaries.V3Junctions.JunctionClosure.Step

/-! Extract the exact original MovingWall junction splice from a literal raw
step between the protected fixed-gauge states.  Numeric equality is unused. -/
namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand MovingWall P8UniversalPump V3JunctionClosure

private theorem nested_next_blocks {b : Nat} {bb uu jj vv cc : List Nat}
    (h : NestedBand.NHyp b bb uu jj vv cc) :
    NestedBand.Braw b bb uu = mwNextB b bb uu jj vv cc ∧
    NestedBand.Jraw b bb uu jj vv = mwNextJ b bb uu jj vv cc := by
  let hm : MWHyp b bb uu jj vv cc :=
    ⟨h.base, h.boundB, h.boundW, h.boundJ, h.boundV, h.boundC,
      h.neB, h.extB, h.neW, h.neV⟩
  have hcu : mwcU b bb uu = NestedBand.cWp b uu := h.absW_any hm.eB_le
  have hcv : mwcV b bb uu jj vv = NestedBand.cVp b vv := h.absV_any hm.eJ_le
  have hcvb : mwcVb b bb uu jj vv cc = NestedBand.cVm b vv := h.absVr_any hm.eC_le
  have hcub : mwcUb b bb uu jj vv cc = NestedBand.cWm b uu := h.absWr_any hm.eJb_le
  have hg : mwGam b bb uu jj vv cc = NestedBand.gam2 b bb uu := by
    simp only [mwGam, hcub, NestedBand.gam2]
  have hyu : mwYU b bb uu = NestedBand.YW b uu := by
    simp only [mwYU, hcu, NestedBand.YW]
  have hyub : mwYUb b bb uu jj vv cc = NestedBand.tYW b uu := by
    simp only [mwYUb, hcub, NestedBand.tYW]
  have hyvb : mwYVb b bb uu jj vv cc = NestedBand.tYV b vv := by
    simp only [mwYVb, hcvb, NestedBand.tYV]
  have hlo : mwMlo b bb uu jj vv = NestedBand.LJ b uu jj vv := by
    simp only [mwMlo, mwDJ, mwXV1, mweJ, hcu, NestedBand.LJ,
      NestedBand.DJ, NestedBand.XV, NestedBand.eJ]
  have hhi : mwMhi b bb uu jj vv cc = NestedBand.RJ b uu jj vv := by
    simp only [mwMhi, mwDJb, mwXUb1, mweJb, hcvb, NestedBand.RJ,
      NestedBand.tDJ, NestedBand.tXW, NestedBand.teJ]
  have hl : mwLext b bb uu = NestedBand.LB b bb uu := rfl
  have hr : mwRext b bb uu jj vv cc = NestedBand.RB b bb uu := by
    simp only [mwRext, mwDBb, hcub, hg, NestedBand.RB, NestedBand.tDB]
  have hgu : NestedBand.gam2 b bb uu ≤ (NestedBand.tYW b uu).length := by
    rw [NestedBand.length_tYW]
    have := h.gam2_le
    have := List.length_pos_iff.mpr h.neW
    omega
  have hgv : NestedBand.gam2 b bb uu ≤ (NestedBand.tYV b vv).length := by
    rw [NestedBand.length_tYV]
    have := h.gam2_le
    have := List.length_pos_iff.mpr h.neV
    omega
  constructor
  · symm
    simp only [mwNextB, hg, hl, hr, hyub]
    rw [reverse_drop_eq_take_reverse _ _ hgu]
    simp only [NestedBand.Braw, NestedBand.UW1, NestedBand.UW, NestedBand.length_tYW]
  · symm
    simp only [mwNextJ, hg, hyu, hyub, hyvb, hlo, hhi]
    rw [reverse_take_eq_drop_reverse _ _ hgu,
      reverse_drop_eq_take_reverse _ _ hgv]
    simp only [NestedBand.Jraw, NestedBand.UW2, NestedBand.UW,
      NestedBand.UV1, NestedBand.UV, NestedBand.length_tYW, NestedBand.length_tYV]

theorem nested_hyp (t : Nat) (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18) :
    NestedBand.NHyp 10 (B t) (U t) J (V t) (C t) := by
  have hm := background_hyp t J hJ
  have ha := bands_absorbing ⟨t % 24, Nat.mod_lt _ (by decide)⟩
  have hphase := background_reduce t 0
  simp only [Nat.add_zero] at hphase
  obtain ⟨_, hu, hv, _, _, _⟩ := hphase
  rw [← hu, ← hv] at ha
  exact ⟨hm.base, hm.boundB, hm.boundU, hm.boundJ, hm.boundV, hm.boundC,
    hm.neB, hm.extB, hm.neU, hm.neV, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩

theorem v_length (t : Nat) : (V t).length = 3 := by
  have hf : ∀ s : Fin 6,
      (N76AssemblyMod11.innerBands.getD s.val []).length = 3 := by decide +kernel
  exact hf ⟨t % 6, Nat.mod_lt _ (by decide)⟩

private theorem next_slice (t : Nat) (J : List Nat) (k : Nat)
    (hJ : J.length = 234) (hk : 1 ≤ k) :
    ((mwtm (B t) (U t) J (V t) (C t) 2 k).drop 59).take 257 =
      U t ++ (J ++ V t) := by
  let R := rp (V t) (k - 1) ++ (C t ++ (rp (V t).reverse k ++
    (J.reverse ++ (rp (U t).reverse 2 ++ (B t).reverse))))
  have he : mwtm (B t) (U t) J (V t) (C t) 2 k =
      (B t ++ U t) ++ ((U t ++ (J ++ V t)) ++ R) := by
    have hk' : k = (k - 1) + 1 := by omega
    have hrp : rp (V t) k = V t ++ rp (V t) (k - 1) := by
      calc
        rp (V t) k = rp (V t) ((k - 1) + 1) := congrArg (rp (V t)) hk'
        _ = V t ++ rp (V t) (k - 1) := rp_succ _ _
    simp only [mwtm, hrp, R, rp_succ, rp_zero, List.nil_append, List.append_nil,
      List.append_assoc]
  have hB : (B t).length = 39 := (phase_bounds (phase t)).1
  have hU : (U t).length = 20 := (phase_bounds (phase t)).2.1
  have hV := v_length t
  have hl : (B t ++ U t).length = 59 := by simp only [List.length_append]; omega
  have hm : (U t ++ (J ++ V t)).length = 257 := by
    simp only [List.length_append]
    omega
  rw [he, ← hl, List.drop_left, ← hm, List.take_left]

/-- A complete literal raw step at the fixed exterior gauge forces exactly
the original MovingWall splice, including its first U and last V blocks. -/
theorem raw_step_splice (t : Nat) (J Jnext : List Nat) (k knext : Nat)
    (hJ : ∀ v ∈ J, v ≤ 18) (hJlen : J.length = 234)
    (hnextlen : Jnext.length = 234) (hk : 2 ≤ k) (hknext : 1 ≤ knext)
    (hstep : wordStep (mwtm (B t) (U t) J (V t) (C t) 2 k) =
      mwtm (B (t + 1)) (U (t + 1)) Jnext (V (t + 1)) (C (t + 1)) 2 knext) :
    mwNextJ 10 (B t) (U t) J (V t) (C t) =
      rp (U (t + 1)) 1 ++ (Jnext ++ rp (V (t + 1)) 1) := by
  have h := nested_hyp t J hJ
  have hn := NestedBand.pairs_tm2 h 0 (k - 2)
  change wordStep (mwtm (B t) (U t) J (V t) (C t) (0 + 2) ((k - 2) + 2)) =
    mwtm (NestedBand.Braw 10 (B t) (U t)) (NestedBand.Wraw 10 (B t) (U t))
      (NestedBand.Jraw 10 (B t) (U t) J (V t)) (NestedBand.Vraw 10 (B t) (U t) (V t))
      (NestedBand.Craw 10 (B t) (U t) (V t) (C t)) 0 (k - 2) at hn
  have hk' : k - 2 + 2 = k := by omega
  simp only [Nat.zero_add, hk'] at hn
  have he := hn.symm.trans hstep
  obtain ⟨hBraw, hJraw⟩ := nested_next_blocks h
  have hBnext := (nonjunction_checks t J hJ).2.2.2.2.1
  have hBlen : (NestedBand.Braw 10 (B t) (U t)).length = 59 := by
    rw [hBraw, hBnext]
    have hb : (B (t + 1)).length = 39 := (phase_bounds (phase (t + 1))).1
    have hu : (U (t + 1)).length = 20 := (phase_bounds (phase (t + 1))).2.1
    simp only [List.length_append, length_rp, hb, hu]
  have hU : (U t).length = 20 := (phase_bounds (phase t)).2.1
  have hV := v_length t
  have hG := h.gam2_le
  have hJrawlen : (NestedBand.Jraw 10 (B t) (U t) J (V t)).length = 257 := by
    simp only [NestedBand.Jraw, List.length_zipWith, List.length_append,
      List.length_reverse, NestedBand.length_YW, NestedBand.length_LJ,
      NestedBand.length_UW2 h, NestedBand.length_RJ, NestedBand.length_UV1 h,
      hU, hV, hJlen]
    omega
  have hs := congrArg (fun P : List Nat => (P.drop 59).take 257) he
  dsimp only at hs
  have hleft :
      ((mwtm (NestedBand.Braw 10 (B t) (U t)) (NestedBand.Wraw 10 (B t) (U t))
        (NestedBand.Jraw 10 (B t) (U t) J (V t)) (NestedBand.Vraw 10 (B t) (U t) (V t))
        (NestedBand.Craw 10 (B t) (U t) (V t) (C t)) 0 (k - 2)).drop 59).take 257 =
      NestedBand.Jraw 10 (B t) (U t) J (V t) := by
    simp only [mwtm, rp_zero, List.nil_append, List.append_nil]
    rw [← hBlen, List.drop_left, ← hJrawlen, List.take_left]
  rw [hleft, next_slice (t + 1) Jnext knext hnextlen hknext] at hs
  rw [← hJraw]
  simpa only [rp_succ, rp_zero, List.append_nil] using hs

#print axioms nested_hyp
#print axioms v_length
#print axioms raw_step_splice
end V3FiniteReturnBridge
