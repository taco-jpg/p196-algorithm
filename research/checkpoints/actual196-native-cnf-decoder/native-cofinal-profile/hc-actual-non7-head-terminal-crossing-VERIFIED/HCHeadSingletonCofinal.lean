import HCActualGrowthHeadEscape
import HCHeadSingletonLow
import HCHeadSingletonMid
import HCHeadSingletonEight
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact finite-alphabet classification needed for the growth-head
    theorem: every positive singleton head ≤10 except 7 has a true
    original bad path with EVERY legal terminal center. Head7 is
    deliberately omitted, since [7],center18 is the actual seed. -/
theorem non7_growth_head_literal_bad (a : Nat) (ha : 0<a) (h10 : a≤10) (h7 : a≠7)
    (z : Fin 11) : LiteralBadPath ⟨[a],slotCenter z.val⟩ := by
  have he : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked1 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked2 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked3 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked4 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked5 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked6 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked8 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked9 z)
  · exact headLitPathCheck_sound _ _ (gcSingletonChecked10 z)

/-- This is a statement about arbitrary hypothetical original DFA
    transition states, not just a finite bad-word checker. -/
theorem non7_growth_head_all_finals_false (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (a : Nat) (ha : 0<a) (h10 : a≤10) (h7 : a≠7) (z : Fin 11) :
    M.final (M.step M.start a) (slotCenter z.val)=false := by
  cases hf : M.final (M.step M.start a) (slotCenter z.val)
  · rfl
  · exact False.elim (literalBadPath_rejected M hc hsafe hs
      (non7_growth_head_literal_bad a ha h10 h7 z) hf)

/-- The state of any such genuine leading coefficient can never
    coincide with the full-word state at ANY actual orbit time.
    Every actual center has a valid exact slot and actual acceptance
    contradicts the all-legal-terminal rejection of this state. -/
theorem non7_growth_head_distinct_every_actual (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (a : Nat) (ha : 0<a) (h10 : a≤10) (h7 : a≠7) (t : Nat) :
    M.step M.start a≠M.run M.start (actualWord t).pairs := by
  intro he
  have hcen := (actualObservation_spec M t).2.1
  have hr := non7_growth_head_all_finals_false M hc hsafe hs a ha h10 h7 (actualObservation M t).1.2
  have ha' := actual_accepts_every M hc hs t
  change M.final (M.run M.start (actualWord t).pairs) (actualWord t).center=true at ha'
  rw [←he,hcen,hr] at ha'
  contradiction

/-- Genuine cofinal ACTUAL growth targets with a fixed, non7 head
    and fixed full-word state. The first-prefix state is live via
    actual accepted continuations at cofinal widths, but rejects
    EVERY legal terminal center; it is disjoint from ALL actual
    full-word states, not merely the even-center class. Prefix
    length is fixed one; no unbounded state count is asserted. -/
theorem original_cofinal_non7_head_all_terminal_disjoint (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i : GrowthHeadIndex J, 0<i.1.val ∧ i.1.val≠7 ∧
      (∀ B, ActualGrowthHeadFiber M i B) ∧
      (∀ z : Fin 11, M.final (M.step M.start i.1.val) (slotCenter z.val)=false) ∧
      (∀ t, M.step M.start i.1.val≠M.run M.start (actualWord t).pairs) ∧
      M.final i.2 none=true ∧ ¬gc28BlockOrbit M i.2 := by
  let L := (List.finRange 11).flatMap (fun a => (List.finRange J).map (fun s => (a,s)))
  let P (i : GrowthHeadIndex J) (B : Nat) := ActualGrowthHeadFiber M i B ∧ i.1.val≠7
  have hm : ∀ i B C, B≤C → P i C → P i B :=
    fun i B C hBC h => ⟨actualGrowthHeadFiber_mono M i B C hBC h.1,h.2⟩
  have H : ∀ B, ∃ i∈L, P i B := by
    intro B
    obtain ⟨t,hB,hg,h7⟩ := actual_non7_growth_cofinal B
    obtain ⟨a,xs,hhead,hpos,hsmall⟩ := actual_growth_target_head_small t hg
    obtain ⟨hd,_,hcen⟩ := actual_growth_exact t hg
    have haeq := gcActual_head_from_pairs (t+1) a xs hhead
    rw [haeq] at h7
    let i : GrowthHeadIndex J := (⟨a,by omega⟩,M.run M.start (actualWord (t+1)).pairs)
    refine ⟨i,?_,⟨⟨t,xs,hB,hd,hcen,hhead,hpos,rfl⟩,h7⟩⟩
    exact List.mem_flatMap.mpr ⟨i.1,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_map.mpr ⟨i.2,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber L P hm H
  obtain ⟨t,xs,_,hg,hcen,hhead,hpos,hq⟩ := (hi 0).1
  have h7 := (hi 0).2
  have h10 : i.1.val≤10 := by have := i.1.isLt; omega
  have hfull := actual_accepts_every M hc hs (t+1)
  change M.final (M.run M.start (actualWord (t+1)).pairs) (actualWord (t+1)).center=true at hfull
  rw [hcen,hq] at hfull
  have hout : ¬gc28BlockOrbit M i.2 := by
    rw [←hq]
    exact gc28Actual_even_outside M hc hsafe hs (t+1) hcen
  exact ⟨i,hpos,h7,fun B => (hi B).1,
    non7_growth_head_all_finals_false M hc hsafe hs i.1.val hpos h10 h7,
    non7_growth_head_distinct_every_actual M hc hsafe hs i.1.val hpos h10 h7,
    hfull,hout⟩

#print axioms non7_growth_head_literal_bad
#print axioms non7_growth_head_all_finals_false
#print axioms non7_growth_head_distinct_every_actual
#print axioms original_cofinal_non7_head_all_terminal_disjoint
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
