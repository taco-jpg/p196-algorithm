import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyTwoThirtySixHeadCut

/-! Strict phase31 head15/16 refinement of the complete earlier-D record.
Every earlier map and literal state is retained. No original orbit is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open B581DPhaseThirtyTwoThirtySixHeadCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseThirtyOneFifteenSixteenCut

private theorem fifteen_sixteen_decimal
    (x r q : Nat) (hxLow : 15≤x) (hxHigh : x≤16)
    (hr : r≤1) (hq : q≤1) :
    ((x+1)%10+(x+r)%10+q)/10=1 ∧
      5≤((x+1)%10+(x+r)%10)%10+4 ∧
      ((x+1)%10+(x+r)%10)%10+4≤8 := by
  have hxCases : x=15 ∨ x=16 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hxCases with rfl|rfl <;>
    rcases hrCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;> decide

private theorem head_at_most_eight_reverse_zero
    (x r : Nat) (hx : x≤8) (hr : r≤1) : (x+r)/10=0 := by
  omega

private theorem nine_plus_bit_cases (r : Nat) (hr : r≤1) :
    9+r=9 ∨ 9+r=10 := by
  omega

structure FifteenSixteenSourceData (W V P Z : List Nat) : Prop where
  earlier : DPhaseThirtySixHeadData W V P Z
  source31_lower : 15≤W.tail.headD 0
  source31_upper : W.tail.headD 0≤16
  target33_bounds : 5≤V.tail.headD 0 ∧ V.tail.headD 0≤8
  target33_reverse : exitCarry V.tail.reverse 1=0
  word35 : P=11::P.tail
  word37 : Z=(9+exitCarry P.tail.reverse 1)::Z.tail
  head37_cases : Z.headD 0=9 ∨ Z.headD 0=10

theorem phase31_fifteen_sixteen_phase37_nine_ten
    (W V P Z : List Nat)
    (hData : DPhaseThirtySixHeadData W V P Z)
    (hLow : 15≤W.tail.headD 0) (hHigh : W.tail.headD 0≤16) :
    FifteenSixteenSourceData W V P Z := by
  obtain ⟨x,A,hWWord⟩ : ∃ x A, W.tail=x::A := by
    cases hWShape : W.tail with
    | nil =>
        have hBad : (15 : Nat)≤0 := by
          simpa only [hWShape,List.headD_nil] using hLow
        exact False.elim ((by decide : ¬(15 : Nat)≤0) hBad)
    | cons x A => exact ⟨x,A,hWShape⟩
  have hxLow : 15≤x := by
    simpa only [hWWord,List.headD_cons] using hLow
  have hxHigh : x≤16 := by
    simpa only [hWWord,List.headD_cons] using hHigh
  have hA : bounded A := fun y hy => hData.tail31_bounded y
    (by rw [hWWord]; exact List.mem_cons_of_mem x hy)
  let r := exitCarry A.reverse 0
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  let g := (x+1)%10+(x+r)%10
  let G := aligned A ((x+1)/10) 0
  have hImage : aligned W.tail 1 0=g::G := by
    simp only [hWWord,aligned_cons,g,G,r]
  have hG : bounded G := fun y hy => hData.image32_tail_bounded y
    (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))

  have hDecimal := fifteen_sixteen_decimal x r q hxLow hxHigh hr hq
  have hImageReverse : exitCarry (aligned W.tail 1 0).reverse 0=1 := by
    simpa only [hImage,List.reverse_cons,exit_append,exitCarry,q,g] using hDecimal.1
  have hHead : g%10+4=(V.tail++[16]).headD 0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hData.phase32_tail_map
    rw [hImageReverse,hImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.reduceAdd] using hh
  have hFullBounds : 5≤(V.tail++[16]).headD 0 ∧
      (V.tail++[16]).headD 0≤8 := by
    rw [←hHead]
    exact hDecimal.2
  have hVNe : V.tail≠[] := by
    intro hNil
    have hBad : (16 : Nat)≤8 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hFullBounds.2
    exact (by decide : ¬(16 : Nat)≤8) hBad
  obtain ⟨v,B,hVWord⟩ := List.exists_cons_of_ne_nil hVNe
  have hVBounds : 5≤V.tail.headD 0 ∧ V.tail.headD 0≤8 := by
    simpa only [hVWord,List.cons_append,List.headD_cons] using hFullBounds
  have hv : v≤8 := by
    simpa only [hVWord,List.headD_cons] using hVBounds.2
  have hB : bounded B := fun y hy => hData.tail33_bounded y
    (by rw [hVWord]; exact List.mem_cons_of_mem v hy)
  let b := exitCarry B.reverse 1
  have hb : b≤1 := exit_bound B.reverse 1 (by decide)
    (fun y hy => hB y (List.mem_reverse.mp hy))
  have hZero : (v+b)/10=0 := head_at_most_eight_reverse_zero v b hv hb
  have hVReverse : exitCarry V.tail.reverse 1=0 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,b] using hZero
  have hPWord : P=11::P.tail := by
    simpa only [hVReverse,Nat.add_zero] using hData.word35
  have hZWord : Z=(9+exitCarry P.tail.reverse 1)::Z.tail := by
    simpa only [hVReverse,Nat.reduceMul,Nat.add_zero] using hData.word37
  have hZHead : Z.headD 0=9+exitCarry P.tail.reverse 1 := by
    rw [hZWord,List.headD_cons]
  have hZCases : Z.headD 0=9 ∨ Z.headD 0=10 := by
    rw [hZHead]
    exact nine_plus_bit_cases (exitCarry P.tail.reverse 1) hData.tail35_reverse_bit
  exact
    { earlier := hData
      source31_lower := hLow
      source31_upper := hHigh
      target33_bounds := hVBounds
      target33_reverse := hVReverse
      word35 := hPWord
      word37 := hZWord
      head37_cases := hZCases }

end B581DPhaseThirtyOneFifteenSixteenCut
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtyOneFifteenSixteenCut.phase31_fifteen_sixteen_phase37_nine_ten
