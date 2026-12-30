import P196.W20ScalarT240.Terminal5ThirteenMovingDualAlgebra
import P196.W20ScalarT240.Terminal9FourElevenProfileActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal5ThirteenMovingDual
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)


theorem caps_phase5_7103913_selected_sixth_carries
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hm : m=13 ∨ m=17)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,m]) :
    m=13 ∧ highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 6=1 ∧
      highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=1 := by
  have hw5 : 5≤width := by omega
  let N : Fin 19 := 13
  let M : Fin 19 := ⟨m,by omega⟩
  obtain ⟨a,aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 6 (by decide) hw 6 (by decide)
  have q6 : (rows.getD (base+6) []).take 6=row6 N M a := by
    change (rows.getD (base+6) []).take 6=
      (step 5 ((rows.getD (base+5) []).take 6) a.val).take 6 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 6 (by decide) hw 6 (by decide)
  have q7 : (rows.getD (base+7) []).take 6=row7 N M a b := by
    change (rows.getD (base+7) []).take 6=
      (step 6 ((rows.getD (base+6) []).take 6) b.val).take 6 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 6 (by decide) hw 6 (by decide)
  have q8 : (rows.getD (base+8) []).take 6=row8 N M a b c := by
    change (rows.getD (base+8) []).take 6=
      (step 7 ((rows.getD (base+7) []).take 6) c.val).take 6 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 6 (by decide) hw 5 (by decide)
  have q9 : (rows.getD (base+9) []).take 5=row9 N M a b c d := by
    change (rows.getD (base+9) []).take 5=
      (step 8 ((rows.getD (base+8) []).take 6) d.val).take 5 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,ea,_e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 5 (by decide) hw5 5 (by decide)
  have image := image_certificate M a b c d hm
  have actual_profile := Terminal9FourElevenProfile.caps_phase9_5121411_selected_fifth_profile
    width rows hc base hb hw5 ((row9 N M a b c d).getD 4 0)
      image.2 (q9.trans image.1)
  have finite_profile : Terminal9FourElevenProfile.ElevenResult
      ((row9 N M a b c d).getD 4 0) e.val := by
    rw [ea]
    exact actual_profile
  have result := after_certificate M a b c d e hm finite_profile
  rcases result with trapped | residual
  · rcases trapped with ⟨literal8,hd,he⟩
    have actual8 : (rows.getD (base+8) []).take 6=[1,13,17,15,14,9] :=
      q8.trans literal8
    have carry8 : highCarryAt (rows.getD (base+8) []) (scalarCarry (base+8)) 6=0 :=
      da.symm.trans hd
    have carry9 : highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=0 :=
      ea.symm.trans he
    have low8 : lowCarryAt (rows.getD (base+8) []) (leftLow (base+8) (cut (base+8))) 6=1 := by
      unfold lowCarryAt
      rw [actual8]
      rcases hb with rfl | rfl | rfl <;> decide
    have value8 : (rows.getD (base+8) []).getD 5 0=9 := by
      have h := congrArg (fun q : List Nat => q.getD 5 0) actual8
      dsimp only at h
      rw [take_getD _ 6 5 (by decide)] at h
      exact h
    have len8 := (caps_head_data width rows hc (base+8) (by omega)).source_length
    have previous8 : highDigitAt (rows.getD (base+8) []) (scalarCarry (base+8)) 5=9 := by
      have h := highDigitAt_eq (rows.getD (base+8) []) (scalarCarry (base+8)) 5
        (by rw [len8]; omega)
      rw [value8,carry8] at h
      exact h
    have idx7 : (base+7+1)%240=base+8 := by omega
    have idx8 : (base+8+1)%240=base+9 := by omega
    have prev8 : base+8-1=base+7 := by omega
    have edge7data := actual_edge width rows hc (base+7) (by omega)
    have edge8data := actual_edge width rows hc (base+8) (by omega)
    rw [idx7] at edge7data
    rw [idx8] at edge8data
    have edgeA : edgeB width (base+8-1) (rows.getD (base+7) []) (rows.getD (base+8) [])=true := by
      simpa only [prev8] using edge7data
    have clockA : clock (base+8-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
    have advanceA : advance (base+8-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
    have clockB : clock (base+8)=1 := by rcases hb with rfl | rfl | rfl <;> decide
    have advanceB : advance (base+8)=1 := by rcases hb with rfl | rfl | rfl <;> decide
    have targetCarry : highCarryAt (rows.getD (base+9) []) (scalarCarry ((base+8+1)%240)) (6-1)=0 := by
      simpa only [idx8] using carry9
    exact (MovingColumnDualTrap.moving_no_dual_trap width (base+8)
      (rows.getD (base+7) []) (rows.getD (base+8) []) (rows.getD (base+9) [])
      edgeA edge8data clockA advanceA clockB advanceB 6 (by decide) hw
      low8 carry8 targetCarry previous8).elim
  · exact ⟨residual.1,aa.symm.trans residual.2.1,ea.symm.trans residual.2.2⟩

theorem caps_phase5_710391317_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,17]) : False := by
  have h := caps_phase5_7103913_selected_sixth_carries width rows hc base hb hw
    17 (Or.inr rfl) hentry
  omega

theorem caps_phase5_710391313_carries
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,13]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 6=1 ∧
      highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=1 := by
  exact (caps_phase5_7103913_selected_sixth_carries width rows hc base hb hw
    13 (Or.inl rfl) hentry).2

#print axioms caps_phase5_7103913_selected_sixth_carries
#print axioms caps_phase5_710391317_excluded
#print axioms caps_phase5_710391313_carries
end W20ScalarT240.Terminal5ThirteenMovingDual
