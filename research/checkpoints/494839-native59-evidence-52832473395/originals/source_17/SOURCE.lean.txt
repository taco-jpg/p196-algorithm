import P196.W20ScalarT240.Terminal7FourMovingCutActual

namespace W20ScalarT240.Terminal7FourHigh9DeadEnd
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem phase8_nine_image (d : Fin 2) :
    (step 8 [1,13,8,10,18,18,9] d.val).take 6=
      [5,12,9,10,18,8+d.val] := by
  have cases : d.val=0 ∨ d.val=1 := by omega
  rcases cases with h | h <;> rw [h] <;> rfl

theorem caps_phase7_four_no_high9
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (source : (Q rows base 7).take 7=[10,6,4,5,9,9,4])
    (high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1)
    (high9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5=1) :
    False := by
  obtain ⟨hw,q8,sum⟩ :=
    Terminal7FourMovingCut.caps_phase7_four_next_cut_sum width rows hc base hb source high7
  obtain ⟨d,dd,image⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7 := dd
  have q9 : (Q rows base 9).take 6=[5,12,9,10,18,8+d.val] := by
    change (Q rows base 9).take 6=
      (step 8 ((Q rows base 8).take 7) d.val).take 6 at image
    rw [q8] at image
    exact image.trans (phase8_nine_image d)
  have ports9 := edge_ports width (base+9) _ _
    (actual_edge width rows hc (base+9) (by omega))
  have value9 : (Q rows base 9).getD 5 0=8+d.val :=
    take_value _ _ 6 5 (by decide) q9
  have rec9 := highCarryAt_eq (Q rows base 9) (scalarCarry (base+9)) 5
    (by rw [ports9.1]; omega)
  rw [high9,value9] at rec9
  have joined : d.val+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=1 := by
    rw [dcut]
    exact sum
  have total : 8+d.val+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=9 := by omega
  rw [total] at rec9
  omega

theorem caps_phase7_four_high9_forces_low7
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (source : (Q rows base 7).take 7=[10,6,4,5,9,9,4])
    (high9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5=1) :
    highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=0 := by
  have ports7 := edge_ports width (base+7) _ _
    (actual_edge width rows hc (base+7) (by omega))
  have bound : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7≤1 :=
    ports7.2.2.2.2.1 7
  by_cases h : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=0
  · exact h
  · have high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1 := by omega
    exact False.elim (caps_phase7_four_no_high9 width rows hc base hb source high7 high9)

#print axioms phase8_nine_image
#print axioms caps_phase7_four_no_high9
#print axioms caps_phase7_four_high9_forces_low7

end W20ScalarT240.Terminal7FourHigh9DeadEnd
