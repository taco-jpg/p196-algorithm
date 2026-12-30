import P196.W20ScalarT240.Terminal65ThirdActual
namespace W20ScalarT240.Terminal65SeventeenElevenFourth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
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



theorem selected_cut (a b c v : Nat)
    (h : Terminal65Third.Selection 17 11 a b c v) : a=1 := by
  unfold Terminal65Third.Selection at h
  omega

#print axioms selected_cut

theorem caps_phase65_seventeen_eleven_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hp : (rows.getD (base+65) []).take 4=[5,17,11,8]) : False := by
  have ht : base+65<240 := by omega
  have he := actual_edge width rows hc (base+65) ht
  have ports := edge_ports width (base+65) _ _ he
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide) hw5
  have partial := edge_partial_prefix width (base+65) (rows.getD (base+65) [])
    (rows.getD ((base+65+1)%240) []) 4 he ht (by decide) hw4
  have bound := (partial_edge_forward (base+65) _ _ _ partial).1
  obtain ⟨y,z,a,b,c,d,p⟩ := Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have h17 : (rows.getD (base+65) []).getD 1 0=17 := by
    simpa using take_value _ _ 4 1 (by decide) hp
  have h11 : (rows.getD (base+65) []).getD 2 0=11 := by
    simpa using take_value _ _ 4 2 (by decide) hp
  have h8 : (rows.getD (base+65) []).getD 3 0=8 := by
    simpa using take_value _ _ 4 3 (by decide) hp
  have ah : a.val=1 := selected_cut _ _ _ _
    (by simpa only [p.second65_eq,p.third65_eq,h17,h11] using p.selection)
  have high : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3=1 :=
    p.carry65_eq.symm.trans ah
  have hi : 3<(rows.getD (base+65) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4
  have link := highCarryAt_eq (rows.getD (base+65) []) (scalarCarry (base+65)) 3 hi
  rw [high,h8] at link
  omega

#print axioms caps_phase65_seventeen_eleven_eight_excluded
end W20ScalarT240.Terminal65SeventeenElevenFourth
