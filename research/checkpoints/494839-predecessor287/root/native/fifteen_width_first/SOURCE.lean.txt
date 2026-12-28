import P196.W20ScalarT240.Terminal17FifteenEightTenActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal17FifteenEightWidth
open ExceptionalPrefix ColumnNormalization Terminal17FifteenEightNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤19) : base+t<240 := by omega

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

private theorem sixteen_last (b : Fin 2) :
    (seven19 (16 : Fin 19) (1 : Fin 2) b).getD 6 0=14 := by
  revert b
  decide +kernel

private theorem ten_last (b : Fin 2) :
    (seven19 (10 : Fin 19) (1 : Fin 2) b).getD 6 0=11 := by
  revert b
  decide +kernel

private theorem boundary_cases
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (y : Fin 19) (a b : Fin 2)
    (hy : y.val=scalar (base+17)) (ha : a.val=scalarCarry (base+17))
    (gate17 : (y.val+a.val)/10=1)
    (last19 : (seven19 y a b).getD 6 0=scalar (base+19)) : False := by
  rcases hb with rfl | rfl | rfl
  · have yy : y.val=4 := hy
    have aa : a.val=0 := ha
    have bad : (0 : Nat)=1 := by
      simpa only [yy,aa] using gate17
    exact Nat.zero_ne_one bad
  · have yy : y=(16 : Fin 19) := Fin.ext hy
    have aa : a=(1 : Fin 2) := Fin.ext ha
    have bad : (14 : Nat)=10 := by
      have h := last19
      rw [yy,aa,sixteen_last] at h
      exact h
    exact (by decide : (14 : Nat)≠10) bad
  · have yy : y=(10 : Fin 19) := Fin.ext hy
    have aa : a=(1 : Fin 2) := Fin.ext ha
    have bad : (11 : Nat)=4 := by
      have h := last19
      rw [yy,aa,ten_last] at h
      exact h
    exact (by decide : (11 : Nat)≠4) bad

private theorem width_seven_of_not_eight (width : Nat)
    (lower : 7≤width) (upper : ¬8≤width) : width=7 := by omega

theorem caps_low11_high13_fifteen_eight_width_seven_excluded
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) : False := by
  obtain ⟨_x,_t,_A,_B,_C,_D,_E,_F,_G,_H,_p,_r,_Cone,_tt,_Ezero,
    y,a,b,c,d,e,s⟩ :=
    Terminal17FifteenEightTen.caps_low11_high13_fifteen_eight_seventh_profile
      7 rows hc base hb k11 hentry h13one hv v21
  have lt17 := phase_lt base 17 hb (by decide)
  have lt19 := phase_lt base 19 hb (by decide)
  have tail17 := caps_scalar_tail 7 rows hc (base+17) lt17
  change (rows.getD (base+17) []).getD 6 0=scalar (base+17) at tail17
  have hy : y.val=scalar (base+17) := s.yval.trans tail17
  have ports17 := edge_ports 7 (base+17) _ _ (actual_edge 7 rows hc _ lt17)
  have boundary := highCarryAt_length (rows.getD (base+17) []) (scalarCarry (base+17))
  rw [ports17.1] at boundary
  have ha : a.val=scalarCarry (base+17) := s.acut.trans boundary
  have tail19 := caps_scalar_tail 7 rows hc (base+19) lt19
  change (rows.getD (base+19) []).getD 6 0=scalar (base+19) at tail19
  have row19 : (rows.getD (base+19) []).getD 6 0=(seven19 y a b).getD 6 0 :=
    take_value _ _ 7 6 (by decide) s.q19
  exact boundary_cases base hb y a b hy ha s.gate17 (row19.symm.trans tail19)

theorem caps_low11_high13_fifteen_eight_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) : 8≤width := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  by_cases hw8 : 8≤width
  · exact hw8
  · have eq7 := width_seven_of_not_eight width hw7 hw8
    subst width
    exact False.elim (caps_low11_high13_fifteen_eight_width_seven_excluded
      rows hc base hb k11 hentry h13one hv v21)

#print axioms caps_low11_high13_fifteen_eight_width_seven_excluded
#print axioms caps_low11_high13_fifteen_eight_width_eight
end W20ScalarT240.Terminal17FifteenEightWidth
