import P196.W20ScalarT240.Terminal21EightZeroReturn
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal21EightReturnFifteen
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+27<240 ∧ base+28<240 ∧ base+29<240 ∧
    (base+27+1)%240=base+28 ∧ (base+28+1)%240=base+29 ∧
    base+28-1=base+27 := by omega

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem zero_of_not_one (x : Nat) (hx : x≤1) (hn : x≠1) : x=0 := by
  omega

private theorem sixteen_sum (d : Nat) (h : 16+d=17) : d=1 := by omega

/-- This is a conditional carry consequence, not an exclusion of the prefix. -/
theorem caps_phase28_9713879_high_sixth_return_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hpref : (rows.getD (base+28) []).take 6=[9,7,13,8,7,9])
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6=1) :
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0 := by
  have times := phases base hb
  have next27 := times.2.2.2.1
  have next28 := times.2.2.2.2.1
  have prev28 := times.2.2.2.2.2
  have edge27 : edgeB width (base+27) (rows.getD (base+27) [])
      (rows.getD (base+28) [])=true := by
    simpa only [next27] using actual_edge width rows hc (base+27) times.1
  have edge28 : edgeB width (base+28) (rows.getD (base+28) [])
      (rows.getD (base+29) [])=true := by
    simpa only [next28] using actual_edge width rows hc (base+28) times.2.1
  have ports28 := edge_ports width (base+28) _ _ edge28
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) times.2.2.1)
  have low28 : lowCarryAt (rows.getD (base+28) [])
      (leftLow (base+28) (cut (base+28))) 6=0 := by
    unfold lowCarryAt
    rw [hpref]
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have value28 : (rows.getD (base+28) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) hpref
  have previous : highDigitAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5=0 := by
    have formula := highDigitAt_eq (rows.getD (base+28) []) (scalarCarry (base+28)) 5
      (by rw [ports28.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
    simpa only [value28,cut28] using formula
  have no_one : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5≠1 := by
    intro one
    exact MovingColumnTrap.moving_no_trap width (base+28)
      (rows.getD (base+27) []) (rows.getD (base+28) []) (rows.getD (base+29) [])
      (by simpa only [prev28] using edge27) edge28
      (by rw [prev28]; rcases hb with rfl | rfl | rfl <;> decide +kernel)
      (by rw [prev28]; rcases hb with rfl | rfl | rfl <;> decide +kernel)
      (by rcases hb with rfl | rfl | rfl <;> decide +kernel)
      (by rcases hb with rfl | rfl | rfl <;> decide +kernel)
      6 (by decide) hw low28 cut28 (by simpa only [next28] using one) previous
  exact zero_of_not_one _ (ports29.2.2.2.2.1 5) no_one

private theorem selected_fifteen_seventeen (x a b c d : Nat)
    (q26 q27 q28 q29 : List Nat)
    (p : Terminal25ZeroSixth.Rows x a b c d q26 q27 q28 q29)
    (fourth : q29.getD 3 0=15) (fifth : q29.getD 4 0=17) :
    q28=[9,7,13,8,7,9] ∧ d=1 := by
  rcases p with ⟨_,_,_,h28,h29,_⟩ | ⟨_,_,_,_,_,h28,h29,_⟩ |
    ⟨_,_,_,_,_,h28,h29,_⟩ | ⟨_,_,_,_,h28,h29,_⟩
  · have bad : (14 : Nat)=15 := by simpa only [h29] using fourth
    exact False.elim ((by decide : (14 : Nat)≠15) bad)
  · have bad : (14 : Nat)=15 := by simpa only [h29] using fourth
    exact False.elim ((by decide : (14 : Nat)≠15) bad)
  · have value : 16+d=17 := by simpa only [h29] using fifth
    exact ⟨h28,sixteen_sum d value⟩
  · have bad : (17 : Nat)=15 := by simpa only [h29] using fourth
    exact False.elim ((by decide : (17 : Nat)≠15) bad)

theorem caps_phase21_ten_eight_return_fifteen_seventeen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8)
    (hfourth : (rows.getD (base+29) []).getD 3 0=15)
    (hfifth : (rows.getD (base+29) []).getD 4 0=17) :
    Terminal21EightZeroReturn.JoinedProfile rows base ∧
    (rows.getD (base+28) []).take 6=[9,7,13,8,7,9] ∧
    highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6=1 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4=1 := by
  obtain ⟨p,a,b,c,d,x,A,B,C,D,s,r⟩ :=
    Terminal21EightZeroReturn.caps_phase21_ten_eight_zero_return_profile
      width rows hc base hb hw hpref cut21 cut23 cut24 hz
  have selected := selected_fifteen_seventeen _ _ _ _ _ _ _ _ _ r.selected
    (by simpa only [take_getD (rows.getD (base+29) []) 5 3 (by decide)] using hfourth)
    (by simpa only [take_getD (rows.getD (base+29) []) 5 4 (by decide)] using hfifth)
  have cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6=1 :=
    r.dcut.symm.trans selected.2
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  have cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0 :=
    caps_phase28_9713879_high_sixth_return_cut width rows hc base hb hw6 selected.1 cut28
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc _ (phases base hb).2.2.1)
  have cut29four : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4=1 := by
    have formula := highCarryAt_eq (rows.getD (base+29) []) (scalarCarry (base+29)) 4
      (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
    simpa only [hfifth,cut29] using formula
  exact ⟨⟨p,a,b,c,d,x,A,B,C,D,s,r⟩,selected.1,cut28,cut29,cut29four⟩

#print axioms caps_phase28_9713879_high_sixth_return_cut
#print axioms caps_phase21_ten_eight_return_fifteen_seventeen
end W20ScalarT240.Terminal21EightReturnFifteen
