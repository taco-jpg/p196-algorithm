import P196.W20ScalarT240.Terminal21EightZeroReturn

namespace W20ScalarT240.Terminal21EightWidthBoundary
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

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤28) : base+t<240 := by omega

private theorem bit_cases (n : Nat) (hn : n≤1) : n=0 ∨ n=1 := by omega

private theorem low23_nine (l : Nat) (hl : l≤1) :
    (norm [16,11,8,15,9,9,9] l).2=1 := by
  rcases bit_cases l hl with rfl | rfl <;> rfl

private theorem low23_eight (l : Nat) (hl : l≤1) :
    (norm [16,11,8,15,9,9,8] l).2=0 := by
  rcases bit_cases l hl with rfl | rfl <;> rfl

private theorem width_seven (width : Nat) (hw : 7≤width)
    (hn : ¬8≤width) : width=7 := by omega

private theorem nine_fourteen_not_ten (x : Nat) (hx : x=9 ∨ x=14) :
    x≠10 := by omega

private theorem phase23_cases (p : Fin 19) (a b c d : Fin 2) (y : Nat)
    (before : Terminal21EightSeventh.BeforeTrap p a b c d)
    (selected : Terminal21EightSeventh.Selected p.val a.val b.val c.val d.val y) :
    (Terminal21EightSeventh.seven23 p a b=[16,11,8,15,9,9,9] ∧ c.val=0) ∨
    (Terminal21EightSeventh.seven23 p a b=[16,11,8,15,9,9,8] ∧ c.val=1) := by
  rcases before with
    ⟨_,_,c0,_,_,q23,_,_⟩ |
    ⟨_,_,_,c0,_,_,q23,_,_⟩ |
    ⟨values,_,b0,_,q23,_,_⟩
  · exact Or.inl ⟨q23,c0⟩
  · exact Or.inl ⟨q23,c0⟩
  · rcases selected with ⟨ten,_,_,_,_⟩ | ⟨_,_,b1,_,_,_⟩ | ⟨_,_,_,c1,_⟩
    · exact False.elim (nine_fourteen_not_ten p.val values ten)
    · exact False.elim ((by decide : (0:Nat)≠1) (b0.symm.trans b1))
    · exact Or.inr ⟨q23,c1⟩

theorem caps_phase21_ten_eight_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8) :
    8≤width := by
  by_cases hw8 : 8≤width
  · exact hw8
  · have w7 := width_seven width hw hw8
    obtain ⟨p,a,b,c,d,s⟩ :=
      Terminal21EightSeventh.caps_phase21_ten_eight_seventh_profile
        width rows hc base hb hw hpref cut21 cut23 cut24 hz
    have edge := actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide))
    obtain ⟨_,_,_,_,_,_,lowEnd,_,highEnd⟩ := edge_ports width (base+23) _ _ edge
    have shared : lowCarryAt (rows.getD (base+23) [])
        (leftLow (base+23) (cut (base+23))) 7=
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7 := by
      simpa only [w7] using lowEnd.trans highEnd.symm
    rcases phase23_cases p a b c d _ s.before_trap s.selected with ⟨q23,c0⟩ | ⟨q23,c1⟩
    · have pref23 := s.q23.trans q23
      have low : lowCarryAt (rows.getD (base+23) [])
          (leftLow (base+23) (cut (base+23))) 7=1 := by
        change (norm ((rows.getD (base+23) []).take 7) _).2=1
        rw [pref23]
        exact low23_nine _ (leftLow_le_one _ _)
      have high : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0 :=
        s.ccut.symm.trans c0
      exact False.elim ((by decide : (1:Nat)≠0) (low.symm.trans (shared.trans high)))
    · have pref23 := s.q23.trans q23
      have low : lowCarryAt (rows.getD (base+23) [])
          (leftLow (base+23) (cut (base+23))) 7=0 := by
        change (norm ((rows.getD (base+23) []).take 7) _).2=0
        rw [pref23]
        exact low23_eight _ (leftLow_le_one _ _)
      have high : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=1 :=
        s.ccut.symm.trans c1
      exact False.elim ((by decide : (0:Nat)≠1) (low.symm.trans (shared.trans high)))

theorem caps_phase21_ten_eight_width_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8) :
    Terminal21EightZeroReturn.JoinedProfile rows base ∧ 8≤width :=
  ⟨Terminal21EightZeroReturn.caps_phase21_ten_eight_zero_return_profile
      width rows hc base hb hw hpref cut21 cut23 cut24 hz,
    caps_phase21_ten_eight_width_eight width rows hc base hb hw hpref cut21 cut23 cut24 hz⟩

#print axioms caps_phase21_ten_eight_width_eight
#print axioms caps_phase21_ten_eight_width_eight_profile
end W20ScalarT240.Terminal21EightWidthBoundary
