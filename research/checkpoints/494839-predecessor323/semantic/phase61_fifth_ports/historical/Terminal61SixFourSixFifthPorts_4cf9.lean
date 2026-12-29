import P196.W20ScalarT240.Terminal61SixFourSixFifthActual
import P196.W20ScalarT240.Terminal65ThirteenSixFourthActual
import P196.W20ScalarT240.Terminal56SixFifteenEightLowFutureActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal61SixFourSixFifthPorts
open ColumnNormalization Terminal61SixFourSixFifth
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

private theorem phase62_facts (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+61<240 ∧ base+62<240 ∧
    (base+61+1)%240=base+62 ∧ (base+62+1)%240=base+63 ∧
    base+62-1=base+61 := by
  omega

private theorem low_literal (l : Nat) (hl : l≤1) :
    (norm [15,12,8,12,9] l).2=1 := by
  have hl01 : l=0 ∨ l=1 := by omega
  rcases hl01 with rfl | rfl <;> rfl

/-- The endpoint cut5=width is included through the accepted shared exit.
The target high carry is at the SAME cut5, since62 is nonadvancing. -/
theorem caps_phase62_five_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q62 : (rows.getD (base+62) []).take 5=[15,12,8,12,9])
    (h62 : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=0)
    (h63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0) : False := by
  have facts := phase62_facts base hb
  have hw5 : 5≤width := caps_width_five width rows hc
  have edge61 := actual_edge width rows hc (base+61) facts.1
  have edge62 := actual_edge width rows hc (base+62) facts.2.1
  rw [facts.2.2.1] at edge61
  rw [facts.2.2.2.1] at edge62
  have ports := edge_ports width (base+62) _ _ edge62
  have hl : leftLow (base+62) (cut (base+62))≤1 := by
    simpa only [lowCarryAt_zero] using ports.2.2.2.1 0
  have lo : lowCarryAt (rows.getD (base+62) [])
      (leftLow (base+62) (cut (base+62))) 5=1 := by
    change (norm ((rows.getD (base+62) []).take 5)
      (leftLow (base+62) (cut (base+62)))).2=1
    rw [q62]
    exact low_literal _ hl
  have hi4 : 4<(rows.getD (base+62) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have value4 : (rows.getD (base+62) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q62
  have prev : highDigitAt (rows.getD (base+62) []) (scalarCarry (base+62)) (5-1)=9 := by
    change highDigitAt (rows.getD (base+62) []) (scalarCarry (base+62)) 4=9
    rw [highDigitAt_eq _ _ 4 hi4,value4,h62]
    rfl
  have edgeA : edgeB width (base+62-1) (rows.getD (base+61) [])
      (rows.getD (base+62) [])=true := by
    simpa only [facts.2.2.2.2] using edge61
  have clockA : clock (base+62-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+62-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+62)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+62)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target : highCarryAt (rows.getD (base+63) [])
      (scalarCarry ((base+62+1)%240)) 5=0 := by
    simpa only [facts.2.2.2.1] using h63
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+62)
    (rows.getD (base+61) []) (rows.getD (base+62) []) (rows.getD (base+63) [])
    edgeA edge62 clockA advanceA clockB advanceB 5 (by decide) hw5 lo h62 target prev

private theorem five_plus_not_selected (c : Nat) (hc : c≤1)
    (h : 5+c∈[2,3,4,7,8]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

private theorem source_ports (x a b : Nat)
    (h :
      (((x=0 ∧ a=1) ∨ (x=5 ∧ a=0))) ∨
      (((x=1 ∧ a=1) ∨ (x=6 ∧ a=0))) ∨
      (((x=4 ∧ a=0) ∨ (x=8 ∧ a=1))) ∨
      (((x=11 ∧ a=0) ∨ (x=15 ∧ a=1))) ∨
      (((x=9 ∧ a=1 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1) ∨ (x=10 ∧ a=0))) ∨
      (((x=12 ∧ a=0) ∨ (x=16 ∧ a=1))) ∨
      (((x=12 ∧ a=1) ∨ (x=17 ∧ a=0)))) :
    (x=1 → a=1) ∧ ((x=4 ∨ x=5) → a=0) := by
  omega

private theorem remaining_ports (x a b c d e : Nat)
    (q62 q63 q64 q65 : List Nat)
    (h : Profile x a b c d e q62 q63 q64 q65)
    (h0 : ¬Arm0 x a b c d e q62 q63 q64 q65)
    (h2 : ¬Arm2 x a b c d e q62 q63 q64 q65) :
    (x=1 → a=1) ∧ ((x=4 ∨ x=5) → a=0) := by
  apply source_ports x a b
  rcases h with p | p | p | p | p | p | p | p | p
  · exact False.elim (h0 p)
  · exact Or.inl p.1
  · exact False.elim (h2 p)
  · exact Or.inr (Or.inl p.1)
  · exact Or.inr (Or.inr (Or.inl p.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl p.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p.1)))))

structure RefinedProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  original : ActualProfile rows base x a b c d e
  six_future : (rows.getD (base+65) []).take 3=[5,13,6] →
    ∃ w : Fin 19, ∃ A B C D : Fin 2,
      Terminal65ThirteenSixFourth.ActualProfile rows base w A B C D
  not_arm_zero : ¬Arm0 x.val a.val b.val c.val d.val e.val
    (row62 x a) (row63 x a b) (row64 x a b c) (row65 x a b c d)
  not_arm_two : ¬Arm2 x.val a.val b.val c.val d.val e.val
    (row62 x a) (row63 x a b) (row64 x a b c) (row65 x a b c d)
  one_cut_one : x.val=1 → a.val=1
  four_five_cut_zero : (x.val=4 ∨ x.val=5) → a.val=0

private theorem refine_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d e : Fin 2)
    (p : ActualProfile rows base x a b c d e) :
    RefinedProfile rows base x a b c d e := by
  have future : (rows.getD (base+65) []).take 3=[5,13,6] →
      ∃ w : Fin 19, ∃ A B C D : Fin 2,
        Terminal65ThirteenSixFourth.ActualProfile rows base w A B C D := by
    intro entry
    exact Terminal65ThirteenSixFourth.caps_phase65_thirteen_six_fourth_profile
      width rows hc base hb entry
  have not0 : ¬Arm0 x.val a.val b.val c.val d.val e.val
      (row62 x a) (row63 x a b) (row64 x a b c) (row65 x a b c d) := by
    intro arm
    rcases arm with ⟨_,_,b0,c0,q62,_,_,_⟩
    exact caps_phase62_five_nine_zero_excluded width rows hc base hb
      (p.trace.q62.trans q62) (p.trace.bcut.symm.trans b0) (p.trace.ccut.symm.trans c0)
  have not2 : ¬Arm2 x.val a.val b.val c.val d.val e.val
      (row62 x a) (row63 x a b) (row64 x a b c) (row65 x a b c d) := by
    intro arm
    rcases arm with ⟨_,_,_,_,q65⟩
    have actual65 : (rows.getD (base+65) []).take 4=[5,13,6,5+c.val] :=
      p.trace.q65.trans q65
    have entry : (rows.getD (base+65) []).take 3=[5,13,6] := by
      have crop := congrArg (List.take 3) actual65
      simpa only [List.take_take] using crop
    obtain ⟨w,A,B,C,D,later⟩ := future entry
    have cover := Terminal65ThirteenSixFourth.profile_values
      _ _ _ _ _ _ _ _ _ later.selected
    have value : (rows.getD (base+65) []).getD 3 0=5+c.val :=
      take_value _ _ 4 3 (by decide) actual65
    rw [later.trace.wval,value] at cover
    exact five_plus_not_selected c.val (Nat.le_of_lt_succ c.isLt) cover
  have ports := remaining_ports _ _ _ _ _ _ _ _ _ _ p.selected not0 not2
  exact {
    original := p
    six_future := future
    not_arm_zero := not0
    not_arm_two := not2
    one_cut_one := ports.1
    four_five_cut_zero := ports.2 }

theorem caps_phase61_six_four_six_fifth_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,6]) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, RefinedProfile rows base x a b c d e := by
  obtain ⟨x,a,b,c,d,e,p⟩ :=
    caps_phase61_six_four_six_fifth_profile width rows hc base hb hentry
  exact ⟨x,a,b,c,d,e,refine_actual width rows hc base hb x a b c d e p⟩

theorem caps_phase61_six_four_six_fifth_four_five_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,6])
    (hvalue : (rows.getD (base+61) []).getD 4 0=4 ∨
      (rows.getD (base+61) []).getD 4 0=5) :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 := by
  obtain ⟨x,a,b,c,d,e,p⟩ :=
    caps_phase61_six_four_six_fifth_refined_profile width rows hc base hb hentry
  have hx : x.val=4 ∨ x.val=5 := by
    simpa only [p.original.trace.xval] using hvalue
  exact p.original.trace.acut.symm.trans (p.four_five_cut_zero hx)

theorem caps_phase56_six_fifteen_eight_low_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    ∃ t : Fin 19, ∃ a b c d : Fin 2, ∃ x : Fin 19, ∃ e f g h j : Fin 2,
      Terminal56SixFifteenEightLowFuture.ActualProfile
        width rows base t a b c d x e f g h j ∧
      RefinedProfile rows base x e f g h j := by
  obtain ⟨t,a,b,c,d,x,e,f,g,h,j,p⟩ :=
    Terminal56SixFifteenEightLowFuture.caps_phase56_six_fifteen_eight_low_future_profile
      width rows hc base hb h56 h15 h8
  exact ⟨t,a,b,c,d,x,e,f,g,h,j,p,refine_actual width rows hc base hb x e f g h j p.future⟩

#print axioms caps_phase62_five_nine_zero_excluded
#print axioms caps_phase61_six_four_six_fifth_refined_profile
#print axioms caps_phase61_six_four_six_fifth_four_five_cut_zero
#print axioms caps_phase56_six_fifteen_eight_low_refined_profile
end W20ScalarT240.Terminal61SixFourSixFifthPorts
