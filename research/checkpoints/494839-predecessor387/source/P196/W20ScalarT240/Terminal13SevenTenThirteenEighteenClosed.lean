import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenReturnActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteenClosed
open ExceptionalPrefix Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25) :
    (rows.getD (base+s) []).length=width :=
  (edge_ports width (base+s) _ _
    (actual_edge width rows hc (base+s) (phase_lt base s hb hs))).1

private theorem phases_eighteen (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+18)-1=base+17 ∧
    ((base+17)+1)%240=base+18 ∧ ((base+18)+1)%240=base+19 ∧
    clock ((base+18)-1)=0 ∧ advance ((base+18)-1)≠1 ∧
    clock (base+18)=1 ∧ advance (base+18)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem low_eighteen (l : Nat) (hl : l≤1) :
    (norm [1,15,12,17,3,8,17,9] l).2=1 := by
  have hlit : l=0 ∨ l=1 := by omega
  rcases hlit with rfl | rfl <;> rfl

private theorem row18_literal :
    Terminal13SevenTenThirteenEighteenReturn.row18=[1,15,12,17,3,8,17,9] := by rfl

theorem caps_phase18_eight_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q18 : (rows.getD (base+18) []).take 8=[1,15,12,17,3,8,17,9])
    (h18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=0)
    (h19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=0) : False := by
  rcases phases_eighteen base hb with ⟨prev,next17,next18,cl17,ad17,cl18,ad18⟩
  have ea:=actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide))
  have eb:=actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide))
  rw [next17] at ea
  rw [next18] at eb
  have ea' : edgeB width ((base+18)-1) (rows.getD (base+17) []) (rows.getD (base+18) [])=true := by
    simpa only [prev] using ea
  have lo : lowCarryAt (rows.getD (base+18) []) (leftLow (base+18) (cut (base+18))) 8=1 := by
    change (norm ((rows.getD (base+18) []).take 8) _).2=1
    rw [q18]
    exact low_eighteen _ (leftLow_le_one _ _)
  have value18 : (rows.getD (base+18) []).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) q18
  have previous : highDigitAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7=9 := by
    rw [highDigitAt_eq _ _ 7 (by rw [row_length width rows hc base 18 hb (by decide)]; omega),
      value18,h18]
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+18)
    (rows.getD (base+17) []) (rows.getD (base+18) []) (rows.getD (base+19) [])
    ea' eb cl17 ad17 cl18 ad18 8 (by decide) hw lo h18
    (by simpa only [next18] using h19) previous

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) : False := by
  have prior:=Terminal13SevenTenThirteenEighteenReturn.caps_low11_phase13_seven_ten_thirteen_eighteen_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  obtain ⟨f,g,h,i,j,k,l,a,b,c,m,p⟩ := prior.future
  have q18 : (rows.getD (base+18) []).take 8=[1,15,12,17,3,8,17,9] := by
    simpa only [row18_literal] using p.early.q18
  exact caps_phase18_eight_nine_zero_excluded width rows hc base hb
    (by have hwidth:=prior.width_ten; omega) q18
    (p.early.fcut.symm.trans p.selected.1)
    (p.early.gcut.symm.trans p.selected.2.1)

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    (rows.getD (base+17) []).getD 6 0=17 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1 := by
  have selected:=Terminal13SevenTenThirteenEighteen.caps_low11_phase13_seven_ten_thirteen_seventh_refined_cover
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  rcases selected with low | high
  · exact low
  · have eighteen : (rows.getD (base+17) []).getD 6 0=18 :=
      take_value _ _ 8 6 (by decide) high.1
    exact False.elim (caps_low11_phase13_seven_ten_thirteen_eighteen_excluded
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : ∃ j i : Fin 2, ∃ p q r s t x y : Fin 19, ∃ b c d a l u : Fin 2,
    Terminal13SevenTenThirteenNoFive.ActualProfile width rows base k11 j i p q r s t x y b c d a l u
  seventh17 : (rows.getD (base+17) []).getD 6 0=17
  cut17_seven : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ActualProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenNoFive.caps_low11_phase13_seven_ten_thirteen_refined_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have ports:=caps_low11_phase13_seven_ten_thirteen_seventeen_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  exact { prior:=prior, seventh17:=ports.1, cut17_seven:=ports.2 }

#print axioms caps_phase18_eight_nine_zero_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_ports
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_profile
end W20ScalarT240.Terminal13SevenTenThirteenEighteenClosed
