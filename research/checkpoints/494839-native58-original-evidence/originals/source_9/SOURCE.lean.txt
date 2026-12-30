import P196.W20ScalarT240.Terminal5TenSixFutureAlgebra
import P196.W20ScalarT240.Terminal5TenSixFourthActual
import P196.W20ScalarT240.Terminal11ZeroFiveFifthClosed
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal5TenSixFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal5TenSixFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

/-- The complete public trace returned by the accepted phase11 supplier. -/
def FullTrace (width : Nat) (rows : List (List Nat)) (base n : Nat) : Prop :=
  n≤9 ∧ ∃ a b c d e f s u v w z : Nat,
    a≤1 ∧ b≤1 ∧ c≤1 ∧ d≤1 ∧ e≤1 ∧ f≤1 ∧
    a=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 3 ∧
    b=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 3 ∧
    c=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 2 ∧
    d=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 2 ∧
    e=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 2 ∧
    f=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 2 ∧
    Terminal11SevenFuture.FutureTrace n a b c d e f s u v w z ∧
    Terminal11SevenFuture.FutureProfile n a c e u v w z ∧
    (Q rows base 12).take 3=[3,14,s] ∧
    (Q rows base 13).take 2=[8,u] ∧
    (Q rows base 14).take 2=[17,v] ∧
    (Q rows base 15).take 2=[8,w] ∧
    (Q rows base 16).take 2=[17,z] ∧
    (Q rows base 17).take 1=[10]

/-- All ten fields of the accepted third-five return are retained. -/
structure FiveReturn (width : Nat) (rows : List (List Nat)) (base : Nat)
    (c13 : Fin 2) : Prop where
  c13cut : c13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4
  q13 : (Q rows base 13).take 4=[8,6,6,8]
  cut13_three_zero : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 3=0
  cut14_three_one : highCarryAt (Q rows base 14) (scalarCarry (base+14)) 3=1
  cut15_four_one : highCarryAt (Q rows base 15) (scalarCarry (base+15)) 4=1
  q14 : (Q rows base 14).take 4=[17,12,12,16+c13.val]
  q15 : (Q rows base 15).take 4=[8,11,6,10+c13.val]
  q16 : (Q rows base 16).take 4=[17,2,14,1+2*c13.val]
  q17 : (Q rows base 17).take 3=[10,7,6+2*c13.val]
  cut17_three : highCarryAt (Q rows base 17) (scalarCarry (base+17)) 3=c13.val

/-- Every nontrivial field of the accepted fixed-third-six return. -/
structure SixReturn (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  cut11_three_zero : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 3=0
  cut13_two_zero : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 2=0
  cut15_two_one : highCarryAt (Q rows base 15) (scalarCarry (base+15)) 2=1
  q12 : (Q rows base 12).take 3=[3,14,12]
  q13 : (Q rows base 13).take 2=[8,8]
  q14 : (Q rows base 14).take 2=[17,16]
  q15 : (Q rows base 15).take 2=[8,15]
  q16 : (Q rows base 16).take 2=[17,11]
  q17 : (Q rows base 17).take 1=[10]

/-- Exact same-row alternatives. No phase6/8/10 exterior cut is identified
with another cut or selected by this projection. -/
def RowPort (rows : List (List Nat)) (base w a c e : Nat) : Prop :=
  (w=5 ∧ a=0 ∧ c=0 ∧ e=1 ∧
    (Q rows base 6).take 4=[15,0,13,10] ∧
    (Q rows base 7).take 4=[10,6,4,5] ∧
    (Q rows base 8).take 4=[1,13,8,10] ∧
    (Q rows base 9).take 3=[5,12,9] ∧
    (Q rows base 10).take 3=[11,5,0] ∧
    (Q rows base 11).take 3=[1,7,5]) ∨
  (w=5 ∧ a=0 ∧ c=1 ∧ e=0 ∧
    (Q rows base 6).take 4=[15,0,13,10] ∧
    (Q rows base 7).take 4=[10,6,4,5] ∧
    (Q rows base 8).take 4=[1,13,8,11] ∧
    (Q rows base 9).take 3=[5,12,10] ∧
    (Q rows base 10).take 3=[11,5,1] ∧
    (Q rows base 11).take 3=[1,7,6]) ∨
  (w=6 ∧ a=0 ∧ c=1 ∧ e=1 ∧
    (Q rows base 6).take 4=[15,0,13,12] ∧
    (Q rows base 7).take 4=[10,6,4,7] ∧
    (Q rows base 8).take 4=[1,13,8,15] ∧
    (Q rows base 9).take 3=[5,12,14] ∧
    (Q rows base 10).take 3=[11,5,10] ∧
    (Q rows base 11).take 3=[1,7,6])

structure FutureProfile (width : Nat) (rows : List (List Nat)) (base w : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2) : Prop where
  prior : Terminal5TenSixFourth.ActualProfile width rows base w
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
  width_five : 5≤width
  scope : w=5 ∨ w=6
  selected : Port w A5.val A7.val A9.val
  row_ports : RowPort rows base w A5.val A7.val A9.val
  trace : FullTrace width rows base
    (l11 (z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val) A10.val)
  five_row : A7.val=0 → (Q rows base 11).take 3=[1,7,5]
  six_row : A7.val=1 → (Q rows base 11).take 3=[1,7,6]
  five_return : A7.val=0 → ∃ c13 : Fin 2, FiveReturn width rows base c13
  six_return : A7.val=1 → SixReturn width rows base

theorem profile_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal5TenSixFourth.ActualProfile width rows base w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10)
    (scope : w=5 ∨ w=6) :
    FutureProfile width rows base w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have b6b : A6.val≤1 := Nat.le_of_lt_succ A6.isLt
  have c7b : A7.val≤1 := Nat.le_of_lt_succ A7.isLt
  have d8b : A8.val≤1 := Nat.le_of_lt_succ A8.isLt
  have e9b : A9.val≤1 := Nat.le_of_lt_succ A9.isLt
  have f10b : A10.val≤1 := Nat.le_of_lt_succ A10.isLt
  have picked := future_port w A5.val A6.val A7.val A8.val A9.val A10.val
    b6b c7b d8b e9b f10b scope old.selected old.link9 old.bound11
  have rowPorts : RowPort rows base w A5.val A7.val A9.val := by
    rcases picked with h | h | h
    · rcases h with ⟨w5,a0,c0,e1⟩
      obtain ⟨u,v,t,y,z,l⟩ := five_zero_rows A6.val A8.val A10.val b6b d8b f10b
      refine Or.inl ⟨w5,a0,c0,e1,?_,?_,?_,?_,?_,?_⟩
      · simpa only [w5,a0,u] using old.q6
      · simpa only [w5,a0,u,v] using old.q7
      · simpa only [w5,a0,c0,u,v,t] using old.q8
      · simpa only [w5,a0,c0,u,v,t,y] using old.q9
      · simpa only [w5,a0,c0,e1,u,v,t,y,z] using old.q10
      · simpa only [w5,a0,c0,e1,u,v,t,y,z,l] using old.q11
    · rcases h with ⟨w5,a0,c1,e0⟩
      obtain ⟨u,v,t,y,z,l⟩ := five_one_rows A6.val A8.val A10.val b6b d8b f10b
      refine Or.inr (Or.inl ⟨w5,a0,c1,e0,?_,?_,?_,?_,?_,?_⟩)
      · simpa only [w5,a0,u] using old.q6
      · simpa only [w5,a0,u,v] using old.q7
      · simpa only [w5,a0,c1,u,v,t] using old.q8
      · simpa only [w5,a0,c1,u,v,t,y] using old.q9
      · simpa only [w5,a0,c1,e0,u,v,t,y,z] using old.q10
      · simpa only [w5,a0,c1,e0,u,v,t,y,z,l] using old.q11
    · rcases h with ⟨w6,a0,c1,e1⟩
      obtain ⟨u,v,t,y,z,l⟩ := six_rows A6.val A8.val A10.val b6b d8b f10b
      refine Or.inr (Or.inr ⟨w6,a0,c1,e1,?_,?_,?_,?_,?_,?_⟩)
      · simpa only [w6,a0,u] using old.q6
      · simpa only [w6,a0,u,v] using old.q7
      · simpa only [w6,a0,c1,u,v,t] using old.q8
      · simpa only [w6,a0,c1,u,v,t,y] using old.q9
      · simpa only [w6,a0,c1,e1,u,v,t,y,z] using old.q10
      · simpa only [w6,a0,c1,e1,u,v,t,y,z,l] using old.q11
  have fiveRow : A7.val=0 → (Q rows base 11).take 3=[1,7,5] := by
    intro c0
    rcases rowPorts with
      ⟨_w,_a,_c,_e,_q6,_q7,_q8,_q9,_q10,q11⟩ |
      ⟨_w,_a,c1,_e,_q6,_q7,_q8,_q9,_q10,_q11⟩ |
      ⟨_w,_a,c1,_e,_q6,_q7,_q8,_q9,_q10,_q11⟩
    · exact q11
    · omega
    · omega
  have sixRow : A7.val=1 → (Q rows base 11).take 3=[1,7,6] := by
    intro c1
    rcases rowPorts with
      ⟨_w,_a,c0,_e,_q6,_q7,_q8,_q9,_q10,_q11⟩ |
      ⟨_w,_a,_c,_e,_q6,_q7,_q8,_q9,_q10,q11⟩ |
      ⟨_w,_a,_c,_e,_q6,_q7,_q8,_q9,_q10,q11⟩
    · omega
    · exact q11
    · exact q11
  have laterTrace : FullTrace width rows base
      (l11 (z10 (y9 (w8 (v7 (u6 w A5.val) A6.val) A7.val) A8.val) A9.val) A10.val) :=
    Terminal11SevenFuture.caps_phase11_17_future_profile
      width rows hc base hb (by omega) _ old.q11
  have fiveReturn : A7.val=0 → ∃ c13 : Fin 2, FiveReturn width rows base c13 := by
    intro c0
    obtain ⟨c13,c13cut,q13,h13,h14,h15,q14,q15,q16,q17,h17⟩ :=
      Terminal11ZeroFiveFifthClosed.caps_phase13_low11_eight_future
        width rows hc base hb hw5 (⟨1,by decide⟩ : Fin 2) (fiveRow c0)
    exact ⟨c13,⟨c13cut,q13,h13,h14,h15,q14,q15,q16,q17,h17⟩⟩
  have sixReturn : A7.val=1 → SixReturn width rows base := by
    intro c1
    obtain ⟨_n,h11,h13,h15,q12,q13,q14,q15,q16,q17⟩ :=
      Terminal11SevenFuture.caps_phase11_17_third_six
        width rows hc base hb (by omega) 6 (by decide) (sixRow c1)
    exact ⟨h11,h13,h15,q12,q13,q14,q15,q16,q17⟩
  exact {
    prior := old
    width_five := hw5
    scope := scope
    selected := picked
    row_ports := rowPorts
    trace := laterTrace
    five_row := fiveRow
    six_row := sixRow
    five_return := fiveReturn
    six_return := sixReturn
  }

theorem caps_phase5_ten_six_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (rows.getD (base+5) []).take 4=[7,10,6,w]) :
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2,
      FutureProfile width rows base w
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
  have entry3 : (rows.getD (base+5) []).take 3=[7,10,6] := by
    simpa only [List.take_take] using congrArg (fun q : List Nat => q.take 3) entry
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,ten⟩ :=
    Terminal5TenThird.caps_phase5_ten_third_profile width rows hc base hb 6 entry3
  obtain ⟨A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal5TenSixFourth.profile_fourth width rows hc base hb w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 ten entry
  exact ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,
    profile_future width rows hc base hb w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old scope⟩

theorem caps_phase5_ten_six_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (rows.getD (base+5) []).take 4=[7,10,6,w]) :
    highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4=0 ∧
    ((highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4=0 ∧
        (Q rows base 11).take 3=[1,7,5] ∧
        ∃ c13 : Fin 2, FiveReturn width rows base c13) ∨
     (highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4=1 ∧
        (Q rows base 11).take 3=[1,7,6] ∧ SixReturn width rows base)) := by
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,p⟩ :=
    caps_phase5_ten_six_future_profile width rows hc base hb w scope entry
  have a0 := (port_values w A5.val A7.val A9.val p.selected).1
  refine ⟨p.prior.A5cut.symm.trans a0,?_⟩
  have cc : A7.val=0 ∨ A7.val=1 := by have h := A7.isLt; omega
  rcases cc with c0 | c1
  · exact Or.inl ⟨p.prior.A7cut.symm.trans c0,p.five_row c0,p.five_return c0⟩
  · exact Or.inr ⟨p.prior.A7cut.symm.trans c1,p.six_row c1,p.six_return c1⟩

#print axioms profile_future
#print axioms caps_phase5_ten_six_future_profile
#print axioms caps_phase5_ten_six_future_values
end W20ScalarT240.Terminal5TenSixFuture
