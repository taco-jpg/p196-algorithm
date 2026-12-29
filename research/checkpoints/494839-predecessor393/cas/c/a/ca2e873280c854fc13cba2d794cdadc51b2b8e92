import P196.W20ScalarT240.Terminal33OneTenFutureActual
import P196.W20ScalarT240.Terminal33TwoElevenFutureActual

namespace W20ScalarT240.Terminal29NineFifthFuture
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Future (rows : List (List Nat)) (base : Nat) : Prop :=
  (((rows.getD (base+29) []).getD 4 0=4 ∨ (rows.getD (base+29) []).getD 4 0=9) ∧
    ∃ a b c d : Fin 2, Terminal33OneTenFuture.ActualProfile rows base a b c d) ∨
  ((rows.getD (base+29) []).getD 4 0=8 ∧
    ∃ a b c d k : Fin 2, Terminal33TwoElevenFuture.ActualProfile rows base a b c d k)

structure MiddleFuture (rows : List (List Nat)) (base : Nat)
    (z : Fin 3) (a b c d : Fin 2) : Prop where
  prior : Terminal29NineFifth.MiddleProfile rows base z a b c d
  future : Future rows base

theorem middle_future_of_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Fin 3) (a b c d : Fin 2)
    (prior : Terminal29NineFifth.MiddleProfile rows base z a b c d) :
    MiddleFuture rows base z a b c d := by
  refine ⟨prior,?_⟩
  rcases prior.fifth29 with four | eight | nine
  · have low := prior.low_branch (Or.inl four)
    obtain ⟨e,f,g,h,later⟩ :=
      Terminal33OneTenFuture.caps_phase33_one_ten_future width rows hc base hb low.2.2.2
    exact Or.inl ⟨Or.inl four,e,f,g,h,later⟩
  · have high := prior.high_branch eight
    obtain ⟨e,f,g,h,k,later⟩ :=
      Terminal33TwoElevenFuture.caps_phase33_two_eleven_future width rows hc base hb high.2.1
    exact Or.inr ⟨eight,e,f,g,h,k,later⟩
  · have low := prior.low_branch (Or.inr nine)
    obtain ⟨e,f,g,h,later⟩ :=
      Terminal33OneTenFuture.caps_phase33_one_ten_future width rows hc base hb low.2.2.2
    exact Or.inl ⟨Or.inr nine,e,f,g,h,later⟩

theorem caps_phase25_one_middle_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z : Fin 3)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5+z.val]) :
    6≤width ∧ ∃ a b c d : Fin 2, MiddleFuture rows base z a b c d := by
  obtain ⟨hw,a,b,c,d,prior⟩ :=
    Terminal29NineFifth.caps_phase25_one_middle_profile width rows hc base hb z entry
  exact ⟨hw,a,b,c,d,middle_future_of_profile width rows hc base hb z a b c d prior⟩

def ReturnCases (rows : List (List Nat)) (base : Nat) : Prop :=
  (highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0 ∧
    (rows.getD (base+41) []).take 2=[2,7]) ∨
  (highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=0 ∧
    ∃ k : Fin 2,
      highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=k.val ∧
      highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=k.val ∧
      (rows.getD (base+41) []).take 2=[2,3+k.val])

theorem middle_return_cases (rows : List (List Nat)) (base : Nat)
    (z : Fin 3) (a b c d : Fin 2) (p : MiddleFuture rows base z a b c d) :
    ReturnCases rows base := by
  rcases p.future with low | high
  · obtain ⟨e,f,g,h,later⟩ := low.2
    exact Or.inl ⟨later.late.cut41,later.late.cut43,later.late.q41⟩
  · obtain ⟨e,f,g,h,k,later⟩ := high.2
    exact Or.inr ⟨later.late.cut41,k,later.late.kcut39.symm,
      later.late.kcut43.symm,later.late.q41⟩

private theorem six_select (a c p : Nat)
    (selected : Terminal29NineFifth.MiddleSelection 1 a c p) : p=4 := by
  rcases selected with arm | arm | arm | arm | arm <;> omega

theorem caps_phase25_one_six_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,6]) :
    6≤width ∧ ∃ a b c d : Fin 2,
      MiddleFuture rows base 1 a b c d ∧
      (rows.getD (base+29) []).getD 4 0=4 ∧
      highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1 ∧
      highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0 ∧
      (rows.getD (base+41) []).take 2=[2,7] := by
  obtain ⟨hw,a,b,c,d,p⟩ := caps_phase25_one_middle_future width rows hc base hb 1 entry
  have four := six_select a.val c.val _ p.prior.selected
  rcases p.future with low | high
  · obtain ⟨e,f,g,h,later⟩ := low.2
    exact ⟨hw,a,b,c,d,p,four,later.late.cut41,later.late.cut43,later.late.q41⟩
  · have impossible : (4 : Nat)=8 := four.symm.trans high.1
    cases impossible

structure OriginalFuture (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal29NineFifth.OriginalProfile rows base k11
  future : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨
    ∃ z : Fin 3, ∃ a b c d : Fin 2, MiddleFuture rows base z a b c d

theorem caps_low11_phase13_twelve_six_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ OriginalFuture rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal29NineFifth.caps_low11_phase13_twelve_six_one_middle_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  refine ⟨hw,prior,?_⟩
  rcases prior.2 with zero | middle
  · exact Or.inl zero
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    exact Or.inr ⟨z,a,b,c,d,middle_future_of_profile width rows hc base hb z a b c d p⟩

theorem original_return_cases (rows : List (List Nat)) (base : Nat) (k11 : Fin 2)
    (p : OriginalFuture rows base k11) :
    (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨ ReturnCases rows base := by
  rcases p.future with zero | middle
  · exact Or.inl zero
  · obtain ⟨z,a,b,c,d,later⟩ := middle
    exact Or.inr (middle_return_cases rows base z a b c d later)

#print axioms middle_future_of_profile
#print axioms caps_phase25_one_middle_future
#print axioms middle_return_cases
#print axioms caps_phase25_one_six_return
#print axioms caps_low11_phase13_twelve_six_future
#print axioms original_return_cases
end W20ScalarT240.Terminal29NineFifthFuture
