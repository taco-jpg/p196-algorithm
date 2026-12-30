import P196.W20ScalarT240.Terminal53FiveSixSevenIncomingAlgebra
import P196.W20ScalarT240.Terminal53IncomingBoundsActual
import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceActual

namespace W20ScalarT240.Terminal53FiveSixSevenIncoming
open ColumnNormalization Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ s t u v w z : Fin 19, ∃ f : Fin 2,
    Terminal53IncomingBounds.ExtendedProfile rows base s t u v w z f
  entry : (rows.getD (base+53) []).take 5=[12,10,5,6,7]
  sixth52 : (rows.getD (base+52) []).getD 5 0=4 ∨
    (rows.getD (base+52) []).getD 5 0=13
  lower53 : 3≤(rows.getD (base+53) []).getD 5 0

theorem caps_phase53_five_six_seven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+53) []).take 5=[12,10,5,6,7]) :
    ActualProfile rows base := by
  obtain ⟨s,t,u,v,w,z,f,p⟩ :=
    Terminal53IncomingBounds.caps_phase52_incoming53_extended_profile
      width rows hc base hb hw7
  have small : (rows.getD (base+53) []).take 5=
      (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5 := by
    simpa only [List.take_take] using congrArg (List.take 5) p.q53
  have ports := incoming_sixth_ports s.val t.val u.val v.val w.val z.val f.val
    p.source (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
    (Nat.le_of_lt_succ f.isLt) (small.symm.trans entry)
  have value := take_value _ _ 6 5 (by decide) p.q53
  exact {
    prior := ⟨s,t,u,v,w,z,f,p⟩
    entry := entry
    sixth52 := by simpa only [p.wval] using ports.1
    lower53 := by rw [value]; exact ports.2 }

theorem caps_phase53_five_six_seven_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+53) []).take 5=[12,10,5,6,7]) :
    3≤(rows.getD (base+53) []).getD 5 0 :=
  (caps_phase53_five_six_seven_incoming_profile width rows hc base hb hw7 entry).lower53

/-- Refine the SAME accepted original16 source witness, retaining its
complete prior while removing the newly impossible family1 values0/1. -/
theorem caps_phase56_six_sixteen_incoming_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16) :
    ∃ (j : Fin 3) (x : Fin 19) (a b c : Fin 2),
      Terminal56SixSixteenSixthSource.ActualProfile width rows base j x a b c ∧
      (j.val=1 → x.val∈[4,5,6]) := by
  obtain ⟨j,x,a,b,c,p⟩ :=
    Terminal56SixSixteenSixthSource.caps_phase56_six_sixteen_source_sixth_profile
      width rows hc base hb h56 h16
  have hw7 := Terminal56SixWidthSeven.caps_phase56_six_width_seven
    width rows hc base hb h56
  refine ⟨j,x,a,b,c,p,?_⟩
  intro hj
  have ej : j=(1 : Fin 3) := Fin.ext hj
  have entry : (rows.getD (base+53) []).take 5=[12,10,5,6,7] := by
    simpa [Terminal56SixSixteenSixthSource.source53,ej] using p.five53
  have lower := caps_phase53_five_six_seven_sixth_lower width rows hc base hb hw7 entry
  have hx : 3≤x.val := by simpa only [p.xval] using lower
  have values := (Terminal56SixSixteenSixthSource.selected_values _ _ _ _ p.selection).2.2.1 hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
  omega

theorem caps_phase56_six_sixteen_incoming_source_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16) :
    ((rows.getD (base+53) []).take 5=[12,10,5,6,2] ∧
      (rows.getD (base+53) []).getD 5 0∈[10,11,15,16]) ∨
    ((rows.getD (base+53) []).take 5=[12,10,5,6,7] ∧
      (rows.getD (base+53) []).getD 5 0∈[4,5,6]) ∨
    ((rows.getD (base+53) []).take 5=[12,14,10,11,6] ∧
      (rows.getD (base+53) []).getD 5 0∈[9,10,11,14,15,16]) := by
  have values := Terminal56SixSixteenSixthSource.caps_phase56_six_sixteen_source_sixth_values
    width rows hc base hb h56 h16
  rcases values with first | middle | last
  · exact Or.inl first
  · have hw7 := Terminal56SixWidthSeven.caps_phase56_six_width_seven
      width rows hc base hb h56
    have lower := caps_phase53_five_six_seven_sixth_lower
      width rows hc base hb hw7 middle.1
    refine Or.inr (Or.inl ⟨middle.1,?_⟩)
    have cover := middle.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cover ⊢
    omega
  · exact Or.inr (Or.inr last)

#print axioms caps_phase53_five_six_seven_incoming_profile
#print axioms caps_phase53_five_six_seven_sixth_lower
#print axioms caps_phase56_six_sixteen_incoming_source_profile
#print axioms caps_phase56_six_sixteen_incoming_source_values
end W20ScalarT240.Terminal53FiveSixSevenIncoming
