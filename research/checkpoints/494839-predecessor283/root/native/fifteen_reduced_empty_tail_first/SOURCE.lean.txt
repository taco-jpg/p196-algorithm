import P196.W20ScalarT240.Terminal17FifteenMiddleActual
import P196.W20ScalarT240.Terminal17FifteenOuterActual

namespace W20ScalarT240.Terminal17FifteenReduced
open ColumnNormalization Terminal17FifteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SixthPairs (x a : Nat) : Prop :=
  (x,a) ∈ ([(3,0),(3,1),(7,1),(8,0),(10,0),(14,1),(11,0),(15,1),(18,1)] :
    List (Nat × Nat))

def Refinement (rows : List (List Nat)) (base : Nat)
    (r : Fin 3) (x t : Fin 19) (a c d e f g h : Fin 2) : Prop :=
  (r=0 ∧ Terminal17FifteenOuter.ZeroRefinement rows base x t a c d e g) ∨
  (r=1 ∧ Terminal17FifteenMiddle.MiddleCases x.val a.val c.val d.val t.val e.val ∧
    g.val=1) ∨
  (r=2 ∧ Terminal17FifteenOuter.TwoRefinement rows base x t a c e f g h)

private theorem route_cases (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by
  have choices : r.val=0 ∨ r.val=1 ∨ r.val=2 := by
    have bound := r.isLt
    omega
  rcases choices with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem zero_pairs (x a c d t e : Nat)
    (p : Terminal17FifteenOuter.ZeroCases x a c d t e) : SixthPairs x a := by
  have cover := Terminal17FifteenOuter.zero_cases_cover x a c d t e p
  rcases cover with h | h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩
  all_goals unfold SixthPairs
  all_goals decide

private theorem middle_pairs (x a c d t e : Nat)
    (p : Terminal17FifteenMiddle.MiddleCases x a c d t e) : SixthPairs x a := by
  have cover := Terminal17FifteenMiddle.middle_cases_cover x a c d t e p
  rcases cover with h | h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩
  all_goals unfold SixthPairs
  all_goals decide

private theorem large_carry (x a : Nat) (p : SixthPairs x a)
    (hx : x=7 ∨ x=14 ∨ x=15 ∨ x=18) : a=1 := by
  have choices : (x=3 ∧ a=0) ∨ (x=3 ∧ a=1) ∨ (x=7 ∧ a=1) ∨
      (x=8 ∧ a=0) ∨ (x=10 ∧ a=0) ∨ (x=14 ∧ a=1) ∨
      (x=11 ∧ a=0) ∨ (x=15 ∧ a=1) ∨ (x=18 ∧ a=1) := by
    simpa only [SixthPairs,List.mem_cons,List.mem_singleton,Prod.mk.injEq,List.not_mem_nil,or_false] using p
  omega

theorem refinement_sixth_pairs (rows : List (List Nat)) (base : Nat)
    (r : Fin 3) (x t : Fin 19) (a c d e f g h : Fin 2)
    (p : Refinement rows base r x t a c d e f g h) : SixthPairs x.val a.val := by
  rcases p with p | p | p
  · exact zero_pairs x.val a.val c.val d.val t.val e.val p.2.selection
  · exact middle_pairs x.val a.val c.val d.val t.val e.val p.2.1
  · have value := p.2.sixth
    have carry := p.2.source_carry
    rw [value,carry]
    unfold SixthPairs
    decide

theorem caps_low11_high13_fifteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    ∃ r : Fin 3, ∃ x t : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base r x t a b c d e f g h ∧
      Refinement rows base r x t a c d e f g h := by
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fifteen_profile width rows hc base hb k11 hentry h13one hv
  rcases route_cases r with rfl | rfl | rfl
  · exact ⟨0,x,t,a,b,c,d,e,f,g,h,p,Or.inl ⟨rfl,
      Terminal17FifteenOuter.profile_zero_refinement rows base x t a b c d e f g h p⟩⟩
  · have hw := Terminal11LowWidthBoundary.caps_low11_width_six
      width rows hc base hb k11 hentry
    have middle := Terminal17FifteenMiddle.profile_middle_inverse
      width rows hc base hb hw x t a b c d e f g h p
    have last := profile_middle_refined width rows hc base hb hw x t a b c d e f g h p
    exact ⟨1,x,t,a,b,c,d,e,f,g,h,p,Or.inr (Or.inl ⟨rfl,middle,last.1⟩)⟩
  · exact ⟨2,x,t,a,b,c,d,e,f,g,h,p,Or.inr (Or.inr ⟨rfl,
      Terminal17FifteenOuter.profile_two_refinement rows base x t a b c d e f g h p⟩)⟩

theorem caps_low11_high13_fifteen_sixth_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    SixthPairs ((rows.getD (base+17) []).getD 5 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6) := by
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p,q⟩ :=
    caps_low11_high13_fifteen_refined_profile width rows hc base hb k11 hentry h13one hv
  have cover := refinement_sixth_pairs rows base r x t a c d e f g h q
  simpa only [p.original.xval,p.original.acut] using cover

theorem caps_low11_high13_fifteen_four_large_carry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=7 ∨
      (rows.getD (base+17) []).getD 5 0=14 ∨
      (rows.getD (base+17) []).getD 5 0=15 ∨
      (rows.getD (base+17) []).getD 5 0=18) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 := by
  exact large_carry _ _
    (caps_low11_high13_fifteen_sixth_pairs width rows hc base hb k11 hentry h13one hv) hx

#print axioms refinement_sixth_pairs
#print axioms caps_low11_high13_fifteen_refined_profile
#print axioms caps_low11_high13_fifteen_sixth_pairs
#print axioms caps_low11_high13_fifteen_four_large_carry
end W20ScalarT240.Terminal17FifteenReduced
