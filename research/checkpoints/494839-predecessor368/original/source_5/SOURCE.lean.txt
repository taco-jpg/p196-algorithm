import P196.W20ScalarT240.Terminal57EightFifthActual

namespace W20ScalarT240.Terminal57EightFifthLowSource
open ColumnNormalization Terminal57EightFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem eleven : ∀ b c d : Fin 2, (row61 11 0 b c d).getD 2 0=9 := by
  decide +kernel

private theorem thirteen : ∀ b c d : Fin 2, (row61 13 0 b c d).getD 2 0=9 := by
  decide +kernel

/-- A new joint source/future projection, independent of all three later inlets. -/
theorem source_third61 (y : Fin 19) (a b c d : Fin 2)
    (hy : y.val=11 ∨ y.val=13) (ha : a.val=0) :
    (row61 y a b c d).getD 2 0=9 := by
  have ea : a=(0 : Fin 2) := Fin.ext ha
  subst a
  rcases hy with hy | hy
  · have ey : y=(11 : Fin 19) := Fin.ext hy
    subst y
    exact eleven b c d
  · have ey : y=(13 : Fin 19) := Fin.ext hy
    subst y
    exact thirteen b c d

theorem source_thirteen_fifteen (u D y a : Nat)
    (p : SixthPort u D y a) (hu : u=13 ∨ u=15) :
    (y=11 ∨ y=13) ∧ a=0 := by
  simp only [SixthPort,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_phase56_six_sixteen_thirteen_fifteen_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16)
    (hsix : (rows.getD (base+56) []).getD 5 0=13 ∨
      (rows.getD (base+56) []).getD 5 0=15) :
    (rows.getD (base+61) []).getD 2 0=9 ∧
    (rows.getD (base+65) []).getD 1 0=15 := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_future_profile width rows hc base hb h56 hvalue
  have hu : u.val=13 ∨ u.val=15 := by simpa only [p.uval] using hsix
  have source := source_thirteen_fifteen _ _ _ _ p.sixth_port hu
  have third : (rows.getD (base+61) []).getD 2 0=9 :=
    (take_value _ _ 4 2 (by decide) p.q61).trans
      (source_third61 y a b c d source.1 source.2)
  refine ⟨third,?_⟩
  rcases p.port.2 with high | low
  · have bad : (rows.getD (base+61) []).getD 2 0=8 := high.1
    omega
  · exact low.2.2.2.1

#print axioms source_third61
#print axioms source_thirteen_fifteen
#print axioms caps_phase56_six_sixteen_thirteen_fifteen_future
end W20ScalarT240.Terminal57EightFifthLowSource
