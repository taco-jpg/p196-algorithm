import Lean
import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual
import P196.W20ScalarT240.Terminal53RemainingReturnActual

namespace W20ScalarT240.Terminal57FiveIncoming54Conditional
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveConditional54Edge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveConditional54Edge

elab "p196FiveConditional54PhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveConditional54PhaseLt

elab "p196FiveConditional54Forward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveConditional54Forward

elab "p196FiveConditional54Value" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveConditional54Value

elab "p196FiveConditional54TakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveConditional54TakeSucc

private theorem extend_three_to_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 6≤width)
    (p : List Nat) (hp : (rows.getD t []).take 3=p) :
    ∃ x v y : Fin 19, (rows.getD t []).take 6=p ++ [x.val,v.val,y.val] ∧
      x.val=(rows.getD t []).getD 3 0 ∧
      v.val=(rows.getD t []).getD 4 0 ∧
      y.val=(rows.getD t []).getD 5 0 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let x0 := (rows.getD t []).getD 3 0
  let v0 := (rows.getD t []).getD 4 0
  let y0 := (rows.getD t []).getD 5 0
  have h3 : 3<(rows.getD t []).length := by rw [ports.1]; omega
  have h4 : 4<(rows.getD t []).length := by rw [ports.1]; omega
  have h5 : 5<(rows.getD t []).length := by rw [ports.1]; omega
  have q6 : (rows.getD t []).take 6=p ++ [x0,v0,y0] := by
    rw [take_succ_getD _ 5 h5,take_succ_getD _ 4 h4,
      take_succ_getD _ 3 h3,hp] <;>
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [q6]; simp))
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [q6]; simp))
  have yb : y0≤18 := ports.2.2.1 y0
    (List.mem_of_mem_take (by rw [q6]; simp))
  exact ⟨⟨x0,Nat.lt_succ_of_le xb⟩,⟨v0,Nat.lt_succ_of_le vb⟩,
    ⟨y0,Nat.lt_succ_of_le yb⟩,q6,rfl,rfl,rfl⟩

def SelectedSource53 (rows : List (List Nat)) (base : Nat) : Prop :=
  (∃ i : Fin 5, ∃ a b c d : Fin 2,
    Terminal53RemainingReturn.ActualProfile rows base i a b c d ∧
      (i.val=0 ∨ i.val=3)) ∨
  (∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal53SevenReturn.ActualProfile rows base w a b c d)

private theorem six_ne_fifteen (q : List Nat)
    (six : q.take 3=[14,12,6]) (fifteen : q.take 3=[14,12,15]) : False := by
  have bad : [14,12,6]=[14,12,15] := six.symm.trans fifteen
  have value := congrArg (fun p : List Nat => p.getD 2 0) bad
  change (6 : Nat)=15 at value
  omega

/-- Conditional filtering of the accepted source profile at the same phase56
row. The original Five57 caller supplies the fifteen prefix directly. -/
theorem profile_selected_source53
    (rows : List (List Nat)) (base : Nat)
    (prior : Terminal53RemainingReturn.GlobalProfile rows base)
    (fifteen : (rows.getD (base+56) []).take 3=[14,12,15]) :
    SelectedSource53 rows base := by
  rcases prior.source with
    ⟨i,a,b,c,d,p⟩ | ⟨b,d,p⟩ | ⟨w,a,b,c,d,p⟩ | ⟨w,a,b,c,d,p⟩
  · rcases p.scalar with high | low
    · exact Or.inl ⟨i,a,b,c,d,p,high.1⟩
    · exact False.elim (six_ne_fifteen _ (p.q56.trans low.2.2.2) fifteen)
  · exact False.elim (six_ne_fifteen _ p.q56 fifteen)
  · exact Or.inr ⟨w,a,b,c,d,p⟩
  · have six : (rows.getD (base+56) []).take 3=[14,12,6] := by
      simpa only [List.take_take] using congrArg (List.take 3) p.fixed56
    exact False.elim (six_ne_fifteen _ six fifteen)

theorem profile_phase54_three_prefixes
    (rows : List (List Nat)) (base : Nat)
    (selected : SelectedSource53 rows base) :
    ∃ j : Fin 3, (rows.getD (base+54) []).take 3=
      Terminal54FifteenSourceClosed.triple j := by
  rcases selected with
    ⟨i,a,b,c,d,p,indices⟩ | ⟨w,a,b,c,d,p⟩
  · have aone : a.val=1 := by
      rcases p.scalar with high | low
      · exact high.2.1
      · exact low.2.1
    have aval : a=(1 : Fin 2) := Fin.ext aone
    rcases indices with zero | three
    · have index : i=(0 : Fin 5) := Fin.ext zero
      refine ⟨0,?_⟩
      simpa only [index,aval,Terminal53RemainingReturn.row54,
        Terminal53RemainingReturn.row53,Terminal53RemainingReturn.sourcePair,
        Terminal54FifteenSourceClosed.triple] using p.q54
    · have index : i=(3 : Fin 5) := Fin.ext three
      refine ⟨1,?_⟩
      simpa only [index,aval,Terminal53RemainingReturn.row54,
        Terminal53RemainingReturn.row53,Terminal53RemainingReturn.sourcePair,
        Terminal54FifteenSourceClosed.triple] using p.q54
  · exact ⟨2,p.triple54⟩

structure Incoming54Profile (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x p y : Fin 19) (a : Fin 2) : Prop where
  prior53 : Terminal53RemainingReturn.GlobalProfile rows base
  previous56 : ∃ v : Fin 19, ∃ B : Fin 2,
    Terminal55SevenFifth.Source56Profile rows base v B
  selected53 : SelectedSource53 rows base
  xval : x.val=(rows.getD (base+54) []).getD 3 0
  pval : p.val=(rows.getD (base+54) []).getD 4 0
  yval : y.val=(rows.getD (base+54) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6
  q54 : (rows.getD (base+54) []).take 6=source54 j x.val p.val y.val
  q55 : (rows.getD (base+55) []).take 6=image55 j x.val p.val y.val a.val

/-- Full conditional predecessor witness, retaining both accepted histories and
the actual54 sixth-column inlet. Width6 is derived from the original caller. -/
theorem caps_phase57_five_incoming54_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ∃ j : Fin 3, ∃ x p y : Fin 19, ∃ a : Fin 2,
      Incoming54Profile rows base j x p y a := by
  have hw := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  obtain ⟨v,B,previous⟩ := Terminal55SevenFifth.caps_phase57_five_source56_profile
    width rows hc base hb hfive
  have fifteen : (rows.getD (base+56) []).take 3=[14,12,15] := by
    simpa only [List.take_take] using congrArg (List.take 3) previous.q56
  have prior := Terminal53RemainingReturn.caps_phase53_all_return_profile
    width rows hc base hb
  have selected := profile_selected_source53 rows base prior fifteen
  obtain ⟨j,head54⟩ := profile_phase54_three_prefixes rows base selected
  obtain ⟨x,p,y,q54,xval,pval,yval⟩ := extend_three_to_six width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) hw _ head54
  obtain ⟨a,acut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw 6 (by decide)
  have q55 : (rows.getD (base+55) []).take 6=image55 j x.val p.val y.val a.val := by
    change (rows.getD (base+55) []).take 6=
      (step 54 ((rows.getD (base+54) []).take 6) a.val).take 6 at out54
    simpa only [q54,image55,source54] using out54
  exact ⟨j,x,p,y,a,{
    prior53 := prior
    previous56 := ⟨v,B,previous⟩
    selected53 := selected
    xval := xval
    pval := pval
    yval := yval
    acut := acut
    q54 := q54
    q55 := q55 }⟩

#print axioms profile_selected_source53
#print axioms profile_phase54_three_prefixes
#print axioms caps_phase57_five_incoming54_profile
end W20ScalarT240.Terminal57FiveIncoming54Conditional
