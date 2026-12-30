import Lean
import P196.W20ScalarT240.Terminal56FifteenGlobalActual
import P196.W20ScalarT240.Terminal54FifteenSourceClosedActual

namespace W20ScalarT240.Terminal56FifteenTenClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FifteenTenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196FifteenTenValue

theorem profile_phase54_three_prefixes
    (rows : List (List Nat)) (base : Nat)
    (profile : Terminal56FifteenGlobal.ActualProfile rows base) :
    ∃ j : Fin 3, (rows.getD (base+54) []).take 3=
      Terminal54FifteenSourceClosed.triple j := by
  rcases profile.source53 with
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

theorem caps_phase56_fifteen_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry56 : (rows.getD (base+56) []).take 4=[14,12,15,10]) : False := by
  have profile := Terminal56FifteenGlobal.caps_fifteen_global_profile
    width rows hc base hb
  obtain ⟨j,entry54⟩ := profile_phase54_three_prefixes rows base profile
  obtain ⟨z,x,w,c,d,inc⟩ := profile.incoming
  have wten : w.val=10 :=
    inc.moving.wval.trans (take_value _ _ 4 3 (by decide) entry56)
  have fixed : z.val=7 ∧ x.val=15 ∧ c.val=0 := by
    rcases inc.scalar with ⟨zseven,allowed⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at allowed
    exact ⟨zseven,by omega,by omega⟩
  have entry55 : (rows.getD (base+55) []).take 4=[7,6,7,15] := by
    simpa only [fixed.1,fixed.2.1] using inc.q55
  have cut55 : ColumnNormalization.highCarryAt
      (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 :=
    inc.ccut.symm.trans fixed.2.2
  have seven : (rows.getD (base+57) []).getD 2 0=7 := by
    have choice := inc.moving.selection
    simp only [Terminal56FifteenProfile.MovingSelection,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at choice
    omega
  obtain ⟨z56,prior⟩ := inc.moving.prior
  obtain ⟨v,A,B,C,D,later⟩ := prior.prior.later57
  have entry57 : (rows.getD (base+57) []).take 3=[8,9,7] :=
    later.prefix57.trans
      (congrArg (fun t : Nat => [8,9,t]) (later.third57_eq.trans seven))
  exact Terminal54FifteenSourceClosed.caps_phase54_fifteen_triple_excluded
    width rows hc base hb j entry54 entry55 cut55 entry56 entry57

theorem caps_phase56_one_or_nine_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+56) []).take 4=[14,12,15,1] ∨
      (rows.getD (base+56) []).take 4=[14,12,15,9] := by
  have profile := Terminal56FifteenGlobal.caps_fifteen_global_profile
    width rows hc base hb
  obtain ⟨z,x,w,c,d,inc⟩ := profile.incoming
  have values := (Terminal56FifteenProfile.moving_values
    w.val d.val ((rows.getD (base+57) []).getD 2 0) inc.moving.selection).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  rcases values with one | nine | ten
  · exact Or.inl (by simpa only [one] using inc.moving.q56)
  · exact Or.inr (by simpa only [nine] using inc.moving.q56)
  · have entry56 : (rows.getD (base+56) []).take 4=[14,12,15,10] := by
      simpa only [ten] using inc.moving.q56
    exact False.elim
      (caps_phase56_fifteen_ten_excluded width rows hc base hb entry56)

#print axioms profile_phase54_three_prefixes
#print axioms caps_phase56_fifteen_ten_excluded
#print axioms caps_phase56_one_or_nine_prefix
end W20ScalarT240.Terminal56FifteenTenClosed
