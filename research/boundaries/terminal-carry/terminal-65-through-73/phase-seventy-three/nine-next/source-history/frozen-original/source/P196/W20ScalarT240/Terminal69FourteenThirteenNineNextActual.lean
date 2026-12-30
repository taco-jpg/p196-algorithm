import Lean
import P196.W20ScalarT240.Terminal69FourteenThirteenNineFifthActual
import P196.W20ScalarT240.Terminal73TwelveNextPortsActual

namespace W20ScalarT240.Terminal69FourteenThirteenNineNext
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196TwelvePortsValue

private theorem zero_fourth : ∀ b d : Fin 2,
    (Terminal69FourteenThirteenNineFifth.row73
      ⟨0,by decide⟩ ⟨1,by decide⟩ b ⟨1,by decide⟩ d).getD 3 0=8 := by
  decide +kernel
private theorem one_fourth : ∀ b d : Fin 2,
    (Terminal69FourteenThirteenNineFifth.row73
      ⟨1,by decide⟩ ⟨0,by decide⟩ b ⟨0,by decide⟩ d).getD 3 0=9 := by
  decide +kernel
private theorem two_fourth : ∀ b : Fin 2,
    (Terminal69FourteenThirteenNineFifth.row73
      ⟨2,by decide⟩ ⟨0,by decide⟩ b ⟨0,by decide⟩ ⟨1,by decide⟩).getD 3 0=4 := by
  decide +kernel
private theorem three_low_fourth : ∀ b d : Fin 2,
    (Terminal69FourteenThirteenNineFifth.row73
      ⟨3,by decide⟩ ⟨0,by decide⟩ b ⟨0,by decide⟩ d).getD 3 0=8 := by
  decide +kernel
private theorem three_high_fourth : ∀ b d : Fin 2,
    (Terminal69FourteenThirteenNineFifth.row73
      ⟨3,by decide⟩ ⟨0,by decide⟩ b ⟨1,by decide⟩ d).getD 3 0=9 := by
  decide +kernel

def Selected (v a c d s : Nat) : Prop :=
  (v=0 ∧ a=1 ∧ c=1 ∧ s=8) ∨
  (v=2 ∧ a=0 ∧ c=0 ∧ d=1 ∧ s=4) ∨
  (v=3 ∧ a=0 ∧ c=0 ∧ s=8)

theorem refine_cases (v : Fin 10) (a b c d : Fin 2)
    (old : Terminal69FourteenThirteenNineFifth.Cases v.val a.val c.val d.val)
    (domain : (Terminal69FourteenThirteenNineFifth.row73 v a b c d).getD 3 0∈[4,8]) :
    Selected v.val a.val c.val d.val
      ((Terminal69FourteenThirteenNineFifth.row73 v a b c d).getD 3 0) := by
  unfold Terminal69FourteenThirteenNineFifth.Cases at old
  unfold Selected
  rcases old with h | h | h | h | h
  · have vf : v=(⟨0,by decide⟩ : Fin 10) := Fin.ext h.1
    have af : a=(⟨1,by decide⟩ : Fin 2) := Fin.ext h.2.1
    have cf : c=(⟨1,by decide⟩ : Fin 2) := Fin.ext h.2.2
    refine Or.inl ⟨h.1,h.2.1,h.2.2,?_⟩
    rw [vf,af,cf]
    exact zero_fourth b d
  · have vf : v=(⟨1,by decide⟩ : Fin 10) := Fin.ext h.1
    have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.1
    have cf : c=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.2
    have nine : (Terminal69FourteenThirteenNineFifth.row73 v a b c d).getD 3 0=9 := by
      rw [vf,af,cf]
      exact one_fourth b d
    rw [nine] at domain
    simp at domain
  · have vf : v=(⟨2,by decide⟩ : Fin 10) := Fin.ext h.1
    have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.1
    have cf : c=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.2.1
    have df : d=(⟨1,by decide⟩ : Fin 2) := Fin.ext h.2.2.2
    refine Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩)
    rw [vf,af,cf,df]
    exact two_fourth b
  · have vf : v=(⟨3,by decide⟩ : Fin 10) := Fin.ext h.1
    have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.1
    have cf : c=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.2
    refine Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2,?_⟩)
    rw [vf,af,cf]
    exact three_low_fourth b d
  · have vf : v=(⟨3,by decide⟩ : Fin 10) := Fin.ext h.1
    have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.1
    have cf : c=(⟨1,by decide⟩ : Fin 2) := Fin.ext h.2.2
    have nine : (Terminal69FourteenThirteenNineFifth.row73 v a b c d).getD 3 0=9 := by
      rw [vf,af,cf]
      exact three_high_fourth b d
    rw [nine] at domain
    simp at domain

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (v : Fin 10) (a b c d : Fin 2) : Prop where
  prior : Terminal69FourteenThirteenNineFifth.RefinedProfile width rows base v a b c d
  later73 : Terminal73TwelveNextPorts.ActualProfile width rows base
  selected : Selected v.val a.val c.val d.val ((Q rows base 73).getD 3 0)

theorem caps_phase69_fourteen_thirteen_nine_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,13,9]) :
    ∃ v : Fin 10, ∃ a b c d : Fin 2, ActualProfile width rows base v a b c d := by
  obtain ⟨v,a,b,c,d,prior⟩ :=
    Terminal69FourteenThirteenNineFifth.caps_phase69_fourteen_thirteen_nine_refined_profile
      width rows hc base hb entry
  have later := Terminal73TwelveNextPorts.caps_phase73_twelve_next_profile
    width rows hc base hb prior.q73three
  have value : (Q rows base 73).getD 3 0=
      (Terminal69FourteenThirteenNineFifth.row73 v a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) prior.prior.q73
  have domain : (Terminal69FourteenThirteenNineFifth.row73 v a b c d).getD 3 0∈[4,8] := by
    rw [←value]
    exact later.fourths
  have model := refine_cases v a b c d prior.cases domain
  have selected : Selected v.val a.val c.val d.val ((Q rows base 73).getD 3 0) := by
    rw [value]
    exact model
  exact ⟨v,a,b,c,d,⟨prior,later,selected⟩⟩

theorem caps_phase69_fourteen_thirteen_nine_next_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,13,9]) :
    (Q rows base 69).getD 4 0∈[0,2,3] := by
  obtain ⟨v,a,b,c,d,p⟩ := caps_phase69_fourteen_thirteen_nine_next_profile
    width rows hc base hb entry
  have selected := p.selected
  have value := p.prior.prior.vval
  simp only [Selected,List.mem_cons,List.not_mem_nil,or_false] at selected ⊢
  omega

theorem caps_phase69_fourteen_thirteen_nine_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 5=[12,14,13,9,1]) : False := by
  have four : (Q rows base 69).take 4=[12,14,13,9] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  have value : (Q rows base 69).getD 4 0=1 := take_value _ _ 5 4 (by decide) entry
  have domain := caps_phase69_fourteen_thirteen_nine_next_fifths width rows hc base hb four
  rw [value] at domain
  simp at domain

theorem caps_phase69_fourteen_thirteen_nine_three_cut71_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 5=[12,14,13,9,3]) :
    H rows base 71 5=0 := by
  have four : (Q rows base 69).take 4=[12,14,13,9] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨v,a,b,c,d,p⟩ := caps_phase69_fourteen_thirteen_nine_next_profile
    width rows hc base hb four
  have three : v.val=3 := p.prior.prior.vval.trans
    (take_value _ _ 5 4 (by decide) entry)
  have selected := p.selected
  have zero : c.val=0 := by unfold Selected at selected; omega
  exact p.prior.prior.ccut.symm.trans zero

theorem caps_phase69_fourteen_thirteen_nine_two_fifth73_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 5=[12,14,13,9,2]) :
    (Q rows base 73).getD 4 0=0 := by
  have four : (Q rows base 69).take 4=[12,14,13,9] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨v,a,b,c,d,p⟩ := caps_phase69_fourteen_thirteen_nine_next_profile
    width rows hc base hb four
  have two : v.val=2 := p.prior.prior.vval.trans
    (take_value _ _ 5 4 (by decide) entry)
  have selected := p.selected
  have sourceFour : (Q rows base 73).getD 3 0=4 := by
    unfold Selected at selected
    omega
  exact p.later73.four_fifth sourceFour

#print axioms refine_cases
#print axioms caps_phase69_fourteen_thirteen_nine_next_profile
#print axioms caps_phase69_fourteen_thirteen_nine_next_fifths
#print axioms caps_phase69_fourteen_thirteen_nine_one_excluded
#print axioms caps_phase69_fourteen_thirteen_nine_three_cut71_zero
#print axioms caps_phase69_fourteen_thirteen_nine_two_fifth73_zero
end W20ScalarT240.Terminal69FourteenThirteenNineNext
