import P196.UniformSixRelaxationProbe.EvenFourSixEighteenPhysical

/-! The new Query18 boundary word, extracted at saved-cycle offset10.
The recorded UNSAT proof uses only this column. Rules are the already
accepted single-column specification; all terminal ports remain free. -/
namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Rules := EvenFourSixEighteenTurn.Rules
def word : List Nat := [13,6,14,9,0,0,0,7,15,5,11,4,8,12,5,15,11,6]
def inletWord : List Nat := [0,1,0,1,0,0,0,1,0,1,0,0,1,0,1,0,1]
def highWord : List Nat := [1,0,1,1,0,0,0,0,1,0,1,0,0,1,0,1,1]
def Values (A : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 18, A i.val 1=word.getD i.val 0
def Inlets (L : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, L i.val 1=inletWord.getD i.val 0
def Highs (H : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, H i.val 1=highWord.getD i.val 0

private theorem high_word_cases (i : Fin 17) :
    (word.getD i.val 0≤8 ∧ highWord.getD i.val 0=0) ∨
    (10≤word.getD i.val 0 ∧ highWord.getD i.val 0=1) ∨
    (i.val=3 ∧ word.getD i.val 0=9 ∧ highWord.getD i.val 0=1) := by
  have checked : ∀ j : Fin 17,
      (word.getD j.val 0≤8 ∧ highWord.getD j.val 0=0) ∨
      (10≤word.getD j.val 0 ∧ highWord.getD j.val 0=1) ∨
      (j.val=3 ∧ word.getD j.val 0=9 ∧ highWord.getD j.val 0=1) := by
    decide +kernel
  exact checked i

/-- Every required high is forced by the coefficient word alone. -/
theorem highs_forced (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Values A) : Highs H := by
  intro i
  have hi : i.val≤16 := by omega
  have ha : A i.val 1=word.getD i.val 0 := values ⟨i.val,by omega⟩
  have hh : H i.val 1=(A i.val 1+H i.val 0)/10 :=
    r.high i.val hi 1 (by decide) (by decide)
  have hb := (r.bounds i.val hi 0).2.2
  have hab := (r.bounds i.val hi 1).1
  change H i.val 1=highWord.getD i.val 0
  rcases high_word_cases i with hsmall | hlarge | hborder
  · rw [hsmall.2]
    omega
  · rw [hlarge.2]
    omega
  · rcases hborder with ⟨heq,_,_⟩
    rw [heq] at ha hh hb ⊢
    change A 3 1=9 at ha
    change H 3 1=(A 3 1+H 3 0)/10 at hh
    change H 3 1=1
    have hn : A 4 1=0 := by
      simpa [word] using values ⟨4,by decide⟩
    have hl := (r.bounds 3 (by decide) 1).2.1
    have he : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    rw [ha,hn] at he
    rw [ha] at hh
    omega

#print axioms highs_forced
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn
