import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! A single-column eighteen-row specification obtained by the exact
depth shift3→1 in the recorded Query17 proof footprint.
Source rows0..16; terminal row17 ports remain free. -/
namespace UniformSixRelaxationProbe.EvenFourSixEighteenTurn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure Rules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤16 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤16 → ∀ d, 1≤d → d≤5 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤16 → ∀ d, 1≤d → d≤6 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤16 → i%2=0 → ∀ d, 1≤d → d≤6 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤15 → i%2=1 → ∀ d, 1≤d → d≤6 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

def word : List Nat := [4,6,14,9,0,0,0,7,15,5,11,4,8,16,14,10,2,2]
def inletWord : List Nat := [0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0]
def highWord : List Nat := [0,0,1,1,0,0,0,0,1,0,1,0,0,1,1,1,0]
def Values (A : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 18, A i.val 1=word.getD i.val 0
def Inlets (L : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, L i.val 1=inletWord.getD i.val 0
def Highs (H : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, H i.val 1=highWord.getD i.val 0

/-- The observed word and inlets already force every required high carry. -/
theorem highs_forced (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Values A) (inlets : Inlets L) : Highs H := by
  intro i
  have hi : i.val≤16 := by omega
  have ha := values ⟨i.val,by omega⟩
  have hl := inlets i
  have hh := r.high i.val hi 1 (by decide) (by decide)
  have hb := (r.bounds i.val hi 0).2.2
  change H i.val 1=highWord.getD i.val 0
  fin_cases i <;> norm_num [word,inletWord,highWord] at ha hl ⊢
  all_goals rw [ha] at hh
  all_goals try omega
  have ha4 : A 4 1=0 := by simpa [word] using (values ⟨4,by decide⟩)
  have he := r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
  rw [ha,hl,ha4] at he
  omega

#print axioms highs_forced
end UniformSixRelaxationProbe.EvenFourSixEighteenTurn
