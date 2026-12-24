import P196.X07AdaptiveZeros.FrontPairModel

/-! The actual outer clock coupled to one retained two-cell zero frontier.
The two displayed carry ports are independent in this finite relaxation;
the physical adapter supplies the carries computed by the complete word. -/
namespace X07AdaptiveZeros

def frontPairOuterCarry (a d : Nat) : Nat := (a+d)/10

def frontPairOuterNext (a d : Nat) : Nat :=
  if frontPairOuterCarry a d=0 then 2*a+d else a%10+1

/-- Twice one boundary's nongrowth erosion, plus the shared overflow.
Adding the two boundary costs gives twice the total gap erosion. -/
def frontPairErosion (g p f e : Nat) : Nat :=
  2*(1-g)*((p+(f+e)/10)/10)+g

theorem front_pair_outer_bounded (a d : Nat)
    (ha : 0<a) (ha18 : a≤18) (hd : d≤1) :
    frontPairOuterCarry a d≤1 ∧
      0<frontPairOuterNext a d ∧ frontPairOuterNext a d≤18 := by
  have hc : frontPairOuterCarry a d≤1 := by unfold frontPairOuterCarry; omega
  refine ⟨hc,?_⟩
  unfold frontPairOuterNext
  split
  · rename_i hg
    unfold frontPairOuterCarry at hg
    constructor <;> omega
  · constructor <;> omega

theorem front_pair_erosion_bounded (g p f e : Nat)
    (hg : g≤1) (hp : p≤18) (hf : f≤18) (he : e≤1) :
    frontPairErosion g p f e≤2 := by
  have hc : (p+(f+e)/10)/10≤1 := by omega
  have hg01 : g=0 ∨ g=1 := by omega
  rcases hg01 with rfl | rfl <;> simp [frontPairErosion] <;> omega

#print axioms front_pair_outer_bounded
#print axioms front_pair_erosion_bounded
end X07AdaptiveZeros
