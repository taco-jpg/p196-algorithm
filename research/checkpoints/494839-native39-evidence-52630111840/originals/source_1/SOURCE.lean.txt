import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The original55 fifth-value branch has its own incoming carry. -/
theorem source_five (p c s d k : Nat) (hc : c≤1) (hd : d≤1)
    (hp : p=5) (image55 : s=2*p+c)
    (band : (2≤s ∧ s≤7) ∨ (11≤s ∧ s≤16))
    (image56 : k=(s+1)%10+(16+(s+d)/10)%10) :
    c=1 ∧ s=11 ∧ k=9 := by
  have hcs : c=1 ∧ s=11 := by omega
  obtain ⟨hcone,hs⟩ := hcs
  have hdiv : (11+d)/10=1 := by omega
  rw [hs,hdiv] at image56
  exact ⟨hcone,hs,image56⟩

theorem source_six (p c s d k : Nat) (hc : c≤1) (hd : d≤1)
    (hp : p=6) (image55 : s=2*p+c)
    (image56 : k=(s+1)%10+(16+(s+d)/10)%10) :
    s=12+c ∧ k=10+c := by
  have hs : s=12+c := by omega
  have hmod : (s+1)%10=s-9 := by omega
  have hdiv : (s+d)/10=1 := by omega
  rw [hmod,hdiv] at image56
  change k=s-9+7 at image56
  exact ⟨hs,by omega⟩

def row58 (k : Nat) (e : Fin 2) : List Nat :=
  (step 57 [8,9,7,8,14,k] e.val).take 6
def row59 (k : Nat) (e f : Fin 2) : List Nat :=
  (step 58 (row58 k e) f.val).take 6
def row60 (k : Nat) (e f g : Fin 2) : List Nat :=
  (step 59 (row59 k e f) g.val).take 6
def row61 (k : Nat) (e f g h : Fin 2) : List Nat :=
  (step 60 (row60 k e f g) h.val).take 5

/-- All boundary bits remain independent until linked to actual rows. -/
theorem nine_rows : ∀ f g h : Fin 2,
    row58 9 1=[16,18,14,17,9,0] ∧
    row59 9 1 f=[15,16,14,13,7,10] ∧
    row60 9 1 f g=[11,14,10,7,16,g.val] ∧
    row61 9 1 f g h=[7,6,8,14,7+g.val] := by
  decide +kernel

theorem ten_rows : ∀ e f g h : Fin 2,
    row58 10 e=[16,18,14,17,9,1+e.val] ∧
    row59 10 e f=[15,16,14,13,7,11+e.val] ∧
    row60 10 e f g=[11,14,10,7,16,2+2*e.val+g.val] ∧
    row61 10 e f g h=[7,6,8,14,9+2*e.val+g.val] := by
  decide +kernel

theorem ten_gate (e f g h a : Fin 2)
    (gate : ((row61 10 e f g h).getD 4 0+a.val)/10=0) :
    e.val=0 ∧ g.val=0 ∧ a.val=0 ∧
      row61 10 e f g h=[7,6,8,14,9] := by
  have literal := (ten_rows e f g h).2.2.2
  rw [literal] at gate
  change (9+2*e.val+g.val+a.val)/10=0 at gate
  have selected : e.val=0 ∧ g.val=0 ∧ a.val=0 := by omega
  obtain ⟨he,hg,ha⟩ := selected
  exact ⟨he,hg,ha,by simpa only [he,hg] using literal⟩

theorem eleven_gate : ∀ e f g h a : Fin 2,
    ((row61 11 e f g h).getD 4 0+a.val)/10=0 →
    e.val=1 ∧ g.val=1 ∧
      row58 11 e=[16,18,14,17,9,4] ∧
      row59 11 e f=[15,16,14,13,7,14] ∧
      row60 11 e f g=[11,14,10,7,16,9] ∧
      row61 11 e f g h=[7,6,8,14,6+h.val] := by
  decide +kernel

#print axioms source_five
#print axioms source_six
#print axioms nine_rows
#print axioms ten_rows
#print axioms ten_gate
#print axioms eleven_gate
end W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFuture
