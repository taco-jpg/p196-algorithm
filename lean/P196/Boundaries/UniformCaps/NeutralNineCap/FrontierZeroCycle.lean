import P196.Bands.MovingWall.NineWireCore

/-! Exact diagnostics for the alternating neutral-wire relaxation.

The four-row cycle is an abstract WireWalk, including every shorter
prefix required by the existing trie soundness theorem.  The eight-cell
block has returning directional ports and can be repeated under the
existing normalization theorem.  Neither construction supplies the
original right exterior, moving target crops, or a returning physical cap.
-/
namespace NeutralNineCap.FrontierZeroCycle

open MovingWall.NineWire Agent120.Neutral LatticeBand

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def fourRow (p : Nat) : List Nat :=
  [[0,4,9,14],[10,4,14,4],[0,10,8,9],[10,1,9,17]].getD (p%4) []

/-- Every prefix, including the empty prefix, passes the exact old
wireStep definition.  No independently chosen target row is admitted. -/
theorem four_prefix_steps : ∀ p : Fin 4, ∀ k : Fin 5,
    (0,(fourRow (p.val+1)).take k.val) ∈
      wireStep [1,0] [1,0] (p.val%2) ((fourRow p.val).take k.val) := by
  decide +kernel

private theorem four_lengths : ∀ p : Fin 4, (fourRow p.val).length=4 := by
  decide +kernel

private theorem four_bounds : ∀ p : Fin 4, ∀ x ∈ fourRow p.val, x<19 := by
  decide +kernel

private theorem four_mod (t : Nat) : fourRow (t%4)=fourRow t := by
  simp only [fourRow,Nat.mod_mod]

private theorem four_next_mod (t : Nat) : fourRow (t%4+1)=fourRow (t+1) := by
  simp only [fourRow,Nat.mod_add_mod]

/-- This is precisely the WireWalk premise of the existing potential
theorem, at depth4 and zero displacement. It is not an ordinary orbit. -/
def fourWalk : WireWalk [1,0] [1,0] 4 where
  tau t := t%2
  w t := fourRow t
  stepDx _ := 0
  tau_lt t := by simp only [List.length_cons,List.length_nil]; omega
  tau_next t := by simp only [List.length_cons,List.length_nil]; omega
  w_len t := by
    simpa only [four_mod] using four_lengths ⟨t%4,Nat.mod_lt _ (by decide)⟩
  w_bound t x hx := by
    exact four_bounds ⟨t%4,Nat.mod_lt _ (by decide)⟩ x (by simpa only [four_mod] using hx)
  step_prefix t w hp := by
    have hlen : w.length≤4 := by
      have hh := hp.length_le
      have hw := four_lengths ⟨t%4,Nat.mod_lt _ (by decide)⟩
      simp only [four_mod] at hw
      omega
    have heq : w=(fourRow t).take w.length := List.prefix_iff_eq_take.mp hp
    have hs := four_prefix_steps ⟨t%4,Nat.mod_lt _ (by decide)⟩ ⟨w.length,by omega⟩
    have hphase : (t%4)%2=t%2 := Nat.mod_mod_of_dvd t (by decide : 2∣4)
    simp only [four_mod,four_next_mod,hphase] at hs
    rw [←heq] at hs
    exact ⟨(0,(fourRow (t+1)).take w.length),hs,by omega,List.take_prefix _ _⟩

private theorem zero_sum (t : Nat) : sumDx fourWalk.stepDx t=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change sumDx fourWalk.stepDx t+0=0
    exact ih

/-- A positive-speed certificate for this depth4 relaxation cannot exist.
The conclusion concerns the proposed proof method, not a physical cap. -/
theorem no_positive_depth_four_certificate (M num den : Nat) (roots : List WTrie)
    (hnum : 0<num)
    (hcert : wireCertOK [1,0] [1,0] 4 M num den roots=true) : False := by
  have h := WireWalk.lower_bound hcert fourWalk (M+1)
  rw [zero_sum,Nat.mul_zero,Nat.zero_add] at h
  have hm : M+1≤num*(M+1) := by
    have hh := Nat.mul_le_mul_right (M+1) (by omega : 1≤num)
    simpa only [Nat.one_mul] using hh
  omega

def eightEven : List Nat := [0,16,5,8,3,11,14,9]
def eightOdd : List Nat := [10,7,12,13,11,5,7,4]
def eightLowEven : List Nat := [1,6,6,8,3,1,5,0]
def eightHighEven : List Nat := [1,6,5,8,4,2,4,9]
def eightLowOdd : List Nat := [0,8,2,4,2,6,7,4]
def eightHighOdd : List Nat := [0,8,3,4,1,5,7,5]

/-- Exact return of all four directional ports. The last even high digit9
is the same digit needed at the beginning of the next spatial copy. -/
theorem eight_port_return :
    norm 10 eightEven 1=(eightLowEven,1) ∧
    norm 10 eightEven.reverse 0=(eightHighEven.reverse,0) ∧
    norm 10 eightOdd 0=(eightLowOdd,0) ∧
    norm 10 eightOdd.reverse 1=(eightHighOdd.reverse,1) ∧
    hiDigits eightEven 0=(eightHighEven,0) ∧
    hiDigits eightOdd 1=(eightHighOdd,1) ∧
    loDigits eightEven 1=eightLowEven ∧
    loDigits eightOdd 0=eightLowOdd ∧
    wireNextRow 1 1 eightLowEven eightHighEven=eightOdd ∧
    wireNextRow 0 0 eightLowOdd eightHighOdd=eightEven ∧
    eightHighEven.getLast?=some 9 := by
  decide +kernel

/-- The old normalization theorem gives coherent ports for arbitrarily
many spatial copies; no finite-depth boundary inlet is silently changed. -/
theorem eight_repeated_normalizations (n : Nat) :
    norm 10 (rp eightEven n) 1=(rp eightLowEven n,1) ∧
    norm 10 (rp eightEven.reverse n) 0=(rp eightHighEven.reverse n,0) ∧
    norm 10 (rp eightOdd n) 0=(rp eightLowOdd n,0) ∧
    norm 10 (rp eightOdd.reverse n) 1=(rp eightHighOdd.reverse n,1) := by
  obtain ⟨hA,hAr,hB,hBr,_⟩ := eight_port_return
  constructor
  · simpa only [hA] using norm_rp_fix (b:=10) (W:=eightEven) (cs:=1) (by rw [hA]) n
  constructor
  · simpa only [hAr] using norm_rp_fix (b:=10) (W:=eightEven.reverse) (cs:=0) (by rw [hAr]) n
  constructor
  · simpa only [hB] using norm_rp_fix (b:=10) (W:=eightOdd) (cs:=0) (by rw [hB]) n
  · simpa only [hBr] using norm_rp_fix (b:=10) (W:=eightOdd.reverse) (cs:=1) (by rw [hBr]) n

theorem eight_wire_steps :
    (0,eightOdd) ∈ wireStep [1,0] [1,0] 0 eightEven ∧
    (0,eightEven) ∈ wireStep [1,0] [1,0] 1 eightOdd := by
  decide +kernel

#print axioms four_prefix_steps
#print axioms fourWalk
#print axioms no_positive_depth_four_certificate
#print axioms eight_port_return
#print axioms eight_repeated_normalizations
#print axioms eight_wire_steps
end NeutralNineCap.FrontierZeroCycle
