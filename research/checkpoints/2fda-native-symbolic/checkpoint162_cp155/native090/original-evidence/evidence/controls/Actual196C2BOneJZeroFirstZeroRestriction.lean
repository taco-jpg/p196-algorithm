import P196.Actual196C2BOneJZeroFirstZeroCertificate
import P196.Actual196SourceNineE8HighFourthObstruction
import P196.Actual196TenThreeFourZeroFifthRestriction

/-!
A restriction on the first-zero growing source of the retained j=0 terminal.
The exact actual witness is kept. The eight cases already removed by the
accepted fifth bound are not part of the new finite certificate. Four bit
forms, comprising seven concrete six-column prefixes, remain possible.
No conclusion about the first-one source or the whole original branch is made.
-/
namespace Actual196C2BOneJZeroFirstZeroRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn
open Actual196C2BOneJZeroFirstZeroCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196TenThreeFourZeroFifthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstZeroRemainingBits (u v b c n k : Nat) : Prop :=
  (u=0 ∧ b=0 ∧ c=0 ∧ n=0 ∧ k=1) ∨
  (u=0 ∧ b=1 ∧ c=1 ∧ n=1 ∧ k=0) ∨
  (u=1 ∧ b=1 ∧ c=0 ∧ n=1 ∧ k=1) ∨
  (u=1 ∧ v=1 ∧ b=0 ∧ c=0 ∧ n=0 ∧ k=0)

theorem actual_first_zero_forbidden_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=p)
    (hmem : p ∈ firstZeroForbiddenRoots) : False := by
  exact six_ancestor_dead_actual_impossible
    (first_zero_root_certificate p hmem) t L d hL hd hp

theorem actual_first_zero_terminal_bits
    (t L u v b c n k : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hu : u<2) (hv : v<2) (hb : b<2)
    (hc : c<2) (hn : n<2) (hk : k<2)
    (hcb : c≤b) (hcn : c≤n)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=
      [10,3,4+9*b,9*c,5+u+9*n,2+2*u+v+9*k]) :
    FirstZeroRemainingBits u v b c n k := by
  have hnzero : b=0 → n=0 := by
    intro hb0
    have hc0 : c=0 := by omega
    have hp5base := congrArg (fun s : List Nat => s.take 5) hp
    change wordPrefix (columnSum d L) 5=
      [10,3,4+9*b,9*c,5+u+9*n] at hp5base
    have hp5 : wordPrefix (columnSum d L) 5=
        [10,3,4,0,5+u+9*n] := by
      simpa only [hb0,hc0,Nat.mul_zero,Nat.add_zero] using hp5base
    have hf := actual_ten_three_four_zero_fifth_bound
      t L (5+u+9*n) d hL hd hp5
    omega
  have hnb : n≤b := by
    by_cases hb0 : b=0
    · have hn0 := hnzero hb0
      omega
    · omega
  unfold FirstZeroRemainingBits
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
    rcases (show v=0 ∨ v=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
    rcases (show k=0 ∨ k=1 by omega) with rfl | rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd] at hp ⊢
  all_goals
    first
    | decide +kernel
    | omega
    | exact False.elim
        (actual_first_zero_forbidden_impossible t L d _ hL hd hp
          (by decide +kernel))

#print axioms actual_first_zero_forbidden_impossible
#print axioms actual_first_zero_terminal_bits

end Actual196C2BOneJZeroFirstZeroRestriction
