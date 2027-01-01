import P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory

namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory.Audit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthHistory
set_option autoImplicit false
set_option Elab.async false


open P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory

example
    (t W v : Nat) (d : Nat → Nat)
    (history : EightLowSixthGrowingHistory t W v d) :
    AZeroEightLowSixthHistory t W v d := by
  exact refine_supplied_low_sixth_eight_history t W v d history

example
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,8,3+v]) :
    AZeroEightLowSixthHistory t W v d := by
  exact actual_one_five_ten_ten_eight_low_sixth_azero_history t W v d room hv can word

example
    (t W v : Nat) (d : Nat → Nat)
    (history : AZeroEightLowSixthHistory t W v d) :
    EightLowSixthGrowingHistory t W v d := by
  exact azero_eight_low_sixth_history_forget t W v d history

example (t W v : Nat) (d : Nat → Nat) :
    AZeroEightLowSixthHistory t W v d ↔
    (EightLowSixthGrowingHistory t W v d ∧
    ∃ e K b c u z n, 11≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      LowSixthEightPorts (columnSum e K) K v 0 b c u z n) := by
  rfl

example (q : Nat → Nat) (K a b c u : Nat) :
    FirstFiveEightPorts q K a b c u ↔
    (a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧
    wordPrefix q 5=[10,4+9*a,6+9*b,4+9*c,4+9*u] ∧
    wordPrefix (DecimalDigits.carry q) 6=[0,1,a,b,c,u] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,a,b,c,u]) := by
  rfl

example (q : Nat → Nat) (K v a b c u z n : Nat) :
    LowSixthEightPorts q K v a b c u z n ↔
    (FirstFiveEightPorts q K a b c u ∧ z<2 ∧ n<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,4+9*u,9*z] ∧
    wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,z] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,u,v*z,n] ∧
    (z=0 → v=1) ∧
    (z=1 → u=1 ∧ n=v) ∧
    (K=11 → v=1 ∧ z=0 ∧ n=u)) := by
  rfl

example (t W v : Nat) (d : Nat → Nat) :
    EightLowSixthGrowingHistory t W v d ↔
    (Canonical (orbit 196 t) d W ∧ 6≤W ∧ v<2 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,10,8,3+v] ∧ 0<t ∧ 12≤W ∧
    ∃ e K a b c u z n, 11≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      LowSixthEightPorts (columnSum e K) K v a b c u z n) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory.refine_supplied_low_sixth_eight_history

#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory.actual_one_five_ten_ten_eight_low_sixth_azero_history

#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory.azero_eight_low_sixth_history_forget

end P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory.Audit
