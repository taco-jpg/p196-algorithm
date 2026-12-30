import P196.BulkCarryArithmetic.Examples.Bridge

namespace PaperBulkExamples

open PaperBulkFixedPoints PaperMixedCarries

structure Table where
  width : Nat
  period : Nat
  words : List (List Nat)
  clocks : List Bool
  lows : List (List Nat)
  highs : List (List Nat)

def Table.coefficients (a : Table) (t : Nat) : Row :=
  row a.width (a.words.getD (t%a.period) [])

def Table.clock (a : Table) (t : Nat) : Bool := a.clocks.getD (t%a.period) false

def Table.low (a : Table) (t : Nat) : Row := row a.width (a.lows.getD (t%a.period) [])

def Table.high (a : Table) (t : Nat) : Row := row a.width (a.highs.getD (t%a.period) [])

def Table.Checked (a : Table) : Prop :=
  0<a.width ∧ 0<a.period ∧ a.words.length=a.period ∧ a.clocks.length=a.period ∧
  a.lows.length=a.period ∧ a.highs.length=a.period ∧
  (∀ w ∈ a.words, w.length=a.width) ∧
  (∀ w ∈ a.lows, w.length=a.width) ∧
  (∀ w ∈ a.highs, w.length=a.width) ∧
  ∀ t : Fin a.period,
    LocalCheck a.width (a.clocks.getD t false)
      (a.words.getD t []) (a.words.getD ((t.val+1)%a.period) [])
      (a.lows.getD t []) (a.highs.getD t [])

theorem Table.actual_step (a : Table) (ha : a.Checked) (t : Nat) :
    CyclicStep a.width (a.clock t) (a.coefficients t) (a.coefficients (t+1))
      (a.low t) (a.high t) := by
  have ht := ha.2.2.2.2.2.2.2.2.2 ⟨t%a.period,Nat.mod_lt _ ha.2.1⟩
  have hm : (t%a.period+1)%a.period=(t+1)%a.period := by
    simp [Nat.add_mod]
  rw [hm] at ht
  exact checked_step a.width ha.1 _ _ _ _ _ ht

theorem Table.time_period (a : Table) (t : Nat) :
    a.coefficients (t+a.period)=a.coefficients t := by
  simp [Table.coefficients]

def Table.Distinct (a : Table) : Prop :=
  ∀ t s : Fin a.period, t≠s → ¬ ∀ i : Fin a.width,
    (a.words.getD t []).getD i 0 = (a.words.getD s []).getD i 0

def Table.SpatiallyPrimitive (a : Table) : Prop :=
  ∀ t : Fin a.period, ∀ s : Fin a.width, 0<s.val → ¬ ∀ i : Fin a.width,
    (a.words.getD t []).getD i 0 =
      (a.words.getD t []).getD ((i.val+s.val)%a.width) 0

theorem index_nat (p n : Nat) : index p (n : Int) = n%p := by
  change ((n : Int) % (p : Int)).toNat=n%p
  rw [← Int.ofNat_emod]
  rfl

theorem Table.phase_injective (a : Table) (ha : a.Checked) (hd : a.Distinct)
    (t s : Nat) : a.coefficients t=a.coefficients s ↔ t%a.period=s%a.period := by
  constructor
  · intro he
    by_cases hm : t%a.period=s%a.period
    · exact hm
    · exfalso
      apply hd ⟨t%a.period,Nat.mod_lt _ ha.2.1⟩
        ⟨s%a.period,Nat.mod_lt _ ha.2.1⟩ (by intro h; exact hm (congrArg Fin.val h))
      intro i
      have hei := congrFun he (i.val : Int)
      simp only [Table.coefficients,row,index_nat,Nat.mod_eq_of_lt i.isLt] at hei
      exact hei
  · intro he
    simp only [Table.coefficients,he]

theorem Table.returns_iff (a : Table) (ha : a.Checked) (hd : a.Distinct) (t : Nat) :
    a.coefficients t=a.coefficients 0 ↔ a.period ∣ t := by
  rw [a.phase_injective ha hd]
  simp only [Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]

theorem Table.no_smaller_spatial_period (a : Table) (ha : a.Checked)
    (hp : a.SpatiallyPrimitive) (t s : Nat) (hs0 : 0<s) (hs : s<a.width) :
    ¬ ∀ i, a.coefficients t (i+(s:Int))=a.coefficients t i := by
  intro he
  apply hp ⟨t%a.period,Nat.mod_lt _ ha.2.1⟩ ⟨s,hs⟩ hs0
  intro i
  have hei := he (i.val : Int)
  simp only [Table.coefficients,row,index_add a.width ha.1,index_nat,
    Nat.mod_eq_of_lt i.isLt] at hei
  exact hei.symm

end PaperBulkExamples
