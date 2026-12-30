import P196.AdjacentDigitStatistics.ModularCounts.Arithmetic

/-! The exact six-cycle label hypotheses of REPORT_205 A. Neighboring
labels are distinct, but nonneighboring labels may repeat. -/

namespace PaperAdjacentModuli

open PaperMultiBand PaperSuffixBudgets

def Six (a : Int) : Prop := a=2 ∨ a=4 ∨ a=8 ∨ a=10 ∨ a=14 ∨ a=16
def ThreeOrNine (d : Nat) : Prop := d=3 ∨ d=9

instance (d : Nat) : Decidable (ThreeOrNine d) := by unfold ThreeOrNine; infer_instance

def DistinctNeighbors : List Int → Prop
  | [] => True
  | [_] => True
  | a::b::bs => a≠b ∧ DistinctNeighbors (b::bs)

def AlternatingResidues : List Int → Prop
  | [] => True
  | [_] => True
  | a::b::bs => a%3≠b%3 ∧ AlternatingResidues (b::bs)

theorem six_unit (a : Int) (ha : Six a) : Nat.gcd a.natAbs 9=1 := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem six_modulus (a : Int) (ha : Six a) : chargeModulus a=9 := by
  rw [chargeModulus,six_unit a ha]

theorem difference_modulus (a b : Int) (ha : Six a) (hb : Six b) (hne : a≠b) :
    ThreeOrNine (chargeModulus (a-b)) ∧
      (chargeModulus (a-b)=9 ↔ a%3≠b%3) := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact False.elim (hne rfl) | decide

theorem difference_unit (a b : Int) (ha : Six a) (hb : Six b) (hne : a%3≠b%3) :
    Nat.gcd (a-b).natAbs 9=1 := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact False.elim (hne rfl) | decide

theorem differences_classes (a : Int) (as : List Int)
    (hs : ∀ x∈a::as,Six x) (hn : DistinctNeighbors (a::as)) :
    ∀ d∈(differences a as).map chargeModulus,ThreeOrNine d := by
  induction as generalizing a with
  | nil => simp [differences]
  | cons b bs ih =>
    intro d hd
    simp only [differences,List.map_cons,List.mem_cons] at hd
    rcases hd with rfl|hd
    · exact (difference_modulus a b (hs a (by simp)) (hs b (by simp)) hn.1).1
    · exact ih b (fun x hx=>hs x (by simp [hx])) hn.2 d hd

theorem band_moduli_classes (labels : List Int) (hs : ∀ x∈labels,Six x)
    (hn : DistinctNeighbors labels) : ∀ d∈bandModuli labels,ThreeOrNine d := by
  cases labels with
  | nil => simp [bandModuli,bandCharges]
  | cons a as =>
    intro d hd
    simp only [bandModuli,bandCharges,List.map_cons,List.mem_cons] at hd
    rcases hd with rfl|hd
    · rw [six_modulus a (hs a (by simp))]
      exact Or.inr rfl
    · exact differences_classes a as hs hn d hd

theorem gcd_classes (d e : Nat) (hd : ThreeOrNine d) (he : ThreeOrNine e) :
    ThreeOrNine (Nat.gcd d e) := by
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> decide

theorem head_class (ds : List Nat) (hd : ∀ d∈ds,ThreeOrNine d) : ThreeOrNine (ds.headD 9) := by
  cases ds with
  | nil => exact Or.inr rfl
  | cons d ds => exact hd d (by simp)

theorem adjacentGcd_classes (ds : List Nat) (hd : ∀ d∈ds,ThreeOrNine d) :
    ∀ d∈adjacentGcd ds,ThreeOrNine d := by
  induction ds with
  | nil => simp [adjacentGcd]
  | cons a as ih =>
    intro d hmem
    simp only [adjacentGcd,List.mem_cons] at hmem
    rcases hmem with rfl|hmem
    · exact gcd_classes a _ (hd a (by simp)) (head_class as (fun x hx=>hd x (by simp [hx])))
    · exact ih (fun x hx=>hd x (by simp [hx])) d hmem

theorem gain_moduli_classes (labels : List Int) (hs : ∀ x∈labels,Six x)
    (hn : DistinctNeighbors labels) : ∀ d∈gainModuli labels,ThreeOrNine d :=
  adjacentGcd_classes _ (band_moduli_classes labels hs hn)

theorem classes_sum_lower (ds : List Nat) (h : ∀ d∈ds,ThreeOrNine d) :
    3*ds.length≤ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd:=h d (by simp)
    have hs:=ih (fun x hx=>h x (by simp [hx]))
    change d=3 ∨ d=9 at hd
    simp only [List.length_cons,List.sum_cons]
    omega

theorem differences_unit (a : Int) (as : List Int)
    (hs : ∀ x∈a::as,Six x) (hn : AlternatingResidues (a::as)) :
    ∀ d∈differences a as,Nat.gcd d.natAbs 9=1 := by
  induction as generalizing a with
  | nil => simp [differences]
  | cons b bs ih =>
    intro d hd
    simp only [differences,List.mem_cons] at hd
    rcases hd with rfl|hd
    · exact difference_unit a b (hs a (by simp)) (hs b (by simp)) hn.1
    · exact ih b (fun x hx=>hs x (by simp [hx])) hn.2 d hd

theorem alternating_unit_charges (labels : List Int) (hs : ∀ x∈labels,Six x)
    (hn : AlternatingResidues labels) : UnitCharges labels := by
  cases labels with
  | nil => simp [UnitCharges,bandCharges]
  | cons a as =>
    intro d hd
    simp only [bandCharges,List.mem_cons] at hd
    rcases hd with rfl|hd
    · exact six_unit d (hs d (by simp))
    · exact differences_unit a as hs hn d hd

theorem adjacentGcd_nines (r : Nat) : adjacentGcd (List.replicate r 9)=List.replicate r 9 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,adjacentGcd,ih]
    cases r with
    | zero => rfl
    | succ r => simp [List.replicate_succ]

theorem alternating_gain_moduli (labels : List Int) (hs : ∀ x∈labels,Six x)
    (hn : AlternatingResidues labels) : gainModuli labels=List.replicate labels.length 9 := by
  rw [gainModuli,unit_band_moduli labels (alternating_unit_charges labels hs hn),adjacentGcd_nines]

end PaperAdjacentModuli

#print axioms PaperAdjacentModuli.six_modulus
#print axioms PaperAdjacentModuli.difference_modulus
#print axioms PaperAdjacentModuli.band_moduli_classes
#print axioms PaperAdjacentModuli.gain_moduli_classes
#print axioms PaperAdjacentModuli.alternating_unit_charges
#print axioms PaperAdjacentModuli.alternating_gain_moduli
