import P196.InterfaceDynamics.Multiband.Units

/-! REPORT_205 Theorem A: adjacent-interface gcd moduli for arbitrary signed
return gains, derived from the exact verified suffix residues. -/

namespace PaperAdjacentModuli

open PaperMultiBand PaperSuffixBudgets

def adjacentGcd : List Nat → List Nat
  | [] => []
  | d::ds => Nat.gcd d (ds.headD 9)::adjacentGcd ds

def gainModuli (labels : List Int) : List Nat := adjacentGcd (bandModuli labels)

inductive GainDivisibility : List Nat → List Int → Prop where
  | nil : GainDivisibility [] []
  | cons (d : Nat) (g : Int) (ds : List Nat) (gs : List Int)
      (head : (d:Int)∣g) (tail : GainDivisibility ds gs) : GainDivisibility (d::ds) (g::gs)

theorem adjacentGcd_length (ds : List Nat) : (adjacentGcd ds).length=ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simpa only [adjacentGcd,List.length_cons] using congrArg Nat.succ ih

theorem gainModuli_length (labels : List Int) : (gainModuli labels).length=labels.length := by
  rw [gainModuli,adjacentGcd_length,bandModuli,List.length_map,bandCharges_length]

theorem signed_modulus_iff (a R : Int) :
    (a*R)%9=0 ↔ (chargeModulus a:Int)∣R := by
  rw [←Int.dvd_iff_emod_eq_zero]
  change ((9:Nat):Int)∣a*R ↔ _
  rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.ofNat_dvd_left,
    Nat.mul_comm a.natAbs R.natAbs,
    PaperBulkArithmetic.gcd_reduction 9 a.natAbs R.natAbs (by omega)]
  simp only [PaperBulkArithmetic.denominator,chargeModulus,Nat.gcd_comm]

theorem residue_head (cs gs : List Int) (h : Residues cs gs) :
    (((cs.map chargeModulus).headD 9):Int)∣gs.sum := by
  cases cs with
  | nil => cases gs with
    | nil => exact Int.dvd_zero _
    | cons g gs => exact False.elim h
  | cons a as => cases gs with
    | nil => exact False.elim h
    | cons g gs => exact (signed_modulus_iff a (g+gs.sum)).mp h.1

theorem residues_gain_divisibility (cs gs : List Int) (h : Residues cs gs) :
    GainDivisibility (adjacentGcd (cs.map chargeModulus)) gs := by
  induction cs generalizing gs with
  | nil => cases gs with
    | nil => exact GainDivisibility.nil
    | cons g gs => exact False.elim h
  | cons a as ih => cases gs with
    | nil => exact False.elim h
    | cons g gs =>
      have htotal:=(signed_modulus_iff a (g+gs.sum)).mp h.1
      have htail:=residue_head as gs h.2
      have hleft : (Nat.gcd (chargeModulus a) ((as.map chargeModulus).headD 9):Int)∣g+gs.sum :=
        Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) htotal
      have hright : (Nat.gcd (chargeModulus a) ((as.map chargeModulus).headD 9):Int)∣gs.sum :=
        Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) htail
      apply GainDivisibility.cons _ _ _ _ _ (ih gs h.2)
      simpa only [show g+gs.sum-gs.sum=g by omega] using Int.dvd_sub hleft hright

theorem divisible_positive_sum (ds : List Nat) (gs : List Int)
    (h : GainDivisibility ds gs) (hp : ∀ g∈gs,0<g) : (ds.sum:Int)≤gs.sum := by
  induction h with
  | nil => exact Int.le_refl _
  | cons d g ds gs hd ht ih =>
    have hg:=Int.le_of_dvd (hp g (by simp)) hd
    have hs:=ih (fun x hx=>hp x (by simp [hx]))
    simp only [List.sum_cons,Int.natCast_add]
    omega

theorem gain_common_divisor (ds : List Nat) (gs : List Int) (h : GainDivisibility ds gs)
    (k : Nat) (hk : ∀ d∈ds,k∣d) : ∀ g∈gs,(k:Int)∣g := by
  induction h with
  | nil => simp
  | cons d g ds gs hd ht ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Int.dvd_trans (Int.ofNat_dvd.mpr (hk d (by simp))) hd
    · exact ih (fun t ht=>hk t (by simp [ht])) x hx

def ceilingNinth (d : Nat) : Nat := (d+8)/9

theorem rounded_sum_bound (d : Nat) (s : Int) (hs : s%9=0) (hd : (d:Int)≤s) :
    (9*ceilingNinth d:Int)≤s := by
  simp only [ceilingNinth,Int.natCast_mul]
  omega

theorem source_modulus_formula (a b : Int) :
    chargeModulus (a-b)=9/Nat.gcd 9 (b-a).natAbs := by
  unfold chargeModulus
  rw [show a-b= -(b-a) by omega,Int.natAbs_neg,Nat.gcd_comm]

end PaperAdjacentModuli

#print axioms PaperAdjacentModuli.gainModuli_length
#print axioms PaperAdjacentModuli.signed_modulus_iff
#print axioms PaperAdjacentModuli.residues_gain_divisibility
#print axioms PaperAdjacentModuli.divisible_positive_sum
#print axioms PaperAdjacentModuli.rounded_sum_bound
#print axioms PaperAdjacentModuli.source_modulus_formula
