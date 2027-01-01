import P196.Boundaries.Scalar240.Suffixes.Penult
import P196.Boundaries.Scalar240.Gauge.GaugeLists
import P196.Bands.MultiBand.MultiBand.Normalization

/-! Thin mass adapter for the original complete W20/T240 edge.
The canonical normalization conservation law and the existing gauge-window
list representation are reused. No new generic charge identity is proved.
This draft must compile and pass official replay before supplying a cut. -/
namespace W20ScalarT240
open W20ScalarGauge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem norm_eq_agent109 (P : List Nat) (c : Nat) :
    norm P c=Agent109.norm P c := by
  induction P generalizing c with
  | nil => rfl
  | cons p P ih => simp only [norm,Agent109.norm,ih]

def edgeCarryMass (t : Nat) (src : List Nat) : Nat :=
  PaperMultiBand.carryMass src (leftLow t (cut t)) +
    PaperMultiBand.carryMass src.reverse (scalarCarry t)

def massDebit (t : Nat) : Nat :=
  leftHigh t (cut t) + clock t * scalarDigit t +
    advance t * (leftRow ((t+1)%240)).getD (cut t%20) 0

def massCredit (t : Nat) : Nat :=
  leftLow t (cut t) + clock t * leftHighDigit t (cut t+19) +
    2 * advance t * scalarDigit t

/-- Exact integer balance, retaining the two actual normalization carry masses. -/
theorem edge_mass_exact (width t : Nat) (src dst : List Nat)
    (ht : t<240) (he : edgeB width t src dst=true) :
    dst.sum + massDebit t + 9*edgeCarryMass t src =
      2*src.sum + massCredit t := by
  have _ := ht
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hw,hlen⟩,_⟩,_⟩,_⟩,hl⟩,hh⟩,_⟩
  let U := (norm src (leftLow t (cut t))).1
  let V := (norm src.reverse (scalarCarry t)).1.reverse
  have hU : U.length=width := by simp only [U,W20ScalarGauge.norm_length,hlen]
  have hV : V.length=width := by
    simp only [V,List.length_reverse,W20ScalarGauge.norm_length,hlen]
  have pairMass :
      U.sum+V.sum+leftHigh t (cut t)+9*edgeCarryMass t src =
        2*src.sum+leftLow t (cut t) := by
    have hL := PaperMultiBand.norm_sum_exact src (leftLow t (cut t))
    have hH := PaperMultiBand.norm_sum_exact src.reverse (scalarCarry t)
    rw [←norm_eq_agent109,hl] at hL
    rw [←norm_eq_agent109,hh,Agent2Exterior.sum_reverse] at hH
    dsimp only [U,V,edgeCarryMass]
    rw [Agent2Exterior.sum_reverse]
    simp only [Nat.mul_add]
    omega
  have hwindow : rawWindow width t src =
      window (clock t) (leftHighDigit t (cut t+19)) (scalarDigit t) U V := by
    simpa only [rawR_zero,digitR,carryR,scalarR,Nat.add_zero,scalarCarry,scalarDigit,U,V]
      using rawR_window 0 width t src hw hlen
  have rawMass :
      (rawWindow width t src).sum+clock t*scalarDigit t =
        U.sum+V.sum+2*scalarDigit t+clock t*leftHighDigit t (cut t+19) := by
    have hg : clock t=0 ∨ clock t=1 := by
      unfold clock
      split <;> simp
    rcases hg with hg | hg
    · rw [hwindow]
      simp only [window,hg,↓reduceIte,Nat.zero_mul,Nat.add_zero]
      rw [Agent2Exterior.sum_zipWith_add _ _ (by
        simp only [List.length_append,List.length_singleton,hU,hV])]
      simp only [Agent2Exterior.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    · rw [hwindow]
      simp only [window,hg,Nat.one_ne_zero,↓reduceIte,Nat.one_mul]
      rw [Agent2Exterior.sum_zipWith_add _ _ (by
        simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil,hU,hV])]
      simp only [Agent2Exterior.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
  have heR : edgeR 0 width t src dst=true := by
    simpa only [edgeR_zero] using he
  have hcrop : rawWindow width t src =
      if advance t=1 then (leftRow ((t+1)%240)).getD (cut t%20) 0::dst
      else dst++[scalar ((t+1)%240)] := by
    simpa only [rawR_zero,scalarR,Nat.add_zero] using edge_raw_eq 0 width t src dst heR
  have hs : scalar ((t+1)%240)=2*scalarDigit t :=
    (tail_scalar_facts t).2.2.2
  have ha : advance t=0 ∨ advance t=1 := by
    unfold advance
    split <;> simp
  rcases ha with ha | ha
  · rw [hcrop] at rawMass
    simp only [ha,Nat.zero_ne_one,↓reduceIte,Agent2Exterior.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero,hs] at rawMass
    simp only [massDebit,massCredit,ha,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    omega
  · rw [hcrop] at rawMass
    simp only [ha,↓reduceIte,List.sum_cons] at rawMass
    simp only [massDebit,massCredit,ha,Nat.one_mul,Nat.mul_one]
    omega

/-- Necessary full-row residue law, kept balanced over natural row sums. -/
theorem edge_mass_mod9 (width t : Nat) (src dst : List Nat)
    (ht : t<240) (he : edgeB width t src dst=true) :
    (dst.sum+massDebit t)%9=(2*src.sum+massCredit t)%9 := by
  have h := edge_mass_exact width t src dst ht he
  omega

/-- Every original temporal row is retained, including the physical239-to0 edge. -/
theorem caps_mass_mod9 (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    ((rows.getD ((t+1)%240) []).sum+massDebit t)%9 =
      (2*(rows.getD t []).sum+massCredit t)%9 := by
  have he : edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
    simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (List.all_eq_true.mp h.2) t (List.mem_range.mpr ht)
  exact edge_mass_mod9 width t _ _ ht he

#print axioms edge_mass_exact
#print axioms edge_mass_mod9
#print axioms caps_mass_mod9
end W20ScalarT240
