import P196.DigitCarry.Flux.CentreBoundaryFlux.Carries
import P196.DigitCarry.Flux.CentreBoundaryFlux.Rec2

/-! Identification of the physical boundary source from literal rec2
coefficients. The hypotheses specify coefficients only. Both carry streams
and the actual overflow are recovered from schoolbook normalization. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux Agent120.Neutral LatticeBand PaperBulkLinearCharges
  PaperSpatialWeightsMod198

theorem rec2_ascending_bit (t j : Nat) : rec2A t j=0 ∨ rec2A t j=1 := by
  exact bit_binary _ _

theorem rec2_descending_bit (t j : Nat) : rec2D t j=0 ∨ rec2D t j=1 := by
  exact bit_binary _ _

theorem rec2_previous_quotient (t j : Nat) (hj : 0<j) :
    rec2D t (j-1)=(rec2P t j+rec2D t j)/10 := by
  have hh := (rec2_carry_quotients t j).2
  have he : j+47=(j-1)+48 := by omega
  rw [he, (rec2_periods t (j-1)).2.2.2.2.2] at hh
  exact hh.symm

/-- The literal finite exterior below the fixed cut. -/
def Rec2Exterior (P : List Nat) (t L : Nat) : Prop :=
  13≤L ∧ coeffField P 0=(if t%2=0 then 17 else 8) ∧
  ∀ i,11≤i → i<L → coeffField P i=rec2P t (i-11)

/-- A single-row sufficient window for recovering both carry streams.
The final orbit theorem instead uses the weaker exterior at adjacent
times and does not require this right lookahead. -/
def Rec2Window (P : List Nat) (t L : Nat) : Prop :=
  13≤L ∧ coeffField P 0=(if t%2=0 then 17 else 8) ∧
  ∀ i,11≤i → i≤L+2 → coeffField P i=rec2P t (i-11)

theorem physical_ascending_rec2 (P : List Nat) (hP : ∀ x∈P,x≤18)
    (t L : Nat) (hL : 12≤L) (hwidth : L<P.length)
    (hmatch : ∀ i,11≤i → i<L → coeffField P i=rec2P t (i-11)) :
    lowCarryField 10 P L=rec2A t (L-11) := by
  have hstart : lowCarryField 10 P 12=rec2A t 1 := by
    have hr := physical_low_quotient P 11 (by omega)
    have hp := hmatch 11 (by omega) (by omega)
    simp only [Nat.sub_self] at hp
    rw [hp] at hr
    have he := reset_quotient (rec2P t 0) (lowCarryField 10 P 11) (rec2A t 0)
      (rec2_bounds t 0) (rec2_first_nonnine t)
      (physical_low_bit P hP 11 (by omega)) (rec2_ascending_bit t 0)
    rw [hr, he, (rec2_carry_quotients t 0).1]
  have hall : ∀ j,12+j≤L → lowCarryField 10 P (12+j)=rec2A t (1+j) := by
    intro j
    induction j with
    | zero => intro _; simpa only [Nat.add_zero] using hstart
    | succ j ih =>
      intro hj
      have hp := hmatch (12+j) (by omega) (by omega)
      have he : 12+j-11=1+j := by omega
      rw [he] at hp
      rw [show 12+(j+1)=(12+j)+1 by omega, physical_low_quotient P (12+j) (by omega),
        hp, ih (by omega), (rec2_carry_quotients t (1+j)).1]
      congr 1 <;> omega
  have hh := hall (L-12) (by omega)
  simpa only [show 12+(L-12)=L by omega, show 1+(L-12)=L-11 by omega] using hh

theorem physical_descending_rec2 (P : List Nat) (hsym : P.reverse=P)
    (hP : ∀ x∈P,x≤18) (t i : Nat) (hi : 11≤i) (hwidth : i+3<P.length)
    (hmatch : ∀ j,i<j → j≤i+3 → coeffField P j=rec2P t (j-11)) :
    descendingCarry 10 P i=rec2D t (i-11) := by
  obtain ⟨k,hk,hn⟩ := rec2_three_anchor t (i+1-11)
  let a := i+1+k
  have ha0 : 0<a := by dsimp only [a]; omega
  have hai : i<a := by dsimp only [a]; omega
  have ha3 : a≤i+3 := by dsimp only [a]; omega
  have haa : a<P.length := by omega
  have ha11 : 11<a := by omega
  have hmatcha := hmatch a hai ha3
  have hshift : i+1-11+k=a-11 := by dsimp only [a]; omega
  rw [hshift] at hn
  have hstart : descendingCarry 10 P (a-1)=rec2D t (a-1-11) := by
    rw [physical_descending_quotient P hsym a ha0 haa, hmatcha]
    have he := reset_quotient (rec2P t (a-11)) (descendingCarry 10 P a) (rec2D t (a-11))
      (rec2_bounds t (a-11)) hn (physical_descending_bit P hP a) (rec2_descending_bit t (a-11))
    rw [he, ← rec2_previous_quotient t (a-11) (by omega)]
    congr 1 <;> omega
  have hh := backward_agreement (descendingCarry 10 P) (fun j=>rec2D t (j-11))
    (fun j x=>(coeffField P j+x)/10) i k
    (by intro j hj hja; exact physical_descending_quotient P hsym j (by omega) (by omega))
    (by
      intro j hj hja
      dsimp only
      rw [hmatch j hj (by omega), ← rec2_previous_quotient t (j-11) (by omega)]
      congr 1 <;> omega)
    (by simpa only [show a-1=i+k by dsimp only [a]; omega] using hstart)
  exact hh

theorem actual_exterior_carries (P : List Nat) (hsym : P.reverse=P)
    (hP : ∀ x∈P,x≤18) (t L : Nat) (he : Rec2Window P t L)
    (hwidth : L+2<P.length) :
    lowCarryField 10 P L=rec2A t (L-11) ∧
    descendingCarry 10 P (L-1)=rec2D t (L-12) ∧
    descendingCarry 10 P (L-2)=rec2D t (L-13) := by
  have hL := he.1
  refine ⟨physical_ascending_rec2 P hP t L (by omega) (by omega)
    (fun i hil hih=>he.2.2 i hil (by omega)), ?_, ?_⟩
  · have hh := physical_descending_rec2 P hsym hP t (L-1) (by omega) (by omega)
      (fun i hil hih=>he.2.2 i (by omega) (by omega))
    simpa only [Nat.sub_sub] using hh
  · have hh := physical_descending_rec2 P hsym hP t (L-2) (by omega) (by omega)
      (fun i hil hih=>he.2.2 i (by omega) (by omega))
    simpa only [Nat.sub_sub] using hh

theorem actual_exterior_source (P : List Nat) (hsym : P.reverse=P)
    (hP : ∀ x∈P,x≤18) (t L : Nat) (he : Rec2Window P t L)
    (hwidth : L+2<P.length) :
    Cong 9 (lowerBoundary 10 P L) (exteriorSource t (L-11)) := by
  have hL := he.1
  have hcarry := actual_exterior_carries P hsym hP t L he hwidth
  have hover := physical_outer_overflow P hsym hP (by omega) t he.2.1
  have hp := he.2.2 (L-1) (by omega) (by omega)
  have hD1 : rec2D t (L-12)=rec2D t (L-11+47) := by
    rw [show L-11+47=(L-12)+48 by omega, (rec2_periods t (L-12)).2.2.2.2.2]
  have hD2 : rec2D t (L-13)=rec2D t (L-11+46) := by
    rw [show L-11+46=(L-13)+48 by omega, (rec2_periods t (L-13)).2.2.2.2.2]
  have hP1 : coeffField P (L-1)=rec2P t (L-11+47) := by
    rw [hp, show L-1-11=L-12 by omega,
      show L-11+47=(L-12)+48 by omega, (rec2_periods t (L-12)).2.2.2.1]
  rw [lower_boundary_source 10 P L (by omega), hover, hcarry.1, hcarry.2.1,
    hcarry.2.2, hD1, hD2, hP1]
  have hpw := (decimal_power_mod9 L).mul_right (exteriorSource t (L-11))
  simp only [Int.one_mul] at hpw
  by_cases ht : t%2=0
  · simpa only [ht, if_true, Nat.one_ne_zero, if_false, exteriorSource] using hpw
  · simpa only [ht, if_false, if_true, exteriorSource] using hpw

end PaperCentreBoundaryFlux
