import P196.NeutralNineCap.EightBulkNineIntervalExactProfile

/-!
SOURCE ONLY, UNCOMPILED.

The exact nine-interval profile is an explicit pending source dependency.
This module adds the SAME actual phase-five incoming edge. In the interior
parameter regime 1 <= d <= 8, it forces coincident phase-five exits and a
two-step parity law. A stride sum of phase-six lift bits is tied to the
actual low inlet at its left end and reverse inlet at its right end.

The parameters d=0 and d=9 remain explicit alternatives. No interval
occurrence, spatial periodicity, global exclusion, or complete returning
witness is supplied. The final concrete two-edge witness concerns only
outgoing phase-six and phase-seven acceptance, not a positive return.
-/
namespace NeutralNineCap.EightBulkNineIntervalTemporalCarry

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkOddEighteenPredecessor
open NeutralNineCap.EightBulkNineIntervalExactProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem odd_non_nine_exit_sync
    (a l h p q y : Nat) (_ha : a<=18) (_hl : l<=1) (_hh : h<=1)
    (_lo : p=(a+l)/10) (_hi : q=(a+h)/10)
    (_row : y=(a+l)%10+(a+h)%10) (_not_nine : y≠9) :
    p=q := by
  by_cases middle : a=9
  · subst a
    have lb : l=0 ∨ l=1 := by omega
    have hb : h=0 ∨ h=1 := by omega
    rcases lb with lb | lb <;> rcases hb with hb | hb <;> omega
  · omega

private theorem odd_lift_parity
    (a l h f c : Nat)
    (_row : f+9*c=(a+l)%10+(a+h)%10) :
    (f+c)%2=(l+h)%2 := by
  omega

private theorem alternating_parity
    (d i : Nat) (_hd : d<=9) :
    (if i%2=0 then d else 9-d)%2=(d+i)%2 := by
  by_cases even : i%2=0
  · simp only [if_pos even]
    omega
  · simp only [if_neg even]
    omega

/-- Actual forward scan before a phase-five cell. -/
def phaseFiveLow (k : Nat) (R : Nat → List Nat) (r i : Nat) : Nat :=
  lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r+i)

/-- Actual reverse scan including a phase-five cell. -/
def phaseFiveHigh (k : Nat) (R : Nat → List Nat) (r i : Nat) : Nat :=
  highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r+i)

/-- Actual forward exit after a phase-six profile cell. -/
def phaseSixCarry (k : Nat) (R : Nat → List Nat) (r i : Nat) : Nat :=
  lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1)

/-- Sum at positions j, j+2, ..., j+2*(m-1). -/
def strideLiftSum (C : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => strideLiftSum C j m+C (j+2*m)

private theorem stride_boundary_parity
    (L H C : Nat → Nat) (d n : Nat)
    (sync : ∀ i, i<=n → H i=L (i+1))
    (parity : ∀ i, i<=n → (C i+L i+H (i+1))%2=(d+i)%2) :
    ∀ j m, j+2*m<=n →
      strideLiftSum C j (m+1)%2=
        (L j+H (j+2*m+1)+(m+1)*(d+j))%2 := by
  intro j m
  induction m with
  | zero =>
      intro hj
      have first := parity j (by omega)
      simp only [strideLiftSum,Nat.mul_zero,Nat.add_zero,
        Nat.zero_add,Nat.zero_mul,Nat.one_mul]
      omega
  | succ m ih =>
      intro hm
      have previous := ih (by omega)
      have next := parity (j+2*(m+1)) (by omega)
      have join := sync (j+2*m+1) (by omega)
      have join_index : j+2*m+1+1=j+2*(m+1) := by omega
      rw [join_index] at join
      have unfold_sum :
          strideLiftSum C j ((m+1)+1)=
            strideLiftSum C j (m+1)+C (j+2*(m+1)) := rfl
      have product :
          ((m+1)+1)*(d+j)=(m+1)*(d+j)+(d+j) := by
        rw [Nat.add_mul,Nat.one_mul]
      change strideLiftSum C j ((m+1)+1)%2=
        (L j+H (j+2*(m+1)+1)+((m+1)+1)*(d+j))%2
      rw [unfold_sum,product]
      omega

/-- The profile is supplied explicitly. The two endpoint terms in the
stride identity are actual scans of the SAME phase-five full row. -/
theorem returning_phase_six_lift_phase_five_carry_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n d : Nat) (hd0 : 1<=d) (hd8 : d<=8)
    (hmargin : r+n<(R 0).length)
    (hprofile : ∀ i, i<=n →
      cell (fullRow k R 6) (8+r+i)=
        (if i%2=0 then d else 9-d)+9*phaseSixCarry k R r i) :
    (∀ i, i<=n →
      phaseFiveHigh k R r i=phaseFiveLow k R r (i+1)) ∧
    (∀ i, i<n →
      phaseFiveLow k R r (i+2)=
        (phaseFiveLow k R r i+d+i+phaseSixCarry k R r i)%2) ∧
    (∀ j m, j+2*m<=n →
      strideLiftSum (phaseSixCarry k R r) j (m+1)%2=
        (phaseFiveLow k R r j+
          phaseFiveHigh k R r (j+2*m+1)+(m+1)*(d+j))%2) := by
  have edge5 : Accept (rightFrameAt 5) (fullRow k R 5) (fullRow k R 6) :=
    existingEighteenEdge k R hk h 5
  have edge6 : Accept (rightFrameAt 6) (fullRow k R 6) (fullRow k R 7) :=
    existingEighteenEdge k R hk h 6
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingEighteenPorts u).1
    have hr := existingEighteenWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  have row : ∀ i, i<=n →
      cell (fullRow k R 6) (8+r+i)=
        (cell (fullRow k R 5) (8+r+i)+phaseFiveLow k R r i)%10+
        (cell (fullRow k R 5) (8+r+i)+phaseFiveHigh k R r (i+1))%10 := by
    intro i hi
    have crop : (rightFrameAt 5).targetLeft.length=0 := rfl
    have result := right_cap_interior_step 5 (8+r+i)
      (fullRow k R 5) (fullRow k R 6) edge5 (by omega)
      (by rw [hlen] <;> omega) (by rw [crop] <;> omega)
      (by rw [crop,Nat.sub_zero,hlen] <;> omega)
    rw [if_neg (show ¬5%2=0 from by decide)] at result
    simpa only [crop,Nat.sub_zero,cell,phaseFiveLow,phaseFiveHigh,
      Nat.add_assoc] using result
  have low_bound : ∀ i, phaseFiveLow k R r i<=1 := by
    intro i
    exact existingEighteenLowBound _ edge5.1 _ _ (low_in_le 5)
  have high_bound : ∀ i, phaseFiveHigh k R r i<=1 := by
    intro i
    exact existingEighteenHighBound _ edge5.1 _ _
      (existingEighteenFrameHigh 5)
  have sync : ∀ i, i<=n →
      phaseFiveHigh k R r i=phaseFiveLow k R r (i+1) := by
    intro i hi
    have ab := existingEighteenCellBound _ edge5.1 (8+r+i)
    have cb : phaseSixCarry k R r i<=1 :=
      existingEighteenLowBound _ edge6.1 _ _ (low_in_le 6)
    have source_index : 8+r+i<(fullRow k R 5).length := by
      rw [hlen 5]
      simpa only [Nat.add_assoc] using
        Nat.add_lt_add_left
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi r) hmargin) 8
    have lo : phaseFiveLow k R r (i+1)=
        (cell (fullRow k R 5) (8+r+i)+phaseFiveLow k R r i)/10 := by
      have result := existingEighteenLowSucc (fullRow k R 5)
        (rightFrameAt 5).lowIn (8+r+i) source_index
      simpa only [phaseFiveLow,Nat.add_assoc] using result
    have rev : phaseFiveHigh k R r i=
        (cell (fullRow k R 5) (8+r+i)+phaseFiveHigh k R r (i+1))/10 := by
      have result := existingEighteenHighSucc (fullRow k R 5)
        (rightFrameAt 5).highIn (8+r+i) source_index
      simpa only [phaseFiveHigh,Nat.add_assoc] using result
    have not_nine : cell (fullRow k R 6) (8+r+i)≠9 := by
      have profile := hprofile i hi
      by_cases even : i%2=0
      · simp only [if_pos even] at profile
        omega
      · simp only [if_neg even] at profile
        omega
    exact (odd_non_nine_exit_sync _ _ _ _ _ _
      ab (low_bound i) (high_bound (i+1)) lo rev (row i hi) not_nine).symm
  have parity : ∀ i, i<=n →
      (phaseSixCarry k R r i+phaseFiveLow k R r i+
        phaseFiveHigh k R r (i+1))%2=(d+i)%2 := by
    intro i hi
    have output := row i hi
    have profile := hprofile i hi
    have local_parity := odd_lift_parity
      (cell (fullRow k R 5) (8+r+i))
      (phaseFiveLow k R r i) (phaseFiveHigh k R r (i+1))
      (if i%2=0 then d else 9-d) (phaseSixCarry k R r i)
      (profile.symm.trans output)
    have alternating := alternating_parity d i (by omega)
    omega
  have two_step : ∀ i, i<n →
      phaseFiveLow k R r (i+2)=
        (phaseFiveLow k R r i+d+i+phaseSixCarry k R r i)%2 := by
    intro i hi
    have equation := parity i (by omega)
    have matching := sync (i+1) (by omega)
    have index : i+1+1=i+2 := by omega
    rw [index] at matching
    have bit := low_bound (i+2)
    omega
  exact ⟨sync,two_step,stride_boundary_parity
    (phaseFiveLow k R r) (phaseFiveHigh k R r)
    (phaseSixCarry k R r) d n sync parity⟩

/-- Equal actual endpoint scan values impose an exact parity restriction.
The equality is an explicit physical premise, not a freely chosen bit. -/
theorem returning_phase_six_equal_endpoint_ports_lift_parity
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n d : Nat) (hd0 : 1<=d) (hd8 : d<=8)
    (hmargin : r+n<(R 0).length)
    (hprofile : ∀ i, i<=n →
      cell (fullRow k R 6) (8+r+i)=
        (if i%2=0 then d else 9-d)+9*phaseSixCarry k R r i)
    (j m : Nat) (hspan : j+2*m<=n)
    (hports :
      lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r+j)=
      highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r+(j+2*m+1))) :
    strideLiftSum (phaseSixCarry k R r) j (m+1)%2=
      ((m+1)*(d+j))%2 := by
  have identity :=
    (returning_phase_six_lift_phase_five_carry_profile
      k R hk h r n d hd0 hd8 hmargin hprofile).2.2 j m hspan
  change phaseFiveLow k R r j=
    phaseFiveHigh k R r (j+2*m+1) at hports
  omega

/-- Attachment to the reviewed exact interval profile. Zero and nine
remain explicit; only the interior regime receives the new carry law. -/
theorem returning_nine_interval_temporal_carry_alternatives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    ∃ d, d<=9 ∧
      (∀ i, i<=n →
        cell (fullRow k R 6) (8+r+i)=
          (if i%2=0 then d else 9-d)+9*phaseSixCarry k R r i) ∧
      (d=0 ∨ d=9 ∨
        (1<=d ∧ d<=8 ∧
          (∀ i, i<=n →
            phaseFiveHigh k R r i=phaseFiveLow k R r (i+1)) ∧
          (∀ i, i<n →
            phaseFiveLow k R r (i+2)=
              (phaseFiveLow k R r i+d+i+phaseSixCarry k R r i)%2) ∧
          (∀ j m, j+2*m<=n →
            strideLiftSum (phaseSixCarry k R r) j (m+1)%2=
              (phaseFiveLow k R r j+
                phaseFiveHigh k R r (j+2*m+1)+(m+1)*(d+j))%2))) := by
  obtain ⟨_outside,d,hd,profile⟩ :=
    returning_phase_eight_eighteen_interval_nine_exact_profile
      k R hk h r n hn hmargin hrun hnine
  have coefficients : ∀ i, i<=n →
      cell (fullRow k R 6) (8+r+i)=
        (if i%2=0 then d else 9-d)+9*phaseSixCarry k R r i := by
    intro i hi
    exact (profile i hi).2.1
  refine ⟨d,hd,coefficients,?_⟩
  by_cases zero : d=0
  · exact Or.inl zero
  · by_cases nine : d=9
    · exact Or.inr (Or.inl nine)
    · have lower : 1<=d := by omega
      have upper : d<=8 := by omega
      exact Or.inr (Or.inr ⟨lower,upper,
        returning_phase_six_lift_phase_five_carry_profile
          k R hk h r n d lower upper hmargin coefficients⟩)

/-- Two distinct complete phase-six rows have the same next two accepted
fixed-bulk rows. This is a finite two-edge witness, not a positive return;
its phase-eight penultimate value eight violates the later returning
suffix constraints. The two displayed phase-seven outside scans are zero. -/
theorem concrete_two_edge_lift_fiber :
    let Q0 := word 6++[0,0,4,5,13,14,0,4]
    let Q1 := word 6++[0,0,4,14,13,14,0,4]
    let Z := word 7++[10,0,4,9,9,9,5,4]
    let T := word 8++[1,8,18,18,18,10,8,10]
    Q0≠Q1 ∧
    Accept (rightFrameAt 6) Q0 Z ∧
    Accept (rightFrameAt 6) Q1 Z ∧
    Accept (rightFrameAt 7) Z T ∧
    lowAt Z (rightFrameAt 7).lowIn 11=0 ∧
    highAt Z (rightFrameAt 7).highIn 14=0 := by
  dsimp only
  unfold Accept bounded
  decide

#print axioms returning_phase_six_lift_phase_five_carry_profile
#print axioms returning_phase_six_equal_endpoint_ports_lift_parity
#print axioms returning_nine_interval_temporal_carry_alternatives
#print axioms concrete_two_edge_lift_fiber
end NeutralNineCap.EightBulkNineIntervalTemporalCarry
