import P196.Foundations.LychrelDigitSums

namespace P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def AfterFourOutgoingProfile (u : Nat → Nat) (L z : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(z+1))
  let theta := carry T (L-(z+1))
  let phi := carry R (L-(z+1))
  (u z=4 ∨ u z=7 ∨ u z=8) ∧ carry u (z+1)=0 ∧
  ((u z=4 ∧ T z=9 ∧ R z=9 ∧ Q z=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T (z+1)=0 ∧ carry R (z+1)=0) ∨
   (u z=7 ∧ T z=14 ∧ R z=9 ∧ Q z=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=0) ∨
   (u z=7 ∧ T z=15 ∧ R z=10 ∧ Q z=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=7 ∧ T z=15 ∧ R z=10 ∧ Q z=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=7 ∧ T z=15 ∧ R z=11 ∧ Q z=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=8 ∧ T z=16 ∧ R z=12 ∧ Q z=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=8 ∧ T z=17 ∧ R z=14 ∧ Q z=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1))

def AfterFourEProfile (e u : Nat → Nat) (E z : Nat) : Prop :=
  (u z=4 → e z=9 ∧ carry e (E-z)=0 ∧ carry e (E-(z+1))=0 ∧ carry e (z+1)=1) ∧
  (u z=7 → (e z=2 ∧ carry e (E-z)=0 ∧ carry e (z+1)=0) ∨
    (e z=11 ∧ carry e (E-z)=1 ∧ carry e (z+1)=1)) ∧
  (u z=8 → (e z=3 ∧ carry e (E-z)=0 ∧ carry e (z+1)=0) ∨
    (e z=12 ∧ carry e (E-z)=1 ∧ carry e (z+1)=1))

private theorem even_width_outgoing_impossible
    (u : Nat → Nat) (L z : Nat)
    (hWidth : L=2*(z+1))
    (hOut : AfterFourOutgoingProfile u L z) : False := by
  have hIndex : L-(z+1)=z+1 := by omega
  obtain ⟨_hcover,hUL,hCases⟩ := hOut
  rcases hCases with h | h | h | h | h | h | h
  all_goals
    obtain ⟨_hu,_ht,_hr,_hq,hEta,hTheta,hPhi,hTL,hRL⟩ := h
    simp only [hIndex] at hEta hTheta hPhi
    omega

private theorem even_e_center_value
    (e u : Nat → Nat) (E L z : Nat)
    (he : Admissible E e) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hWidth : E=2*(z+1)) (hLow : carry e z=1) :
    u (z+1)=2*((e z+(e z+1)/10)%10) := by
  have hwE : z+1<E := by omega
  have hwL : z+1<L := by omega
  have hRefIndex : E-1-(z+1)=z := by omega
  have hMirror : e (z+1)=e z := by
    simpa only [hRefIndex] using he.2.2.2.1 (z+1) hwE
  have hLowNext : carry e (z+1)=(e z+1)/10 := by
    change (e z+carry e z)/10=(e z+1)/10
    rw [hLow]
  have hCenter0 := even_center_overflow e (z+1)
    (by simpa only [hWidth] using heg)
  have hCenter : nextColumns e E (z+1)=2*extended e E (z+1) := by
    simpa only [← hWidth] using hCenter0
  have hExt : extended e E (z+1)=(e z+(e z+1)/10)%10 := by
    simp only [extended,if_pos hwE,output,hMirror,hLowNext]
  rw [heu (z+1) hwL,hExt] at hCenter
  exact hCenter

private theorem odd_width_after_four_impossible
    (e u : Nat → Nat) (E L z : Nat)
    (he : Admissible E e) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hWidth : E=2*(z+1)) (hLow : carry e z=1)
    (hOut : AfterFourOutgoingProfile u L z)
    (hEP : AfterFourEProfile e u E z) : False := by
  let T := nextColumns u L
  have hCenter := even_e_center_value e u E L z he hEL heg heu hWidth hLow
  have hC4 : u z=4 → u (z+1)=0 := by
    intro h4
    have he9 := (hEP.1 h4).1
    simpa only [he9] using hCenter
  have hC7 : u z=7 → u (z+1)=4 := by
    intro h7
    rcases hEP.2.1 h7 with h2 | h11
    · simpa only [h2.1] using hCenter
    · simpa only [h11.1] using hCenter
  have hC8 : u z=8 → u (z+1)=6 := by
    intro h8
    rcases hEP.2.2 h8 with h3 | h12
    · simpa only [h3.1] using hCenter
    · simpa only [h12.1] using hCenter
  obtain ⟨hCover,hUL,hCases⟩ := hOut
  have hUBound : u (z+1)≤6 := by
    rcases hCover with h4 | h7 | h8
    · simpa only [hC4 h4] using (by decide : (0 : Nat)≤6)
    · simpa only [hC7 h7] using (by decide : (4 : Nat)≤6)
    · simpa only [hC8 h8] using (by decide : (6 : Nat)≤6)
  have hLWidth : L=2*(z+1)+1 := by omega
  have hIndex : L-(z+1)=(z+1)+1 := by omega
  have hEta0 : carry u (L-(z+1))=0 := by
    rw [hIndex]
    change (u (z+1)+carry u (z+1))/10=0
    rw [hUL]
    omega
  have hTCenter : T (z+1)=2*((u (z+1)+carry u (z+1))%10) := by
    have h := odd_center_no_overflow u (z+1)
      (by simpa only [hLWidth] using hU0)
    simpa only [← hLWidth,T] using h
  have hBad7 : u z=7 → carry T (z+1)=1 →
      carry T (L-(z+1))=1 → False := by
    intro h7 hTL hTheta
    have hTC : T (z+1)=8 := by
      simpa only [hC7 h7,hUL] using hTCenter
    have hTheta0 : carry T (L-(z+1))=0 := by
      rw [hIndex]
      change (T (z+1)+carry T (z+1))/10=0
      simp only [hTC,hTL]
    exact (by decide : (0 : Nat)≠1) (hTheta0.symm.trans hTheta)
  have hBad8 : u z=8 → carry T (z+1)=1 →
      carry T (L-(z+1))=0 → False := by
    intro h8 hTL hTheta
    have hTC : T (z+1)=12 := by
      simpa only [hC8 h8,hUL] using hTCenter
    have hTheta1 : carry T (L-(z+1))=1 := by
      rw [hIndex]
      change (T (z+1)+carry T (z+1))/10=1
      simp only [hTC,hTL]
    exact (by decide : (1 : Nat)≠0) (hTheta1.symm.trans hTheta)
  rcases hCases with h | h | h | h | h | h | h
  · obtain ⟨_hu,_ht,_hr,_hq,hEta,_hTheta,_hPhi,_hTL,_hRL⟩ := h
    omega
  · obtain ⟨h7,_ht,_hr,_hq,_hEta,hTheta,_hPhi,hTL,_hRL⟩ := h
    exact hBad7 h7 hTL hTheta
  · obtain ⟨_hu,_ht,_hr,_hq,hEta,_hTheta,_hPhi,_hTL,_hRL⟩ := h
    omega
  · obtain ⟨_hu,_ht,_hr,_hq,hEta,_hTheta,_hPhi,_hTL,_hRL⟩ := h
    omega
  · obtain ⟨_hu,_ht,_hr,_hq,hEta,_hTheta,_hPhi,_hTL,_hRL⟩ := h
    omega
  · obtain ⟨h8,_ht,_hr,_hq,_hEta,hTheta,_hPhi,hTL,_hRL⟩ := h
    exact hBad8 h8 hTL hTheta
  · obtain ⟨_hu,_ht,_hr,_hq,hEta,_hTheta,_hPhi,_hTL,_hRL⟩ := h
    omega

theorem exact_after_four_profiles_force_center_gap
    (e u : Nat → Nat) (A E L j : Nat)
    (he : Admissible E e) (hAE : E=A+1) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ q, q<L → nextColumns e E q=u q)
    (hU0 : carry u L=0)
    (hLow : carry e (j+1)=1)
    (hOut : AfterFourOutgoingProfile u L (j+1))
    (hEP : AfterFourEProfile e u E (j+1))
    (hHalf : j<A/2) :
    j+1<A/2 := by
  by_cases hGap : j+1<A/2
  · exact hGap
  have hCenter : j+1=A/2 := by omega
  have hParity : A=2*(j+1) ∨ A=2*(j+1)+1 := by omega
  rcases hParity with hEven | hOdd
  · exact False.elim (even_width_outgoing_impossible u L (j+1)
      (by omega) hOut)
  · exact False.elim (odd_width_after_four_impossible e u E L (j+1)
      he hEL heg heu hU0 (by omega) hLow hOut hEP)

#print axioms exact_after_four_profiles_force_center_gap

end P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore
