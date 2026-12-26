import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming

/-! Continue the actual E=17/A=9 wrap with its retained inner A carry.
The full actual U/T/R inlet is reused. Both U=9/E=1/A=11 and
U=14/E=6/A=16 alternatives and their distinct next low carries survive. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem incoming_e_small (e eps u back lowNext : Nat)
    (hHi : e≤9) (hEps : eps≤1)
    (hBack : back=(e+eps)/10) (hLow : lowNext=(e+1)/10)
    (hU : u=(e+1)%10+7+back)
    (hCases : u=9 ∨ u=14 ∨ u=17 ∨ u=18) :
    (u=9 ∧ e=1 ∧ back=0 ∧ lowNext=0) ∨
    (u=14 ∧ e=6 ∧ back=0 ∧ lowNext=0) := by
  by_cases hNine : e=9
  · have hBackBound : back≤1 := by omega
    rw [hNine] at hU
    rcases hCases with h | h | h | h <;> omega
  have hBackZero : back=0 := by omega
  have hLowZero : lowNext=0 := by omega
  have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
  rw [hMod,hBackZero] at hU
  rcases hCases with h | h | h | h
  · exact Or.inl ⟨h,by omega,hBackZero,hLowZero⟩
  · exact Or.inr ⟨h,by omega,hBackZero,hLowZero⟩
  · omega
  · omega

private theorem following_nine_or_fourteen
    (x t r q eta theta phi : Nat)
    (hRows : ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows x t r q eta theta phi)
    (hCases : x=9 ∨ x=14) :
    t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1 := by
  unfold ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows at hRows
  rcases hRows with h | h | h | h | h <;>
    rcases hCases with hX | hX <;> omega

theorem physical_seventeen_nine_incoming
    (a e u : Nat → Nat) (A E L m : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : m+1<A)
    (hEPrevious : e m=17) (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=9) (hAPreviousBack : carry a (A-m)=1)
    (hABack : carry a (A-(m+1))=1) (hALow : carry a (m+1)=0)
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    T k=9 ∧ R k=9 ∧ Q k=0 ∧
    carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
    carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
    carry a (A-k)=1 ∧ carry a (k+1)=1 ∧
    ((u k=9 ∧ e k=1 ∧ a k=11 ∧ carry u (k+1)=0) ∨
     (u k=14 ∧ e k=6 ∧ a k=16 ∧ carry u (k+1)=1)) := by
  let k := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hABackAt : carry a (A-k)=1 := hABack
  have hALowAt : carry a k=0 := hALow
  have hELowAt : carry e k=1 := hELow
  have hFollowing :=
    ElevenFiveFourFiveRepeatZeroIncoming.actual_reflected_one_zero_following_rows
      u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
  have hUCases : u k=9 ∨ u k=14 ∨ u k=17 ∨ u k=18 := by
    have hRows := hFollowing.2.2.2
    rcases hRows with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious,hAPreviousBack,hABackAt] at hAGrowth
  have hAIdentity : e k=output a k := by omega
  have hAOutput : output a k≤9 := output_bounded a k
  have hEUpper : e k≤9 := by omega
  have hAMod : e k=a k%10 := by
    change e k=(a k+carry a k)%10 at hAIdentity
    simpa only [hALowAt,Nat.add_zero] using hAIdentity
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUIdentity : u k=output e k+7+carry e (E-k) := by omega
  change u k=(e k+carry e k)%10+7+carry e (E-k) at hUIdentity
  rw [hELowAt] at hUIdentity
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hELowNext : carry e (k+1)=(e k+1)/10 := by
    change (e k+carry e k)/10=(e k+1)/10
    rw [hELowAt]
  have hECases := incoming_e_small (e k) (carry e (E-(k+1))) (u k)
    (carry e (E-k)) (carry e (k+1))
    hEUpper hEInner hEBack hELowNext hUIdentity hUCases
  have hURestricted : u k=9 ∨ u k=14 := by
    rcases hECases with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hNarrow := following_nine_or_fourteen
    (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
    hFollowing.2.2.2 hURestricted
  obtain ⟨hT,hR,hQ,hUInner,hTInner,hRInner⟩ := hNarrow
  have hTLowAt : carry T k=0 := hTL
  have hRLowAt : carry R k=1 := hRL
  have hTNext : carry T (k+1)=0 := by
    change (T k+carry T k)/10=0
    rw [hT,hTLowAt]
  have hRNext : carry R (k+1)=1 := by
    change (R k+carry R k)/10=1
    rw [hR,hRLowAt]
  have hABackEquation := back_equation a A k ha hkA
  rw [hABackAt] at hABackEquation
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hAUpper : a k≤18 := ha.2.2.1 k hkA
  have hALower : 9≤a k := by omega
  have hANotNine : a k≠9 := by
    intro hNine
    rw [hNine] at hAMod
    rcases hECases with h | h <;> omega
  have hADiv : a k/10=1 := by omega
  have hMod := Nat.mod_add_div (a k) 10
  rw [hADiv] at hMod
  have hAValue : a k=e k+10 := by omega
  have hANext : carry a (k+1)=1 := by
    change (a k+carry a k)/10=1
    simpa only [hALowAt,Nat.add_zero] using hADiv
  have hULowAt : carry u k=0 := hUL
  change T k=9 ∧ R k=9 ∧ Q k=0 ∧ _
  refine ⟨hT,hR,hQ,hUInner,hTInner,hRInner,hTNext,hRNext,?_⟩
  rcases hECases with ⟨hU,hE,hBack,hNext⟩ | ⟨hU,hE,hBack,hNext⟩
  · have hUNext : carry u (k+1)=0 := by
      change (u k+carry u k)/10=0
      rw [hU,hULowAt]
    have hAEleven : a k=11 := by omega
    exact ⟨hBack,hNext,hABackAt,hANext,Or.inl ⟨hU,hE,hAEleven,hUNext⟩⟩
  · have hUNext : carry u (k+1)=1 := by
      change (u k+carry u k)/10=1
      rw [hU,hULowAt]
    have hASixteen : a k=16 := by omega
    exact ⟨hBack,hNext,hABackAt,hANext,Or.inr ⟨hU,hE,hASixteen,hUNext⟩⟩

end P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming

#print axioms P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming.physical_seventeen_nine_incoming
