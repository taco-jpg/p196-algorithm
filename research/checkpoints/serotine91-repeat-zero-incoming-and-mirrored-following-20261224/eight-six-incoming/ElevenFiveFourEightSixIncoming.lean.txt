import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming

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

private theorem incoming_a_affine (a delta alpha back lowNext c : Nat)
    (ha : a≤18) (hDelta : delta≤1) (hAlpha : alpha≤1) (hc : c≤8)
    (hBack : back=(a+alpha)/10)
    (hLow : lowNext=(a+delta)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back ∧ back≤1 := by
  by_cases hSmall : a≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    omega
  · by_cases hWrap : a=9
    · omega
    · have hBackOne : back=1 := by omega
      have hLowOne : lowNext=1 := by omega
      omega


private theorem incoming_e_six_profiles (e eps u back lowNext : Nat)
    (hLo : 5≤e) (hHi : e≤16) (hEps : eps≤1)
    (hBack : back=(e+eps)/10) (hLow : lowNext=e/10)
    (hU : u=e%10+8+back) (hCases : u=9 ∨ u=14 ∨ u=17 ∨ u=18) :
    (u=9 ∧ e=10 ∧ back=1 ∧ lowNext=1) ∨
    (u=14 ∧ e=6 ∧ back=0 ∧ lowNext=0) ∨
    (u=14 ∧ e=15 ∧ back=1 ∧ lowNext=1) ∨
    (u=17 ∧ e=9 ∧ back=0 ∧ lowNext=0 ∧ eps=0) ∨
    (u=18 ∧ e=9 ∧ back=1 ∧ lowNext=0 ∧ eps=1) := by
  by_cases hSmall : e≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    have hMod : e%10=e := Nat.mod_eq_of_lt (by omega)
    rw [hMod,hBackZero] at hU
    have hFourteen : u=14 := by rcases hCases with h | h | h | h <;> omega
    have hSix : e=6 := by omega
    exact Or.inr (Or.inl ⟨hFourteen,hSix,hBackZero,hLowZero⟩)
  by_cases hNine : e=9
  · have hLowZero : lowNext=0 := by omega
    have hBackEps : back=eps := by omega
    have hUValue : u=17+eps := by
      rw [hNine,hBackEps] at hU
      omega
    have hEpsCases : eps=0 ∨ eps=1 := by omega
    rcases hEpsCases with hZero | hOne
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega,hNine,by omega,hLowZero,hZero⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by omega,hNine,by omega,hLowZero,hOne⟩)))
  have hTen : 10≤e := by omega
  have hBackOne : back=1 := by omega
  have hLowOne : lowNext=1 := by omega
  have hDiv : e/10=1 := by omega
  have hMod := Nat.mod_add_div e 10
  rw [hDiv] at hMod
  rcases hCases with hU9 | hU14 | hU17 | hU18
  · have hTenE : e=10 := by omega
    exact Or.inl ⟨hU9,hTenE,hBackOne,hLowOne⟩
  · have hFifteenE : e=15 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hU14,hFifteenE,hBackOne,hLowOne⟩))
  · omega
  · omega

private theorem incoming_a_zero_boundary (a delta alpha back lowNext : Nat)
    (ha : a≤18) (hDelta : delta≤1) (hAlpha : alpha≤1)
    (hBack : back=(a+alpha)/10)
    (hLow : lowNext=(a+delta)/10)
    (hBalance : a+back=10*lowNext) :
    a=9*back ∧ lowNext=back ∧ back≤1 ∧
    (a=9 → delta=1 ∧ alpha=1) := by
  have hAffine := incoming_a_affine a delta alpha back lowNext 0
    ha hDelta hAlpha (by decide) hBack hLow (by omega)
  have hA : a=9*back := by omega
  refine ⟨hA,hAffine.2.1,hAffine.2.2,?_⟩
  intro hNine
  have hBackOne : back=1 := by omega
  have hLowOne : lowNext=1 := by omega
  exact ⟨by omega,by omega⟩

private theorem incoming_a_nine_boundary (a delta alpha back lowNext : Nat)
    (ha : a≤18) (hDelta : delta≤1) (hAlpha : alpha≤1)
    (hBack : back=(a+alpha)/10)
    (hLow : lowNext=(a+delta)/10)
    (hBalance : a+back=9+10*lowNext) :
    a=9+9*back ∧ lowNext=back ∧ back≤1 ∧
    (a=9 → delta=0 ∧ alpha=0) := by
  by_cases hSmall : a≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      have hLowZero : lowNext=0 := by omega
      have hBackZero : back=0 := by omega
      have hDeltaZero : delta=0 := by omega
      have hAlphaZero : alpha=0 := by omega
      exact ⟨by omega,by omega,hBackBound,fun _ => ⟨hDeltaZero,hAlphaZero⟩⟩
    · have hTen : 10≤a := by omega
      have hBackOne : back=1 := by omega
      have hLowOne : lowNext=1 := by omega
      have hEighteen : a=18 := by omega
      refine ⟨by omega,by omega,by omega,?_⟩
      intro hImpossible
      omega

theorem physical_eight_six_incoming_following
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
    (hEPrevious : e m=8) (hEPreviousBack : carry e (E-m)=0)
    (hELow : carry e (m+1)=0)
    (hAPrevious : a m=6+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
      FollowingRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))) ∧
    5≤e k ∧ e k≤16 ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 ∧
    ((u k=9 ∧ e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=4+9*carry a (A-k)) ∨
     (u k=14 ∧ e k=6 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        a k=9*carry a (A-k) ∧
        (a k=9 → carry a (A-m)=1 ∧ carry a (A-(k+1))=1)) ∨
     (u k=14 ∧ e k=15 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=9+9*carry a (A-k) ∧
        (a k=9 → carry a (A-m)=0 ∧ carry a (A-(k+1))=0)) ∨
     (u k=17 ∧ e k=9 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=0 ∧ a k=3+9*carry a (A-k)) ∨
     (u k=18 ∧ e k=9 ∧ carry e (E-k)=1 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=1 ∧ a k=3+9*carry a (A-k))) := by
  let k := m+1
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hFollowing := actual_reflected_one_zero_following_rows
    u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
  have hUCases : u k=9 ∨ u k=14 ∨ u k=17 ∨ u k=18 := by
    have hRows := hFollowing.2.2.2
    rcases hRows with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  refine ⟨hFollowing,?_⟩
  clear hFollowing
  have hADelta : carry a (A-m)≤1 :=
    carry_bounded a A ha.2.2.1 (A-m) (Nat.sub_le A m)
  have hABounded : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hAOutput : output a k≤9 := output_bounded a k
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious] at hAGrowth
  have hAIdentity :
      e k+carry a (A-m)=output a k+6+carry a (A-k) := by omega
  have hELower : 5≤e k := by omega
  have hEUpper : e k≤16 := by omega
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUIdentity : u k=output e k+8+carry e (E-k) := by omega
  have hELowAt : carry e k=0 := hELow
  change u k=(e k+carry e k)%10+8+carry e (E-k) at hUIdentity
  rw [hELowAt,Nat.add_zero] at hUIdentity
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hELowNext : carry e (k+1)=e k/10 := by
    change (e k+carry e k)/10=e k/10
    rw [hELowAt,Nat.add_zero]
  have hECases := incoming_e_six_profiles (e k) (carry e (E-(k+1))) (u k)
    (carry e (E-k)) (carry e (k+1))
    hELower hEUpper hEInner hEBack hELowNext hUIdentity hUCases
  have hALowAt : carry a k=carry a (A-m) := hALow
  have hAColumn := column_equation a k
  rw [hALowAt] at hAColumn
  have hABalance :
      e k+10*carry a (k+1)=a k+6+carry a (A-k) := by omega
  have hABack := back_equation a A k ha hkA
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hALowRecurrence :
      carry a (k+1)=(a k+carry a (A-m))/10 := by
    change (a k+carry a k)/10=(a k+carry a (A-m))/10
    rw [hALowAt]
  have hAProfile : ∀ c : Nat, c≤8 → e k=c+6 →
      a k=c+9*carry a (A-k) ∧
      carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 := by
    intro c hc hE
    have hBalance : a k+carry a (A-k)=c+10*carry a (k+1) := by omega
    exact incoming_a_affine (a k) (carry a (A-m)) (carry a (A-(k+1)))
      (carry a (A-k)) (carry a (k+1)) c
      (ha.2.2.1 k hkA) hADelta hAInner hc hABack hALowRecurrence hBalance
  refine ⟨hELower,hEUpper,?_⟩
  rcases hECases with
    ⟨hU,hE,hBack,hNext⟩ | ⟨hU,hE,hBack,hNext⟩ |
    ⟨hU,hE,hBack,hNext⟩ | ⟨hU,hE,hBack,hNext,hInner⟩ |
    ⟨hU,hE,hBack,hNext,hInner⟩
  · have hA := hAProfile 4 (by decide) (by omega)
    exact ⟨hA.2.1,hA.2.2,Or.inl ⟨hU,hE,hBack,hNext,hA.1⟩⟩
  · have hBalance : a k+carry a (A-k)=10*carry a (k+1) := by omega
    have hA := incoming_a_zero_boundary
      (a k) (carry a (A-m)) (carry a (A-(k+1)))
      (carry a (A-k)) (carry a (k+1))
      (ha.2.2.1 k hkA) hADelta hAInner hABack hALowRecurrence hBalance
    exact ⟨hA.2.1,hA.2.2.1,
      Or.inr (Or.inl ⟨hU,hE,hBack,hNext,hA.1,hA.2.2.2⟩)⟩
  · have hBalance : a k+carry a (A-k)=9+10*carry a (k+1) := by omega
    have hA := incoming_a_nine_boundary
      (a k) (carry a (A-m)) (carry a (A-(k+1)))
      (carry a (A-k)) (carry a (k+1))
      (ha.2.2.1 k hkA) hADelta hAInner hABack hALowRecurrence hBalance
    exact ⟨hA.2.1,hA.2.2.1,
      Or.inr (Or.inr (Or.inl ⟨hU,hE,hBack,hNext,hA.1,hA.2.2.2⟩))⟩
  · have hA := hAProfile 3 (by decide) (by omega)
    exact ⟨hA.2.1,hA.2.2,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hU,hE,hBack,hNext,hInner,hA.1⟩)))⟩
  · have hA := hAProfile 3 (by decide) (by omega)
    exact ⟨hA.2.1,hA.2.2,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hU,hE,hBack,hNext,hInner,hA.1⟩)))⟩

end P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming
