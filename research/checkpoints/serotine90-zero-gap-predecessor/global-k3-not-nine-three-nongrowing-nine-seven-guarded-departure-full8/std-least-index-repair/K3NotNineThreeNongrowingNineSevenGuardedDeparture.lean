import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-!
SOURCE_ONLY_UNCOMPILED. Original8 and the whole selected global parent remain
literal. This is the SAME G1-nine / U1-seven family, distinct from U1-four.
The physical t-7 predecessor is retained through both matched offset calls.
A G departure at column2 is separate from the later guarded departure:
the latter reuses the complete earlier private proof with only 3<=j changed
to 2<=j. Its q>j inlet still supplies q>=3 for the reflected-zero proof.
No new induction, finite enumeration, native execution, ancestor replay,
caller guard, caller room, or global exclusion is claimed. The source-only
guarded-departure donor remains immutable and its Root peer is pending
at this source construction. All current/following reflected bits are distinct.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDeparture
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem reflected_eq (q : Nat → Nat) (L k : Nat)
    (hq : Admissible L q) (hk : k<L) :
    backCarry q L k=(q k+backCarry q L (k+1))/10 := by
  have h := (folded_carry_transition q L k hk hq.2.2.2.1).2
  have hi : L-1-k=L-(k+1) := by omega
  simpa only [backCarry,hi] using h

private theorem nongrowing_eq (q : Nat → Nat) (L k : Nat)
    (hq : Admissible L q) (hk : k<L) (hNG : carry q L=0) :
    nextColumns q L k=(q k+carry q k)%10+
      (q k+backCarry q L (k+1))%10 := by
  have h := folded_emission_no_overflow q L k hk hq.2.2.2.1 hNG
  have hi : L-1-k=L-(k+1) := by omega
  simpa only [backCarry,hi] using h

private theorem scalar_nine_bit (b : Nat) (hb : b≤1) :
    (9+b)/10=b := by
  omega

private theorem scalar_low_small (x : Nat) (hx : x≤9) :
    (x+0)/10=0 := by
  omega

private theorem scalar_small_image (x b : Nat)
    (hx : x≤2) (hb : b≤1) :
    (x+0)%10+(x+b)%10≤5 := by
  omega

private theorem scalar_outer_eleven (x : Nat)
    (he : x+10=12) : x=2 := by
  omega

private theorem scalar_second_nine (x b : Nat)
    (he : x+20=21+b) : x=1+b := by
  omega

private theorem scalar_later_nine (x b : Nat)
    (he : x+10*(1+b)=19+b) : x+9*b=9 := by
  omega

private theorem scalar_guard_nine_first (b t : Nat)
    (hb : b≤1) (hg : DoubleLowGuard 9 b t) : b=1 := by
  have h := (double_guard_nine b t).mp hg
  omega

private theorem scalar_guard_nine_second (b : Nat)
    (hb : b≤1) (hg : DoubleLowGuard 9 1 b) : b=1 := by
  have h := (double_guard_nine 1 b).mp hg
  omega

private theorem scalar_departure_zero (x b : Nat)
    (hb : b≤1) (hBack : 0=(x+b)/10) (hNot : x≠9) :
    x≤8 ∧ (x+1)/10=0 := by
  omega

private theorem scalar_departure_one (x b : Nat)
    (hx : x≤18) (hb : b≤1) (hBack : 1=(x+b)/10) (hNot : x≠9) :
    10≤x ∧ (x+1)/10=1 := by
  omega

private theorem scalar_reflected_one_lower (x b : Nat)
    (hb : b≤1) (hBack : 1=(x+b)/10) : 9≤x := by
  omega

private theorem scalar_zero_departure_values (g e v b : Nat)
    (he : e=g+10) (hBound : e≤18) (hb : b≤1)
    (hV : 9≤v) (hMap : v=(e+0)%10+(e+b)%10) (hNot : e≠18) :
    (g=4 ∨ g=5 ∨ g=6 ∨ g=7) ∧ v+20=2*e+b := by
  omega

private theorem scalar_one_departure_values (g e : Nat)
    (hg : 10≤g) (hBound : g≤18) (he : e+9=g)
    (hThree : e≠3) (hEight : e≠8) :
    g=10 ∨ g=11 ∨ g=13 ∨ g=14 ∨ g=15 ∨ g=16 ∨ g=18 := by
  omega

private theorem zero_carries_of_small_prefix (q : Nat → Nat) (n : Nat)
    (hSmall : ∀ k, k<n → q k≤9) :
    ∀ k, k≤n → carry q k=0 := by
  have hTrace := forward_trace_unique q (fun _ => 0) n rfl
    (by
      intro k hk
      exact (scalar_low_small (q k) (hSmall k hk)).symm)
  intro k hk
  exact (hTrace k hk).symm

private theorem growing_nine_prefix (G E : Nat → Nat) (W q : Nat)
    (hG : Admissible W G) (hq : 2≤q) (hqW : q<W)
    (hGrow : carry G W=1)
    (hMap : ∀ k, k<W+1 → nextColumns G W k=E k)
    (hHead : G 0=11) (hBefore : ∀ k, 1≤k → k<q → G k=9) :
    (∀ k, 1≤k → k≤q →
      carry G k=1 ∧ backCarry G W k=backCarry G W 1) ∧
    E 0=2 ∧ E 1=1+backCarry G W 1 ∧
    (∀ k, 2≤k → k<q → E k+9*backCarry G W 1=9) := by
  have hLowOne : carry G 1=1 := by
    change (G 0+0)/10=1
    rw [hHead]
    rfl
  have hPorts : ∀ k, 1≤k → k≤q →
      carry G k=1 ∧ backCarry G W k=backCarry G W 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkq
      by_cases hOne : k=1
      · subst k
        exact ⟨hLowOne,rfl⟩
      · have hPrev := ih (k-1) (by omega) (by omega) (by omega)
        have hNine := hBefore (k-1) (by omega) (by omega)
        have hIndex : k-1+1=k := by omega
        have hLow : carry G ((k-1)+1)=1 := by
          change (G (k-1)+carry G (k-1))/10=1
          rw [hNine,hPrev.1]
          rfl
        have hBack := reflected_eq G W (k-1) hG (by omega)
        rw [hNine,hIndex,scalar_nine_bit (backCarry G W k)
          (backCarry_bounded G W k hG.2.2.1)] at hBack
        exact ⟨by simpa only [hIndex] using hLow,hBack.symm.trans hPrev.2⟩
  have hOuter := next_column_overflow_outer G W hG.1 hGrow
  rw [hMap 0 (by omega),hLowOne,hHead] at hOuter
  have hE0 : E 0=2 := scalar_outer_eleven (E 0) hOuter
  have hBackZero : backCarry G W 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hOne := growing_balance G W 1 hG (by decide) (by omega) hGrow
  rw [hMap 1 (by omega),hBefore 1 (by decide) hq,
    hHead,hLowOne,(hPorts 2 (by decide) hq).1] at hOne
  simp only [Nat.sub_self,hBackZero] at hOne
  have hE1 : E 1=1+backCarry G W 1 := scalar_second_nine (E 1)
    (backCarry G W 1) hOne
  refine ⟨hPorts,hE0,hE1,?_⟩
  intro k hk hkq
  have hPrevIndex : 1≤k-1 := by omega
  have hBalance := growing_balance G W k hG (by omega) (by omega) hGrow
  rw [hMap k (by omega),hBefore k (by omega) hkq,
    hBefore (k-1) hPrevIndex (by omega),
    (hPorts k (by omega) (by omega)).1,
    (hPorts (k+1) (by omega) (by omega)).1,
    (hPorts k (by omega) (by omega)).2,
    (hPorts (k-1) hPrevIndex (by omega)).2] at hBalance
  exact scalar_later_nine (E k) (backCarry G W 1) hBalance

private theorem zero_reflection_prefix (E V : Nat → Nat) (W q : Nat)
    (hE : Admissible (W+1) E) (hV : Admissible (W+1) V)
    (hNG : carry E (W+1)=0)
    (hq : 3≤q) (hqW : q<W)
    (hMap : ∀ k, k<W+1 → nextColumns E (W+1) k=V k)
    (hSmall : ∀ k, k<q → E k≤9)
    (hHead : E 0=2) (hFirst : E 1=1)
    (hNines : ∀ k, 2≤k → k<q → E k=9)
    (hGuard : ∀ k, k<W+1 →
      DoubleLowGuard (E k)
        (carry E k+backCarry E (W+1) (k+1))
        (carry V k+backCarry V (W+1) (k+1))) :
    carry E q=0 ∧ carry V q=0 ∧
    backCarry E (W+1) q=1 ∧ backCarry V (W+1) q=1 := by
  have hELow := zero_carries_of_small_prefix E q hSmall
  have hNextE : ∀ k, 2≤k → k<q → backCarry E (W+1) (k+1)=1 := by
    intro k hk hkq
    have hg := hGuard k (by omega)
    rw [hNines k hk hkq,hELow k (by omega),Nat.zero_add] at hg
    exact scalar_guard_nine_first (backCarry E (W+1) (k+1))
      (carry V k+backCarry V (W+1) (k+1))
      (backCarry_bounded E (W+1) (k+1) hE.2.2.1) hg
  have hVSmall : ∀ k, k<q → V k≤9 := by
    intro k hkq
    have hm := nongrowing_eq E (W+1) k hE (by omega) hNG
    rw [hMap k (by omega),hELow k (by omega)] at hm
    by_cases hZero : k=0
    · subst k
      rw [hHead] at hm
      have hb := scalar_small_image 2 (backCarry E (W+1) (0+1))
        (by decide) (backCarry_bounded E (W+1) (0+1) hE.2.2.1)
      omega
    · by_cases hOne : k=1
      · subst k
        rw [hFirst] at hm
        have hb := scalar_small_image 1 (backCarry E (W+1) (1+1))
          (by decide) (backCarry_bounded E (W+1) (1+1) hE.2.2.1)
        omega
      · rw [hNines k (by omega) hkq,hNextE k (by omega) hkq] at hm
        have hv : V k=9 := by simpa using hm
        exact hv.le
  have hVLow := zero_carries_of_small_prefix V q hVSmall
  have hPred : q-1+1=q := by omega
  have hEQ : backCarry E (W+1) q=1 := by
    simpa only [hPred] using hNextE (q-1) (by omega) (by omega)
  have hg := hGuard (q-1) (by omega)
  rw [hNines (q-1) (by omega) (by omega),
    hELow (q-1) (by omega),hVLow (q-1) (by omega),
    hPred,hEQ,Nat.zero_add] at hg
  have hVBound : backCarry V (W+1) q≤1 :=
    backCarry_bounded V (W+1) q hV.2.2.1
  exact ⟨hELow q (Nat.le_refl q),hVLow q (Nat.le_refl q),hEQ,
    scalar_guard_nine_second (backCarry V (W+1) q) hVBound hg⟩

private theorem low_image_prefix (E V : Nat → Nat) (W q : Nat)
    (hE : Admissible (W+1) E) (hNG : carry E (W+1)=0)
    (hqW : q<W)
    (hMap : ∀ k, k<W+1 → nextColumns E (W+1) k=V k)
    (hSmall : ∀ k, k<q → E k≤2) :
    carry E q=0 ∧ carry V q=0 := by
  have hELow := zero_carries_of_small_prefix E q (by intro k hk; have := hSmall k hk; omega)
  have hVSmall : ∀ k, k<q → V k≤9 := by
    intro k hk
    have hm := nongrowing_eq E (W+1) k hE (by omega) hNG
    rw [hMap k (by omega),hELow k (by omega)] at hm
    have hb := scalar_small_image (E k) (backCarry E (W+1) (k+1))
      (hSmall k hk) (backCarry_bounded E (W+1) (k+1) hE.2.2.1)
    omega
  exact ⟨hELow q (Nat.le_refl q),
    zero_carries_of_small_prefix V q hVSmall q (Nat.le_refl q)⟩

private theorem first_guarded_departure (G E V : Nat → Nat) (W j : Nat)
    (hG : Admissible W G) (hE : Admissible (W+1) E)
    (hV : Admissible (W+1) V)
    (hGrow : carry G W=1) (hENG : carry E (W+1)=0)
    (hGE : ∀ k, k<W+1 → nextColumns G W k=E k)
    (hEV : ∀ k, k<W+1 → nextColumns E (W+1) k=V k)
    (hHead : G 0=11) (hj : 2≤j) (hjW : j<W)
    (hBeforeJ : ∀ k, 1≤k → k≤j → G k=9)
    (hHigh : ∃ k, k<W+1 ∧ 10≤E k)
    (hGuard : ∀ k, k<W+1 →
      DoubleLowGuard (E k)
        (carry E k+backCarry E (W+1) (k+1))
        (carry V k+backCarry V (W+1) (k+1)))
    (hExcluded : ∀ k, k<W+1 → E k≠3 ∧ E k≠8 ∧ E k≠18) :
    ∃ q, j<q ∧ 2*q+1≤W ∧ G q≠9 ∧
      (∀ k, 1≤k → k<q → G k=9) ∧ carry G q=1 ∧
      ((backCarry G W q=0 ∧
        (G q=4 ∨ G q=5 ∨ G q=6 ∨ G q=7) ∧
        E 1=1 ∧ (∀ k, 2≤k → k<q → E k=9) ∧ E q=G q+10 ∧
        carry G (q+1)=0 ∧ carry E q=0 ∧ carry V q=0 ∧
        backCarry E (W+1) q=1 ∧ backCarry V (W+1) q=1 ∧
        V q+20=2*E q+backCarry E (W+1) (q+1)) ∨
       (backCarry G W q=1 ∧
        (G q=10 ∨ G q=11 ∨ G q=13 ∨ G q=14 ∨
          G q=15 ∨ G q=16 ∨ G q=18) ∧
        E 1=2 ∧ (∀ k, 2≤k → k<q → E k=0) ∧ E q+9=G q ∧
        carry G (q+1)=1 ∧ carry E q=0 ∧ carry V q=0)) := by
  classical
  have hLast : G (W-1)=11 := by
    have hs := hG.2.2.2.1 0 hG.1
    simpa only [Nat.sub_zero,hHead] using hs.symm
  have hExists : ∃ q, 1≤q ∧ q<W ∧ G q≠9 :=
    ⟨W-1,by omega,by omega,by omega⟩
  have hLeast : ∀ b, (1 ≤ b ∧ b < W ∧ G b ≠ 9) →
      ∃ q, (1 ≤ q ∧ q < W ∧ G q ≠ 9) ∧
        ∀ k, k < q → ¬ (1 ≤ k ∧ k < W ∧ G k ≠ 9) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases hEarlier : ∃ k, k < b ∧ (1 ≤ k ∧ k < W ∧ G k ≠ 9)
      · obtain ⟨k, hkb, hk⟩ := hEarlier
        exact ih k hkb hk
      · refine ⟨b, hb, ?_⟩
        intro k hkb hk
        exact hEarlier ⟨k, hkb, hk⟩
  obtain ⟨b, hb⟩ := hExists
  obtain ⟨q, hq, hMinimal⟩ := hLeast b hb
  have hBefore : ∀ k, 1 ≤ k → k < q → G k = 9 := by
    intro k hk hkq
    apply Classical.byContradiction
    intro hNot
    exact hMinimal k hkq ⟨hk, by omega, hNot⟩
  have hjq : j<q := by
    by_contra hBad
    have hn := hBeforeJ q hq.1 (by omega)
    exact hq.2.2 hn
  obtain ⟨hPorts,hE0,hE1,hEPrefix⟩ :=
    growing_nine_prefix G E W q hG (by omega) hq.2.1 hGrow hGE hHead hBefore
  have hBit : backCarry G W 1≤1 := backCarry_bounded G W 1 hG.2.2.1
  have hSmall : ∀ k, k<q → E k≤9 := by
    intro k hk
    by_cases hZero : k=0
    · subst k
      rw [hE0]
      decide
    · by_cases hOne : k=1
      · subst k
        rw [hE1]
        omega
      · have he := hEPrefix k (by omega) hk
        omega
  have hHalf : 2*q≤W := by
    by_contra hBad
    obtain ⟨k,hk,hHighK⟩ := hHigh
    by_cases hkq : k<q
    · have hLow := hSmall k hkq
      omega
    · have hm : (W+1)-1-k<q := by omega
      have hLow := hSmall ((W+1)-1-k) hm
      have hs := hE.2.2.2.1 k hk
      omega
  have hRoom : 2*q+1≤W := by
    by_contra hBad
    have hEqual : 2*q=W := by omega
    have hm : 1≤W-1-q ∧ W-1-q<q := by omega
    have hNine := hBefore (W-1-q) hm.1 hm.2
    have hs := hG.2.2.2.1 q hq.2.1
    exact hq.2.2 (hs.trans hNine)
  have hBalance := growing_balance G W q hG (by omega) hq.2.1 hGrow
  rw [hGE q (by omega),hBefore (q-1) (by omega) (by omega),
    (hPorts q (by omega) (by omega)).1,
    (hPorts q (by omega) (by omega)).2,
    (hPorts (q-1) (by omega) (by omega)).2] at hBalance
  have hLow : carry G (q+1)=(G q+1)/10 := by
    change (G q+carry G q)/10=(G q+1)/10
    rw [(hPorts q (by omega) (by omega)).1]
  have hRef := reflected_eq G W q hG hq.2.1
  rw [(hPorts q (by omega) (by omega)).2] at hRef
  have hCases : backCarry G W 1=0 ∨ backCarry G W 1=1 := by omega
  refine ⟨q,hjq,hRoom,hq.2.2,hBefore,(hPorts q (by omega) (by omega)).1,?_⟩
  rcases hCases with hZero | hOne
  · have hBackQ : backCarry G W q=0 :=
      (hPorts q (by omega) (by omega)).2.trans hZero
    rw [hZero] at hRef hBalance
    obtain ⟨_hGSmall,hLowValue⟩ := scalar_departure_zero (G q)
      (backCarry G W (q+1)) (backCarry_bounded G W (q+1) hG.2.2.1)
      hRef hq.2.2
    have hGNext : carry G (q+1)=0 := hLow.trans hLowValue
    rw [hGNext] at hBalance
    have hECurrent : E q=G q+10 := by omega
    have hEFirst : E 1=1 := by simpa only [hZero,Nat.add_zero] using hE1
    have hNines : ∀ k, 2≤k → k<q → E k=9 := by
      intro k hk hkq
      have he := hEPrefix k hk hkq
      simpa only [hZero,Nat.mul_zero,Nat.add_zero] using he
    obtain ⟨hELow,hVLow,hEBack,hVBack⟩ :=
      zero_reflection_prefix E V W q hE hV hENG (by omega) hq.2.1
        hEV hSmall hE0 hEFirst hNines hGuard
    have hVRef := reflected_eq V (W+1) q hV (by omega)
    rw [hVBack] at hVRef
    have hVLower := scalar_reflected_one_lower (V q)
      (backCarry V (W+1) (q+1))
      (backCarry_bounded V (W+1) (q+1) hV.2.2.1) hVRef
    have hMap := nongrowing_eq E (W+1) q hE (by omega) hENG
    rw [hEV q (by omega),hELow] at hMap
    obtain ⟨hValues,hVEquation⟩ := scalar_zero_departure_values
      (G q) (E q) (V q) (backCarry E (W+1) (q+1))
      hECurrent (hE.2.2.1 q (by omega))
      (backCarry_bounded E (W+1) (q+1) hE.2.2.1)
      hVLower hMap (hExcluded q (by omega)).2.2
    exact Or.inl ⟨hBackQ,hValues,hEFirst,hNines,hECurrent,
      hGNext,hELow,hVLow,hEBack,hVBack,hVEquation⟩
  · have hBackQ : backCarry G W q=1 :=
      (hPorts q (by omega) (by omega)).2.trans hOne
    rw [hOne] at hRef hBalance
    obtain ⟨hGLower,hLowValue⟩ := scalar_departure_one (G q)
      (backCarry G W (q+1)) (hG.2.2.1 q hq.2.1)
      (backCarry_bounded G W (q+1) hG.2.2.1) hRef hq.2.2
    have hGNext : carry G (q+1)=1 := hLow.trans hLowValue
    rw [hGNext] at hBalance
    have hECurrent : E q+9=G q := by omega
    have hEFirst : E 1=2 := by simpa only [hOne] using hE1
    have hZeros : ∀ k, 2≤k → k<q → E k=0 := by
      intro k hk hkq
      have he := hEPrefix k hk hkq
      rw [hOne] at he
      omega
    have hTiny : ∀ k, k<q → E k≤2 := by
      intro k hk
      by_cases hZeroK : k=0
      · subst k
        exact hE0.le
      · by_cases hOneK : k=1
        · subst k
          exact hEFirst.le
        · rw [hZeros k (by omega) hk]
          omega
    obtain ⟨hELow,hVLow⟩ :=
      low_image_prefix E V W q hE hENG hq.2.1 hEV hTiny
    have hValues := scalar_one_departure_values (G q) (E q)
      hGLower (hG.2.2.1 q hq.2.1) hECurrent
      (hExcluded q (by omega)).1 (hExcluded q (by omega)).2.1
    exact Or.inr ⟨hBackQ,hValues,hEFirst,hZeros,hECurrent,hGNext,hELow,hVLow⟩

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem incoming_one_seven_match
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 3≤N)
    (h0 : nextColumns a N 0=1) (h1 : nextColumns a N 1=7) :
    carry a N=1 ∧ a 1=6+9*backCarry a N 1 ∧
      carry a 2=backCarry a N 1 := by
  have hBit := carry_bounded a N ha.2.2.1 N (Nat.le_refl N)
  have hGrow : carry a N=1 := by
    by_cases hZero : carry a N=0
    · have hGe := DecimalPrefixObstruction.no_overflow_outer_ge_two a N ha hZero
      rw [h0] at hGe
      omega
    · omega
  have hOuter := next_column_overflow_outer a N ha.1 hGrow
  rw [h0] at hOuter
  obtain ⟨hA0,hLow1⟩ := scalar_outer_one (a 0) (carry a 1)
    ha.2.1 (carry_bounded a N ha.2.2.1 1 (by omega)) hOuter
  have hBack0 : backCarry a N 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hMatched :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N 1 1 6 1 ha ⟨by decide,by omega⟩ hGrow
      (by simpa only [Nat.sub_self] using hA0) hLow1
      (by simpa only [Nat.sub_self] using hBack0) h1 ⟨by decide,by decide⟩
  exact ⟨hGrow,hMatched.1,hMatched.2⟩

private theorem scalar_support_seven (b c h k j : Nat)
    (hs : Support 7 b c 9 h k j) :
    b=14 ∧ c=9 ∧ h=0 ∧ k=1 ∧ j=1 := by
  unfold Support at hs
  omega

private theorem scalar_zero_first_window (x y h : Nat)
    (hBack : 0=(x+h)/10)
    (hEmit : y=x%10+(x+h)%10) :
    x≤9 ∧ y=2*x+h := by
  omega

private theorem scalar_middle_lower (y r k : Nat)
    (hk : k≤1) (hBack : 1=(y+k)/10)
    (hEmit : r=(y+1)%10+(y+k)%10) (hr : 9≤r) :
    14≤y := by
  omega

private theorem scalar_seven_second_range (x y h : Nat)
    (hx : x≤9) (hy : 14≤y) (hh : h≤1) (hEmit : y=2*x+h) :
    x=7 ∨ x=8 ∨ x=9 := by
  omega

private theorem scalar_last_upper (r z j : Nat)
    (hr : r≤18) (hj : j≤1) (hBack : 1=(r+j)/10)
    (hEmit : z=r%10+(r+j)%10) : z≤17 := by
  omega

private theorem scalar_last_nine (r j : Nat)
    (hr : r≤18) (hj : j≤1) (hBack : 1=(r+j)/10)
    (hEmit : 9=r%10+(r+j)%10) :
    (r=9 ∧ j=1) ∨ (r=14 ∧ j=1) := by
  omega

private theorem scalar_middle_nine (y k : Nat)
    (hy : y≤18) (hk : k≤1) (hBack : 1=(y+k)/10)
    (hEmit : 9=(y+1)%10+(y+k)%10) : y=14 ∧ k=0 := by
  omega

private theorem scalar_middle_fourteen (y k : Nat)
    (hy : y≤18) (hk : k≤1) (hBack : 1=(y+k)/10)
    (hEmit : 14=(y+1)%10+(y+k)%10) : y=16 ∧ k=1 := by
  omega

private theorem scalar_linear_fourteen (x h : Nat)
    (hh : h≤1) (he : 14=2*x+h) : x=7 ∧ h=0 := by
  omega

private theorem scalar_linear_sixteen (x h : Nat)
    (hh : h≤1) (he : 16=2*x+h) : x=8 ∧ h=0 := by
  omega

private theorem scalar_immediate_zero (x e : Nat)
    (hx : x≤8) (he : e=x+10) (h13 : e≠13) (h18 : e≠18) :
    x=0 ∨ x=1 ∨ x=2 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by
  omega

private theorem scalar_immediate_one (x e : Nat)
    (hx : 10≤x) (hUpper : x≤17) (he : e+9=x)
    (h3 : e≠3) (h8 : e≠8) :
    x=10 ∨ x=11 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 := by
  omega

private theorem incoming_seven_second_match
    (a : Nat → Nat) (N x : Nat) (ha : Admissible N a) (hN : 3≤N)
    (hGrow : carry a N=1)
    (hPrevious : a 1=6+9*backCarry a N 1)
    (hLow : carry a 2=backCarry a N 1)
    (hOutput : nextColumns a N 2=x)
    (hValues : x=7 ∨ x=8 ∨ x=9) :
    a 2=(x-6)+9*backCarry a N 2 ∧
      carry a 3=backCarry a N 2 := by
  have hNext : nextColumns a N 2=6+(x-6) := by
    rw [hOutput]
    omega
  exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
    a N 2 6 (x-6) (backCarry a N 1) ha ⟨by decide,by omega⟩ hGrow
    hPrevious hLow rfl hNext ⟨by omega,by omega⟩

theorem global_not_nine_three_nongrowing_nine_seven_guarded_departure
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
    columnSum g W 0=11 →
    carry (columnSum p L) L=0 →
    carry (T (columnSum p L) L) L=0 →
    carry (R (columnSum p L) L) L=0 →
    columnSum g W 1=9 → columnSum p L 1=7 →
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    let V := nextColumns E ell
    T u L 1=14 ∧ R u L 1=9 ∧
    carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=0 ∧
    carry u (L-2)=0 ∧ carry (T u L) (L-2)=1 ∧
    carry (R u L) (L-2)=1 ∧ (u 2=7 ∨ u 2=8 ∨ u 2=9) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
      carry (columnSum a N) N=1 ∧
      (∀ k, k<L → nextColumns (columnSum a N) N k=u k) ∧
      columnSum a N 1=6+9*backCarry (columnSum a N) N 1 ∧
      carry (columnSum a N) 2=backCarry (columnSum a N) N 1 ∧
      columnSum a N 2=(u 2-6)+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      ((G 2≠9 ∧
        (G 2=0 ∨ G 2=1 ∨ G 2=2 ∨ G 2=4 ∨ G 2=5 ∨ G 2=6 ∨
         G 2=7 ∨ G 2=10 ∨ G 2=11 ∨ G 2=13 ∨ G 2=14 ∨
         G 2=15 ∨ G 2=16)) ∨
       (G 2=9 ∧ ((u 2=7 ∧ T u L 2=14 ∧ R u L 2=9 ∧
          carry u 3=0 ∧ carry (T u L) 3=1 ∧ carry (R u L) 3=0 ∧
          carry u (L-3)=0 ∧ carry (T u L) (L-3)=0 ∧
          carry (R u L) (L-3)=1) ∨
         (u 2=8 ∧ T u L 2=16 ∧ R u L 2=14 ∧
          carry u 3=0 ∧ carry (T u L) 3=1 ∧ carry (R u L) 3=1 ∧
          carry u (L-3)=0 ∧ carry (T u L) (L-3)=1 ∧
          carry (R u L) (L-3)=1)) ∧
        (∃ q, 2<q ∧ 2*q+1≤L ∧ G q≠9 ∧
      (∀ k, 1≤k → k<q → G k=9) ∧ carry G q=1 ∧
      ((backCarry G W q=0 ∧
        (G q=4 ∨ G q=5 ∨ G q=6 ∨ G q=7) ∧
        E 1=1 ∧ (∀ k, 2≤k → k<q → E k=9) ∧ E q=G q+10 ∧
        carry G (q+1)=0 ∧ carry E q=0 ∧ carry V q=0 ∧
        backCarry E ell q=1 ∧ backCarry V ell q=1 ∧
        V q+20=2*E q+backCarry E ell (q+1)) ∨
       (backCarry G W q=1 ∧
        (G q=10 ∨ G q=11 ∨ G q=13 ∨ G q=14 ∨
          G q=15 ∨ G q=16 ∨ G q=18) ∧
        E 1=2 ∧ (∀ k, 2≤k → k<q → E k=0) ∧ E q+9=G q ∧
        carry G (q+1)=1 ∧ carry E q=0 ∧ carry V q=0))))) := by
  have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGNine hUSeven
  let u := columnSum p L
  let G := columnSum g W
  let E := columnSum e ell
  let V := nextColumns E ell
  change u 1=7 at hUSeven
  have hpCanonical := hHistory.1
  have hL := hHistory.2.1
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hpCanonical
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWidthHistory := hHistory.2.2.1
  change (iterPairs u L 3).1=W at hWidthHistory
  have hWL : W=L := by omega
  have hQMap : ∀ k, k<L → Q u L k=G k := by
    intro k hk
    have hm := hHistory.2.2.2.1 k (by omega)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hm
  have hQEleven : Q u L 0=11 := (hQMap 0 (by omega)).trans hEleven
  have hQNine : Q u L 1=9 := (hQMap 1 (by omega)).trans hGNine
  obtain ⟨hU0,_hT0,_hR0,hULow1,hTLow1,hRLow1,_bU1,_bT1,_bR1⟩ :=
    outer_chain u L hu (by omega) hcU hcT hcR hQEleven
  have hAllowed : Allowed (Q u L 1) := by rw [hQNine]; decide
  have hSD : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
    rcases second_column_data u L hu (by omega) hcU hcT hcR hQEleven with
      ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
  have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hSD
  rw [hUSeven,hQNine] at hSupport
  obtain ⟨hT1,hR1,hBU,hBT,hBR⟩ :=
    scalar_support_seven (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
  have hULow2 : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hUSeven,hULow1]
    rfl
  have hTLow2 : carry (T u L) 2=1 := by
    change (T u L 1+carry (T u L) 1)/10=1
    rw [hT1,hTLow1]
    rfl
  have hRLow2 : carry (R u L) 2=0 := by
    change (R u L 1+carry (R u L) 1)/10=0
    rw [hR1,hRLow1]
    rfl
  obtain ⟨hU2Bound,hT2Bound,hR2Bound,hh,hk,hj,h0,he,h1,hf,h2,hg⟩ :=
    third_column_data u L hu (by omega) hcU hcT hcR hQEleven
  rw [hBU] at h0
  rw [hBT] at h1
  rw [hBR] at h2
  rw [hUSeven] at he
  change T u L 2=(u 2)%10+(u 2+carry u (L-3))%10 at he
  rw [hT1] at hf
  change R u L 2=(T u L 2+1)%10+
    (T u L 2+carry (T u L) (L-3))%10 at hf
  rw [hR1] at hg
  change Q u L 2=(R u L 2)%10+
    (R u L 2+carry (R u L) (L-3))%10 at hg
  obtain ⟨hUSmall,hTLinear⟩ :=
    scalar_zero_first_window (u 2) (T u L 2) (carry u (L-3)) h0 he
  have hRLower := scalar_reflected_one_lower (R u L 2)
    (carry (R u L) (L-3)) hj h2
  have hTLower := scalar_middle_lower (T u L 2) (R u L 2)
    (carry (T u L) (L-3)) hk h1 hf hRLower
  have hUValues := scalar_seven_second_range (u 2) (T u L 2)
    (carry u (L-3)) hUSmall hTLower hh hTLinear
  have hQUpper := scalar_last_upper (R u L 2) (Q u L 2)
    (carry (R u L) (L-3)) hR2Bound hj h2 hg
  have hGUpper : G 2≤17 := by
    rw [← hQMap 2 (by omega)]
    exact hQUpper
  obtain ⟨a,N,ha,hLower,_⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-7)
  have ht : 110≤t := hCommon.1
  have hN : 3≤N := by omega
  let A := columnSum a N
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  have hpStep : Canonical (step (orbit 196 (t-7))) p L := by
    change Canonical (orbit 196 (t-7+1)) p L
    rw [show t-7+1=t-6 by omega]
    exact hpCanonical
  obtain ⟨b,hb,hRep⟩ := representation_next
    (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)
  obtain ⟨hNL,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep
  have hActualMap : ∀ k, k<L → nextColumns A N k=u k := by
    intro k hk
    exact (hRep k (by omega)).symm.trans (hSame k (by omega))
  obtain ⟨hAG,hA1,hALow2⟩ := incoming_one_seven_match A N hA hN
    ((hActualMap 0 (by omega)).trans hU0)
    ((hActualMap 1 (by omega)).trans hUSeven)
  have hWidthGrow : L=N+1 := by simpa [nextWidth,hAG] using hNL.symm
  obtain ⟨hA2,hALow3⟩ := incoming_seven_second_match A N (u 2) hA hN
    hAG hA1 hALow2 (hActualMap 2 (by omega)) hUValues
  refine ⟨hT1,hR1,hULow2,hTLow2,hRLow2,hBU,hBT,hBR,hUValues,
    a,N,ha,hWidthGrow,hAG,hActualMap,hA1,hALow2,hA2,hALow3,?_⟩
  have hCanonicalG := hK3.2.2.1
  have hGG := hK3.2.2.2.1
  have hFull := hK3.2.2.2.2.2.1
  have hp := hFull.previous.original.entry.full.profiled
  have run := hp.run
  have hWidthE := hFull.previous.original.entry.incoming_width
  have hG : Admissible W G :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-3)) g W hCanonicalG
  have hEell : Admissible ell E :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-3+1)) e ell run.start
  have hEN := (run.literal_carries t ell 3 d e).1
  change carry E ell=0 at hEN
  have hVell : Admissible ell V := by
    simpa only [V,nextWidth,hEN,if_true] using
      NormalizationBridge.admissible_next E ell hEell
  have hE : Admissible (W+1) E := by simpa only [hWidthE] using hEell
  have hV : Admissible (W+1) V := by simpa only [hWidthE] using hVell
  have hENG : carry E (W+1)=0 := by simpa only [hWidthE] using hEN
  have hGE : ∀ k, k<W+1 → nextColumns G W k=E k := by
    intro k hk
    exact hFull.previous.original.entry.incoming_columns k (by omega)
  have hEV : ∀ k, k<W+1 → nextColumns E (W+1) k=V k := by
    intro k _hk
    rw [hWidthE]
  have hGuard : ∀ k, k<W+1 →
      DoubleLowGuard (E k)
        (carry E k+backCarry E (W+1) (k+1))
        (carry V k+backCarry V (W+1) (k+1)) := by
    intro k hk
    have hguard := (hp.three (by rfl) k (by omega)).1
    change DoubleLowGuard (E k)
      (carry E k+carry E (ell-1-k))
      (carry V k+carry V (ell-1-k)) at hguard
    have hIndex : ell-1-k=ell-(k+1) := by omega
    simpa only [backCarry,hWidthE,hIndex] using hguard
  have hExcluded : ∀ k, k<W+1 → E k≠3 ∧ E k≠8 ∧ E k≠18 := by
    intro k hk
    have hx := hp.three (by rfl) k (by omega)
    exact ⟨hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.2⟩
  have hE2Not13 : E 2≠13 :=
    (hp.three (by rfl) 2 (by omega)).2.2.2.2.1
  by_cases hGTwo : G 2=9
  · refine Or.inr ⟨hGTwo,?_,?_⟩
    · have hQTwo : Q u L 2=9 := (hQMap 2 (by omega)).trans hGTwo
      have hLastNine := scalar_last_nine (R u L 2)
        (carry (R u L) (L-3)) hR2Bound hj h2
        (by simpa only [hQTwo] using hg)
      rcases hLastNine with ⟨hR9,hRBack⟩ | ⟨hR14,hRBack⟩
      · obtain ⟨hT14,hTBack⟩ := scalar_middle_nine (T u L 2)
          (carry (T u L) (L-3)) hT2Bound hk h1
          (by simpa only [hR9] using hf)
        obtain ⟨hU7,hUBack⟩ := scalar_linear_fourteen (u 2)
          (carry u (L-3)) hh (by simpa only [hT14] using hTLinear)
        have hULow3 : carry u 3=0 := by
          change (u 2+carry u 2)/10=0
          rw [hU7,hULow2]
          rfl
        have hTLow3 : carry (T u L) 3=1 := by
          change (T u L 2+carry (T u L) 2)/10=1
          rw [hT14,hTLow2]
          rfl
        have hRLow3 : carry (R u L) 3=0 := by
          change (R u L 2+carry (R u L) 2)/10=0
          rw [hR9,hRLow2]
          rfl
        exact Or.inl ⟨hU7,hT14,hR9,hULow3,hTLow3,hRLow3,hUBack,hTBack,hRBack⟩
      · obtain ⟨hT16,hTBack⟩ := scalar_middle_fourteen (T u L 2)
          (carry (T u L) (L-3)) hT2Bound hk h1
          (by simpa only [hR14] using hf)
        obtain ⟨hU8,hUBack⟩ := scalar_linear_sixteen (u 2)
          (carry u (L-3)) hh (by simpa only [hT16] using hTLinear)
        have hULow3 : carry u 3=0 := by
          change (u 2+carry u 2)/10=0
          rw [hU8,hULow2]
          rfl
        have hTLow3 : carry (T u L) 3=1 := by
          change (T u L 2+carry (T u L) 2)/10=1
          rw [hT16,hTLow2]
          rfl
        have hRLow3 : carry (R u L) 3=1 := by
          change (R u L 2+carry (R u L) 2)/10=1
          rw [hR14,hRLow2]
          rfl
        exact Or.inr ⟨hU8,hT16,hR14,hULow3,hTLow3,hRLow3,hUBack,hTBack,hRBack⟩
    · have hNines : ∀ k, 1≤k → k≤2 → G k=9 := by
        intro k hk hk2
        have hCases : k=1 ∨ k=2 := by omega
        rcases hCases with hOne | hTwo
        · simpa only [hOne] using hGNine
        · simpa only [hTwo] using hGTwo
      have hHigh : ∃ k, k<W+1 ∧ 10≤E k := by
        obtain ⟨k,hk,hh⟩ := hp.earlier_high 0 (by decide)
        refine ⟨k,by omega,?_⟩
        change 10≤E k at hh
        exact hh
      obtain ⟨q,hq2,hqW,hNot,hBefore,hLow,hCases⟩ :=
        first_guarded_departure G E V W 2 hG hE hV hGG hENG hGE hEV
          hEleven (by decide) (by omega) hNines hHigh hGuard hExcluded
      refine ⟨q,hq2,by omega,hNot,hBefore,hLow,?_⟩
      simpa only [hWidthE] using hCases
  · refine Or.inl ⟨hGTwo,?_⟩
    have hBeforeTwo : ∀ k, 1≤k → k<2 → G k=9 := by
      intro k hk hk2
      have hOne : k=1 := by omega
      simpa only [hOne] using hGNine
    obtain ⟨hGPorts,_hE0,_hE1,_hEPrefix⟩ :=
      growing_nine_prefix G E W 2 hG (by decide) (by omega) hGG hGE hEleven hBeforeTwo
    have hGNext : carry G 3=(G 2+1)/10 := by
      change (G 2+carry G 2)/10=(G 2+1)/10
      rw [(hGPorts 2 (by decide) (by decide)).1]
    have hBalance := growing_balance G W 2 hG (by decide) (by omega) hGG
    rw [hGE 2 (by omega),hGNine,
      (hGPorts 2 (by decide) (by decide)).1,
      (hGPorts 2 (by decide) (by decide)).2] at hBalance
    have hRef := reflected_eq G W 2 hG (by omega)
    rw [(hGPorts 2 (by decide) (by decide)).2] at hRef
    have hBit : backCarry G W 1≤1 := backCarry_bounded G W 1 hG.2.2.1
    have hCases : backCarry G W 1=0 ∨ backCarry G W 1=1 := by omega
    rcases hCases with hZero | hOne
    · rw [hZero] at hBalance hRef
      obtain ⟨hSmall,hLowValue⟩ := scalar_departure_zero (G 2)
        (backCarry G W 3) (backCarry_bounded G W 3 hG.2.2.1) hRef hGTwo
      have hLow : carry G 3=0 := hGNext.trans hLowValue
      rw [hLow] at hBalance
      have hEValue : E 2=G 2+10 := by omega
      have hValues := scalar_immediate_zero (G 2) (E 2) hSmall hEValue
        hE2Not13 (hExcluded 2 (by omega)).2.2
      omega
    · rw [hOne] at hBalance hRef
      obtain ⟨hLarge,hLowValue⟩ := scalar_departure_one (G 2)
        (backCarry G W 3) (hG.2.2.1 2 (by omega))
        (backCarry_bounded G W 3 hG.2.2.1) hRef hGTwo
      have hLow : carry G 3=1 := hGNext.trans hLowValue
      rw [hLow] at hBalance
      have hEValue : E 2+9=G 2 := by omega
      have hValues := scalar_immediate_one (G 2) (E 2) hLarge hGUpper hEValue
        (hExcluded 2 (by omega)).1 (hExcluded 2 (by omega)).2.1
      omega

end Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDeparture
