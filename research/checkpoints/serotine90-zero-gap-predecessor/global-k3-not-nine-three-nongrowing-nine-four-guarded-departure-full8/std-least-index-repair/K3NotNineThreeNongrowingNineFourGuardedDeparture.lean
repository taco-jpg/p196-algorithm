import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineFourFirstExit

/-!
SOURCE_ONLY_UNCOMPILED. The complete original8 matched-exit result is retained.
A separate least G departure uses the SAME actual E profile at every index.
The original earlier-high E witness and symmetry give a uniform half-width bound.
Neither branch is excluded; the reflected-one branch deliberately retains G=18.
No native execution, finite enumeration, accepted proof replay, or new caller
guard is used. Current and following reflected carries have distinct indices.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineFourGuardedDeparture
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingNineFourFirstExit
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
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

private theorem exit_symmetry_room (u : Nat → Nat) (L j : Nat)
    (hu : Admissible L u) (hj : 3≤j) (hjL : j+1<L)
    (hOne : u 1=4) (hExit : u j=14)
    (hBefore : ∀ k, 2≤k → k<j → u k=9) :
    2*j+1≤L := by
  let m := L-1-j
  have hmL : m<L := by dsimp [m]; omega
  have hMirror : u m=14 := by
    have hs := hu.2.2.2.1 j (by omega)
    change u j=u m at hs
    exact hs.symm.trans hExit
  have hm1 : 1≤m := by dsimp [m]; omega
  have hm2 : 2≤m := by
    by_contra hBad
    have hm : m=1 := by omega
    rw [hm,hOne] at hMirror
    omega
  have hjm : j≤m := by
    by_contra hBad
    have hNine := hBefore m hm2 (by omega)
    omega
  dsimp [m] at hjm
  omega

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
    (hHead : G 0=11) (hj : 3≤j) (hjW : j<W)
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

/-- SAME original8 and matched incoming witness, with a finite guarded G departure. -/
theorem global_not_nine_three_nongrowing_nine_four_guarded_departure
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (((ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=9 →
      columnSum p L 1=4 →
      columnSum p L 2=9 ∧ T (columnSum p L) L 2=9 ∧
      R (columnSum p L) L 2=9 ∧ columnSum g W 2=9 ∧
      carry (columnSum p L) (L-3)=1 ∧
      carry (T (columnSum p L) L) (L-3)=1 ∧
      carry (R (columnSum p L) L) (L-3)=1) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=9 →
      columnSum p L 1=4 →
      ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        ∃ j, (3≤j ∧ j+1<L ∧
        columnSum p L j=14 ∧ T (columnSum p L) L j=9 ∧
        R (columnSum p L) L j=9 ∧ columnSum g W j=9 ∧
        backCarry (columnSum p L) L (j+1)=1 ∧
        backCarry (T (columnSum p L) L) L (j+1)=1 ∧
        backCarry (R (columnSum p L) L) L (j+1)=1 ∧
        carry (columnSum p L) (j+1)=1 ∧
        carry (T (columnSum p L) L) (j+1)=0 ∧
        carry (R (columnSum p L) L) (j+1)=0 ∧
        (∀ k, 2≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9)) ∧
          columnSum a N (j-1)=6+9*backCarry (columnSum a N) N (j-1) ∧
          carry (columnSum a N) j=backCarry (columnSum a N) N (j-1) ∧
          columnSum a N j=8+9*backCarry (columnSum a N) N j ∧
          carry (columnSum a N) (j+1)=backCarry (columnSum a N) N j) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=9 →
      columnSum p L 1=4 →
      ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        ∃ j, ((3≤j ∧ j+1<L ∧
        columnSum p L j=14 ∧ T (columnSum p L) L j=9 ∧
        R (columnSum p L) L j=9 ∧ columnSum g W j=9 ∧
        backCarry (columnSum p L) L (j+1)=1 ∧
        backCarry (T (columnSum p L) L) L (j+1)=1 ∧
        backCarry (R (columnSum p L) L) L (j+1)=1 ∧
        carry (columnSum p L) (j+1)=1 ∧
        carry (T (columnSum p L) L) (j+1)=0 ∧
        carry (R (columnSum p L) L) (j+1)=0 ∧
        (∀ k, 2≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9)) ∧
          columnSum a N (j-1)=6+9*backCarry (columnSum a N) N (j-1) ∧
          carry (columnSum a N) j=backCarry (columnSum a N) N (j-1) ∧
          columnSum a N j=8+9*backCarry (columnSum a N) N j ∧
          carry (columnSum a N) (j+1)=backCarry (columnSum a N) N j) ∧ 2*j+1≤L ∧
      ∃ q, j<q ∧ 2*q+1≤L ∧ columnSum g W q≠9 ∧
        (∀ k, 1≤k → k<q → columnSum g W k=9) ∧ carry (columnSum g W) q=1 ∧
        ((backCarry (columnSum g W) W q=0 ∧
          (columnSum g W q=4 ∨ columnSum g W q=5 ∨ columnSum g W q=6 ∨ columnSum g W q=7) ∧
          columnSum e ell 1=1 ∧ (∀ k, 2≤k → k<q → columnSum e ell k=9) ∧
          columnSum e ell q=columnSum g W q+10 ∧
          carry (columnSum g W) (q+1)=0 ∧ carry (columnSum e ell) q=0 ∧
          carry (nextColumns (columnSum e ell) ell) q=0 ∧ backCarry (columnSum e ell) ell q=1 ∧
          backCarry (nextColumns (columnSum e ell) ell) ell q=1 ∧
          nextColumns (columnSum e ell) ell q+20=2*columnSum e ell q+backCarry (columnSum e ell) ell (q+1)) ∨
         (backCarry (columnSum g W) W q=1 ∧
          (columnSum g W q=10 ∨ columnSum g W q=11 ∨ columnSum g W q=13 ∨ columnSum g W q=14 ∨
            columnSum g W q=15 ∨ columnSum g W q=16 ∨ columnSum g W q=18) ∧
          columnSum e ell 1=2 ∧ (∀ k, 2≤k → k<q → columnSum e ell k=0) ∧
          columnSum e ell q+9=columnSum g W q ∧
          carry (columnSum g W) (q+1)=1 ∧ carry (columnSum e ell) q=0 ∧
          carry (nextColumns (columnSum e ell) ell) q=0)) := by
  have hOld := global_not_nine_three_nongrowing_nine_four_matched_exit
    t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGNine hUFour
  obtain ⟨a,N,ha,hNL,hAG,hAU,j,hProfile,hMatched⟩ :=
    hOld.2 p L hHistory hEleven hcU hcT hcR hGNine hUFour
  have hProfileSaved := hProfile
  rcases hProfile with
    ⟨hj3,hjL,hUj,_hTj,_hRj,hGj,_hBUj,_hBTj,_hBRj,_hLUj,_hLTj,_hLRj,hBeforeJ⟩
  let u := columnSum p L
  let G := columnSum g W
  let E := columnSum e ell
  let V := nextColumns E ell
  have hpCanonical := hHistory.1
  have hL := hHistory.2.1
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hpCanonical
  have hJRoom : 2*j+1≤L := exit_symmetry_room u L j hu hj3 hjL hUFour hUj
    (by intro k hk hkj; exact (hBeforeJ k hk hkj).1)
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWidthHistory := hHistory.2.2.1
  change (iterPairs u L 3).1=W at hWidthHistory
  have hWL : W=L := by omega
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
  have hNines : ∀ k, 1≤k → k≤j → G k=9 := by
    intro k hk hkj
    by_cases hAt : k=j
    · subst k
      exact hGj
    · by_cases hOne : k=1
      · subst k
        exact hGNine
      · exact (hBeforeJ k (by omega) (by omega)).2.2.2
  have hHigh : ∃ k, k<W+1 ∧ 10≤E k := by
    obtain ⟨k,hk,hh⟩ := hp.earlier_high 0 (by decide)
    refine ⟨k,by omega,?_⟩
    change 10≤E k at hh
    exact hh
  have hGuard : ∀ k, k<W+1 →
      DoubleLowGuard (E k)
        (carry E k+backCarry E (W+1) (k+1))
        (carry V k+backCarry V (W+1) (k+1)) := by
    intro k hk
    have hg := (hp.three (by rfl) k (by omega)).1
    change DoubleLowGuard (E k)
      (carry E k+carry E (ell-1-k))
      (carry V k+carry V (ell-1-k)) at hg
    have hIndex : ell-1-k=ell-(k+1) := by omega
    simpa only [backCarry,hWidthE,hIndex] using hg
  have hExcluded : ∀ k, k<W+1 → E k≠3 ∧ E k≠8 ∧ E k≠18 := by
    intro k hk
    have hx := hp.three (by rfl) k (by omega)
    exact ⟨hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.2⟩
  obtain ⟨q,hjq,hqW,hNot,hBefore,hLow,hCases⟩ :=
    first_guarded_departure G E V W j hG hE hV hGG hENG hGE hEV
      hEleven hj3 (by omega) hNines hHigh hGuard hExcluded
  refine ⟨a,N,ha,hNL,hAG,hAU,j,⟨hProfileSaved,hMatched⟩,hJRoom,
    q,hjq,by omega,hNot,hBefore,hLow,?_⟩
  simpa only [G,E,V,hWidthE] using hCases

#print axioms global_not_nine_three_nongrowing_nine_four_guarded_departure
end Direct196Nongrowth.K3NotNineThreeNongrowingNineFourGuardedDeparture
