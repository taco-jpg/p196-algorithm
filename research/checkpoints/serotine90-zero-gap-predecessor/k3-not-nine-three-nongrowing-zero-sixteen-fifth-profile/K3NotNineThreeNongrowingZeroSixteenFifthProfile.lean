import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation
import P196.Direct196Nongrowth.GrowingMatchedNineZeroRay

/-!
SOURCE_ONLY_UNCOMPILED. The complete original8 zero-sixteen parent is retained.
The SAME actual t-7 incoming witness is reused at index5 with matched base8.
The seven/eight phases use direct equations; nine uses positive offset1.
The accepted full14 zero-back ray is applied once at index6. No ray is reproved.
The actual E5 profile removes G5eight/twelve but preserves both G5nine phases.
No additional caller guard, room, occurrence premise, finite search or native run.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenFifthProfile
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation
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

private theorem scalar_window (digit c value : Nat)
    (hd : digit ≤ 9) (he : digit + 10*c = value) :
    10*c ≤ value ∧ value ≤ 9+10*c := by
  omega

private theorem low_window (q : Nat → Nat) (i : Nat) :
    10*carry q (i+1) ≤ q i+carry q i ∧
      q i+carry q i ≤ 9+10*carry q (i+1) := by
  exact scalar_window (output q i) (carry q (i+1))
    (q i+carry q i) (output_bounded q i) (column_equation q i)

private theorem reflected_window (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    10*backCarry q L i ≤ q i+backCarry q L (i+1) ∧
      q i+backCarry q L (i+1) ≤ 9+10*backCarry q L i := by
  exact scalar_window (backOutput q L i) (backCarry q L i)
    (q i+backCarry q L (i+1))
    (output_bounded q (L-1-i))
    (back_column_equation q L i ha.2.2.2.1 hi)

private theorem scalar_ray_pair (u a c n : Nat)
    (hc : c≤1) (he : u+10*c=a+10)
    (hl : 10*c≤a+1) (hr : u+n≤9) :
    u=9 ∧ a=9 := by
  omega

private theorem scalar_bit_cases (b : Nat) (hb : b≤1) :
    b=0 ∨ b=1 := by
  omega

private theorem scalar_nonzero_bit (b : Nat) (hb : b≤1) (hn : b≠0) :
    b=1 := by
  omega

private theorem scalar_third_first_window (x h y : Nat)
    (hh : h≤1) (hr : 0=(x+h)/10)
    (he : y=(x+1)%10+(x+h)%10) :
    x≤9 ∧ (x≤8 → y=2*x+1+h) ∧ (x=9 → h=0 ∧ y=9) := by
  omega

private theorem fifth_cancel (x c a h b : Nat)
    (he : x+10*(c+h)=a+(8+9*h)+h+b) :
    x+10*c=a+8+b := by
  omega

private theorem fifth_lower (x c a h b : Nat)
    (hh : h≤1) (hl : 10*c≤a+h) (he : x+10*c=a+8+b) :
    7≤x := by
  omega

private theorem fifth_seven (a c b h n : Nat)
    (hc : c≤1) (hb : b≤1) (hh : h≤1) (hn : n≤1)
    (he : 7+10*c=a+8+b)
    (hl : c=(a+h)/10) (hr : b=(a+n)/10) :
    a=9 ∧ c=1 ∧ b=0 ∧ h=1 ∧ n=0 := by
  omega

private theorem fifth_eight (a c b h n : Nat)
    (hc : c≤1) (hb : b≤1) (hh : h≤1) (hn : n≤1)
    (he : 8+10*c=a+8+b)
    (hl : c=(a+h)/10) (hr : b=(a+n)/10) :
    (a=0 ∧ c=0 ∧ b=0) ∨
      (a=9 ∧ c=1 ∧ b=1 ∧ h=1 ∧ n=1) := by
  omega

private theorem fifth_values (x : Nat) (hl : 7≤x) (hu : x≤9) :
    x=7 ∨ x=8 ∨ x=9 := by
  omega

private theorem fifth_after_sixteen (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hr : r=16%10+(16+k)%10)
    (hz : z=r%10+(r+j)%10) :
    r=12+k ∧ z=4+2*k+j := by
  omega

private theorem fifth_after_seventeen (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hr : r=17%10+(17+k)%10)
    (hz : z=r%10+(r+j)%10) :
    r=14+k ∧ z=8+2*k+j := by
  omega

private theorem fifth_after_eighteen (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hr : r=18%10+(18+k)%10)
    (hz : z=r%10+(r+j)%10) :
    r=16+k ∧ z=12+2*k+j := by
  omega

private theorem fifth_after_nine (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hBack : 1=(9+k)/10)
    (hr : r=9%10+(9+k)%10)
    (hBackR : 1=(r+j)/10)
    (hz : z=r%10+(r+j)%10) :
    r=9 ∧ z=9 ∧ k=1 ∧ j=1 := by
  omega

private theorem fifth_positive_tail (base z k j : Nat)
    (he : z=base+2*k+j) (hn : z≠base) :
    1≤k+j := by
  omega

private theorem fifth_growing_phases (g e c b n : Nat)
    (hg : g≤18) (hb : b≤1) (hn : n≤1)
    (hLow : c=(g+1)/10) (hBack : b=(g+n)/10)
    (hBalance : e+10*(c+b)=g+10+b) :
    (g=9 ∧ ((e=9 ∧ b=0) ∨ (e=0 ∧ b=1))) ∨
    (g≤8 ∧ b=0 ∧ e=g+10) ∨
    (10≤g ∧ b=1 ∧ e+9=g) := by
  by_cases hSmall : g≤8
  · exact Or.inr (Or.inl ⟨hSmall,by omega,by omega⟩)
  · by_cases hNine : g=9
    · exact Or.inl ⟨hNine,by omega⟩
    · exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

private theorem fifth_G_exclusions (g e b : Nat)
    (hPhases : (g=9 ∧ ((e=9 ∧ b=0) ∨ (e=0 ∧ b=1))) ∨
      (g≤8 ∧ b=0 ∧ e=g+10) ∨ (10≤g ∧ b=1 ∧ e+9=g))
    (hThree : e≠3) (hEighteen : e≠18) :
    g≠8 ∧ g≠12 := by
  omega

private theorem fifth_G_bounds (z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hShape : z=4+2*k+j ∨ z=8+2*k+j ∨ z=12+2*k+j ∨ z=9) :
    4≤z ∧ z≤15 := by
  omega

private theorem fifth_E_values (g e b : Nat)
    (hl : 4≤g) (hu : g≤15) (hEight : g≠8) (hTwelve : g≠12)
    (hPhases : (g=9 ∧ ((e=9 ∧ b=0) ∨ (e=0 ∧ b=1))) ∨
      (g≤8 ∧ b=0 ∧ e=g+10) ∨ (10≤g ∧ b=1 ∧ e+9=g)) :
    e=0 ∨ e=1 ∨ e=2 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=9 ∨
      e=14 ∨ e=15 ∨ e=16 ∨ e=17 := by
  omega

private theorem incoming_fifth_phases
    (A : Nat → Nat) (N x : Nat) (hA : Admissible N A) (hN : 7≤N)
    (hGrow : carry A N=1)
    (hPrevious : A 4=8+9*backCarry A N 4)
    (hLow : carry A 5=backCarry A N 4)
    (hOutput : nextColumns A N 5=x) :
    7≤x ∧ x+10*carry A 6=A 5+8+backCarry A N 5 ∧
    (x=7 → A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
      backCarry A N 5=0 ∧ backCarry A N 6=0) ∧
    (x=8 →
      (A 5=0 ∧ carry A 6=0 ∧ backCarry A N 5=0) ∨
      (A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
        backCarry A N 5=1 ∧ backCarry A N 6=1)) ∧
    (x=9 → A 5=1+9*backCarry A N 5 ∧
      carry A 6=backCarry A N 5) := by
  have hRaw := growing_balance A N 5 hA (by decide) (by omega) hGrow
  change nextColumns A N 5+10*(carry A 6+backCarry A N 4)=
    A 5+A 4+carry A 5+backCarry A N 5 at hRaw
  rw [hOutput,hPrevious,hLow] at hRaw
  have hBalance := fifth_cancel x (carry A 6) (A 5)
    (backCarry A N 4) (backCarry A N 5) hRaw
  have hWindow := low_window A 5
  rw [hLow] at hWindow
  have hLowEq : carry A 6=(A 5+backCarry A N 4)/10 := by
    change (A 5+carry A 5)/10=(A 5+backCarry A N 4)/10
    rw [hLow]
  have hBackEq := reflected_eq A N 5 hA (by omega)
  have hC := carry_bounded A N hA.2.2.1 6 (by omega)
  have hB := backCarry_bounded A N 5 hA.2.2.1
  have hH := backCarry_bounded A N 4 hA.2.2.1
  have hNext := backCarry_bounded A N 6 hA.2.2.1
  refine ⟨fifth_lower x (carry A 6) (A 5)
    (backCarry A N 4) (backCarry A N 5) hH hWindow.1 hBalance,hBalance,?_,?_,?_⟩
  · intro hSeven
    obtain ⟨hA5,hC6,hB5,hB4,hB6⟩ := fifth_seven
      (A 5) (carry A 6) (backCarry A N 5)
      (backCarry A N 4) (backCarry A N 6) hC hB hH hNext
      (by simpa only [hSeven] using hBalance) hLowEq hBackEq
    have hA4 : A 4=17 := by simpa only [hB4] using hPrevious
    have hC5 : carry A 5=1 := hLow.trans hB4
    exact ⟨hA4,hA5,hC5,hC6,hB5,hB6⟩
  · intro hEight
    have hCases := fifth_eight (A 5) (carry A 6)
      (backCarry A N 5) (backCarry A N 4) (backCarry A N 6)
      hC hB hH hNext (by simpa only [hEight] using hBalance) hLowEq hBackEq
    rcases hCases with ⟨hA5,hC6,hB5⟩ | ⟨hA5,hC6,hB5,hB4,hB6⟩
    · exact Or.inl ⟨hA5,hC6,hB5⟩
    · have hA4 : A 4=17 := by simpa only [hB4] using hPrevious
      have hC5 : carry A 5=1 := hLow.trans hB4
      exact Or.inr ⟨hA4,hA5,hC5,hC6,hB5,hB6⟩
  · intro hNine
    exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      A N 5 8 1 (backCarry A N 4) hA ⟨by decide,by omega⟩ hGrow
      hPrevious hLow rfl (hOutput.trans hNine) ⟨by decide,by decide⟩

private theorem incoming_seven_reflected_one
    (A U : Nat → Nat) (N : Nat)
    (hA : Admissible N A) (hU : Admissible (N+1) U) (hN : 7≤N)
    (hGrow : carry A N=1)
    (hMap : ∀ m, m<N+1 → nextColumns A N m=U m)
    (hA5 : A 5=9) (hLow6 : carry A 6=1)
    (hBack5 : backCarry A N 5=0) (hBack6 : backCarry A N 6=0) :
    backCarry U (N+1) 6=1 := by
  have hBit := backCarry_bounded U (N+1) 6 hU.2.2.1
  by_cases hZero : backCarry U (N+1) 6=0
  · have hRaw := growing_balance A N 6 hA (by decide) (by omega) hGrow
    change nextColumns A N 6+10*(carry A 7+backCarry A N 5)=
      A 6+A 5+carry A 6+backCarry A N 6 at hRaw
    rw [hMap 6 (by omega),hA5,hLow6,hBack5,hBack6] at hRaw
    have hBalance : U 6+10*carry A 7=A 6+10 := by
      simpa only [Nat.add_zero,Nat.add_assoc] using hRaw
    have hLow := low_window A 6
    rw [hLow6] at hLow
    have hBack := reflected_window U (N+1) 6 hU (by omega)
    have hUpper : U 6+backCarry U (N+1) 7≤9 := by
      simpa only [hZero,Nat.mul_zero,Nat.add_zero] using hBack.2
    obtain ⟨hUNine,hANine⟩ := scalar_ray_pair (U 6) (A 6) (carry A 7)
      (backCarry U (N+1) 7)
      (carry_bounded A N hA.2.2.1 7 (by omega)) hBalance hLow.1 hUpper
    exact False.elim
      (P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible
        A U N 6 hA hU (by omega) hGrow hMap hANine hUNine
        hLow6 hBack6 hZero)
  · exact scalar_nonzero_bit (backCarry U (N+1) 6) hBit hZero

private theorem fifth_raw_rows
    (x y r z h k j : Nat)
    (hh : h≤1) (hk : k≤1) (hj : j≤1)
    (hValues : x=7 ∨ x=8 ∨ x=9)
    (hSeven : x=7 → h=1)
    (hFirst : x≤9 ∧ (x≤8 → y=2*x+1+h) ∧ (x=9 → h=0 ∧ y=9))
    (hMiddle : 1=(y+k)/10)
    (hEmitR : r=y%10+(y+k)%10)
    (hBackR : 1=(r+j)/10)
    (hEmitG : z=r%10+(r+j)%10) :
    (x=7 ∧ y=16 ∧ r=12+k ∧ z=4+2*k+j ∧ h=1) ∨
    (x=8 ∧ y=17 ∧ r=14+k ∧ z=8+2*k+j ∧ h=0) ∨
    (x=8 ∧ y=18 ∧ r=16+k ∧ z=12+2*k+j ∧ h=1) ∨
    (x=9 ∧ y=9 ∧ r=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=1) := by
  rcases hValues with hX | hX | hX
  · have hH := hSeven hX
    have hY : y=16 := by
      simpa only [hX,hH] using hFirst.2.1 (by rw [hX]; decide)
    obtain ⟨hR,hZ⟩ := fifth_after_sixteen r z k j hk hj
      (by simpa only [hY] using hEmitR) hEmitG
    exact Or.inl ⟨hX,hY,hR,hZ,hH⟩
  · rcases scalar_bit_cases h hh with hH | hH
    · have hY : y=17 := by
        simpa only [hX,hH] using hFirst.2.1 (by rw [hX]; decide)
      obtain ⟨hR,hZ⟩ := fifth_after_seventeen r z k j hk hj
        (by simpa only [hY] using hEmitR) hEmitG
      exact Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH⟩)
    · have hY : y=18 := by
        simpa only [hX,hH] using hFirst.2.1 (by rw [hX]; decide)
      obtain ⟨hR,hZ⟩ := fifth_after_eighteen r z k j hk hj
        (by simpa only [hY] using hEmitR) hEmitG
      exact Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH⟩))
  · obtain ⟨hH,hY⟩ := hFirst.2.2 hX
    obtain ⟨hR,hZ,hK,hJ⟩ := fifth_after_nine r z k j hk hj
      (by simpa only [hY] using hMiddle)
      (by simpa only [hY] using hEmitR) hBackR hEmitG
    exact Or.inr (Or.inr (Or.inr ⟨hX,hY,hR,hZ,hH,hK,hJ⟩))

private theorem fifth_filter_rows
    (x y r z h k j : Nat) (hNo : z≠8 ∧ z≠12)
    (hRows : (x=7 ∧ y=16 ∧ r=12+k ∧ z=4+2*k+j ∧ h=1) ∨
      (x=8 ∧ y=17 ∧ r=14+k ∧ z=8+2*k+j ∧ h=0) ∨
      (x=8 ∧ y=18 ∧ r=16+k ∧ z=12+2*k+j ∧ h=1) ∨
      (x=9 ∧ y=9 ∧ r=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=1)) :
    (x=7 ∧ y=16 ∧ r=12+k ∧ z=4+2*k+j ∧ h=1) ∨
    (x=8 ∧ y=17 ∧ r=14+k ∧ z=8+2*k+j ∧ h=0 ∧ 1≤k+j) ∨
    (x=8 ∧ y=18 ∧ r=16+k ∧ z=12+2*k+j ∧ h=1 ∧ 1≤k+j) ∨
    (x=9 ∧ y=9 ∧ r=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=1) := by
  rcases hRows with ⟨hX,hY,hR,hZ,hH⟩ | ⟨hX,hY,hR,hZ,hH⟩ |
    ⟨hX,hY,hR,hZ,hH⟩ | ⟨hX,hY,hR,hZ,hH,hK,hJ⟩
  · exact Or.inl ⟨hX,hY,hR,hZ,hH⟩
  · exact Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,
      fifth_positive_tail 8 z k j hZ hNo.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,
      fifth_positive_tail 12 z k j hZ hNo.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hX,hY,hR,hZ,hH,hK,hJ⟩))

private theorem actual_fifth_profile
    (t ell W : Nat) (d e g p : Nat→Nat) (L : Nat)
    (hK3 : K3NotNine t ell W d e g)
    (hHistory : EarlierHistory t W g p L)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hData :
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    ∃ (a : Nat→Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
      carry (columnSum a N) N=1 ∧
      (∀ i, i<L → nextColumns (columnSum a N) N i=u i) ∧
      columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      columnSum a N 3=6+9*backCarry (columnSum a N) N 3 ∧
      carry (columnSum a N) 4=backCarry (columnSum a N) N 3 ∧
      columnSum a N 4=8+9*backCarry (columnSum a N) N 4 ∧
      carry (columnSum a N) 5=backCarry (columnSum a N) N 4 ∧
      u 2=11 ∧ T u L 2=3 ∧ R u L 2=7 ∧
      u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9 ∧
      u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧ G 4=9 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=0 ∧
      backCarry u L 3=1 ∧ backCarry (T u L) L 3=0 ∧ backCarry (R u L) L 3=1 ∧
      carry u 4=1 ∧ carry (T u L) 4=0 ∧ carry (R u L) 4=0 ∧
      backCarry u L 4=1 ∧ backCarry (T u L) L 4=1 ∧ backCarry (R u L) L 4=1 ∧
      carry u 5=1 ∧ carry (T u L) 5=0 ∧ carry (R u L) 5=0 ∧
      backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 ∧ backCarry (R u L) L 5=1 ∧
      E 2=7 ∧ carry E 2=0 ∧ carry E 3=0 ∧ carry E 4=0 ∧ carry E 5=0 ∧
      backCarry E ell 3=0 ∧
      carry G 3=1 ∧ carry G 4=1 ∧ carry G 5=1 ∧
      ((E 3=6 ∧ E 4=9 ∧
        backCarry G W 3=0 ∧ backCarry G W 4=0 ∧ backCarry G W 5=0 ∧
        backCarry E ell 4=1 ∧ backCarry E ell 5=1) ∨
       (E 3=7 ∧ E 4=0 ∧
        backCarry G W 3=1 ∧ backCarry G W 4=1 ∧ backCarry G W 5=1 ∧
        backCarry E ell 4=0 ∧ backCarry E ell 5≤1))) :
    let U := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    let h := backCarry U L 6
    let k := backCarry (T U L) L 6
    let j := backCarry (R U L) L 6
    ∃ (a : Nat→Nat) (N : Nat),
      let A := columnSum a N
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧ carry A N=1 ∧
      (∀ m, m<L → nextColumns A N m=U m) ∧
      A 2=5+9*backCarry A N 2 ∧ carry A 3=backCarry A N 2 ∧
      A 3=6+9*backCarry A N 3 ∧ carry A 4=backCarry A N 3 ∧
      A 4=8+9*backCarry A N 4 ∧ carry A 5=backCarry A N 4 ∧
      U 5+10*carry A 6=A 5+8+backCarry A N 5 ∧
      (U 5=7 → A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
        backCarry A N 5=0 ∧ backCarry A N 6=0) ∧
      (U 5=8 →
        (A 5=0 ∧ carry A 6=0 ∧ backCarry A N 5=0) ∨
        (A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
          backCarry A N 5=1 ∧ backCarry A N 6=1)) ∧
      (U 5=9 → A 5=1+9*backCarry A N 5 ∧ carry A 6=backCarry A N 5) ∧
      (U 5=7 ∨ U 5=8 ∨ U 5=9) ∧ h≤1 ∧ k≤1 ∧ j≤1 ∧
      carry U 6=(U 5+1)/10 ∧ carry (T U L) 6=T U L 5/10 ∧
      carry (R U L) 6=R U L 5/10 ∧
      (U 5=7 → h=1) ∧
      ((U 5=7 ∧ T U L 5=16 ∧ R U L 5=12+k ∧ G 5=4+2*k+j ∧ h=1) ∨
       (U 5=8 ∧ T U L 5=17 ∧ R U L 5=14+k ∧ G 5=8+2*k+j ∧ h=0 ∧ 1≤k+j) ∨
       (U 5=8 ∧ T U L 5=18 ∧ R U L 5=16+k ∧ G 5=12+2*k+j ∧ h=1 ∧ 1≤k+j) ∨
       (U 5=9 ∧ T U L 5=9 ∧ R U L 5=9 ∧ G 5=9 ∧ h=0 ∧ k=1 ∧ j=1)) ∧
      4≤G 5 ∧ G 5≤15 ∧ G 5≠8 ∧ G 5≠12 ∧
      carry E 5=0 ∧
      E 5+10*(carry G 6+backCarry G W 5)=G 5+10+backCarry G W 5 ∧
      ((G 5=9 ∧ ((E 5=9 ∧ backCarry G W 5=0) ∨
        (E 5=0 ∧ backCarry G W 5=1))) ∨
       (G 5≤8 ∧ backCarry G W 5=0 ∧ E 5=G 5+10) ∨
       (10≤G 5 ∧ backCarry G W 5=1 ∧ E 5+9=G 5)) ∧
      (E 5=0 ∨ E 5=1 ∨ E 5=2 ∨ E 5=4 ∨ E 5=5 ∨ E 5=6 ∨ E 5=9 ∨
        E 5=14 ∨ E 5=15 ∨ E 5=16 ∨ E 5=17) := by
  let U := columnSum p L
  let G := columnSum g W
  let E := columnSum e ell
  have hL := hHistory.2.1
  have hU : Admissible L U :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hHistory.1
  have hT : Admissible L (T U L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hCT : carry (nextColumns U L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns U L) L) L=0 := hcR
  have hWidthZero : (iterPairs U L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWidthHistory := hHistory.2.2.1
  change (iterPairs U L 3).1=W at hWidthHistory
  have hWL : W=L := by omega
  have hQMap : ∀ m, m<L → Q U L m=G m := by
    intro m hm
    have hmapped := hHistory.2.2.2.1 m (by omega)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hmapped
  rcases hData with
    ⟨a,N,ha,hWidth,hGrow,hActualMap,hA2,hLA3,hA3,hLA4,hA4,hLA5,
      _hU2,_hT2,_hR2,_hU3,_hT3,_hR3,_hG3,_hU4,_hT4,_hR4,hG4,
      _hCU3,_hCT3,_hCR3,_hBU3,_hBT3,_hBR3,
      _hCU4,_hCT4,_hCR4,_hBU4,_hBT4,_hBR4,
      hCU5,hCT5,hCR5,hBU5,hBT5,hBR5,
      _hE2,_hCE2,_hCE3,_hCE4,hCE5,_hBE3,_hCG3,_hCG4,hCG5,hEPhases⟩
  let A := columnSum a N
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  have hN : 7≤N := by omega
  have hIncoming := incoming_fifth_phases A N (U 5) hA hN hGrow
    hA4 hLA5 (hActualMap 5 (by omega))
  have hh := backCarry_bounded U L 6 hU.2.2.1
  have hk := backCarry_bounded (T U L) L 6 hT.2.2.1
  have hj := backCarry_bounded (R U L) L 6 hR.2.2.1
  have hRefU := reflected_eq U L 5 hU (by omega)
  rw [hBU5] at hRefU
  have hRefT := reflected_eq (T U L) L 5 hT (by omega)
  rw [hBT5] at hRefT
  have hRefR := reflected_eq (R U L) L 5 hR (by omega)
  rw [hBR5] at hRefR
  have hEmitT : T U L 5=(U 5+1)%10+(U 5+backCarry U L 6)%10 := by
    simpa only [hCU5] using nongrowing_eq U L 5 hU (by omega) hcU
  have hEmitR : R U L 5=T U L 5%10+
      (T U L 5+backCarry (T U L) L 6)%10 := by
    simpa only [hCT5,Nat.add_zero] using
      nongrowing_eq (T U L) L 5 hT (by omega) hcT
  have hEmitG : G 5=R U L 5%10+
      (R U L 5+backCarry (R U L) L 6)%10 := by
    have he := nongrowing_eq (R U L) L 5 hR (by omega) hcR
    change Q U L 5=(R U L 5+carry (R U L) 5)%10+
      (R U L 5+backCarry (R U L) L 6)%10 at he
    rw [hQMap 5 (by omega),hCR5,Nat.add_zero] at he
    exact he
  have hFirst := scalar_third_first_window (U 5) (backCarry U L 6)
    (T U L 5) hh hRefU hEmitT
  have hValues := fifth_values (U 5) hIncoming.1 hFirst.1
  have hSeven : U 5=7 → backCarry U L 6=1 := by
    intro hSevenValue
    obtain ⟨_hA4,hA5,_hLow5,hLow6,hBack5,hBack6⟩ :=
      hIncoming.2.2.1 hSevenValue
    have hUNext : Admissible (N+1) U := by
      rw [hWidth]
      exact hU
    have hWholeMap : ∀ m, m<N+1 → nextColumns A N m=U m := by
      intro m hm
      exact hActualMap m (by omega)
    have hReflected := incoming_seven_reflected_one A U N hA hUNext hN
      hGrow hWholeMap hA5 hLow6 hBack5 hBack6
    simpa only [hWidth] using hReflected
  have hRawRows := fifth_raw_rows (U 5) (T U L 5) (R U L 5) (G 5)
    (backCarry U L 6) (backCarry (T U L) L 6) (backCarry (R U L) L 6)
    hh hk hj hValues hSeven hFirst hRefT hEmitR hRefR hEmitG
  have hGShape : G 5=4+2*backCarry (T U L) L 6+backCarry (R U L) L 6 ∨
      G 5=8+2*backCarry (T U L) L 6+backCarry (R U L) L 6 ∨
      G 5=12+2*backCarry (T U L) L 6+backCarry (R U L) L 6 ∨ G 5=9 := by
    rcases hRawRows with ⟨_,_,_,hz,_⟩ | ⟨_,_,_,hz,_⟩ |
      ⟨_,_,_,hz,_⟩ | ⟨_,_,_,hz,_,_,_⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr hz))
  have hGBounds := fifth_G_bounds (G 5) (backCarry (T U L) L 6)
    (backCarry (R U L) L 6) hk hj hGShape
  have hBackJoin : backCarry G W 4=backCarry G W 5 := by
    rcases hEPhases with ⟨_,_,_,hb4,hb5,_,_⟩ | ⟨_,_,_,hb4,hb5,_,_⟩
    · exact hb4.trans hb5.symm
    · exact hb4.trans hb5.symm
  have hGCanonical := hK3.2.2.1
  have hGrowG := hK3.2.2.2.1
  have hFull := hK3.2.2.2.2.2.1
  have hProfile := hFull.previous.original.entry.full.profiled
  have hWidthE := hFull.previous.original.entry.incoming_width
  have hG : Admissible W G :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-3)) g W hGCanonical
  have hGE : ∀ m, m<W+1 → nextColumns G W m=E m := by
    intro m hm
    exact hFull.previous.original.entry.incoming_columns m (by omega)
  have hLowG6 : carry G 6=(G 5+1)/10 := by
    change (G 5+carry G 5)/10=(G 5+1)/10
    rw [hCG5]
  have hBackG5 := reflected_eq G W 5 hG (by omega)
  have hBG5 := backCarry_bounded G W 5 hG.2.2.1
  have hBG6 := backCarry_bounded G W 6 hG.2.2.1
  have hRawG := growing_balance G W 5 hG (by decide) (by omega) hGrowG
  change nextColumns G W 5+10*(carry G 6+backCarry G W 4)=
    G 5+G 4+carry G 5+backCarry G W 5 at hRawG
  rw [hGE 5 (by omega),hG4,hCG5,hBackJoin] at hRawG
  have hGBalance : E 5+10*(carry G 6+backCarry G W 5)=
      G 5+10+backCarry G W 5 := by
    exact hRawG
  have hGPhases := fifth_growing_phases (G 5) (E 5) (carry G 6)
    (backCarry G W 5) (backCarry G W 6) (hG.2.2.1 5 (by omega))
    hBG5 hBG6 hLowG6 hBackG5 hGBalance
  have hEExcluded : E 5≠3 ∧ E 5≠18 := by
    have hx := hProfile.three (by rfl) 5 (by omega)
    exact ⟨hx.2.2.1,hx.2.2.2.2.2⟩
  have hNo := fifth_G_exclusions (G 5) (E 5) (backCarry G W 5)
    hGPhases hEExcluded.1 hEExcluded.2
  have hRows := fifth_filter_rows (U 5) (T U L 5) (R U L 5) (G 5)
    (backCarry U L 6) (backCarry (T U L) L 6) (backCarry (R U L) L 6) hNo hRawRows
  have hEValues := fifth_E_values (G 5) (E 5) (backCarry G W 5)
    hGBounds.1 hGBounds.2 hNo.1 hNo.2 hGPhases
  have hULow6 : carry U 6=(U 5+1)/10 := by
    change (U 5+carry U 5)/10=(U 5+1)/10
    rw [hCU5]
  have hTLow6 : carry (T U L) 6=T U L 5/10 := by
    change (T U L 5+carry (T U L) 5)/10=T U L 5/10
    rw [hCT5,Nat.add_zero]
  have hRLow6 : carry (R U L) 6=R U L 5/10 := by
    change (R U L 5+carry (R U L) 5)/10=R U L 5/10
    rw [hCR5,Nat.add_zero]
  exact ⟨a,N,ha,hWidth,hGrow,hActualMap,hA2,hLA3,hA3,hLA4,hA4,hLA5,
    hIncoming.2.1,hIncoming.2.2.1,hIncoming.2.2.2.1,hIncoming.2.2.2.2,
    hValues,hh,hk,hj,hULow6,hTLow6,hRLow6,hSeven,hRows,
    hGBounds.1,hGBounds.2,hNo.1,hNo.2,hCE5,hGBalance,hGPhases,hEValues⟩

theorem global_not_nine_three_nongrowing_zero_sixteen_fifth_profile
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (
(
    (
    ((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)
    ) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum p L 2=11 →
      (4≤columnSum p L 3 ∧ columnSum p L 3≤15) ∧
      columnSum g W 2≠11 ∧
      (columnSum g W 2=13 ∨ columnSum g W 2=14 ∨
        columnSum g W 2=15 ∨ columnSum g W 2=16)
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=16 →
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    ∃ (a : Nat→Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
      carry (columnSum a N) N=1 ∧
      (∀ i, i<L → nextColumns (columnSum a N) N i=u i) ∧
      columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      columnSum a N 3=6+9*backCarry (columnSum a N) N 3 ∧
      carry (columnSum a N) 4=backCarry (columnSum a N) N 3 ∧
      columnSum a N 4=8+9*backCarry (columnSum a N) N 4 ∧
      carry (columnSum a N) 5=backCarry (columnSum a N) N 4 ∧
      u 2=11 ∧ T u L 2=3 ∧ R u L 2=7 ∧
      u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9 ∧
      u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧ G 4=9 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=0 ∧
      backCarry u L 3=1 ∧ backCarry (T u L) L 3=0 ∧ backCarry (R u L) L 3=1 ∧
      carry u 4=1 ∧ carry (T u L) 4=0 ∧ carry (R u L) 4=0 ∧
      backCarry u L 4=1 ∧ backCarry (T u L) L 4=1 ∧ backCarry (R u L) L 4=1 ∧
      carry u 5=1 ∧ carry (T u L) 5=0 ∧ carry (R u L) 5=0 ∧
      backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 ∧ backCarry (R u L) L 5=1 ∧
      E 2=7 ∧ carry E 2=0 ∧ carry E 3=0 ∧ carry E 4=0 ∧ carry E 5=0 ∧
      backCarry E ell 3=0 ∧
      carry G 3=1 ∧ carry G 4=1 ∧ carry G 5=1 ∧
      ((E 3=6 ∧ E 4=9 ∧
        backCarry G W 3=0 ∧ backCarry G W 4=0 ∧ backCarry G W 5=0 ∧
        backCarry E ell 4=1 ∧ backCarry E ell 5=1) ∨
       (E 3=7 ∧ E 4=0 ∧
        backCarry G W 3=1 ∧ backCarry G W 4=1 ∧ backCarry G W 5=1 ∧
        backCarry E ell 4=0 ∧ backCarry E ell 5≤1))
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=16 →
    let U := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    let h := backCarry U L 6
    let k := backCarry (T U L) L 6
    let j := backCarry (R U L) L 6
    ∃ (a : Nat→Nat) (N : Nat),
      let A := columnSum a N
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧ carry A N=1 ∧
      (∀ m, m<L → nextColumns A N m=U m) ∧
      A 2=5+9*backCarry A N 2 ∧ carry A 3=backCarry A N 2 ∧
      A 3=6+9*backCarry A N 3 ∧ carry A 4=backCarry A N 3 ∧
      A 4=8+9*backCarry A N 4 ∧ carry A 5=backCarry A N 4 ∧
      U 5+10*carry A 6=A 5+8+backCarry A N 5 ∧
      (U 5=7 → A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
        backCarry A N 5=0 ∧ backCarry A N 6=0) ∧
      (U 5=8 →
        (A 5=0 ∧ carry A 6=0 ∧ backCarry A N 5=0) ∨
        (A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
          backCarry A N 5=1 ∧ backCarry A N 6=1)) ∧
      (U 5=9 → A 5=1+9*backCarry A N 5 ∧ carry A 6=backCarry A N 5) ∧
      (U 5=7 ∨ U 5=8 ∨ U 5=9) ∧ h≤1 ∧ k≤1 ∧ j≤1 ∧
      carry U 6=(U 5+1)/10 ∧ carry (T U L) 6=T U L 5/10 ∧
      carry (R U L) 6=R U L 5/10 ∧
      (U 5=7 → h=1) ∧
      ((U 5=7 ∧ T U L 5=16 ∧ R U L 5=12+k ∧ G 5=4+2*k+j ∧ h=1) ∨
       (U 5=8 ∧ T U L 5=17 ∧ R U L 5=14+k ∧ G 5=8+2*k+j ∧ h=0 ∧ 1≤k+j) ∨
       (U 5=8 ∧ T U L 5=18 ∧ R U L 5=16+k ∧ G 5=12+2*k+j ∧ h=1 ∧ 1≤k+j) ∨
       (U 5=9 ∧ T U L 5=9 ∧ R U L 5=9 ∧ G 5=9 ∧ h=0 ∧ k=1 ∧ j=1)) ∧
      4≤G 5 ∧ G 5≤15 ∧ G 5≠8 ∧ G 5≠12 ∧
      carry E 5=0 ∧
      E 5+10*(carry G 6+backCarry G W 5)=G 5+10+backCarry G W 5 ∧
      ((G 5=9 ∧ ((E 5=9 ∧ backCarry G W 5=0) ∨
        (E 5=0 ∧ backCarry G W 5=1))) ∨
       (G 5≤8 ∧ backCarry G W 5=0 ∧ E 5=G 5+10) ∨
       (10≤G 5 ∧ backCarry G W 5=1 ∧ E 5+9=G 5)) ∧
      (E 5=0 ∨ E 5=1 ∨ E 5=2 ∨ E 5=4 ∨ E 5=5 ∨ E 5=6 ∨ E 5=9 ∨
        E 5=14 ∨ E 5=15 ∨ E 5=16 ∨ E 5=17) := by
  have hParent := global_not_nine_three_nongrowing_zero_sixteen_continuation
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGZero hGSixteen
  exact actual_fifth_profile t ell W d e g p L hK3 hHistory hcU hcT hcR
    (hParent.2 p L hHistory hEleven hcU hcT hcR hGZero hGSixteen)

#print axioms global_not_nine_three_nongrowing_zero_sixteen_fifth_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenFifthProfile
