import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile
import P196.Direct196Nongrowth.GrowingMatchedNineZeroRay

/-!
SOURCE_ONLY_UNCOMPILED. The complete ad6810 original8 result is retained.
This is the SAME G1-nine/U1-eight/G2-nine third-column continuation.
The complete canonical t-7 incoming row is reused from the parent witness.
The admitted zero-back growing-nine obstruction is applied once at index4,
including the whole SAME map through its outer column. No ray is reproved.
U3five and U3six use direct scalar equations, never a zero/negative offset.
U3nine uses the admitted positive offset3. The original E3 exclusions remove G3twelve/seventeen, yielding five
trimmed row groups with all physical reflected bits. G3eighteen remains
permitted by this profile; the column2-only exclusion is not extended.
G3nine has THREE rows. Both actual incoming A phases and the zero phase's
free adjacent reflected bits remain. No extra original caller premise,
following guard, finite search, native execution, or global exclusion.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineEightNineThirdProfile
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile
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

private theorem scalar_nine_bit (b : Nat) (hb : b≤1) :
    (9+b)/10=b := by
  omega

private theorem scalar_nine_second_split (g e c b n : Nat)
    (hg : g≤18) (hb : b≤1) (hn : n≤1)
    (hLow : c=(g+1)/10) (hBack : b=(g+n)/10)
    (hBalance : e+10*(c+b)=g+10+b) :
    g=9 ∨ (g≤8 ∧ e=g+10) ∨ (10≤g ∧ b=1 ∧ e+9=g) := by
  by_cases hSmall : g≤8
  · exact Or.inr (Or.inl ⟨hSmall,by omega⟩)
  · by_cases hNine : g=9
    · exact Or.inl hNine
    · exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

private theorem scalar_cancel_matched_six (x c a h b : Nat)
    (he : x+10*(c+h)=a+(6+9*h)+h+b) :
    x+10*c=a+6+b := by
  omega

private theorem scalar_incoming_lower_five (x c a h b : Nat)
    (hh : h≤1) (hl : 10*c≤a+h) (he : x+10*c=a+6+b) :
    5≤x := by
  omega

private theorem scalar_incoming_five (a c b h n : Nat)
    (hc : c≤1) (hb : b≤1) (hh : h≤1) (hn : n≤1)
    (he : 5+10*c=a+6+b)
    (hl : c=(a+h)/10) (hr : b=(a+n)/10) :
    a=9 ∧ c=1 ∧ b=0 ∧ h=1 ∧ n=0 := by
  omega

private theorem scalar_incoming_six (a c b h n : Nat)
    (hc : c≤1) (hb : b≤1) (hh : h≤1) (hn : n≤1)
    (he : 6+10*c=a+6+b)
    (hl : c=(a+h)/10) (hr : b=(a+n)/10) :
    (a=0 ∧ c=0 ∧ b=0) ∨
      (a=9 ∧ c=1 ∧ b=1 ∧ h=1 ∧ n=1) := by
  omega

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

private theorem scalar_third_reflected_zero (r j : Nat)
    (hr : 0=(r+j)/10) : r≤9 := by
  omega

private theorem scalar_third_middle_window (y k r : Nat)
    (hk : k≤1) (hr : 1=(y+k)/10)
    (he : r=y%10+(y+k)%10) (hR : r≤9) :
    y=9 ∨ y≤14 := by
  omega

private theorem scalar_third_values (x h y : Nat)
    (hh : h≤1) (hl : 5≤x) (hu : x≤9)
    (he : x≤8 → y=2*x+1+h) (hy : y=9 ∨ y≤14) :
    x=5 ∨ x=6 ∨ x=9 := by
  omega

private theorem scalar_after_twelve (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hr : r=12%10+(12+k)%10)
    (hz : z=(r+1)%10+(r+j)%10) :
    r=4+k ∧ z=9+2*k+j := by
  omega

private theorem scalar_after_thirteen (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hr : r=13%10+(13+k)%10)
    (hz : z=(r+1)%10+(r+j)%10) :
    r=6+k ∧ z=13+2*k+j := by
  omega

private theorem scalar_after_fourteen (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hr : r=14%10+(14+k)%10) (hb : 0=(r+j)/10)
    (hz : z=(r+1)%10+(r+j)%10) :
    (r=8 ∧ z=17+j ∧ k=0) ∨ (r=9 ∧ z=9 ∧ k=1 ∧ j=0) := by
  omega

private theorem scalar_after_nine (r z k j : Nat)
    (hk : k≤1) (hj : j≤1)
    (hBack : 1=(9+k)/10)
    (hr : r=9%10+(9+k)%10) (hb : 0=(r+j)/10)
    (hz : z=(r+1)%10+(r+j)%10) :
    r=9 ∧ z=9 ∧ k=1 ∧ j=0 := by
  omega

private theorem scalar_twelve_nine_bits (k j : Nat)
    (he : 9+2*k+j=9) : k=0 ∧ j=0 := by
  omega

private theorem scalar_thirteen_not_nine (k j : Nat)
    (he : 13+2*k+j=9) : False := by
  omega

private theorem scalar_seventeen_not_nine (j : Nat)
    (he : 17+j=9) : False := by
  omega

private theorem scalar_third_exclusions (g e b : Nat)
    (hSplit : g=9 ∨ (g≤8 ∧ e=g+10) ∨ (10≤g ∧ b=1 ∧ e+9=g))
    (hThree : e≠3) (hEight : e≠8) :
    g≠12 ∧ g≠17 := by
  omega

private theorem scalar_twelve_filter (z k j : Nat)
    (hk : k≤1) (hj : j≤1) (he : z=9+2*k+j) (hn : z≠12) :
    k+j≤1 := by
  omega

private theorem scalar_seventeen_filter (z j : Nat)
    (hj : j≤1) (he : z=17+j) (hn : z≠17) :
    z=18 ∧ j=1 := by
  omega

private theorem incoming_third_phases
    (A : Nat → Nat) (N x : Nat) (hA : Admissible N A) (hN : 5≤N)
    (hGrow : carry A N=1)
    (hPrevious : A 2=6+9*backCarry A N 2)
    (hLow : carry A 3=backCarry A N 2)
    (hOutput : nextColumns A N 3=x) :
    5≤x ∧ x+10*carry A 4=A 3+6+backCarry A N 3 ∧
    (x=5 → A 2=15 ∧ A 3=9 ∧ carry A 3=1 ∧ carry A 4=1 ∧
      backCarry A N 3=0 ∧ backCarry A N 4=0) ∧
    (x=6 →
      (A 3=0 ∧ carry A 4=0 ∧ backCarry A N 3=0) ∨
      (A 2=15 ∧ A 3=9 ∧ carry A 3=1 ∧ carry A 4=1 ∧
        backCarry A N 3=1 ∧ backCarry A N 4=1)) ∧
    (x=9 → A 3=3+9*backCarry A N 3 ∧
      carry A 4=backCarry A N 3) := by
  have hRaw := growing_balance A N 3 hA (by decide) (by omega) hGrow
  change nextColumns A N 3+10*(carry A 4+backCarry A N 2)=
    A 3+A 2+carry A 3+backCarry A N 3 at hRaw
  rw [hOutput,hPrevious,hLow] at hRaw
  have hBalance := scalar_cancel_matched_six x (carry A 4) (A 3)
    (backCarry A N 2) (backCarry A N 3) hRaw
  have hWindow := low_window A 3
  rw [hLow] at hWindow
  have hLowEq : carry A 4=(A 3+backCarry A N 2)/10 := by
    change (A 3+carry A 3)/10=(A 3+backCarry A N 2)/10
    rw [hLow]
  have hBackEq := reflected_eq A N 3 hA (by omega)
  have hC := carry_bounded A N hA.2.2.1 4 (by omega)
  have hB := backCarry_bounded A N 3 hA.2.2.1
  have hH := backCarry_bounded A N 2 hA.2.2.1
  have hNext := backCarry_bounded A N 4 hA.2.2.1
  refine ⟨scalar_incoming_lower_five x (carry A 4) (A 3)
    (backCarry A N 2) (backCarry A N 3) hH hWindow.1 hBalance,hBalance,?_,?_,?_⟩
  · intro hFive
    obtain ⟨hA3,hC4,hB3,hB2,hB4⟩ := scalar_incoming_five
      (A 3) (carry A 4) (backCarry A N 3)
      (backCarry A N 2) (backCarry A N 4) hC hB hH hNext
      (by simpa only [hFive] using hBalance) hLowEq hBackEq
    have hA2 : A 2=15 := by simpa only [hB2] using hPrevious
    have hC3 : carry A 3=1 := hLow.trans hB2
    exact ⟨hA2,hA3,hC3,hC4,hB3,hB4⟩
  · intro hSix
    have hCases := scalar_incoming_six (A 3) (carry A 4)
      (backCarry A N 3) (backCarry A N 2) (backCarry A N 4)
      hC hB hH hNext (by simpa only [hSix] using hBalance) hLowEq hBackEq
    rcases hCases with ⟨hA3,hC4,hB3⟩ | ⟨hA3,hC4,hB3,hB2,hB4⟩
    · exact Or.inl ⟨hA3,hC4,hB3⟩
    · have hA2 : A 2=15 := by simpa only [hB2] using hPrevious
      have hC3 : carry A 3=1 := hLow.trans hB2
      exact Or.inr ⟨hA2,hA3,hC3,hC4,hB3,hB4⟩
  · intro hNine
    exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      A N 3 6 3 (backCarry A N 2) hA ⟨by decide,by omega⟩ hGrow
      hPrevious hLow rfl (hOutput.trans hNine) ⟨by decide,by decide⟩

private theorem incoming_five_reflected_one
    (A U : Nat → Nat) (N : Nat)
    (hA : Admissible N A) (hU : Admissible (N+1) U) (hN : 5≤N)
    (hGrow : carry A N=1)
    (hMap : ∀ m, m<N+1 → nextColumns A N m=U m)
    (hA3 : A 3=9) (hLow4 : carry A 4=1)
    (hBack3 : backCarry A N 3=0) (hBack4 : backCarry A N 4=0) :
    backCarry U (N+1) 4=1 := by
  have hBit := backCarry_bounded U (N+1) 4 hU.2.2.1
  by_cases hZero : backCarry U (N+1) 4=0
  · have hRaw := growing_balance A N 4 hA (by decide) (by omega) hGrow
    change nextColumns A N 4+10*(carry A 5+backCarry A N 3)=
      A 4+A 3+carry A 4+backCarry A N 4 at hRaw
    rw [hMap 4 (by omega),hA3,hLow4,hBack3,hBack4] at hRaw
    have hBalance : U 4+10*carry A 5=A 4+10 := by
      simpa only [Nat.add_zero,Nat.add_assoc] using hRaw
    have hLow := low_window A 4
    rw [hLow4] at hLow
    have hBack := reflected_window U (N+1) 4 hU (by omega)
    have hUpper : U 4+backCarry U (N+1) 5≤9 := by
      simpa only [hZero,Nat.mul_zero,Nat.add_zero] using hBack.2
    obtain ⟨hUNine,hANine⟩ := scalar_ray_pair (U 4) (A 4) (carry A 5)
      (backCarry U (N+1) 5)
      (carry_bounded A N hA.2.2.1 5 (by omega)) hBalance hLow.1 hUpper
    exact False.elim
      (P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible
        A U N 4 hA hU (by omega) hGrow hMap hANine hUNine
        hLow4 hBack4 hZero)
  · exact scalar_nonzero_bit (backCarry U (N+1) 4) hBit hZero

private theorem third_nine_guard_filter
    (G E : Nat → Nat) (W : Nat)
    (hG : Admissible W G) (hW : 4≤W)
    (hGrow : carry G W=1)
    (hGE : ∀ m, m<W+1 → nextColumns G W m=E m)
    (hG0 : G 0=11) (hG1 : G 1=9) (hG2 : G 2=9)
    (hExcluded : E 3≠3 ∧ E 3≠8) :
    G 3≠12 ∧ G 3≠17 := by
  have hLow1 : carry G 1=1 := by
    change (G 0+carry G 0)/10=1
    rw [hG0]
    rfl
  have hLow2 : carry G 2=1 := by
    change (G 1+carry G 1)/10=1
    rw [hG1,hLow1]
    rfl
  have hLow3 : carry G 3=1 := by
    change (G 2+carry G 2)/10=1
    rw [hG2,hLow2]
    rfl
  have hBack3Bit := backCarry_bounded G W 3 hG.2.2.1
  have hBack4Bit := backCarry_bounded G W 4 hG.2.2.1
  have hBack2Eq := reflected_eq G W 2 hG (by omega)
  rw [hG2] at hBack2Eq
  have hBackJoin : backCarry G W 2=backCarry G W 3 :=
    hBack2Eq.trans (scalar_nine_bit (backCarry G W 3) hBack3Bit)
  have hLow4 : carry G 4=(G 3+1)/10 := by
    change (G 3+carry G 3)/10=(G 3+1)/10
    rw [hLow3]
  have hBack3Eq := reflected_eq G W 3 hG (by omega)
  have hRaw := growing_balance G W 3 hG (by decide) (by omega) hGrow
  change nextColumns G W 3+10*(carry G 4+backCarry G W 2)=
    G 3+G 2+carry G 3+backCarry G W 3 at hRaw
  rw [hGE 3 (by omega),hG2,hLow3,hBackJoin] at hRaw
  have hBalance : E 3+10*(carry G 4+backCarry G W 3)=
      G 3+10+backCarry G W 3 := by
    simpa only [Nat.add_assoc] using hRaw
  have hSplit := scalar_nine_second_split (G 3) (E 3) (carry G 4)
    (backCarry G W 3) (backCarry G W 4) (hG.2.2.1 3 (by omega))
    hBack3Bit hBack4Bit hLow4 hBack3Eq hBalance
  exact scalar_third_exclusions (G 3) (E 3) (backCarry G W 3)
    hSplit hExcluded.1 hExcluded.2

private theorem third_scalar_rows
    (x y r z h k j : Nat)
    (hh : h≤1) (hk : k≤1) (hj : j≤1)
    (hValues : x=5 ∨ x=6 ∨ x=9)
    (hFive : x=5 → h=1)
    (hFirst : x≤9 ∧ (x≤8 → y=2*x+1+h) ∧ (x=9 → h=0 ∧ y=9))
    (hMiddle : 1=(y+k)/10)
    (hEmitR : r=y%10+(y+k)%10)
    (hBackR : 0=(r+j)/10)
    (hEmitG : z=(r+1)%10+(r+j)%10) :
    (x=5 ∧ y=12 ∧ r=4+k ∧ z=9+2*k+j ∧ h=1) ∨
    (x=6 ∧ y=13 ∧ r=6+k ∧ z=13+2*k+j ∧ h=0) ∨
    (x=6 ∧ y=14 ∧ r=8 ∧ z=17+j ∧ h=1 ∧ k=0) ∨
    (x=6 ∧ y=14 ∧ r=9 ∧ z=9 ∧ h=1 ∧ k=1 ∧ j=0) ∨
    (x=9 ∧ y=9 ∧ r=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=0) := by
  rcases hValues with hX | hX | hX
  · have hH := hFive hX
    have hY : y=12 := by
      simpa only [hX,hH] using hFirst.2.1 (by rw [hX]; decide)
    obtain ⟨hR,hZ⟩ := scalar_after_twelve r z k j hk hj
      (by simpa only [hY] using hEmitR) hEmitG
    exact Or.inl ⟨hX,hY,hR,hZ,hH⟩
  · rcases scalar_bit_cases h hh with hH | hH
    · have hY : y=13 := by
        simpa only [hX,hH] using hFirst.2.1 (by rw [hX]; decide)
      obtain ⟨hR,hZ⟩ := scalar_after_thirteen r z k j hk hj
        (by simpa only [hY] using hEmitR) hEmitG
      exact Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH⟩)
    · have hY : y=14 := by
        simpa only [hX,hH] using hFirst.2.1 (by rw [hX]; decide)
      have hCases := scalar_after_fourteen r z k j hk hj
        (by simpa only [hY] using hEmitR) hBackR hEmitG
      rcases hCases with ⟨hR,hZ,hK⟩ | ⟨hR,hZ,hK,hJ⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)))
  · obtain ⟨hH,hY⟩ := hFirst.2.2 hX
    obtain ⟨hR,hZ,hK,hJ⟩ := scalar_after_nine r z k j hk hj
      (by simpa only [hY] using hMiddle)
      (by simpa only [hY] using hEmitR) hBackR hEmitG
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)))

private theorem third_nine_rows
    (x y r z h k j : Nat)
    (hRows : (x=5 ∧ y=12 ∧ r=4+k ∧ z=9+2*k+j ∧ h=1) ∨
    (x=6 ∧ y=13 ∧ r=6+k ∧ z=13+2*k+j ∧ h=0) ∨
    (x=6 ∧ y=14 ∧ r=8 ∧ z=17+j ∧ h=1 ∧ k=0) ∨
    (x=6 ∧ y=14 ∧ r=9 ∧ z=9 ∧ h=1 ∧ k=1 ∧ j=0) ∨
    (x=9 ∧ y=9 ∧ r=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=0))
    (hNine : z=9) :
    (x=5 ∧ y=12 ∧ r=4 ∧ h=1 ∧ k=0 ∧ j=0) ∨
    (x=6 ∧ y=14 ∧ r=9 ∧ h=1 ∧ k=1 ∧ j=0) ∨
    (x=9 ∧ y=9 ∧ r=9 ∧ h=0 ∧ k=1 ∧ j=0) := by
  rcases hRows with ⟨hX,hY,hR,hZ,hH⟩ | ⟨hX,hY,hR,hZ,hH⟩ |
    ⟨hX,hY,hR,hZ,hH,hK⟩ | ⟨hX,hY,hR,hZ,hH,hK,hJ⟩ |
    ⟨hX,hY,hR,hZ,hH,hK,hJ⟩
  · obtain ⟨hK,hJ⟩ := scalar_twelve_nine_bits k j (hZ.symm.trans hNine)
    have hR4 : r=4 := by simpa only [hK,Nat.add_zero] using hR
    exact Or.inl ⟨hX,hY,hR4,hH,hK,hJ⟩
  · exact False.elim (scalar_thirteen_not_nine k j (hZ.symm.trans hNine))
  · exact False.elim (scalar_seventeen_not_nine j (hZ.symm.trans hNine))
  · exact Or.inr (Or.inl ⟨hX,hY,hR,hH,hK,hJ⟩)
  · exact Or.inr (Or.inr ⟨hX,hY,hR,hH,hK,hJ⟩)

private theorem third_filtered_rows
    (x y r z h k j : Nat) (hk : k≤1) (hj : j≤1)
    (hNo : z≠12 ∧ z≠17)
    (hRows : (x=5 ∧ y=12 ∧ r=4+k ∧ z=9+2*k+j ∧ h=1) ∨
    (x=6 ∧ y=13 ∧ r=6+k ∧ z=13+2*k+j ∧ h=0) ∨
    (x=6 ∧ y=14 ∧ r=8 ∧ z=17+j ∧ h=1 ∧ k=0) ∨
    (x=6 ∧ y=14 ∧ r=9 ∧ z=9 ∧ h=1 ∧ k=1 ∧ j=0) ∨
    (x=9 ∧ y=9 ∧ r=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=0)) :
    (x=5 ∧ y=12 ∧ r=4+k ∧ z=9+2*k+j ∧ h=1 ∧ k+j≤1) ∨
    (x=6 ∧ y=13 ∧ r=6+k ∧ z=13+2*k+j ∧ h=0) ∨
    (x=6 ∧ y=14 ∧ r=8 ∧ z=18 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (x=6 ∧ y=14 ∧ r=9 ∧ z=9 ∧ h=1 ∧ k=1 ∧ j=0) ∨
    (x=9 ∧ y=9 ∧ r=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=0) := by
  rcases hRows with ⟨hX,hY,hR,hZ,hH⟩ | ⟨hX,hY,hR,hZ,hH⟩ |
    ⟨hX,hY,hR,hZ,hH,hK⟩ | ⟨hX,hY,hR,hZ,hH,hK,hJ⟩ |
    ⟨hX,hY,hR,hZ,hH,hK,hJ⟩
  · have hTail := scalar_twelve_filter z k j hk hj hZ hNo.1
    exact Or.inl ⟨hX,hY,hR,hZ,hH,hTail⟩
  · exact Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH⟩)
  · obtain ⟨hZ18,hJ⟩ := scalar_seventeen_filter z j hj hZ hNo.2
    exact Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ18,hH,hK,hJ⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)))

private theorem actual_third_profile
    (t ell W : Nat) (d e g p : Nat → Nat) (L : Nat)
    (hK3 : K3NotNine t ell W d e g)
    (hHistory : EarlierHistory t W g p L)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hEleven : columnSum g W 0=11) (hGNine : columnSum g W 1=9)
    (hGTwo : columnSum g W 2=9)
    (hData : let u := columnSum p L
    let G := columnSum g W
    let h := carry u (L-3)
    let k := carry (T u L) (L-3)
    let j := carry (R u L) (L-3)
    T u L 1=17 ∧ R u L 1=14 ∧
    carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=1 ∧
    carry u (L-2)=1 ∧ carry (T u L) (L-2)=0 ∧
    carry (R u L) (L-2)=1 ∧
    (u 2=9 ∨ u 2=12 ∨ u 2=13 ∨ u 2=14) ∧
    h≤1 ∧ k≤1 ∧ j≤1 ∧
    carry u 3=u 2/10 ∧ carry (T u L) 3=(T u L 2+1)/10 ∧
    carry (R u L) 3=1 ∧
    (G 2≠3 ∧ G 2≠8 ∧ G 2≠12 ∧ G 2≠17 ∧ G 2≠18) ∧
    ((u 2=9 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=9 ∧ G 2=0 ∧ h=0 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=10 ∧ G 2=1+j ∧ h=0 ∧ k=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=11 ∧ G 2=4 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=12 ∧ G 2=5+j ∧ h=1 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=13 ∧ G 2=7 ∧ h=0 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧ G 2=9+j ∧ h=0 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=15 ∧ G 2=11 ∧ h=1 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=16 ∧ G 2=13+j ∧ h=1 ∧ k=1) ∨
    (u 2=14 ∧ T u L 2=8 ∧ R u L 2=17 ∧ G 2=15+j ∧ h=0 ∧ k=0) ∨
    (u 2=14 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1)) ∧
    (G 2=9 → u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=1 ∧
      h=0 ∧ k=1 ∧ j=0) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
      carry (columnSum a N) N=1 ∧
      (∀ m, m<L → nextColumns (columnSum a N) N m=u m) ∧
      columnSum a N 1=7+9*backCarry (columnSum a N) N 1 ∧
      carry (columnSum a N) 2=backCarry (columnSum a N) N 1 ∧
      columnSum a N 2=(u 2-7)+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2) :
    let U := columnSum p L
    let G := columnSum g W
    let h := backCarry U L 4
    let k := backCarry (T U L) L 4
    let j := backCarry (R U L) L 4
    (U 3=5 ∨ U 3=6 ∨ U 3=9) ∧ h≤1 ∧ k≤1 ∧ j≤1 ∧
    carry U 4=(U 3+1)/10 ∧ carry (T U L) 4=T U L 3/10 ∧
    carry (R U L) 4=(R U L 3+1)/10 ∧
    (U 3=5 → h=1) ∧
    (G 3≠12 ∧ G 3≠17) ∧
    ((U 3=5 ∧ T U L 3=12 ∧ R U L 3=4+k ∧ G 3=9+2*k+j ∧ h=1 ∧ k+j≤1) ∨
    (U 3=6 ∧ T U L 3=13 ∧ R U L 3=6+k ∧ G 3=13+2*k+j ∧ h=0) ∨
    (U 3=6 ∧ T U L 3=14 ∧ R U L 3=8 ∧ G 3=18 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (U 3=6 ∧ T U L 3=14 ∧ R U L 3=9 ∧ G 3=9 ∧ h=1 ∧ k=1 ∧ j=0) ∨
    (U 3=9 ∧ T U L 3=9 ∧ R U L 3=9 ∧ G 3=9 ∧ h=0 ∧ k=1 ∧ j=0)) ∧
    (G 3=9 →
      (U 3=5 ∧ T U L 3=12 ∧ R U L 3=4 ∧ carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=0 ∧ h=1 ∧ k=0 ∧ j=0) ∨
      (U 3=6 ∧ T U L 3=14 ∧ R U L 3=9 ∧ carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=1 ∧ h=1 ∧ k=1 ∧ j=0) ∨
      (U 3=9 ∧ T U L 3=9 ∧ R U L 3=9 ∧ carry U 4=1 ∧ carry (T U L) 4=0 ∧ carry (R U L) 4=1 ∧ h=0 ∧ k=1 ∧ j=0)) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      let A := columnSum a N
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧ carry A N=1 ∧
      (∀ m, m<L → nextColumns A N m=U m) ∧
      A 1=7+9*backCarry A N 1 ∧ carry A 2=backCarry A N 1 ∧
      A 2=6+9*backCarry A N 2 ∧ carry A 3=backCarry A N 2 ∧
      U 3+10*carry A 4=A 3+6+backCarry A N 3 ∧
      (U 3=5 → A 2=15 ∧ A 3=9 ∧ carry A 3=1 ∧ carry A 4=1 ∧
        backCarry A N 3=0 ∧ backCarry A N 4=0) ∧
      (U 3=6 →
        (A 3=0 ∧ carry A 4=0 ∧ backCarry A N 3=0) ∨
        (A 2=15 ∧ A 3=9 ∧ carry A 3=1 ∧ carry A 4=1 ∧
          backCarry A N 3=1 ∧ backCarry A N 4=1)) ∧
      (U 3=9 → A 3=3+9*backCarry A N 3 ∧
        carry A 4=backCarry A N 3) := by
  let U := columnSum p L
  let G := columnSum g W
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
    have hmap := hHistory.2.2.2.1 m (by omega)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hmap
  rcases hData with
    ⟨_hT1,_hR1,_hULow2,_hTLow2,_hRLow2,_hUBack2,_hTBack2,_hRBack2,
      _hUValues,_hh2,_hk2,_hj2,_hUFormula,_hTFormula,_hRFormula,
      _hExcluded,_hOldRows,hSelected,
      a,N,ha,hWidthGrow,hGrow,hActualMap,hA1,hALow2,hA2,hALow3⟩
  obtain ⟨hU13,_hT6,_hR14,hULow3,hTLow3,hRLow3,hB0,hB1,hB2⟩ :=
    hSelected hGTwo
  have hUBack3 : backCarry U L 3=0 := hB0
  have hTBack3 : backCarry (T U L) L 3=1 := hB1
  have hRBack3 : backCarry (R U L) L 3=0 := hB2
  let A := columnSum a N
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  have hN : 5≤N := by omega
  have hPrevious : A 2=6+9*backCarry A N 2 := by
    simpa only [hU13] using hA2
  have hPhases := incoming_third_phases A N (U 3) hA hN hGrow
    hPrevious hALow3 (hActualMap 3 (by omega))
  have hh := backCarry_bounded U L 4 hU.2.2.1
  have hk := backCarry_bounded (T U L) L 4 hT.2.2.1
  have hj := backCarry_bounded (R U L) L 4 hR.2.2.1
  have hRefU := reflected_eq U L 3 hU (by omega)
  rw [hUBack3] at hRefU
  have hRefT := reflected_eq (T U L) L 3 hT (by omega)
  rw [hTBack3] at hRefT
  have hRefR := reflected_eq (R U L) L 3 hR (by omega)
  rw [hRBack3] at hRefR
  have hEmitT : T U L 3=(U 3+1)%10+(U 3+backCarry U L 4)%10 := by
    simpa only [hULow3] using nongrowing_eq U L 3 hU (by omega) hcU
  have hEmitR : R U L 3=T U L 3%10+
      (T U L 3+backCarry (T U L) L 4)%10 := by
    simpa only [hTLow3,Nat.add_zero] using
      nongrowing_eq (T U L) L 3 hT (by omega) hcT
  have hEmitG : G 3=(R U L 3+1)%10+
      (R U L 3+backCarry (R U L) L 4)%10 := by
    have he := nongrowing_eq (R U L) L 3 hR (by omega) hcR
    change Q U L 3=(R U L 3+carry (R U L) 3)%10+
      (R U L 3+backCarry (R U L) L 4)%10 at he
    rw [hQMap 3 (by omega),hRLow3] at he
    exact he
  have hFirst := scalar_third_first_window (U 3) (backCarry U L 4)
    (T U L 3) hh hRefU hEmitT
  have hRUpper := scalar_third_reflected_zero (R U L 3)
    (backCarry (R U L) L 4) hRefR
  have hMiddle := scalar_third_middle_window (T U L 3)
    (backCarry (T U L) L 4) (R U L 3) hk hRefT hEmitR hRUpper
  have hValues := scalar_third_values (U 3) (backCarry U L 4)
    (T U L 3) hh hPhases.1 hFirst.1 hFirst.2.1 hMiddle
  have hFive : U 3=5 → backCarry U L 4=1 := by
    intro hFiveValue
    obtain ⟨_hA2,hA3,_hLow3,hLow4,hBack3,hBack4⟩ := hPhases.2.2.1 hFiveValue
    have hUNext : Admissible (N+1) U := by
      simpa only [hWidthGrow] using hU
    have hWholeMap : ∀ m, m<N+1 → nextColumns A N m=U m := by
      intro m hm
      exact hActualMap m (by simpa only [hWidthGrow] using hm)
    have hReflected := incoming_five_reflected_one A U N hA hUNext hN
      hGrow hWholeMap hA3 hLow4 hBack3 hBack4
    simpa only [hWidthGrow] using hReflected
  have hRawRows := third_scalar_rows (U 3) (T U L 3) (R U L 3) (G 3)
    (backCarry U L 4) (backCarry (T U L) L 4) (backCarry (R U L) L 4)
    hh hk hj hValues hFive hFirst hRefT hEmitR hRefR hEmitG
  let E := columnSum e ell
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
  have hExcluded : E 3≠3 ∧ E 3≠8 := by
    have hx := hProfile.three (by rfl) 3 (by omega)
    exact ⟨hx.2.2.1,hx.2.2.2.1⟩
  have hNo := third_nine_guard_filter G E W hG (by omega) hGrowG hGE
    hEleven hGNine hGTwo hExcluded
  have hRows := third_filtered_rows (U 3) (T U L 3) (R U L 3) (G 3)
    (backCarry U L 4) (backCarry (T U L) L 4) (backCarry (R U L) L 4)
    hk hj hNo hRawRows
  have hULow4 : carry U 4=(U 3+1)/10 := by
    change (U 3+carry U 3)/10=(U 3+1)/10
    rw [hULow3]
  have hTLow4 : carry (T U L) 4=T U L 3/10 := by
    change (T U L 3+carry (T U L) 3)/10=T U L 3/10
    rw [hTLow3,Nat.add_zero]
  have hRLow4 : carry (R U L) 4=(R U L 3+1)/10 := by
    change (R U L 3+carry (R U L) 3)/10=(R U L 3+1)/10
    rw [hRLow3]
  have hNine : G 3=9 →
      (U 3=5 ∧ T U L 3=12 ∧ R U L 3=4 ∧ carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=0 ∧ backCarry U L 4=1 ∧ backCarry (T U L) L 4=0 ∧ backCarry (R U L) L 4=0) ∨
      (U 3=6 ∧ T U L 3=14 ∧ R U L 3=9 ∧ carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=1 ∧ backCarry U L 4=1 ∧ backCarry (T U L) L 4=1 ∧ backCarry (R U L) L 4=0) ∨
      (U 3=9 ∧ T U L 3=9 ∧ R U L 3=9 ∧ carry U 4=1 ∧ carry (T U L) 4=0 ∧ carry (R U L) 4=1 ∧ backCarry U L 4=0 ∧ backCarry (T U L) L 4=1 ∧ backCarry (R U L) L 4=0) := by
    intro hGNine
    have hCases := third_nine_rows (U 3) (T U L 3) (R U L 3) (G 3)
      (backCarry U L 4) (backCarry (T U L) L 4) (backCarry (R U L) L 4)
      hRawRows hGNine
    rcases hCases with ⟨hX,hY,hR3,hH,hK,hJ⟩ |
      ⟨hX,hY,hR3,hH,hK,hJ⟩ | ⟨hX,hY,hR3,hH,hK,hJ⟩
    · exact Or.inl ⟨hX,hY,hR3,
        by simpa only [hX] using hULow4,
        by simpa only [hY] using hTLow4,
        by simpa only [hR3] using hRLow4,hH,hK,hJ⟩
    · exact Or.inr (Or.inl ⟨hX,hY,hR3,
        by simpa only [hX] using hULow4,
        by simpa only [hY] using hTLow4,
        by simpa only [hR3] using hRLow4,hH,hK,hJ⟩)
    · exact Or.inr (Or.inr ⟨hX,hY,hR3,
        by simpa only [hX] using hULow4,
        by simpa only [hY] using hTLow4,
        by simpa only [hR3] using hRLow4,hH,hK,hJ⟩)
  exact ⟨hValues,hh,hk,hj,hULow4,hTLow4,hRLow4,hFive,hNo,hRows,hNine,
    a,N,ha,hWidthGrow,hGrow,hActualMap,hA1,hALow2,hPrevious,hALow3,
    hPhases.2.1,hPhases.2.2.1,hPhases.2.2.2.1,hPhases.2.2.2.2⟩

theorem global_not_nine_three_nongrowing_nine_eight_nine_third_profile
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
      columnSum g W 1∈[0,2,3,9,14]) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
    columnSum g W 0=11 →
    carry (columnSum p L) L=0 →
    carry (T (columnSum p L) L) L=0 →
    carry (R (columnSum p L) L) L=0 →
    columnSum g W 1=9 → columnSum p L 1=8 →
    let u := columnSum p L
    let G := columnSum g W
    let h := carry u (L-3)
    let k := carry (T u L) (L-3)
    let j := carry (R u L) (L-3)
    T u L 1=17 ∧ R u L 1=14 ∧
    carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=1 ∧
    carry u (L-2)=1 ∧ carry (T u L) (L-2)=0 ∧
    carry (R u L) (L-2)=1 ∧
    (u 2=9 ∨ u 2=12 ∨ u 2=13 ∨ u 2=14) ∧
    h≤1 ∧ k≤1 ∧ j≤1 ∧
    carry u 3=u 2/10 ∧ carry (T u L) 3=(T u L 2+1)/10 ∧
    carry (R u L) 3=1 ∧
    (G 2≠3 ∧ G 2≠8 ∧ G 2≠12 ∧ G 2≠17 ∧ G 2≠18) ∧
    ((u 2=9 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=9 ∧ G 2=0 ∧ h=0 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=10 ∧ G 2=1+j ∧ h=0 ∧ k=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=11 ∧ G 2=4 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=12 ∧ G 2=5+j ∧ h=1 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=13 ∧ G 2=7 ∧ h=0 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧ G 2=9+j ∧ h=0 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=15 ∧ G 2=11 ∧ h=1 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=16 ∧ G 2=13+j ∧ h=1 ∧ k=1) ∨
    (u 2=14 ∧ T u L 2=8 ∧ R u L 2=17 ∧ G 2=15+j ∧ h=0 ∧ k=0) ∨
    (u 2=14 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1)) ∧
    (G 2=9 → u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=1 ∧
      h=0 ∧ k=1 ∧ j=0) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
      carry (columnSum a N) N=1 ∧
      (∀ m, m<L → nextColumns (columnSum a N) N m=u m) ∧
      columnSum a N 1=7+9*backCarry (columnSum a N) N 1 ∧
      carry (columnSum a N) 2=backCarry (columnSum a N) N 1 ∧
      columnSum a N 2=(u 2-7)+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
    columnSum g W 0=11 →
    carry (columnSum p L) L=0 →
    carry (T (columnSum p L) L) L=0 →
    carry (R (columnSum p L) L) L=0 →
    columnSum g W 1=9 → columnSum p L 1=8 → columnSum g W 2=9 →
    let U := columnSum p L
    let G := columnSum g W
    let h := backCarry U L 4
    let k := backCarry (T U L) L 4
    let j := backCarry (R U L) L 4
    (U 3=5 ∨ U 3=6 ∨ U 3=9) ∧ h≤1 ∧ k≤1 ∧ j≤1 ∧
    carry U 4=(U 3+1)/10 ∧ carry (T U L) 4=T U L 3/10 ∧
    carry (R U L) 4=(R U L 3+1)/10 ∧
    (U 3=5 → h=1) ∧
    (G 3≠12 ∧ G 3≠17) ∧
    ((U 3=5 ∧ T U L 3=12 ∧ R U L 3=4+k ∧ G 3=9+2*k+j ∧ h=1 ∧ k+j≤1) ∨
    (U 3=6 ∧ T U L 3=13 ∧ R U L 3=6+k ∧ G 3=13+2*k+j ∧ h=0) ∨
    (U 3=6 ∧ T U L 3=14 ∧ R U L 3=8 ∧ G 3=18 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (U 3=6 ∧ T U L 3=14 ∧ R U L 3=9 ∧ G 3=9 ∧ h=1 ∧ k=1 ∧ j=0) ∨
    (U 3=9 ∧ T U L 3=9 ∧ R U L 3=9 ∧ G 3=9 ∧ h=0 ∧ k=1 ∧ j=0)) ∧
    (G 3=9 →
      (U 3=5 ∧ T U L 3=12 ∧ R U L 3=4 ∧ carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=0 ∧ h=1 ∧ k=0 ∧ j=0) ∨
      (U 3=6 ∧ T U L 3=14 ∧ R U L 3=9 ∧ carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=1 ∧ h=1 ∧ k=1 ∧ j=0) ∨
      (U 3=9 ∧ T U L 3=9 ∧ R U L 3=9 ∧ carry U 4=1 ∧ carry (T U L) 4=0 ∧ carry (R U L) 4=1 ∧ h=0 ∧ k=1 ∧ j=0)) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      let A := columnSum a N
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧ carry A N=1 ∧
      (∀ m, m<L → nextColumns A N m=U m) ∧
      A 1=7+9*backCarry A N 1 ∧ carry A 2=backCarry A N 1 ∧
      A 2=6+9*backCarry A N 2 ∧ carry A 3=backCarry A N 2 ∧
      U 3+10*carry A 4=A 3+6+backCarry A N 3 ∧
      (U 3=5 → A 2=15 ∧ A 3=9 ∧ carry A 3=1 ∧ carry A 4=1 ∧
        backCarry A N 3=0 ∧ backCarry A N 4=0) ∧
      (U 3=6 →
        (A 3=0 ∧ carry A 4=0 ∧ backCarry A N 3=0) ∨
        (A 2=15 ∧ A 3=9 ∧ carry A 3=1 ∧ carry A 4=1 ∧
          backCarry A N 3=1 ∧ backCarry A N 4=1)) ∧
      (U 3=9 → A 3=3+9*backCarry A N 3 ∧
        carry A 4=backCarry A N 3) := by
  have hParent := global_not_nine_three_nongrowing_nine_eight_correlated_profile
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGNine hUEight hGTwo
  exact actual_third_profile t ell W d e g p L hK3 hHistory hcU hcT hcR
    hEleven hGNine hGTwo
    (hParent.2 p L hHistory hEleven hcU hcT hcR hGNine hUEight)

#print axioms global_not_nine_three_nongrowing_nine_eight_nine_third_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingNineEightNineThirdProfile
