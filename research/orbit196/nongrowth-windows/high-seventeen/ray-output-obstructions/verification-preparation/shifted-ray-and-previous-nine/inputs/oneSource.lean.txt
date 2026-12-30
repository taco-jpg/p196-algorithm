import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. A matched base-one growing input with current output eleven forces the exact current/next carry frame. No finite-ray theorem or actual196 branch is applied here. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingMatchedOneEleven

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)
private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem one_eleven_scalar (v b bn n h o : Nat)
    (hv : v≤18) (hb : b≤1) (hbn : bn≤1)
    (hBackLow : 10*b≤v+bn) (_hBackHigh : v+bn≤10*b+9)
    (hGrow : 11+10*n=v+1+b) (hColumn : o+10*n=v+h)
    (hOutput : o≤9) :
    h=0 ∧ v=9 ∧ n=0 ∧ b=1 ∧ bn=1 := by
  have hn : n=0 := by omega
  have hvLower : 9≤v := by omega
  have hvUpper : v≤9 := by omega
  exact ⟨by omega,by omega,hn,by omega,by omega⟩

theorem growing_matched_one_eleven_frame
    (q : Nat → Nat) (L i h : Nat)
    (hq : Admissible L q)
    (hRoom : 0<i ∧ i<L)
    (hGrow : carry q L=1)
    (hMatched : q (i-1)=1+9*h ∧ carry q i=h ∧
      backCarry q L (i-1)=h)
    (hOutput : nextColumns q L i=11) :
    h=0 ∧ q i=9 ∧ carry q i=0 ∧ carry q (i+1)=0 ∧
    backCarry q L i=1 ∧ backCarry q L (i+1)=1 := by
  obtain ⟨hPrevious,hLow,hBackPrevious⟩ := hMatched
  have hBalance := growing_balance q L i hq hRoom.1 hRoom.2 hGrow
  rw [hOutput] at hBalance
  have hGrowing : 11+10*carry q (i+1)=q i+1+backCarry q L i := by omega
  have hColumn := column_equation q i
  change output q i+10*carry q (i+1)=q i+carry q i at hColumn
  rw [hLow] at hColumn
  have hBound := hq.2.2.1 i hRoom.2
  have hBit := back_bit q L i hq
  have hNextBit := back_bit q L (i+1) hq
  have hBackColumn := back_column_equation q L i hq.2.2.2.1 hRoom.2
  change backOutput q L i+10*backCarry q L i =
    q i+backCarry q L (i+1) at hBackColumn
  have hBackOutput : backOutput q L i≤9 := output_bounded q (L-1-i)
  have hOutBound := output_bounded q i
  obtain ⟨hZero,hNine,hLowNext,hBack,hBackNext⟩ :=
    one_eleven_scalar (q i) (backCarry q L i) (backCarry q L (i+1))
      (carry q (i+1)) h (output q i)
      hBound hBit hNextBit (by omega) (by omega) hGrowing hColumn hOutBound
  exact ⟨hZero,hNine,hLow.trans hZero,hLowNext,hBack,hBackNext⟩

#print axioms growing_matched_one_eleven_frame
end P196.Direct196Nongrowth.GrowingMatchedOneEleven
