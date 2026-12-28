import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Exact thirteen correlated predecessor profiles for the four allowed D values. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingFollowingFourD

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

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

private theorem repair_first_ae
    (A E D an ab ax en eb ex : Nat)
    (hA : A≤18 ∧ an≤1 ∧ ab≤1 ∧ ax≤1 ∧
      10*an≤A ∧ A≤10*an+9 ∧ 10*ab≤A+ax ∧ A+ax≤10*ab+9)
    (hE : E≤18 ∧ en≤1 ∧ eb≤1 ∧ ex≤1 ∧
      10*en≤E+1 ∧ E+1≤10*en+9 ∧ 10*eb≤E+ex ∧ E+ex≤10*eb+9)
    (hD : 4≤D ∧ D≤9)
    (hAE : E+10*(an+0)=A+8+0+ab)
    (hED : D+10*(en+1)=E+11+1+eb) :
    en=1 ∧ eb=1 ∧ E=D+7 ∧ an=ab ∧ A+1=D+9*ab := by
  omega

private theorem repair_second_ae
    (A E D an ax en eb ex : Nat)
    (hA : A≤18 ∧ an≤1 ∧ ax≤1 ∧
      10*an≤A+1 ∧ A+1≤10*an+9 ∧ A+ax≤9)
    (hE : E≤18 ∧ en≤1 ∧ eb≤1 ∧ ex≤1 ∧
      10*en≤E ∧ E≤10*en+9 ∧ 10*eb≤E+ex ∧ E+ex≤10*eb+9)
    (hD : 4≤D ∧ D≤9)
    (hAE : E+10*(an+0)=A+9+1+0)
    (hED : D+10*(en+0)=E+2+0+eb) :
    an=0 ∧ en=1 ∧ eb=1 ∧ E=D+7 ∧ A+3=D := by
  omega

private theorem repair_first_f_balance
    (F P l pb b A n : Nat)
    (hPhase : (P=5 ∧ l=0 ∧ pb=0) ∨ (P=14 ∧ l=1 ∧ pb=1))
    (hEq : A+10*(n+pb)=F+P+l+b) :
    A+10*n=F+5+b := by
  rcases hPhase with h | h <;> omega

private theorem repair_second_f_balance
    (F P l pb b A n : Nat)
    (hPhase : (P=6 ∧ l=0 ∧ pb=0) ∨ (P=15 ∧ l=1 ∧ pb=1))
    (hEq : A+10*(n+pb)=F+P+l+b) :
    A+10*n=F+6+b := by
  rcases hPhase with h | h <;> omega


private theorem repair_first_f_rows
    (F A D n b x l c : Nat)
    (hF : F≤18 ∧ n≤1 ∧ b≤1 ∧ x≤1 ∧ l≤1 ∧
      10*n≤F+l ∧ F+l≤10*n+9 ∧ 10*b≤F+x ∧ F+x≤10*b+9)
    (hc : c≤1) (hD : D=4 ∨ D=5 ∨ D=6 ∨ D=9)
    (hA : A+1=D+9*c) (hEq : A+10*n=F+5+b) :
    (F=0 ∧ A=5 ∧ D=6 ∧ n=0 ∧ b=0 ∧ c=0) ∨
    (F=3 ∧ A=8 ∧ D=9 ∧ n=0 ∧ b=0 ∧ c=0) ∨
    (F=7 ∧ A=12 ∧ D=4 ∧ n=0 ∧ b=0 ∧ c=1) ∨
    (F=8 ∧ A=13 ∧ D=5 ∧ n=0 ∧ b=0 ∧ c=1) ∨
    (F=9 ∧ A=14 ∧ D=6 ∧ n=0 ∧ b=0 ∧ c=1 ∧ l=0 ∧ x=0) ∨
    (F=12 ∧ A=8 ∧ D=9 ∧ n=1 ∧ b=1 ∧ c=0) ∨
    (F=16 ∧ A=12 ∧ D=4 ∧ n=1 ∧ b=1 ∧ c=1) ∨
    (F=17 ∧ A=13 ∧ D=5 ∧ n=1 ∧ b=1 ∧ c=1) ∨
    (F=18 ∧ A=14 ∧ D=6 ∧ n=1 ∧ b=1 ∧ c=1) ∨
    (F=9 ∧ A=4 ∧ D=5 ∧ n=1 ∧ b=0 ∧ c=0 ∧ l=1 ∧ x=0) ∨
    (F=9 ∧ A=5 ∧ D=6 ∧ n=1 ∧ b=1 ∧ c=0 ∧ l=1 ∧ x=1) := by
  have hn : n=0 ∨ n=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hD with rfl | rfl | rfl | rfl
  · rcases hcCases with rfl | rfl
    · have hAValue : A=3 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · omega
        · omega
      · rcases hb with rfl | rfl
        · omega
        · omega
    · have hAValue : A=12 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=7 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=16 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))
  · rcases hcCases with rfl | rfl
    · have hAValue : A=4 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · omega
        · omega
      · rcases hb with rfl | rfl
        · have hFValue : F=9 := by omega
          subst F
          have hlValue : l=1 := by omega
          have hxValue : x=0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩))))))))))
        · omega
    · have hAValue : A=13 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=8 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=17 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))))))))
  · rcases hcCases with rfl | rfl
    · have hAValue : A=5 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=0 := by omega
          subst F
          exact Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=9 := by omega
          subst F
          have hlValue : l=1 := by omega
          have hxValue : x=1 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩))))))))))
    · have hAValue : A=14 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=9 := by omega
          subst F
          have hlValue : l=0 := by omega
          have hxValue : x=0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩)))))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=18 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))))
  · rcases hcCases with rfl | rfl
    · have hAValue : A=8 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=3 := by omega
          subst F
          exact Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=12 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))))))
    · have hAValue : A=17 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · omega
        · omega
      · rcases hb with rfl | rfl
        · omega
        · omega

private theorem repair_second_f_rows
    (F A D n b x l : Nat)
    (hF : F≤18 ∧ n≤1 ∧ b≤1 ∧ x≤1 ∧ l≤1 ∧
      10*n≤F+l ∧ F+l≤10*n+9 ∧ 10*b≤F+x ∧ F+x≤10*b+9)
    (hD : D=4 ∨ D=5 ∨ D=6 ∨ D=9)
    (hA : A+3=D) (hEq : A+10*n=F+6+b) :
    (F=0 ∧ A=6 ∧ D=9 ∧ n=0 ∧ b=0) ∨
    (F=9 ∧ A=6 ∧ D=9 ∧ n=1 ∧ b=1 ∧ l=1 ∧ x=1) := by
  have hn : n=0 ∨ n=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  rcases hD with rfl | rfl | rfl | rfl
  · have hAValue : A=1 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · omega
      · omega
    · rcases hb with rfl | rfl
      · omega
      · omega
  · have hAValue : A=2 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · omega
      · omega
    · rcases hb with rfl | rfl
      · omega
      · omega
  · have hAValue : A=3 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · omega
      · omega
    · rcases hb with rfl | rfl
      · omega
      · omega
  · have hAValue : A=6 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · have hFValue : F=0 := by omega
        subst F
        exact Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)
      · omega
    · rcases hb with rfl | rfl
      · omega
      · have hFValue : F=9 := by omega
        subst F
        have hlValue : l=1 := by omega
        have hxValue : x=1 := by omega
        exact Or.inr (⟨rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩)

theorem three_growing_following_four_D_profiles
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hGrowth : carry f N=1 ∧ carry a (N+1)=1 ∧ carry e (N+2)=1)
    (hMaps : nextColumns f N i=a i ∧ nextColumns a (N+1) i=e i ∧
      nextColumns e (N+2) i=d i)
    (hDOptions : d i=4 ∨ d i=5 ∨ d i=6 ∨ d i=9)
    (hPreviousBackA : backCarry a (N+1) (i-1)=0)
    (hPrevious :
      ((((f (i-1)=5 ∧ carry f i=0 ∧ backCarry f N (i-1)=0) ∨
         (f (i-1)=14 ∧ carry f i=1 ∧ backCarry f N (i-1)=1)) ∧
        a (i-1)=8 ∧ e (i-1)=11 ∧ carry a i=0 ∧ carry e i=1 ∧
        backCarry e (N+2) (i-1)=1) ∨
       (((f (i-1)=6 ∧ carry f i=0 ∧ backCarry f N (i-1)=0) ∨
         (f (i-1)=15 ∧ carry f i=1 ∧ backCarry f N (i-1)=1)) ∧
        a (i-1)=9 ∧ e (i-1)=2 ∧ carry a i=1 ∧ carry e i=0 ∧
        backCarry e (N+2) (i-1)=0 ∧ backCarry a (N+1) i=0))) :
    carry e (i+1)=1 ∧ backCarry e (N+2) i=1 ∧
    ((f i=0 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=3 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=7 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=8 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5) ∧ backCarry f N (i+1)=0) ∨
      (f i=12 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=16 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=17 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=18 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=4 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f N (i+1)=0) ∨
      (f i=9 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f N (i+1)=1) ∨
      (f i=0 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=6 ∨ f (i-1)=15)) ∨
      (f i=9 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=15) ∧ backCarry f N (i+1)=1)) := by
  have hRoomA : i<N+1 := Nat.lt_trans hRoom.2 (Nat.lt_succ_self N)
  have hRoomE : i<N+2 := Nat.lt_trans hRoomA (Nat.lt_succ_self (N+1))
  have hFC := column_constraints f N i hf hRoom.2
  have hAC := column_constraints a (N+1) i ha hRoomA
  have hEC := column_constraints e (N+2) i he hRoomE
  have hFA := growing_balance f N i hf hRoom.1 hRoom.2 hGrowth.1
  have hAE := growing_balance a (N+1) i ha hRoom.1 hRoomA hGrowth.2.1
  have hED := growing_balance e (N+2) i he hRoom.1 hRoomE hGrowth.2.2
  rw [hMaps.1] at hFA
  rw [hMaps.2.1,hPreviousBackA] at hAE
  rw [hMaps.2.2] at hED
  have hDInterval : 4≤d i ∧ d i≤9 := by
    rcases hDOptions with h | h | h | h
    · rw [h]; exact ⟨by decide,by decide⟩
    · rw [h]; exact ⟨by decide,by decide⟩
    · rw [h]; exact ⟨by decide,by decide⟩
    · rw [h]; exact ⟨by decide,by decide⟩
  rcases hPrevious with hFirst | hSecond
  · rcases hFirst with ⟨hFPhase,hPrevA,hPrevE,hLowA,hLowE,hBackE⟩
    rw [hLowA] at hAC
    rw [hLowE] at hEC
    rw [hPrevA,hLowA] at hAE
    rw [hPrevE,hLowE,hBackE] at hED
    have hAEProfile := repair_first_ae
      (a i) (e i) (d i) (carry a (i+1)) (backCarry a (N+1) i) (backCarry a (N+1) (i+1))
      (carry e (i+1)) (backCarry e (N+2) i) (backCarry e (N+2) (i+1))
      ⟨hAC.1,hAC.2.2.1,hAC.2.2.2.1,hAC.2.2.2.2.1,hAC.2.2.2.2.2.1,hAC.2.2.2.2.2.2.1,hAC.2.2.2.2.2.2.2.1,hAC.2.2.2.2.2.2.2.2⟩
      ⟨hEC.1,hEC.2.2.1,hEC.2.2.2.1,hEC.2.2.2.2.1,hEC.2.2.2.2.2.1,hEC.2.2.2.2.2.2.1,hEC.2.2.2.2.2.2.2.1,hEC.2.2.2.2.2.2.2.2⟩
      hDInterval hAE hED
    rcases hAEProfile with ⟨hENext,hEBack,hERel,hANeq,hARel⟩
    have hFBalance := repair_first_f_balance
      (f i) (f (i-1)) (carry f i) (backCarry f N (i-1))
      (backCarry f N i) (a i) (carry f (i+1)) hFPhase hFA
    have hRows := repair_first_f_rows
      (f i) (a i) (d i) (carry f (i+1)) (backCarry f N i)
      (backCarry f N (i+1)) (carry f i) (backCarry a (N+1) i)
      ⟨hFC.1,hFC.2.2.1,hFC.2.2.2.1,hFC.2.2.2.2.1,hFC.2.1,hFC.2.2.2.2.2.1,hFC.2.2.2.2.2.2.1,hFC.2.2.2.2.2.2.2.1,hFC.2.2.2.2.2.2.2.2⟩ hAC.2.2.2.1 hDOptions hARel hFBalance
    have hParent : f (i-1)=5 ∨ f (i-1)=14 :=
      hFPhase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hPhaseZero : carry f i=0 → f (i-1)=5 := by
      intro hZero
      rcases hFPhase with h | h
      · exact h.1
      · cases (h.2.1.symm.trans hZero)
    have hPhaseOne : carry f i=1 → f (i-1)=14 := by
      intro hOne
      rcases hFPhase with h | h
      · cases (h.2.1.symm.trans hOne)
      · exact h.1
    refine ⟨hENext,hEBack,?_⟩
    rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
    · rcases h0 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=13 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩)
    · rcases h1 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=16 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩))
    · rcases h2 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=11 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩)))
    · rcases h3 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=12 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩))))
    · rcases h4 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue,hLowValue,hNextBackValue⟩
      have hEValue : e i=13 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hPhaseZero hLowValue,hNextBackValue⟩)))))
    · rcases h5 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=16 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩))))))
    · rcases h6 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=11 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩)))))))
    · rcases h7 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=12 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩))))))))
    · rcases h8 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue⟩
      have hEValue : e i=13 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hParent⟩)))))))))
    · rcases h9 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue,hLowValue,hNextBackValue⟩
      have hEValue : e i=12 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hPhaseOne hLowValue,hNextBackValue⟩))))))))))
    · rcases h10 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hABValue,hLowValue,hNextBackValue⟩
      have hEValue : e i=13 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq.trans hABValue,hABValue,hPhaseOne hLowValue,hNextBackValue⟩)))))))))))
  · rcases hSecond with ⟨hFPhase,hPrevA,hPrevE,hLowA,hLowE,hBackE,hBackA⟩
    rw [hLowA,hBackA] at hAC
    rw [hLowE] at hEC
    rw [hPrevA,hLowA,hBackA] at hAE
    rw [hPrevE,hLowE,hBackE] at hED
    have hAEProfile := repair_second_ae
      (a i) (e i) (d i) (carry a (i+1)) (backCarry a (N+1) (i+1))
      (carry e (i+1)) (backCarry e (N+2) i) (backCarry e (N+2) (i+1))
      ⟨hAC.1,hAC.2.2.1,hAC.2.2.2.2.1,hAC.2.2.2.2.2.1,hAC.2.2.2.2.2.2.1,hAC.2.2.2.2.2.2.2.2⟩
      ⟨hEC.1,hEC.2.2.1,hEC.2.2.2.1,hEC.2.2.2.2.1,hEC.2.2.2.2.2.1,hEC.2.2.2.2.2.2.1,hEC.2.2.2.2.2.2.2.1,hEC.2.2.2.2.2.2.2.2⟩
      hDInterval hAE hED
    rcases hAEProfile with ⟨hANeq,hENext,hEBack,hERel,hARel⟩
    have hFBalance := repair_second_f_balance
      (f i) (f (i-1)) (carry f i) (backCarry f N (i-1))
      (backCarry f N i) (a i) (carry f (i+1)) hFPhase hFA
    have hRows := repair_second_f_rows
      (f i) (a i) (d i) (carry f (i+1)) (backCarry f N i)
      (backCarry f N (i+1)) (carry f i)
      ⟨hFC.1,hFC.2.2.1,hFC.2.2.2.1,hFC.2.2.2.2.1,hFC.2.1,hFC.2.2.2.2.2.1,hFC.2.2.2.2.2.2.1,hFC.2.2.2.2.2.2.2.1,hFC.2.2.2.2.2.2.2.2⟩ hDOptions hARel hFBalance
    have hParent : f (i-1)=6 ∨ f (i-1)=15 :=
      hFPhase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hPhaseOne : carry f i=1 → f (i-1)=15 := by
      intro hOne
      rcases hFPhase with h | h
      · cases (h.2.1.symm.trans hOne)
      · exact h.1
    refine ⟨hENext,hEBack,?_⟩
    rcases hRows with h0 | h1
    · rcases h0 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue⟩
      have hEValue : e i=16 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq,hBackA,hParent⟩))))))))))))
    · rcases h1 with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue,hLowValue,hNextBackValue⟩
      have hEValue : e i=16 := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hFValue,hAValue,hEValue,hDValue,hNextValue,hBackValue,hANeq,hBackA,hPhaseOne hLowValue,hNextBackValue⟩))))))))))))

#print axioms P196.Direct196Nongrowth.ThreeGrowingFollowingFourD.three_growing_following_four_D_profiles
end P196.Direct196Nongrowth.ThreeGrowingFollowingFourD
