import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineFourPrefix

/-!
SOURCE_ONLY_UNCOMPILED. The whole original8 first-family prefix is retained.
This is a uniform finite first-departure result, not a global exclusion.
The existing matched-offset theorem is used at3/6 along the nine prefix.
A least non-nine position exists by symmetry and U1=4; no finite search is run.
The other G1nine Support families and all original physical obligations remain.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineFourFirstExit
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingNineFourPrefix
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_window (digit c value : Nat)
    (hd : digit ≤ 9) (he : digit + 10*c = value) :
    10*c ≤ value ∧ value ≤ 9+10*c := by
  omega

private theorem low_window (q : Nat → Nat) (i : Nat) :
    10*carry q (i+1) ≤ q i+carry q i ∧
      q i+carry q i ≤ 9+10*carry q (i+1) := by
  exact scalar_window (output q i) (carry q (i+1))
    (q i+carry q i) (output_bounded q i) (column_equation q i)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem scalar_offset_three_upper (u a c b n : Nat)
    (hn : n≤1) (hHigh : a+b≤9+10*c)
    (he : u+10*(c+b)=a+(3+9*b)+b+n) : u≤13 := by
  omega

private theorem scalar_support_four (b c h k j : Nat)
    (hs : Support 4 b c 9 h k j) :
    b=9 ∧ c=9 ∧ h=1 ∧ k=1 ∧ j=1 := by
  unfold Support at hs
  omega

private theorem scalar_nine_step (x y h k : Nat)
    (hx : x≤13) (hh : h≤1) (hk : k≤1)
    (hIn : 1=(x+h)/10)
    (hMap : y=x%10+(x+h)%10)
    (hNext : 1=(y+k)/10) :
    x=9 ∧ y=9 ∧ h=1 ∧ k=1 := by
  omega

private theorem scalar_offset_six_upper (u a c b n : Nat)
    (hn : n≤1) (hHigh : a+b≤9+10*c)
    (he : u+10*(c+b)=a+(6+9*b)+b+n) : u≤16 := by
  omega

private theorem scalar_emission_upper (x y b : Nat)
    (hx : x≤16) (hb : b≤1)
    (hIn : 1=(x+b)/10)
    (hMap : y=x%10+(x+b)%10) : y≤13 := by
  omega

private theorem scalar_exit_fourteen (x b : Nat)
    (hx : x≤16) (hb : b≤1) (hNot : x≠9)
    (hIn : 1=(x+b)/10)
    (hMap : 9=x%10+(x+b)%10) : x=14 ∧ b=1 := by
  omega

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

private theorem incoming_one_four_match
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 3≤N)
    (h0 : nextColumns a N 0=1) (h1 : nextColumns a N 1=4) :
    carry a N=1 ∧ a 1=3+9*backCarry a N 1 ∧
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
      a N 1 1 3 1 ha ⟨by decide,by omega⟩ hGrow
      (by simpa only [Nat.sub_self] using hA0) hLow1
      (by simpa only [Nat.sub_self] using hBack0) h1 ⟨by decide,by decide⟩
  exact ⟨hGrow,hMatched.1,hMatched.2⟩

private def TripleInlet (u : Nat → Nat) (L k : Nat) : Prop :=
  carry u k=0 ∧ carry (T u L) k=0 ∧ carry (R u L) k=0 ∧
  backCarry u L k=1 ∧ backCarry (T u L) L k=1 ∧
  backCarry (R u L) L k=1

private def OffsetInlet (a : Nat → Nat) (N k : Nat) : Prop :=
  (a (k-1)=3+9*backCarry a N (k-1) ∨
    a (k-1)=6+9*backCarry a N (k-1)) ∧
  carry a k=backCarry a N (k-1)

private def JointInlet (a u : Nat → Nat) (N L k : Nat) : Prop :=
  OffsetInlet a N k ∧ TripleInlet u L k

private theorem nongrowing_nine_step (q : Nat → Nat) (L k : Nat)
    (hq : Admissible L q) (hk : k<L) (hNG : carry q L=0)
    (hNine : q k=9) (hLow : carry q k=0) (hBack : backCarry q L k=1) :
    carry q (k+1)=0 ∧ backCarry q L (k+1)=1 ∧
      nextColumns q L k=9 := by
  have hRef := reflected_eq q L k hq hk
  have hBound := backCarry_bounded q L (k+1) hq.2.2.1
  rw [hBack,hNine] at hRef
  have hNextBack : backCarry q L (k+1)=1 := by omega
  have hNextLow : carry q (k+1)=0 := by
    change (q k+carry q k)/10=0
    rw [hNine,hLow]
    rfl
  have hMap := nongrowing_eq q L k hq hk hNG
  rw [hNine,hLow,hNextBack] at hMap
  exact ⟨hNextLow,hNextBack,by simpa using hMap⟩

private theorem advance_inlet (a u : Nat → Nat) (N L k : Nat)
    (ha : Admissible N a) (hu : Admissible L u)
    (hT : Admissible L (T u L)) (hR : Admissible L (R u L))
    (hWidth : L=N+1) (hGrow : carry a N=1)
    (hMap : ∀ i, i<L → nextColumns a N i=u i)
    (hcU : carry u L=0) (hcT : carry (T u L) L=0)
    (hcR : carry (R u L) L=0)
    (hk0 : 0<k) (hk : k<N) (hIn : JointInlet a u N L k) (hNine : u k=9) :
    JointInlet a u N L (k+1) ∧ T u L k=9 ∧ R u L k=9 ∧ Q u L k=9 := by
  rcases hIn with ⟨⟨hPrevious,hLowA⟩,hPorts⟩
  rcases hPorts with ⟨hULow,hTLow,hRLow,hUBack,hTBack,hRBack⟩
  have hU := nongrowing_nine_step u L k hu (by omega) hcU hNine hULow hUBack
  have hTNine : T u L k=9 := hU.2.2
  have hTStep := nongrowing_nine_step (T u L) L k hT (by omega)
    hcT hTNine hTLow hTBack
  have hRNine : R u L k=9 := hTStep.2.2
  have hRStep := nongrowing_nine_step (R u L) L k hR (by omega)
    hcR hRNine hRLow hRBack
  have hQ : Q u L k=9 := hRStep.2.2
  have hMatched : (a k=3+9*backCarry a N k ∨ a k=6+9*backCarry a N k) ∧
      carry a (k+1)=backCarry a N k := by
    rcases hPrevious with hThree | hSix
    · have hm :=
        P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
          a N k 3 6 (backCarry a N (k-1)) ha ⟨hk0,hk⟩ hGrow
          hThree hLowA rfl ((hMap k (by omega)).trans hNine) ⟨by decide,by decide⟩
      exact ⟨Or.inr hm.1,hm.2⟩
    · have hm :=
        P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
          a N k 6 3 (backCarry a N (k-1)) ha ⟨hk0,hk⟩ hGrow
          hSix hLowA rfl ((hMap k (by omega)).trans hNine) ⟨by decide,by decide⟩
      exact ⟨Or.inl hm.1,hm.2⟩
  refine ⟨?_,hTNine,hRNine,hQ⟩
  refine ⟨?_,hU.1,hTStep.1,hRStep.1,hU.2.1,hTStep.2.1,hRStep.2.1⟩
  simpa only [OffsetInlet,Nat.add_sub_cancel] using hMatched

private theorem first_exit_profile (u : Nat → Nat) (L j : Nat)
    (hu : Admissible L u) (hT : Admissible L (T u L))
    (hR : Admissible L (R u L)) (hj : j<L)
    (hcU : carry u L=0) (hcT : carry (T u L) L=0)
    (hcR : carry (R u L) L=0)
    (hPorts : TripleInlet u L j) (hUpper : u j≤16) (hNot : u j≠9) :
    u j=14 ∧ T u L j=9 ∧ R u L j=9 ∧ Q u L j=9 ∧
    backCarry u L (j+1)=1 ∧ backCarry (T u L) L (j+1)=1 ∧
    backCarry (R u L) L (j+1)=1 ∧
    carry u (j+1)=1 ∧ carry (T u L) (j+1)=0 ∧ carry (R u L) (j+1)=0 := by
  rcases hPorts with ⟨hULow,hTLow,hRLow,hUBack,hTBack,hRBack⟩
  have hBU := backCarry_bounded u L (j+1) hu.2.2.1
  have hBT := backCarry_bounded (T u L) L (j+1) hT.2.2.1
  have hBR := backCarry_bounded (R u L) L (j+1) hR.2.2.1
  have hEU := reflected_eq u L j hu hj
  have hET := reflected_eq (T u L) L j hT hj
  have hER := reflected_eq (R u L) L j hR hj
  rw [hUBack] at hEU
  rw [hTBack] at hET
  rw [hRBack] at hER
  have hMU := nongrowing_eq u L j hu hj hcU
  have hMT := nongrowing_eq (T u L) L j hT hj hcT
  have hMR := nongrowing_eq (R u L) L j hR hj hcR
  rw [hULow,Nat.add_zero] at hMU
  rw [hTLow,Nat.add_zero] at hMT
  rw [hRLow,Nat.add_zero] at hMR
  change T u L j=u j%10+(u j+backCarry u L (j+1))%10 at hMU
  change R u L j=T u L j%10+(T u L j+backCarry (T u L) L (j+1))%10 at hMT
  change Q u L j=R u L j%10+(R u L j+backCarry (R u L) L (j+1))%10 at hMR
  have hTUpper := scalar_emission_upper (u j) (T u L j)
    (backCarry u L (j+1)) hUpper hBU hEU hMU
  obtain ⟨hTNine,hRNine,hBTN,hBRN⟩ :=
    scalar_nine_step (T u L j) (R u L j)
      (backCarry (T u L) L (j+1)) (backCarry (R u L) L (j+1))
      hTUpper hBT hBR hET hMT hER
  obtain ⟨hFourteen,hBUN⟩ := scalar_exit_fourteen (u j)
    (backCarry u L (j+1)) hUpper hBU hNot hEU
    (by simpa only [hTNine] using hMU)
  have hQNine : Q u L j=9 := by simpa [hRNine,hBRN] using hMR
  have hULowNext : carry u (j+1)=1 := by
    change (u j+carry u j)/10=1
    rw [hFourteen,hULow]
    rfl
  have hTLowNext : carry (T u L) (j+1)=0 := by
    change (T u L j+carry (T u L) j)/10=0
    rw [hTNine,hTLow]
    rfl
  have hRLowNext : carry (R u L) (j+1)=0 := by
    change (R u L j+carry (R u L) j)/10=0
    rw [hRNine,hRLow]
    rfl
  exact ⟨hFourteen,hTNine,hRNine,hQNine,hBUN,hBTN,hBRN,hULowNext,hTLowNext,hRLowNext⟩

private theorem uniform_first_exit (a u : Nat → Nat) (N L : Nat)
    (ha : Admissible N a) (hu : Admissible L u)
    (hT : Admissible L (T u L)) (hR : Admissible L (R u L))
    (hWidth : L=N+1) (hGrow : carry a N=1)
    (hMap : ∀ i, i<L → nextColumns a N i=u i)
    (hcU : carry u L=0) (hcT : carry (T u L) L=0)
    (hcR : carry (R u L) L=0)
    (hL : 4≤L) (hUOne : u 1=4) (hUTwo : u 2=9)
    (hInitial : JointInlet a u N L 2) :
    ∃ j, (3≤j ∧ j+1<L ∧
      u j=14 ∧ T u L j=9 ∧ R u L j=9 ∧ Q u L j=9 ∧
      backCarry u L (j+1)=1 ∧ backCarry (T u L) L (j+1)=1 ∧
      backCarry (R u L) L (j+1)=1 ∧
      carry u (j+1)=1 ∧ carry (T u L) (j+1)=0 ∧ carry (R u L) (j+1)=0 ∧
      (∀ k, 2≤k → k<j → u k=9 ∧ T u L k=9 ∧ R u L k=9 ∧ Q u L k=9)) ∧
      a (j-1)=6+9*backCarry a N (j-1) ∧
      carry a j=backCarry a N (j-1) ∧
      a j=8+9*backCarry a N j ∧ carry a (j+1)=backCarry a N j := by
  classical
  have hEnd : u (L-2)=4 := by
    have hs := hu.2.2.2.1 1 (by omega)
    have hi : L-1-1=L-2 := by omega
    rw [hi,hUOne] at hs
    exact hs.symm
  have hExists : ∃ j, 2≤j ∧ j<N ∧ u j≠9 :=
    ⟨L-2,by omega,by omega,by omega⟩
  have hLeast : ∀ b, (2 ≤ b ∧ b < N ∧ u b ≠ 9) →
      ∃ j, (2 ≤ j ∧ j < N ∧ u j ≠ 9) ∧
        ∀ k, k < j → ¬ (2 ≤ k ∧ k < N ∧ u k ≠ 9) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases hEarlier : ∃ k, k < b ∧ (2 ≤ k ∧ k < N ∧ u k ≠ 9)
      · obtain ⟨k, hkb, hk⟩ := hEarlier
        exact ih k hkb hk
      · refine ⟨b, hb, ?_⟩
        intro k hkb hk
        exact hEarlier ⟨k, hkb, hk⟩
  obtain ⟨b, hb⟩ := hExists
  obtain ⟨j, hj, hMinimal⟩ := hLeast b hb
  have hPrefix : ∀ k, 2 ≤ k → k < j → u k = 9 := by
    intro k hk hkj
    apply Classical.byContradiction
    intro hNot
    exact hMinimal k hkj ⟨hk, by omega, hNot⟩
  have hThree : 3≤j := by
    by_contra hBad
    have hjTwo : j=2 := by omega
    have hNot := hj.2.2
    rw [hjTwo,hUTwo] at hNot
    exact hNot rfl
  have hInlets : ∀ k, 2≤k → k≤j → JointInlet a u N L k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkj
      by_cases hTwo : k=2
      · subst k
        exact hInitial
      · have hPrev := ih (k-1) (by omega) (by omega) (by omega)
        have hNine := hPrefix (k-1) (by omega) (by omega)
        have hAdvance := advance_inlet a u N L (k-1) ha hu hT hR
          hWidth hGrow hMap hcU hcT hcR (by omega) (by omega) hPrev hNine
        have hi : k-1+1=k := by omega
        simpa only [hi] using hAdvance.1
  have hIn : JointInlet a u N L j := hInlets j hj.1 (Nat.le_refl j)
  have hUpper : u j≤16 ∧
      (a (j-1)=3+9*backCarry a N (j-1) → u j≤13) := by
    obtain ⟨⟨hPrev,hLow⟩,_⟩ := hIn
    have hBalance := growing_balance a N j ha (by omega) hj.2.1 hGrow
    rw [hMap j (by omega),hLow] at hBalance
    have hHigh := (low_window a j).2
    rw [hLow] at hHigh
    have hBackBound := backCarry_bounded a N j ha.2.2.1
    rcases hPrev with hThree | hSix
    · rw [hThree] at hBalance
      have hBound := scalar_offset_three_upper (u j) (a j) (carry a (j+1))
        (backCarry a N (j-1)) (backCarry a N j) hBackBound hHigh hBalance
      exact ⟨by omega,fun _ => hBound⟩
    · rw [hSix] at hBalance
      have hBound := scalar_offset_six_upper (u j) (a j) (carry a (j+1))
        (backCarry a N (j-1)) (backCarry a N j) hBackBound hHigh hBalance
      refine ⟨hBound,?_⟩
      intro hThree
      omega
  obtain ⟨hU,hTN,hRN,hQN,hBU,hBT,hBR,hLU,hLT,hLR⟩ :=
    first_exit_profile u L j hu hT hR (by omega) hcU hcT hcR hIn.2 hUpper.1 hj.2.2
  have hPreviousSix : a (j-1)=6+9*backCarry a N (j-1) := by
    rcases hIn.1.1 with hPrevThree | hPrevSix
    · have hAtMost := hUpper.2 hPrevThree
      omega
    · exact hPrevSix
  have hMatched :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N j 6 8 (backCarry a N (j-1)) ha ⟨by omega,hj.2.1⟩ hGrow
      hPreviousSix hIn.1.2 rfl ((hMap j (by omega)).trans hU)
      ⟨by decide,by decide⟩
  refine ⟨j,?_,hPreviousSix,hIn.1.2,hMatched.1,hMatched.2⟩
  refine ⟨hThree,by omega,hU,hTN,hRN,hQN,hBU,hBT,hBR,hLU,hLT,hLR,?_⟩
  intro k hk hkj
  have hNine := hPrefix k hk hkj
  have hAdvance := advance_inlet a u N L k ha hu hT hR hWidth hGrow hMap
    hcU hcT hcR (by omega) (by omega) (hInlets k hk (by omega)) hNine
  exact ⟨hNine,hAdvance.2.1,hAdvance.2.2.1,hAdvance.2.2.2⟩

/-- The same actual incoming witness and both matched exit phases are retained. -/
theorem global_not_nine_three_nongrowing_nine_four_matched_exit
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((ExistingHeadRefinement t ell W d e g ∧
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
          carry (columnSum a N) (j+1)=backCarry (columnSum a N) N j := by
  have hOld := global_not_nine_three_nongrowing_nine_four_prefix t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGNine hUFour
  have hPrefix := hOld.2 p L hHistory hEleven hcU hcT hcR hGNine hUFour
  let u := columnSum p L
  change u 1=4 at hUFour
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
  have hWL : W=L := by omega
  have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
    intro i hi
    have hm := hMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  have hQEleven : Q u L 0=11 := (hQMap 0 (by omega)).trans hEleven
  have hQNine : Q u L 1=9 := (hQMap 1 (by omega)).trans hGNine
  obtain ⟨hU0,_hT0,_hR0,hULow1,hTLow1,hRLow1,_bU1,_bT1,_bR1⟩ :=
    outer_chain u L hu (by omega) hcU hcT hcR hQEleven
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
    exact hp
  obtain ⟨b,hb,hRep⟩ := representation_next
    (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)
  obtain ⟨hNL,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep
  have hActualMap : ∀ i, i<L → nextColumns A N i=u i := by
    intro i hi
    exact (hRep i (by omega)).symm.trans (hSame i (by omega))
  obtain ⟨hGrow,hA1,hALow2⟩ := incoming_one_four_match A N hA hN
    ((hActualMap 0 (by omega)).trans hU0)
    ((hActualMap 1 (by omega)).trans hUFour)
  have hWidthGrow : L=N+1 := by simpa [nextWidth,hGrow] using hNL.symm
  have hT : Admissible L (T u L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hAllowed : Allowed (Q u L 1) := by rw [hQNine]; decide
  have hSD : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
    rcases second_column_data u L hu (by omega) hcU hcT hcR hQEleven with
      ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
  have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hSD
  rw [hUFour,hQNine] at hSupport
  obtain ⟨hT1,hR1,hBU,hBT,hBR⟩ :=
    scalar_support_four (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
  have hULow2 : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hUFour,hULow1]
    rfl
  have hTLow2 : carry (T u L) 2=0 := by
    change (T u L 1+carry (T u L) 1)/10=0
    rw [hT1,hTLow1]
    rfl
  have hRLow2 : carry (R u L) 2=0 := by
    change (R u L 1+carry (R u L) 1)/10=0
    rw [hR1,hRLow1]
    rfl
  have hInitial : JointInlet A u N L 2 :=
    ⟨⟨Or.inl hA1,hALow2⟩,hULow2,hTLow2,hRLow2,hBU,hBT,hBR⟩
  have hUTwo : u 2=9 := hPrefix.1
  obtain ⟨j,hProfile,hMatched⟩ :=
    uniform_first_exit A u N L hA hu hT hR hWidthGrow hGrow hActualMap
      hcU hcT hcR (by omega) hUFour hUTwo hInitial
  obtain ⟨hj3,hjL,hU,hTN,hRN,hQN,hBUJ,hBTJ,hBRJ,hLUJ,hLTJ,hLRJ,hBefore⟩ := hProfile
  refine ⟨a,N,ha,hWidthGrow,hGrow,hActualMap,j,?_,hMatched⟩
  refine ⟨hj3,hjL,hU,hTN,hRN,(hQMap j (by omega)).symm.trans hQN,
    hBUJ,hBTJ,hBRJ,hLUJ,hLTJ,hLRJ,?_⟩
  intro k hk hkj
  obtain ⟨hU9,hT9,hR9,hQ9⟩ := hBefore k hk hkj
  exact ⟨hU9,hT9,hR9,(hQMap k (by omega)).symm.trans hQ9⟩

/-- Backward-compatible original first-exit interface, by projection only. -/
theorem global_not_nine_three_nongrowing_nine_four_first_exit
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((ExistingHeadRefinement t ell W d e g ∧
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
      ∃ j, 3≤j ∧ j+1<L ∧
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
          R (columnSum p L) L k=9 ∧ columnSum g W k=9) := by
  have hStrong := global_not_nine_three_nongrowing_nine_four_matched_exit t ell W d e g hCommon hK3
  refine ⟨hStrong.1,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGNine hUFour
  obtain ⟨a,N,_hCanonical,_hWidth,_hGrow,_hMap,j,hProfile,_hMatched⟩ :=
    hStrong.2 p L hHistory hEleven hcU hcT hcR hGNine hUFour
  exact ⟨j,hProfile⟩

#print axioms global_not_nine_three_nongrowing_nine_four_matched_exit
#print axioms global_not_nine_three_nongrowing_nine_four_first_exit
end Direct196Nongrowth.K3NotNineThreeNongrowingNineFourFirstExit
