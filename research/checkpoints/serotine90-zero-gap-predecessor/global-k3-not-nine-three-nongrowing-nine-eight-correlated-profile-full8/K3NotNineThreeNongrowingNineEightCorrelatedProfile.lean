import P196.Direct196Nongrowth.K3NotNineThreeNongrowingElevenExclusion
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-!
SOURCE_ONLY_UNCOMPILED. The complete original8 no-eleven parent is retained.
This is the distinct SAME G1-nine / U1-eight family. The actual canonical
t-7 predecessor remains bound through admitted incoming18 and two positive
matched-offset calls. All following reflected bits remain physical carries.
The exclusion of G2=18 uses the original E guards at columns1 and2 only.
It is not a statement about later guarded departures. Eleven correlated
row groups retain every compatible incoming A phase. No finite-exit proof,
native execution, new caller guard/room, or global-arm exclusion is claimed.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingElevenExclusion
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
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

private theorem scalar_nine_bit (b : Nat) (hb : b≤1) :
    (9+b)/10=b := by
  omega

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem scalar_outer_eleven (x : Nat)
    (he : x+10=12) : x=2 := by
  omega

private theorem scalar_second_nine (x b : Nat)
    (he : x+20=21+b) : x=1+b := by
  omega

private theorem scalar_guard_nine_first (b t : Nat)
    (hb : b≤1) (hg : DoubleLowGuard 9 b t) : b=1 := by
  have h := (double_guard_nine b t).mp hg
  omega

private theorem scalar_reflected_one_lower (x b : Nat)
    (hb : b≤1) (hBack : 1=(x+b)/10) : 9≤x := by
  omega

private theorem scalar_guard_two (s t : Nat)
    (hg : DoubleLowGuard 2 s t) : s=0 := by
  unfold DoubleLowGuard at hg
  omega

private theorem scalar_support_eight (b c h k j : Nat)
    (hs : Support 8 b c 9 h k j) :
    b=17 ∧ c=14 ∧ h=1 ∧ k=0 ∧ j=1 := by
  unfold Support at hs
  omega

private theorem scalar_eight_middle_window (y r k : Nat)
    (hk : k≤1) (hBack : 0=(y+k)/10)
    (hEmit : r=(y+1)%10+(y+k)%10) (hr : 9≤r) :
    4≤y ∧ y≤9 ∧ (y=9 → k=0 ∧ r=9) ∧
      (y≤8 → r=2*y+1+k) := by
  omega

private theorem scalar_eight_first_rows (x y h : Nat)
    (hx : x≤17) (hh : h≤1) (hy : 4≤y ∧ y≤9)
    (hBack : 1=(x+h)/10)
    (hEmit : y=x%10+(x+h)%10) :
    (x=9 ∧ y=9 ∧ h=1) ∨
    (x=12 ∧ y=4 ∧ h=0) ∨
    (x=12 ∧ y=5 ∧ h=1) ∨
    (x=13 ∧ y=6 ∧ h=0) ∨
    (x=13 ∧ y=7 ∧ h=1) ∨
    (x=14 ∧ y=8 ∧ h=0) ∨
    (x=14 ∧ y=9 ∧ h=1) := by
  by_cases hNine : x=9
  · exact Or.inl ⟨hNine,by omega,by omega⟩
  · have hLarge : 10≤x := by omega
    have hLinear : y+20=2*x+h := by omega
    omega

private theorem scalar_eight_at_nine (z j : Nat)
    (hj : j≤1) (hBack : 1=(9+j)/10)
    (hEmit : z=(9+1)%10+(9+j)%10) :
    z=0 ∧ j=1 := by
  omega

private theorem scalar_eight_after_four (r z k j : Nat)
    (hk : k≤1) (hj : j≤1) (hR : r=9+k)
    (hBack : 1=(r+j)/10)
    (hEmit : z=(r+1)%10+(r+j)%10) :
    (r=9 ∧ z=0 ∧ k=0 ∧ j=1) ∨
    (r=10 ∧ z=1+j ∧ k=1) := by
  omega

private theorem scalar_eight_after_five (r z k j : Nat)
    (hk : k≤1) (hj : j≤1) (hR : r=11+k)
    (hEmit : z=(r+1)%10+(r+j)%10) (hNoThree : z≠3) :
    (r=11 ∧ z=4 ∧ k=0 ∧ j=1) ∨
    (r=12 ∧ z=5+j ∧ k=1) := by
  omega

private theorem scalar_eight_after_six (r z k j : Nat)
    (hk : k≤1) (hj : j≤1) (hR : r=13+k)
    (hEmit : z=(r+1)%10+(r+j)%10) (hNoEight : z≠8) :
    (r=13 ∧ z=7 ∧ k=0 ∧ j=0) ∨
    (r=14 ∧ z=9+j ∧ k=1) := by
  omega

private theorem scalar_eight_after_seven (r z k j : Nat)
    (hk : k≤1) (hj : j≤1) (hR : r=15+k)
    (hEmit : z=(r+1)%10+(r+j)%10) (hNoTwelve : z≠12) :
    (r=15 ∧ z=11 ∧ k=0 ∧ j=0) ∨
    (r=16 ∧ z=13+j ∧ k=1) := by
  omega

private theorem scalar_eight_after_eight (r z k j : Nat)
    (hk : k≤1) (hj : j≤1) (hR : r=17+k)
    (hEmit : z=(r+1)%10+(r+j)%10)
    (hNoSeventeen : z≠17) (hNoEighteen : z≠18) :
    r=17 ∧ z=15+j ∧ k=0 := by
  omega

private theorem scalar_eight_final_nine (r j : Nat)
    (hr : r≤18) (hj : j≤1) (hBack : 1=(r+j)/10)
    (hEmit : 9=(r+1)%10+(r+j)%10) :
    r=14 ∧ j=0 := by
  omega

private theorem scalar_eight_middle_fourteen (y k : Nat)
    (hk : k≤1) (hBack : 0=(y+k)/10)
    (hEmit : 14=(y+1)%10+(y+k)%10) :
    y=6 ∧ k=1 := by
  omega

private theorem scalar_eight_first_six (x h : Nat)
    (hx : x≤17) (hh : h≤1) (hBack : 1=(x+h)/10)
    (hEmit : 6=x%10+(x+h)%10) :
    x=13 ∧ h=0 := by
  omega

private theorem scalar_eight_low_last (r : Nat)
    (hLower : 9≤r) (hUpper : r≤18) :
    (r+1)/10=1 := by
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

private theorem scalar_eighteen_ports (x y c b n : Nat)
    (hn : n≤1) (hFirst : x=1+b)
    (hLow : c=(18+1)/10) (hBack : b=(18+n)/10)
    (hBalance : y+10*(c+b)=18+10+b) :
    x=2 ∧ y=9 := by
  omega

private theorem scalar_second_exclusions (g e b : Nat)
    (hSplit : g=9 ∨ (g≤8 ∧ e=g+10) ∨ (10≤g ∧ b=1 ∧ e+9=g))
    (hThree : e≠3) (hEight : e≠8) (hThirteen : e≠13)
    (hEighteen : e≠18) (hNoEighteen : g≠18) :
    g≠3 ∧ g≠8 ∧ g≠12 ∧ g≠17 ∧ g≠18 := by
  omega

private theorem scalar_eight_first_values (x y h : Nat)
    (hRows : (x=9 ∧ y=9 ∧ h=1) ∨
      (x=12 ∧ y=4 ∧ h=0) ∨ (x=12 ∧ y=5 ∧ h=1) ∨
      (x=13 ∧ y=6 ∧ h=0) ∨ (x=13 ∧ y=7 ∧ h=1) ∨
      (x=14 ∧ y=8 ∧ h=0) ∨ (x=14 ∧ y=9 ∧ h=1)) :
    x=9 ∨ x=12 ∨ x=13 ∨ x=14 := by
  omega

private theorem incoming_one_eight_match
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 3≤N)
    (h0 : nextColumns a N 0=1) (h1 : nextColumns a N 1=8) :
    carry a N=1 ∧ a 1=7+9*backCarry a N 1 ∧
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
      a N 1 1 7 1 ha ⟨by decide,by omega⟩ hGrow
      (by simpa only [Nat.sub_self] using hA0) hLow1
      (by simpa only [Nat.sub_self] using hBack0) h1 ⟨by decide,by decide⟩
  exact ⟨hGrow,hMatched.1,hMatched.2⟩

private theorem incoming_eight_second_match
    (a : Nat → Nat) (N x : Nat) (ha : Admissible N a) (hN : 3≤N)
    (hGrow : carry a N=1)
    (hPrevious : a 1=7+9*backCarry a N 1)
    (hLow : carry a 2=backCarry a N 1)
    (hOutput : nextColumns a N 2=x)
    (hValues : x=9 ∨ x=12 ∨ x=13 ∨ x=14) :
    a 2=(x-7)+9*backCarry a N 2 ∧
      carry a 3=backCarry a N 2 := by
  have hNext : nextColumns a N 2=7+(x-7) := by
    rw [hOutput]
    omega
  exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
    a N 2 7 (x-7) (backCarry a N 1) ha ⟨by decide,by omega⟩ hGrow
    hPrevious hLow rfl hNext ⟨by omega,by omega⟩

private theorem second_nine_guard_filter
    (G E V : Nat → Nat) (W : Nat)
    (hG : Admissible W G) (hE : Admissible (W+1) E) (hW : 3≤W)
    (hGrow : carry G W=1)
    (hGE : ∀ k, k<W+1 → nextColumns G W k=E k)
    (hG0 : G 0=11) (hG1 : G 1=9)
    (hGuard1 : DoubleLowGuard (E 1)
      (carry E 1+backCarry E (W+1) 2)
      (carry V 1+backCarry V (W+1) 2))
    (hGuard2 : DoubleLowGuard (E 2)
      (carry E 2+backCarry E (W+1) 3)
      (carry V 2+backCarry V (W+1) 3))
    (hExcluded : E 2≠3 ∧ E 2≠8 ∧ E 2≠13 ∧ E 2≠18) :
    G 2≠3 ∧ G 2≠8 ∧ G 2≠12 ∧ G 2≠17 ∧ G 2≠18 := by
  have hGLow1 : carry G 1=1 := by
    change (G 0+carry G 0)/10=1
    rw [hG0]
    rfl
  have hGLow2 : carry G 2=1 := by
    change (G 1+carry G 1)/10=1
    rw [hG1,hGLow1]
    rfl
  have hGBack0 : backCarry G W 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hGBack2Bit := backCarry_bounded G W 2 hG.2.2.1
  have hGBack1Eq := reflected_eq G W 1 hG (by omega)
  rw [hG1] at hGBack1Eq
  have hGBackJoin : backCarry G W 1=backCarry G W 2 :=
    hGBack1Eq.trans (scalar_nine_bit (backCarry G W 2) hGBack2Bit)
  have hOuter := next_column_overflow_outer G W hG.1 hGrow
  rw [hGE 0 (by omega),hGLow1,hG0] at hOuter
  have hE0 : E 0=2 := scalar_outer_eleven (E 0) hOuter
  have hFirst := growing_balance G W 1 hG (by decide) (by omega) hGrow
  change nextColumns G W 1+10*(carry G 2+backCarry G W 0)=
    G 1+G 0+carry G 1+backCarry G W 1 at hFirst
  rw [hGE 1 (by omega),hGLow2,hGBack0,hG1,hG0,hGLow1,hGBackJoin] at hFirst
  have hE1 : E 1=1+backCarry G W 2 :=
    scalar_second_nine (E 1) (backCarry G W 2) hFirst
  have hELow1 : carry E 1=0 := by
    change (E 0+carry E 0)/10=0
    rw [hE0]
    rfl
  have hGNext : carry G 3=(G 2+1)/10 := by
    change (G 2+carry G 2)/10=(G 2+1)/10
    rw [hGLow2]
  have hGBack2Eq := reflected_eq G W 2 hG (by omega)
  have hGBack3Bit := backCarry_bounded G W 3 hG.2.2.1
  have hBalance := growing_balance G W 2 hG (by decide) (by omega) hGrow
  change nextColumns G W 2+10*(carry G 3+backCarry G W 1)=
    G 2+G 1+carry G 2+backCarry G W 2 at hBalance
  rw [hGE 2 (by omega),hG1,hGLow2,hGBackJoin] at hBalance
  have hRelation : E 2+10*(carry G 3+backCarry G W 2)=
      G 2+10+backCarry G W 2 := by
    exact hBalance
  have hNoEighteen : G 2≠18 := by
    intro hEighteen
    obtain ⟨hEOneTwo,hETwoNine⟩ := scalar_eighteen_ports
      (E 1) (E 2) (carry G 3) (backCarry G W 2) (backCarry G W 3)
      hGBack3Bit hE1
      (by simpa only [hEighteen] using hGNext)
      (by simpa only [hEighteen] using hGBack2Eq)
      (by simpa only [hEighteen] using hRelation)
    have hELow2 : carry E 2=0 := by
      change (E 1+carry E 1)/10=0
      rw [hEOneTwo,hELow1]
      rfl
    have hFirstGuard : DoubleLowGuard 2
        (0+backCarry E (W+1) 2)
        (carry V 1+backCarry V (W+1) 2) := by
      simpa only [hEOneTwo,hELow1] using hGuard1
    have hZeroSum := scalar_guard_two _ _ hFirstGuard
    have hEBack2 : backCarry E (W+1) 2=0 := by
      simpa only [Nat.zero_add] using hZeroSum
    have hEBack3Bit := backCarry_bounded E (W+1) 3 hE.2.2.1
    have hEBack2Eq := reflected_eq E (W+1) 2 hE (by omega)
    rw [hEBack2,hETwoNine] at hEBack2Eq
    have hEBack3 : backCarry E (W+1) 3=0 :=
      (hEBack2Eq.trans (scalar_nine_bit (backCarry E (W+1) 3) hEBack3Bit)).symm
    have hSecondGuard : DoubleLowGuard 9 0
        (carry V 2+backCarry V (W+1) 3) := by
      simpa only [hETwoNine,hELow2,hEBack3,Nat.zero_add] using hGuard2
    exact Nat.zero_ne_one (scalar_guard_nine_first 0
      (carry V 2+backCarry V (W+1) 3) (by decide) hSecondGuard)
  have hSplit := scalar_nine_second_split (G 2) (E 2) (carry G 3)
    (backCarry G W 2) (backCarry G W 3) (hG.2.2.1 2 (by omega))
    hGBack2Bit hGBack3Bit hGNext hGBack2Eq hRelation
  exact scalar_second_exclusions (G 2) (E 2) (backCarry G W 2) hSplit
    hExcluded.1 hExcluded.2.1 hExcluded.2.2.1 hExcluded.2.2.2 hNoEighteen

private theorem second_eight_rows
    (x y r z h k j : Nat)
    (hd : ThirdData 8 17 14 1 0 1 x y r z h k j)
    (hx : x≤17)
    (hNo : z≠3 ∧ z≠8 ∧ z≠12 ∧ z≠17 ∧ z≠18) :
    (x=9 ∧ y=9 ∧ r=9 ∧ z=0 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (x=12 ∧ y=4 ∧ r=9 ∧ z=0 ∧ h=0 ∧ k=0 ∧ j=1) ∨
    (x=12 ∧ y=4 ∧ r=10 ∧ z=1+j ∧ h=0 ∧ k=1) ∨
    (x=12 ∧ y=5 ∧ r=11 ∧ z=4 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (x=12 ∧ y=5 ∧ r=12 ∧ z=5+j ∧ h=1 ∧ k=1) ∨
    (x=13 ∧ y=6 ∧ r=13 ∧ z=7 ∧ h=0 ∧ k=0 ∧ j=0) ∨
    (x=13 ∧ y=6 ∧ r=14 ∧ z=9+j ∧ h=0 ∧ k=1) ∨
    (x=13 ∧ y=7 ∧ r=15 ∧ z=11 ∧ h=1 ∧ k=0 ∧ j=0) ∨
    (x=13 ∧ y=7 ∧ r=16 ∧ z=13+j ∧ h=1 ∧ k=1) ∨
    (x=14 ∧ y=8 ∧ r=17 ∧ z=15+j ∧ h=0 ∧ k=0) ∨
    (x=14 ∧ y=9 ∧ r=9 ∧ z=0 ∧ h=1 ∧ k=0 ∧ j=1) := by
  rcases hd with ⟨_hx,_hy,hr,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
  change y=x%10+(x+h)%10 at he
  change r=(y+1)%10+(y+k)%10 at hf
  change z=(r+1)%10+(r+j)%10 at hg
  have hRLower := scalar_reflected_one_lower r j hj h2
  have hMiddle := scalar_eight_middle_window y r k hk h1 hf hRLower
  have hFirst := scalar_eight_first_rows x y h hx hh
    ⟨hMiddle.1,hMiddle.2.1⟩ h0 he
  rcases hFirst with ⟨hX,hY,hH⟩ | ⟨hX,hY,hH⟩ | ⟨hX,hY,hH⟩ |
    ⟨hX,hY,hH⟩ | ⟨hX,hY,hH⟩ | ⟨hX,hY,hH⟩ | ⟨hX,hY,hH⟩
  · obtain ⟨hK,hR⟩ := hMiddle.2.2.1 hY
    obtain ⟨hZ,hJ⟩ := scalar_eight_at_nine z j hj
      (by simpa only [hR] using h2) (by simpa only [hR] using hg)
    exact Or.inl ⟨hX,hY,hR,hZ,hH,hK,hJ⟩
  · have hR := hMiddle.2.2.2 (by rw [hY]; decide)
    have hCases := scalar_eight_after_four r z k j hk hj
      (by simpa only [hY] using hR) h2 hg
    rcases hCases with ⟨hR,hZ,hK,hJ⟩ | ⟨hR,hZ,hK⟩
    · exact Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK⟩))
  · have hR := hMiddle.2.2.2 (by rw [hY]; decide)
    have hCases := scalar_eight_after_five r z k j hk hj
      (by simpa only [hY] using hR) hg hNo.1
    rcases hCases with ⟨hR,hZ,hK,hJ⟩ | ⟨hR,hZ,hK⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK⟩))))
  · have hR := hMiddle.2.2.2 (by rw [hY]; decide)
    have hCases := scalar_eight_after_six r z k j hk hj
      (by simpa only [hY] using hR) hg hNo.2.1
    rcases hCases with ⟨hR,hZ,hK,hJ⟩ | ⟨hR,hZ,hK⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK⟩))))))
  · have hR := hMiddle.2.2.2 (by rw [hY]; decide)
    have hCases := scalar_eight_after_seven r z k j hk hj
      (by simpa only [hY] using hR) hg hNo.2.2.1
    rcases hCases with ⟨hR,hZ,hK,hJ⟩ | ⟨hR,hZ,hK⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK,hJ⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK⟩))))))))
  · have hR := hMiddle.2.2.2 (by rw [hY]; decide)
    obtain ⟨hR,hZ,hK⟩ := scalar_eight_after_eight r z k j hk hj
      (by simpa only [hY] using hR) hg hNo.2.2.2.1 hNo.2.2.2.2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hY,hR,hZ,hH,hK⟩)))))))))
  · obtain ⟨hK,hR⟩ := hMiddle.2.2.1 hY
    obtain ⟨hZ,hJ⟩ := scalar_eight_at_nine z j hj
      (by simpa only [hR] using h2) (by simpa only [hR] using hg)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hX,hY,hR,hZ,hH,hK,hJ⟩))))))))))

theorem global_not_nine_three_nongrowing_nine_eight_correlated_profile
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
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 := by
  have hParent := global_not_nine_three_nongrowing_without_eleven
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGNine hUEight
  let u := columnSum p L
  let G := columnSum g W
  let E := columnSum e ell
  let V := nextColumns E ell
  change u 1=8 at hUEight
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
  have hQMap : ∀ m, m<L → Q u L m=G m := by
    intro m hm
    have hmap := hHistory.2.2.2.1 m (by omega)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hmap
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
  rw [hUEight,hQNine] at hSupport
  obtain ⟨hT1,hR1,hBU,hBT,hBR⟩ :=
    scalar_support_eight (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
  have hULow2 : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hUEight,hULow1]
    rfl
  have hTLow2 : carry (T u L) 2=1 := by
    change (T u L 1+carry (T u L) 1)/10=1
    rw [hT1,hTLow1]
    rfl
  have hRLow2 : carry (R u L) 2=1 := by
    change (R u L 1+carry (R u L) 1)/10=1
    rw [hR1,hRLow1]
    rfl
  have hThird : ThirdData 8 17 14 1 0 1
      (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) := by
    have hd := third_column_data u L hu (by omega) hcU hcT hcR hQEleven
    rw [hUEight,hT1,hR1,hBU,hBT,hBR] at hd
    exact hd
  obtain ⟨hU2Bound,hT2Bound,hR2Bound,hh,hk,hj,h0,he,h1,hf,h2,hg⟩ := hThird
  change T u L 2=(u 2)%10+(u 2+carry u (L-3))%10 at he
  change R u L 2=(T u L 2+1)%10+
    (T u L 2+carry (T u L) (L-3))%10 at hf
  change Q u L 2=(R u L 2+1)%10+
    (R u L 2+carry (R u L) (L-3))%10 at hg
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
  have hActualMap : ∀ m, m<L → nextColumns A N m=u m := by
    intro m hm
    exact (hRep m (by omega)).symm.trans (hSame m (by omega))
  have hIncomingUpper :=
    P196.Direct196Nongrowth.IncomingOneEightThirdUpper.incoming_one_eight_third_upper
      A N hA hN ((hActualMap 0 (by omega)).trans hU0)
      ((hActualMap 1 (by omega)).trans hUEight)
  have hUUpper : u 2≤17 := by
    simpa only [hActualMap 2 (by omega)] using hIncomingUpper
  have hRLower := scalar_reflected_one_lower (R u L 2)
    (carry (R u L) (L-3)) hj h2
  have hMiddle := scalar_eight_middle_window (T u L 2) (R u L 2)
    (carry (T u L) (L-3)) hk h1 hf hRLower
  have hFirst := scalar_eight_first_rows (u 2) (T u L 2)
    (carry u (L-3)) hUUpper hh ⟨hMiddle.1,hMiddle.2.1⟩ h0 he
  have hUValues := scalar_eight_first_values (u 2) (T u L 2)
    (carry u (L-3)) hFirst
  obtain ⟨hAG,hA1,hALow2⟩ := incoming_one_eight_match A N hA hN
    ((hActualMap 0 (by omega)).trans hU0)
    ((hActualMap 1 (by omega)).trans hUEight)
  have hWidthGrow : L=N+1 := by simpa [nextWidth,hAG] using hNL.symm
  obtain ⟨hA2,hALow3⟩ := incoming_eight_second_match A N (u 2) hA hN
    hAG hA1 hALow2 (hActualMap 2 (by omega)) hUValues
  have hULow3 : carry u 3=u 2/10 := by
    change (u 2+carry u 2)/10=u 2/10
    rw [hULow2,Nat.add_zero]
  have hTLow3 : carry (T u L) 3=(T u L 2+1)/10 := by
    change (T u L 2+carry (T u L) 2)/10=(T u L 2+1)/10
    rw [hTLow2]
  have hRLow3 : carry (R u L) 3=1 := by
    change (R u L 2+carry (R u L) 2)/10=1
    rw [hRLow2]
    exact scalar_eight_low_last (R u L 2) hRLower hR2Bound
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
  have hE : Admissible (W+1) E := by simpa only [hWidthE] using hEell
  have hGE : ∀ m, m<W+1 → nextColumns G W m=E m := by
    intro m hm
    exact hFull.previous.original.entry.incoming_columns m (by omega)
  have hGuard : ∀ m, m<W+1 →
      DoubleLowGuard (E m)
        (carry E m+backCarry E (W+1) (m+1))
        (carry V m+backCarry V (W+1) (m+1)) := by
    intro m hm
    have hguard := (hp.three (by rfl) m (by omega)).1
    change DoubleLowGuard (E m)
      (carry E m+carry E (ell-1-m))
      (carry V m+carry V (ell-1-m)) at hguard
    have hIndex : ell-1-m=ell-(m+1) := by omega
    simpa only [backCarry,hWidthE,hIndex] using hguard
  have hExcluded : E 2≠3 ∧ E 2≠8 ∧ E 2≠13 ∧ E 2≠18 := by
    have hx := hp.three (by rfl) 2 (by omega)
    exact ⟨hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2⟩
  have hNoG := second_nine_guard_filter G E V W hG hE (by omega) hGG hGE
    hEleven hGNine (hGuard 1 (by omega)) (hGuard 2 (by omega)) hExcluded
  have hNoQ : Q u L 2≠3 ∧ Q u L 2≠8 ∧ Q u L 2≠12 ∧
      Q u L 2≠17 ∧ Q u L 2≠18 := by
    simpa only [hQMap 2 (by omega)] using hNoG
  have hRows := second_eight_rows (u 2) (T u L 2) (R u L 2) (Q u L 2)
    (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3))
    ⟨hU2Bound,hT2Bound,hR2Bound,hh,hk,hj,h0,he,h1,hf,h2,hg⟩ hUUpper hNoQ
  rw [hQMap 2 (by omega)] at hRows
  refine ⟨hT1,hR1,hULow2,hTLow2,hRLow2,hBU,hBT,hBR,hUValues,
    hh,hk,hj,hULow3,hTLow3,hRLow3,hNoG,hRows,?_,
    a,N,ha,hWidthGrow,hAG,hActualMap,hA1,hALow2,hA2,hALow3⟩
  intro hGTwo
  have hQTwo : Q u L 2=9 := (hQMap 2 (by omega)).trans hGTwo
  obtain ⟨hR14,hJ0⟩ := scalar_eight_final_nine (R u L 2)
    (carry (R u L) (L-3)) hR2Bound hj h2
    (by simpa only [hQTwo] using hg)
  obtain ⟨hT6,hK1⟩ := scalar_eight_middle_fourteen (T u L 2)
    (carry (T u L) (L-3)) hk h1
    (by simpa only [hR14] using hf)
  obtain ⟨hU13,hH0⟩ := scalar_eight_first_six (u 2)
    (carry u (L-3)) hUUpper hh h0
    (by simpa only [hT6] using he)
  have hULowThree : carry u 3=1 := by
    simpa only [hU13] using hULow3
  have hTLowThree : carry (T u L) 3=0 := by
    simpa only [hT6] using hTLow3
  exact ⟨hU13,hT6,hR14,hULowThree,hTLowThree,hRLow3,hH0,hK1,hJ0⟩

#print axioms global_not_nine_three_nongrowing_nine_eight_correlated_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile
