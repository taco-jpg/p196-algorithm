import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Existing F16six/seven branch has D16two/three. Exact current low0111/back001 and precedingQ10/back1, together with retained S<=4 and SAME S!=3, yield seven correlated current/following carry cases. No original196 occurrence or new original24 hypothesis is claimed. Future reflectedQ bits remain free except the two boundaryQ9 cases.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.NongrowingTwoThreeTenSmallFuture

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


private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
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


private theorem narrow_two_three_ten_small_future
    (d u r q s dn un rn qn db ub rb qb qbn : Nat)
    (_hD : d=2 ∨ d=3)
    (_hDB : db≤1) (_hUB : ub≤1) (_hRB : rb≤1)
    (_hQB : qb≤1) (_hQBN : qbn≤1)
    (_hDLow : 10*dn≤d ∧ d≤10*dn+9)
    (_hULow : 10*un≤u+1 ∧ u+1≤10*un+9)
    (_hRLow : 10*rn≤r+1 ∧ r+1≤10*rn+9)
    (_hRBack : 10≤r+rb ∧ r+rb≤19)
    (_hQLow : 10*qn≤q+1 ∧ q+1≤10*qn+9)
    (_hQBack : 10*qb≤q+qbn ∧ q+qbn≤10*qb+9)
    (_hDU : u+10*dn=2*d+db)
    (_hUR : r+10*un=2*u+1+ub)
    (_hRQ : q+10*(rn+1)=2*r+1+rb)
    (_hQS : s+10*(qn+1)=q+10+1+qb)
    (_hSmall : s≤4) (_hNotThree : s≠3) :
    dn=0 ∧ un=0 ∧ rn=1 ∧
    ((d=2 ∧ qn=0 ∧ qb=0 ∧
      ((u=4 ∧ r=9 ∧ q=0 ∧ s=1 ∧ db=0 ∧ ub=0 ∧ rb=1) ∨
       (u=4 ∧ r=10 ∧ q=1 ∧ s=2 ∧ db=0 ∧ ub=1 ∧ rb=0) ∨
       (u=5 ∧ r=11 ∧ q=3 ∧ s=4 ∧ db=1 ∧ ub=0 ∧ rb=0))) ∨
     (d=3 ∧ qn=1 ∧
      ((u=6 ∧ r=14 ∧ q=9 ∧ s=0 ∧ db=0 ∧ ub=1 ∧ rb=0 ∧ qb=0 ∧ qbn=0) ∨
       (u=6 ∧ r=14 ∧ q=9 ∧ s=1 ∧ db=0 ∧ ub=1 ∧ rb=0 ∧ qb=1 ∧ qbn=1) ∨
       (u=6 ∧ r=14 ∧ q=10 ∧ s=2 ∧ db=0 ∧ ub=1 ∧ rb=1 ∧ qb=1) ∨
       (u=7 ∧ r=15 ∧ q=12 ∧ s=4 ∧ db=1 ∧ ub=0 ∧ rb=1 ∧ qb=1)))) := by
  have hDn : dn=0 := by omega
  have hUn : un=0 := by omega
  have hRn : rn=1 := by omega
  refine ⟨hDn,hUn,hRn,?_⟩
  rcases _hD with hTwo | hThree
  · left
    have hQn : qn=0 := by omega
    have hQb : qb=0 := by omega
    refine ⟨hTwo,hQn,hQb,?_⟩
    have hChoices : s=1 ∨ s=2 ∨ s=4 := by omega
    rcases hChoices with hOne | hTwoS | hFour <;> omega
  · right
    have hQn : qn=1 := by omega
    refine ⟨hThree,hQn,?_⟩
    have hChoices : s=0 ∨ s=1 ∨ s=2 ∨ s=4 := by omega
    rcases hChoices with hZero | hOne | hTwoS | hFour <;> omega


theorem two_three_ten_small_future_ports
    (d u r q s : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u)
    (hr : Admissible N r) (hq : Admissible N q)
    (hi0 : 0<i) (hi : i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i) (hQS : nextColumns q N i=s i)
    (hD : d i=2 ∨ d i=3)
    (hLow : carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1)
    (hQPrev : q (i-1)=10) (hQBackPrev : backCarry q N (i-1)=1)
    (hSmall : s i≤4) (hNotThree : s i≠3) :
    (carry d (i+1))=0 ∧ (carry u (i+1))=0 ∧ (carry r (i+1))=1 ∧
    (((d i)=2 ∧ (carry q (i+1))=0 ∧ (backCarry q N i)=0 ∧
      (((u i)=4 ∧ (r i)=9 ∧ (q i)=0 ∧ (s i)=1 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=0 ∧ (backCarry r N (i+1))=1) ∨
       ((u i)=4 ∧ (r i)=10 ∧ (q i)=1 ∧ (s i)=2 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=0) ∨
       ((u i)=5 ∧ (r i)=11 ∧ (q i)=3 ∧ (s i)=4 ∧ (backCarry d N (i+1))=1 ∧ (backCarry u N (i+1))=0 ∧ (backCarry r N (i+1))=0))) ∨
     ((d i)=3 ∧ (carry q (i+1))=1 ∧
      (((u i)=6 ∧ (r i)=14 ∧ (q i)=9 ∧ (s i)=0 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=0 ∧ (backCarry q N i)=0 ∧ (backCarry q N (i+1))=0) ∨
       ((u i)=6 ∧ (r i)=14 ∧ (q i)=9 ∧ (s i)=1 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=0 ∧ (backCarry q N i)=1 ∧ (backCarry q N (i+1))=1) ∨
       ((u i)=6 ∧ (r i)=14 ∧ (q i)=10 ∧ (s i)=2 ∧ (backCarry d N (i+1))=0 ∧ (backCarry u N (i+1))=1 ∧ (backCarry r N (i+1))=1 ∧ (backCarry q N i)=1) ∨
       ((u i)=7 ∧ (r i)=15 ∧ (q i)=12 ∧ (s i)=4 ∧ (backCarry d N (i+1))=1 ∧ (backCarry u N (i+1))=0 ∧ (backCarry r N (i+1))=1 ∧ (backCarry q N i)=1)))) := by
  have hDCol := column_constraints d N i hd hi
  have hUCol := column_constraints u N i hu hi
  have hRCol := column_constraints r N i hr hi
  have hQCol := column_constraints q N i hq hi
  have hDMap := nongrowing_balance d N i hd hi hDNG
  rw [hDU] at hDMap
  have hUMap := nongrowing_balance u N i hu hi hUNG
  rw [hUR] at hUMap
  have hRMap := nongrowing_balance r N i hr hi hRNG
  rw [hRQ] at hRMap
  have hQMap := growing_balance q N i hq hi0 hi hQG
  rw [hQS] at hQMap
  apply narrow_two_three_ten_small_future (d i) (u i) (r i) (q i) (s i)
    (carry d (i+1)) (carry u (i+1)) (carry r (i+1)) (carry q (i+1))
    (backCarry d N (i+1)) (backCarry u N (i+1)) (backCarry r N (i+1))
    (backCarry q N i) (backCarry q N (i+1))
  · exact hD
  · exact hDCol.2.2.2.2.1
  · exact hUCol.2.2.2.2.1
  · exact hRCol.2.2.2.2.1
  · exact hQCol.2.2.2.1
  · exact hQCol.2.2.2.2.1
  · simpa only [hLow.1,Nat.add_zero] using
      And.intro hDCol.2.2.2.2.2.1 hDCol.2.2.2.2.2.2.1
  · simpa only [hLow.2.1] using
      And.intro hUCol.2.2.2.2.2.1 hUCol.2.2.2.2.2.2.1
  · simpa only [hLow.2.2.1] using
      And.intro hRCol.2.2.2.2.2.1 hRCol.2.2.2.2.2.2.1
  · simpa only [hBack.2.2] using
      And.intro hRCol.2.2.2.2.2.2.2.1 hRCol.2.2.2.2.2.2.2.2
  · simpa only [hLow.2.2.2] using
      And.intro hQCol.2.2.2.2.2.1 hQCol.2.2.2.2.2.2.1
  · exact And.intro hQCol.2.2.2.2.2.2.2.1 hQCol.2.2.2.2.2.2.2.2
  · simpa only [hLow.1,hBack.1,Nat.add_zero] using hDMap
  · simpa only [hLow.2.1,hBack.2.1,Nat.add_zero] using hUMap
  · simpa only [hLow.2.2.1,hBack.2.2] using hRMap
  · simpa only [hQPrev,hQBackPrev,hLow.2.2.2] using hQMap
  · exact hSmall
  · exact hNotThree

#print axioms two_three_ten_small_future_ports
end P196.Direct196Nongrowth.NongrowingTwoThreeTenSmallFuture
