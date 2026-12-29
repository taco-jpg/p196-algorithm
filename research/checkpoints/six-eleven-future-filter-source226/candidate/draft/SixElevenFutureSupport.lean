import P196.Foundations.LychrelDigitSums

namespace P196.Research.SixElevenFutureSupport
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. This is the actual future row following q=6,
   low-q1 and B=11/low-B0. The incoming C carry stays its actual bit.
   No corridor identification or infinite-run conclusion is asserted. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem low_one_zero_future_support (b e f c d : Nat)
    (eBit : e≤1) (fBit : f≤1)
    (ec : c=(b+1)%10+(b+e)%10)
    (ed : d=c%10+(c+f)%10) (small : d≤9) :
    (b≠7 ∧ b≠8 ∧ b≠12 ∧ b≠13) ∧
      (b=9 ∨ b=14 → e=1 ∨ (c=9 ∧ f=1)) := by
  have ee : e=0 ∨ e=1 := by omega
  have ff : f=0 ∨ f=1 := by omega
  have excluded : ¬ (b=7 ∨ b=8 ∨ b=12 ∨ b=13) := by
    intro alternatives
    rcases alternatives with rfl | rfl | rfl | rfl <;>
      rcases ee with rfl | rfl <;> rcases ff with rfl | rfl <;>
      subst c d <;> simp at small
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro equal
    exact excluded (Or.inl equal)
  · intro equal
    exact excluded (Or.inr (Or.inl equal))
  · intro equal
    exact excluded (Or.inr (Or.inr (Or.inl equal)))
  · intro equal
    exact excluded (Or.inr (Or.inr (Or.inr equal)))
  · intro special
    by_cases eOne : e=1
    · exact Or.inl eOne
    · have eZero : e=0 := by omega
      have cNine : c=9 := by
        rcases special with rfl | rfl <;>
          simpa only [eZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ec
      have fOne : f=1 := by
        rcases ff with zero | one
        · have impossible : d=18 := by
            simpa only [cNine,zero,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ed
          omega
        · exact one
      exact Or.inr ⟨cNine,fOne⟩

private theorem six_eleven_forbidden_q (n a b : Nat)
    (aBit : a≤1)
    (emission : b=n%10+(6+(n+a)/10)%10)
    (excluded : b≠7 ∧ b≠8 ∧ b≠12 ∧ b≠13) :
    n≠1 ∧ n≠2 ∧ n≠6 ∧ n≠7 ∧ n≠10 ∧ n≠11 ∧ n≠15 ∧ n≠16 := by
  have impossible : ¬ (n=1 ∨ n=2 ∨ n=6 ∨ n=7 ∨ n=10 ∨ n=11 ∨ n=15 ∨ n=16) := by
    intro alternatives
    have aa : a=0 ∨ a=1 := by omega
    rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases aa with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at emission <;>
      omega
  exact ⟨fun h => impossible (Or.inl h),
    fun h => impossible (Or.inr (Or.inl h)),
    fun h => impossible (Or.inr (Or.inr (Or.inl h))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))⟩

def SixElevenFutureSuccessorPorts (q : Nat → Nat) (L i : Nat) : Prop :=
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  let j := i+1
  carry q j=0 ∧ carry B j=1 ∧ carry C j=0 ∧
    B j=q j%10+(6+(q j+carry q (L-(j+1)))/10)%10 ∧
    (q j≠1 ∧ q j≠2 ∧ q j≠6 ∧ q j≠7 ∧ q j≠10 ∧ q j≠11 ∧ q j≠15 ∧ q j≠16) ∧
    (B j≠7 ∧ B j≠8 ∧ B j≠12 ∧ B j≠13) ∧
    (B j=9 ∨ B j=14 → carry B ((L+1)-(j+1))=1 ∨
      (C j=9 ∧ carry C ((L+1)-(j+1))=1))

theorem same_six_eleven_future_successor_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j,j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (qSix : q i=6) (qLow : carry q i=1)
    (bEleven : nextColumns q L i=11) (bLow : carry (nextColumns q L) i=0) :
    SixElevenFutureSuccessorPorts q L i := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  let j := i+1
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change (∀ k,k<L+1 → nextColumns C (L+1) k≤9) at hsmall
  change B i=11 at bEleven
  change carry B i=0 at bLow
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have qNextLow : carry q j=0 := by
    have step := row_low q i
    change carry q j=(q i+carry q i)/10 at step
    simpa only [qSix,qLow,Nat.reduceAdd,Nat.reduceDiv] using step
  have bNextLow : carry B j=1 := by
    have step := row_low B i
    change carry B j=(B i+carry B i)/10 at step
    simpa only [bEleven,bLow,Nat.add_zero,Nat.reduceDiv] using step
  have cSmall : C i≤3 := by
    have bit := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
    have choices : carry B ((L+1)-(i+1))=0 ∨
        carry B ((L+1)-(i+1))=1 := by omega
    have step := row_ng B (L+1) i hB (by omega) hB0
    change C i=(B i+carry B i)%10+(B i+carry B ((L+1)-(i+1)))%10 at step
    rcases choices with zero | one
    · simp only [bEleven,bLow,zero,Nat.add_zero,Nat.reduceMod] at step
      omega
    · simp only [bEleven,bLow,one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at step
      omega
  have cNextLow : carry C j=0 := by
    have bit := row_bit C (L+1) i hC (by omega)
    have small : C i+carry C i<10 := by omega
    have step := row_low C i
    change carry C j=(C i+carry C i)/10 at step
    exact step.trans (Nat.div_eq_of_lt small)
  have qNextBack : carry q (L-(i+1))=
      (q j+carry q (L-(j+1)))/10 := row_high q L j hq hi
  have bNext : B j=q j%10+(6+(q j+carry q (L-(j+1)))/10)%10 := by
    have step := row_grow q L i hq hi hg
    change B j=(q j+carry q j)%10+(q i+carry q (L-(i+1)))%10 at step
    simpa only [qNextLow,qSix,qNextBack,Nat.add_zero] using step
  have cNext : C j=(B j+1)%10+(B j+carry B ((L+1)-(j+1)))%10 := by
    have step := row_ng B (L+1) j hB (by omega) hB0
    change C j=(B j+carry B j)%10+(B j+carry B ((L+1)-(j+1)))%10 at step
    simpa only [bNextLow] using step
  have dNext : nextColumns C (L+1) j=C j%10+
      (C j+carry C ((L+1)-(j+1)))%10 := by
    have step := row_ng C (L+1) j hC (by omega) hC0
    simpa only [cNextLow,Nat.add_zero] using step
  have support := low_one_zero_future_support
    (B j) (carry B ((L+1)-(j+1))) (carry C ((L+1)-(j+1)))
    (C j) (nextColumns C (L+1) j)
    (row_bit B (L+1) ((L+1)-(j+1)) hB (Nat.sub_le _ _))
    (row_bit C (L+1) ((L+1)-(j+1)) hC (Nat.sub_le _ _))
    cNext dNext (hsmall j (by omega))
  have qSupport := six_eleven_forbidden_q (q j) (carry q (L-(j+1))) (B j)
    (row_bit q L (L-(j+1)) hq (Nat.sub_le _ _)) bNext support.1
  exact ⟨qNextLow,bNextLow,cNextLow,bNext,qSupport,support.1,support.2⟩

#check same_six_eleven_future_successor_support
#print axioms same_six_eleven_future_successor_support

end P196.Research.SixElevenFutureSupport
