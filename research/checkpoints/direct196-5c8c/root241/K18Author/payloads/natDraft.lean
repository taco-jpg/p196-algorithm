import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Exact remaining K18 local equations; no finite enumeration. -/
namespace Direct196Overflow.COneAOneG47EighteenDraft
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def EighteenNextCases (m l k j h g cK aJ cH aG : Nat) : Prop :=
  (m=5 ∧ l=15 ∧ k=11 ∧ j=3 ∧ h=11 ∧ g=2 ∧ cK=0 ∧ aJ=0 ∧ cH=0 ∧ aG=0) ∨
  (m=6 ∧ l=16 ∧ k=13 ∧ j=7 ∧ h=15 ∧ g=11 ∧ cK=0 ∧ aJ=0 ∧ cH=1 ∧ aG=1) ∨
  (m=7 ∧ l=17 ∧ k=15 ∧ j=12 ∧ h=11 ∧ g=2 ∧ cK=1 ∧ aJ=1 ∧ cH=0 ∧ aG=0) ∨
  (m=8 ∧ l=18 ∧ k=17 ∧ j=16 ∧ h=15 ∧ g=11 ∧ cK=1 ∧ aJ=1 ∧ cH=1 ∧ aG=1)

private theorem eighteen_next_nat
    (m l k j h g cM cL cK aJ cJ cH aG : Nat)
    (mBound : m≤18) (lBound : l≤18) (kBound : k≤18)
    (jBound : j≤18) (hBound : h≤18) (gBound : g≤18)
    (mBit : cM≤1) (lBit : cL≤1) (kBit : cK≤1)
    (jBit : aJ≤1) (jNextBit : cJ≤1) (hBit : cH≤1) (gBit : aG≤1)
    (reverseM : 0=(m+cM)/10)
    (emittedM : l=(m+1)%10+9)
    (reverseL : 1=(l+cL)/10)
    (emittedL : k=l%10+(l+cL)%10)
    (reverseK : 1=(k+cK)/10)
    (emittedK : j=(k+1)%10+(k+cK)%10)
    (reverseJ : aJ=(j+cJ)/10)
    (emittedJ : h=(j+1)%10+(17+aJ)%10)
    (reverseH : 1=(h+cH)/10)
    (emittedH : g=h%10+(h+cH)%10)
    (emittedG : 9=(g+1)%10+(16+aG)%10)
    (gCases : g=2 ∨ g=11) :
    cL=1 ∧ EighteenNextCases m l k j h g cK aJ cH aG := by
  have jCases : aJ=0 ∨ aJ=1 := by omega
  rcases gCases with gCase | gCase <;> rcases jCases with jCase | jCase
  · rw [gCase] at emittedH emittedG
    have hData : h=11 ∧ cH=0 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=3 := by omega
    rw [jValue] at emittedK
    have kData : k=11 ∧ cK=0 := by omega
    rw [kData.1] at emittedL
    have lData : l=15 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=5 := by omega
    have gPort : aG=0 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    left
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩
  · rw [gCase] at emittedH emittedG
    have hData : h=11 ∧ cH=0 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=12 := by omega
    rw [jValue] at emittedK
    have kData : k=15 ∧ cK=1 := by omega
    rw [kData.1] at emittedL
    have lData : l=17 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=7 := by omega
    have gPort : aG=0 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    right; right; left
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩
  · rw [gCase] at emittedH emittedG
    have hData : h=15 ∧ cH=1 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=7 := by omega
    rw [jValue] at emittedK
    have kData : k=13 ∧ cK=0 := by omega
    rw [kData.1] at emittedL
    have lData : l=16 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=6 := by omega
    have gPort : aG=1 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    right; left
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩
  · rw [gCase] at emittedH emittedG
    have hData : h=15 ∧ cH=1 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=16 := by omega
    rw [jValue] at emittedK
    have kData : k=17 ∧ cK=1 := by omega
    rw [kData.1] at emittedL
    have lData : l=18 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=8 := by omega
    have gPort : aG=1 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    right; right; right
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩

#print axioms EighteenNextCases
#print axioms eighteen_next_nat
end Direct196Overflow.COneAOneG47EighteenDraft
