import Std

/-! Correlated scalar cases for the fourth10/11 continuation.
All five carry bits are independently bounded. The final11/12 alternative
is an explicit input; no original-orbit or global row assertion is made.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.B581U9SevenFourthTenElevenCarryScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fourth_ten_eleven_positive_tail_cases
    (g a b d r t m w n j k z : Nat)
    (hA : a≤1) (hB : b≤1) (hD : d≤1)
    (hR : r≤1) (hT : t≤1)
    (hG : g=10 ∨ g=11)
    (hGCarry : (g+a)/10=1)
    (hM : m=g%10+(g+a)%10)
    (hW : w=(m+1)%10+9)
    (hWCarry : (w+b)/10=1)
    (hN : n=w%10+(w+b)%10)
    (hJ : j=(n+1)%10+1+(n+d)/10)
    (hJCarry : (j+r)/10=0)
    (hK : k=(j+1)%10+(j+r)%10)
    (hZ : z=k%10+3+(k+t)/10)
    (hTarget : z=11 ∨ z=12) :
    (g=10 ∧
      ((a=0 ∧ b=1 ∧ r=1 ∧ z=11) ∨
       (a=1 ∧ b=0 ∧ r=0 ∧ t=0 ∧ z=12))) ∨
    (g=11 ∧ a=1 ∧
      ((b=0 ∧ r=0 ∧ z=11) ∨
       (b=0 ∧ r=1 ∧ z=12) ∨
       (b=1 ∧ r=0 ∧ t=0 ∧ z=12))) := by
  have hm : m+20=2*g+a := by
    clear hW hWCarry hN hJ hJCarry hK hZ hTarget
    omega
  have hmUpper : m≤3 := by
    clear hGCarry hM hW hWCarry hN hJ hJCarry hK hZ hTarget
    omega
  have hw : w=m+10 := by
    clear hGCarry hM hWCarry hN hJ hJCarry hK hZ hTarget
    omega
  have hn : n=2*m+b := by
    clear hGCarry hM hW hJ hJCarry hK hZ hTarget
    omega
  have hnUpper : n≤7 := by
    clear hGCarry hM hW hWCarry hN hJ hJCarry hK hZ hTarget
    omega
  have hj : j=n+2 := by
    clear hGCarry hM hW hWCarry hN hJCarry hK hZ hTarget
    omega
  clear hGCarry hM hW hWCarry hN hJ hw
  rcases hG with rfl | rfl
  · have hk : k=4*a+2*b+5+r := by
      clear hZ hTarget
      omega
    clear hJCarry hK
    by_cases ha : a=0
    · have hkm : k%10=k := by omega
      have hkc : (k+t)/10=0 := by omega
      have hz : z=8+2*b+r := by omega
      have hb : b=1 := by omega
      have hr : r=1 := by omega
      have hz11 : z=11 := by omega
      exact Or.inl ⟨rfl,Or.inl ⟨ha,hb,hr,hz11⟩⟩
    · have ha1 : a=1 := by omega
      have hk9 : k=9 := by
        by_cases hklt : k<10
        · omega
        · have hklo : 10≤k := by omega
          have hkhi : k≤12 := by omega
          have hkm : k%10=k-10 := by omega
          have hkc : (k+t)/10=1 := by omega
          omega
      have hb : b=0 := by omega
      have hr : r=0 := by omega
      have ht : t=0 := by omega
      have hz12 : z=12 := by omega
      exact Or.inl ⟨rfl,Or.inr ⟨ha1,hb,hr,ht,hz12⟩⟩
  · by_cases ha : a=0
    · have hk : k=13+2*b+r := by
        clear hZ hTarget
        omega
      clear hJCarry hK
      have hkm : k%10=k-10 := by omega
      have hkc : (k+t)/10=1 := by omega
      have hz : z≤10 := by omega
      have hBad : False := by omega
      exact False.elim hBad
    · have ha1 : a=1 := by
        clear hJCarry hK hZ hTarget
        omega
      by_cases hb : b=0
      · have hk : k=17+r := by
          clear hZ hTarget
          omega
        have hz : z=11+r := by
          clear hJCarry hK hTarget
          omega
        clear hJCarry hK hZ hTarget
        by_cases hr : r=0
        · have hz11 : z=11 := by omega
          exact Or.inr ⟨rfl,ha1,Or.inl ⟨hb,hr,hz11⟩⟩
        · have hr1 : r=1 := by omega
          have hz12 : z=12 := by omega
          exact Or.inr ⟨rfl,ha1,Or.inr (Or.inl ⟨hb,hr1,hz12⟩)⟩
      · have hb1 : b=1 := by
          clear hJCarry hK hZ hTarget
          omega
        have hr : r=0 := by
          clear hK hZ hTarget
          omega
        have hk : k=9 := by
          clear hZ hTarget
          omega
        clear hJCarry hK
        have ht : t=0 := by omega
        have hz12 : z=12 := by omega
        exact Or.inr ⟨rfl,ha1,Or.inr (Or.inr ⟨hb1,hr,ht,hz12⟩)⟩

#print axioms fourth_ten_eleven_positive_tail_cases
end UniformCapLeftTailDynamics.B581U9SevenFourthTenElevenCarryScalar
