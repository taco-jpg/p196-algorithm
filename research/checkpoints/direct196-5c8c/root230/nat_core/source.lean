import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
Arithmetic for two SAME growing layers separated by one nongrowing layer.
These are explicit local carry equations, not actual-orbit conclusions.
The intended physical application retains J→H→G→R→P, J previous0,
J low carry0, H ordinary/reflected cut(0,0), G previous11,
and the existing R/P paired-nine hypotheses.
-/
namespace Direct196Overflow.COneAOneTwoGrowthArithmetic
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The original draft omitted the second row's reflected recurrence.
This exact counterexample concerns those incomplete scalar premises only. -/
private theorem omitted_recurrence_counterexample :
    7≤(7:Nat) ∧ (7:Nat)≤9 ∧ (0:Nat)≤1 ∧ (0:Nat)≤1 ∧
    (7+0:Nat)/10=0 ∧
    (15:Nat)=(7+1)%10+(7+0)%10 ∧
    (7:Nat)=15%10+(2+0)%10 ∧ ¬8≤(7:Nat) := by
  decide

theorem delayed_zero_forces_middle
    (a b c j0 j1 j2 j3 x y z h1 h2 h3 u v : Nat)
    (ba : a≤18) (bb : b≤18) (bc : c≤18)
    (bj0 : j0≤1) (bj1 : j1≤1) (bj2 : j2≤1) (bj3 : j3≤1)
    (bx : x≤18) (byBound : y≤18) (bz : z≤18)
    (bh1 : h1≤1) (bh2 : h2≤1) (bh3 : h3≤1)
    (jFirst : j0=(a+j1)/10)
    (jSecond : j1=(b+j2)/10)
    (jThird : j2=(c+j3)/10)
    (emitX : x=a%10+j0)
    (emitY : y=(b+a/10)%10+(a+j1)%10)
    (emitZ : z=(c+(b+a/10)/10)%10+(b+j2)%10)
    (hFirst : (x+h1)/10=0)
    (hSecond : h1=(y+h2)/10)
    (hThird : h2=(z+h3)/10)
    (emitU : u=x%10+(x+h1)%10)
    (emitV : v=(y+x/10)%10+(y+h2)%10)
    (uCases : u=7 ∨ u=16)
    (vCases : v=2 ∨ v=11) :
    x=3 ∧ y=11 ∧ u=7 ∧ v=2 ∧ h1=1 ∧ h2=0 ∧
      7≤z ∧ z≤9 ∧ (a=3 ∨ a=12) ∧ (b=8 ∨ b=17) := by
  have alternatives :
      (x=3 ∧ y=11 ∧ u=7 ∧ v=2 ∧ h1=1 ∧ h2=0) ∨
      (x=3 ∧ y=15 ∧ u=7 ∧ v=11 ∧ h1=1 ∧ h2=1) ∨
      (x=8 ∧ y=1 ∧ u=16 ∧ v=2 ∧ h1=0 ∧ h2=0) ∨
      (x=8 ∧ y=5 ∧ u=16 ∧ v=11 ∧ h1=0 ∧ h2=1) := by
    omega
  rcases alternatives with h | h | h | h
  · rcases h with ⟨hx,hy,hu,hv,hh1,hh2⟩
    have aCases : a=3 ∨ a=12 := by omega
    have bCases : b=8 ∨ b=17 := by omega
    have lower : 7≤z := by omega
    have upper : z≤9 := by omega
    exact ⟨hx,hy,hu,hv,hh1,hh2,lower,upper,aCases,bCases⟩
  · rcases h with ⟨hx,hy,hu,hv,hh1,hh2⟩
    omega
  · rcases h with ⟨hx,hy,hu,hv,hh1,hh2⟩
    omega
  · rcases h with ⟨hx,hy,hu,hv,hh1,hh2⟩
    omega

theorem next_output_at_least_eight
    (z h w k l r : Nat)
    (low : 7≤z) (high : z≤9) (hb : h≤1) (kb : k≤1) (lb : l≤1)
    (reflected : (z+h)/10=0)
    (first : w=(z+1)%10+(z+h)%10)
    (secondCarry : k=(w+l)/10)
    (second : r=w%10+(2+k)%10) : 8≤r := by
  omega

#print axioms delayed_zero_forces_middle
#print axioms next_output_at_least_eight
end Direct196Overflow.COneAOneTwoGrowthArithmetic
