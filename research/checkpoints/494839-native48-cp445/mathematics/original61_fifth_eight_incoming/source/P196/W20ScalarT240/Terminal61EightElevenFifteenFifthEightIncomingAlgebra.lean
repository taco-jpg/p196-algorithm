import P196.W20ScalarT240.Terminal57FiveThirteenRefinedAlgebra
import P196.W20ScalarT240.Terminal57FiveThirteenIncomingAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenFifthEightIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source_pairs_eight (x a : Nat)
    (selected : Terminal57FiveThirteenRefined.SourcePairs x a 8) :
    x=5 ∧ a=0 := by
  simp only [Terminal57FiveThirteenRefined.SourcePairs,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  omega

theorem source60_eight_preimage (u k : Nat) (hu : u≤18) (hk : k≤1)
    (image : (u+1)%10+(16+(u+k)/10)%10=8) : u=1 ∨ u=10 := by
  have quotient : (u+k)/10≤1 := by omega
  have digit : (16+(u+k)/10)%10=6+(u+k)/10 := by omega
  rw [digit] at image
  have quotient_cases : (u+k)/10=0 ∨ (u+k)/10=1 := by omega
  rcases quotient_cases with q | q
  · rw [q] at image
    have small : u≤9 := by omega
    exact Or.inl (by omega)
  · rw [q] at image
    have lower : 9≤u := by omega
    exact Or.inr (by omega)

theorem row58_five :
    Terminal57FiveHighFifth.row58 13 (5 : Fin 19) (0 : Fin 2)=
      [16,18,11,6,11] := by
  rfl

theorem image58 (z e : Nat) :
    ((step 57 [8,9,5,13,5,z] e).take 6).getD 5 0=
      z%10+(z+e)%10 := by
  rfl

theorem image59 (r f : Nat) :
    ((step 58 [16,18,11,6,11,r] f).take 6).getD 5 0=
      (r+1)%10+(11+(r+f)/10)%10 := by
  rfl

theorem image60 (s g : Nat) :
    ((step 59 [15,16,11,8,8,s] g).take 6).getD 5 0=
      s%10+(s+g)%10 := by
  rfl

theorem late_preimage (z e r f s g u : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1)
    (source_zero : (z+e)/10=0) (target_zero : (s+g)/10=0)
    (first : r=z%10+(z+e)%10)
    (middle : s=(r+1)%10+(11+(r+f)/10)%10)
    (last : u=s%10+(s+g)%10) (selected : u=1 ∨ u=10) :
    u=10 ∧ s=5 ∧ g=0 ∧
      ((z=1 ∧ e=1 ∧ r=3) ∨ (z=6 ∧ e=0 ∧ r=12)) := by
  have zSmall : z+e<10 := by omega
  have zOnly : z<10 := by omega
  have rLinear : r=2*z+e := by
    rw [Nat.mod_eq_of_lt zOnly,Nat.mod_eq_of_lt zSmall] at first
    omega
  have rBound : r≤18 := by omega
  have quotient : (r+f)/10≤1 := by omega
  have digit : (11+(r+f)/10)%10=1+(r+f)/10 := by omega
  rw [digit] at middle
  have sLower : 1≤s := by omega
  have sSmall : s+g<10 := by omega
  have sOnly : s<10 := by omega
  have uLinear : u=2*s+g := by
    rw [Nat.mod_eq_of_lt sOnly,Nat.mod_eq_of_lt sSmall] at last
    omega
  have uTen : u=10 := by omega
  have sFive : s=5 := by omega
  have gZero : g=0 := by omega
  have rCases : r=3 ∨ r=12 := by
    have qCases : (r+f)/10=0 ∨ (r+f)/10=1 := by omega
    rcases qCases with q | q
    · rw [q] at middle
      have small : r≤9 := by omega
      exact Or.inl (by omega)
    · rw [q] at middle
      have lower : 9≤r := by omega
      exact Or.inr (by omega)
  refine ⟨uTen,sFive,gZero,?_⟩
  rcases rCases with rThree | rTwelve
  · exact Or.inl ⟨by omega,by omega,rThree⟩
  · exact Or.inr ⟨by omega,by omega,rTwelve⟩

theorem source56_preimage (u a : Nat) (hu : u≤18) (ha : a≤1)
    (image : u%10+(3+(u+a)/10)%10=5) : u=2 ∨ u=11 := by
  have quotient : (u+a)/10≤1 := by omega
  have digit : (3+(u+a)/10)%10=3+(u+a)/10 := by omega
  rw [digit] at image
  have qCases : (u+a)/10=0 ∨ (u+a)/10=1 := by omega
  rcases qCases with q | q
  · rw [q] at image
    have small : u≤9 := by omega
    exact Or.inl (by omega)
  · rw [q] at image
    have lower : 9≤u := by omega
    exact Or.inr (by omega)

theorem moving56_image (u t eta : Nat) :
    ((step 56 [14,12,15,9,3,u,t] eta).take 6).getD 5 0=
      (t+u/10)%10+(u+(t+eta)/10)%10 := by
  rfl

theorem source56_seventh (u a t eta z : Nat)
    (ha : a≤1) (ht : t≤18) (heta : eta≤1)
    (us : u=2 ∨ u=11) (zs : z=1 ∨ z=6)
    (same_cut : a=(t+eta)/10)
    (image : z=(t+u/10)%10+(u+a)%10) :
    (z=1 ∧ u=11 ∧ a=0 ∧ t=9 ∧ eta=0) ∨
      (z=6 ∧ ((t=4 ∧ a=0) ∨ (t=13 ∧ a=1))) := by
  have aCases : a=0 ∨ a=1 := by omega
  rcases us with rfl | rfl <;>
    rcases aCases with rfl | rfl <;>
    rcases zs with rfl | rfl <;> omega

#print axioms source_pairs_eight
#print axioms source60_eight_preimage
#print axioms row58_five
#print axioms image58
#print axioms image59
#print axioms image60
#print axioms late_preimage
#print axioms source56_preimage
#print axioms moving56_image
#print axioms source56_seventh
end W20ScalarT240.Terminal61EightElevenFifteenFifthEightIncoming
