import P196.W20ScalarT240.Terminal61EightElevenFifteenRefinedAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenSevenClosed
open Terminal76Boundary Terminal61EightElevenFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source60_image (u k : Nat) :
    ((step 60 [11,14,3,17,16,u] k).take 5).getD 4 0=
      (u+1)%10+(16+(u+k)/10)%10 := by
  rfl

theorem source60_preimage (u k : Nat) (hu : u≤18) (hk : k≤1)
    (image : (u+1)%10+(16+(u+k)/10)%10=7) :
    u=0 ∨ (u=9 ∧ k=1) := by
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
    have fixed : u=9 := by omega
    exact Or.inr ⟨fixed,by omega⟩

theorem moving60_image (u s eta : Nat) :
    ((step 60 [11,14,3,17,16,u,s] eta).take 6).getD 5 0=
      (s+(u+1)/10)%10+(u+(s+eta)/10)%10 := by
  rfl

theorem moving60_upper (u k s eta : Nat) (hk : k≤1)
    (selected : u=0 ∨ (u=9 ∧ k=1)) (same_cut : k=(s+eta)/10) :
    (s+(u+1)/10)%10+(u+(s+eta)/10)%10≤10 := by
  have delayed : (u+k)%10≤1 := by
    rcases selected with rfl | ⟨rfl,rfl⟩
    · have small : k<10 := by omega
      simpa only [Nat.zero_add,Nat.mod_eq_of_lt small] using hk
    · decide
  have digit : (s+(u+1)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [←same_cut]
  omega

theorem row62_seven :
    row62 7 (1 : Fin 2)=[15,17,3,11,16] := by
  rfl

theorem image62 (r a : Nat) :
    ((step 61 [7,8,11,15,7,r] a).take 6).getD 5 0=
      r%10+(r+a)%10 := by
  rfl

theorem image63 (s b : Nat) :
    ((step 62 [15,17,3,11,16,s] b).take 6).getD 5 0=
      (s+1)%10+(16+(s+b)/10)%10 := by
  rfl

theorem late_excluded (r a s b t c : Nat)
    (hr : r≤10) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (source : (r+a)/10=1)
    (next_image : s=r%10+(r+a)%10)
    (image : t=(s+1)%10+(16+(s+b)/10)%10)
    (target : (t+c)/10=1) : False := by
  have source_cases : (r=9 ∧ a=1) ∨ r=10 := by omega
  have next_cases : s=9 ∨ s=0 ∨ s=1 := by
    rcases source_cases with ⟨rfl,rfl⟩ | rfl
    · exact Or.inl (by omega)
    · have remainder : (10+a)%10=a := by omega
      rw [remainder] at next_image
      omega
  have upper : t≤8 := by
    rcases next_cases with rfl | rfl | rfl <;> omega
  omega

#print axioms source60_image
#print axioms source60_preimage
#print axioms moving60_image
#print axioms moving60_upper
#print axioms row62_seven
#print axioms image62
#print axioms image63
#print axioms late_excluded
end W20ScalarT240.Terminal61EightElevenFifteenSevenClosed
