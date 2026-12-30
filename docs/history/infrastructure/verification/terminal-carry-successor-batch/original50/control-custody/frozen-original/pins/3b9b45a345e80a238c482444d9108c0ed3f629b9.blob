import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenSevenSmall
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seven_rows : ∀ b c d : Fin 2,
    Terminal65ThirteenEightTenFifth.row66 7 1=[11,6,18,0,16] ∧
    Terminal65ThirteenEightTenFifth.row67 7 1 b=[11,8,15,9,7] ∧
    Terminal65ThirteenEightTenFifth.row68 7 1 b c=[3,18,10,9,15+c.val] ∧
    Terminal65ThirteenEightTenFifth.row69 7 1 b c d=[12,10,1,6+c.val] := by
  decide +kernel

theorem sixth66_image (m a : Nat) :
    (step 65 [5,13,8,10,7,m] a).getD 5 0=m%10+(m+a)%10 := by
  rfl

theorem sixth67_image (n b : Nat) :
    (step 66 [11,6,18,0,16,n] b).getD 5 0=
      (n+1)%10+(16+(n+b)/10)%10 := by
  rfl

theorem sixth68_image (l c : Nat) :
    (step 67 [11,8,15,9,7,l] c).getD 5 0=l%10+(l+c)%10 := by
  rfl

theorem fifth69_image (c z d : Nat) :
    (step 68 [3,18,10,9,15+c,z] d).getD 4 0=
      (z+(15+c+1)/10)%10+(15+c+(z+d)/10)%10 := by
  rfl

private theorem bounded_reflected_range
    (m a n : Nat) (upper : m≤12) (ab : a≤1)
    (gate : (m+a)/10=1) (image : n=m%10+(m+a)%10) :
    n=9 ∨ n≤5 := by
  have lower : 9≤m := by
    clear image n
    omega
  by_cases nine : m=9
  · have aone : a=1 := by
      clear image n
      omega
    subst m
    subst a
    left
    exact image
  · have quotient : m/10=1 := by
      clear image n
      omega
    have remm : m%10=m-10 := by
      clear image n
      omega
    have rema : (m+a)%10=m+a-10 := by
      clear image n
      omega
    rw [remm,rema] at image
    right
    omega

private theorem bounded_shifted_range
    (n b l : Nat) (range : n=9 ∨ n≤5) (bb : b≤1)
    (image : l=(n+1)%10+(16+(n+b)/10)%10) :
    6≤l ∧ l≤12 := by
  rcases range with nine | small
  · subst n
    have qbound : (9+b)/10≤1 := by
      clear image l
      omega
    have innerquot : (16+(9+b)/10)/10=1 := by
      clear image l
      omega
    have inner : (16+(9+b)/10)%10=6+(9+b)/10 := by
      clear image l
      omega
    rw [inner] at image
    change l=0+(6+(9+b)/10) at image
    omega
  · have nextsmall : n+1<10 := by omega
    have qzero : (n+b)/10=0 := by
      clear image l
      omega
    rw [qzero,Nat.mod_eq_of_lt nextsmall] at image
    change l=n+1+6 at image
    omega

private theorem bounded_middle_cut_cases
    (l c k : Nat) (upper : l≤12) (cb : c≤1)
    (image : k=(l+c)/10) : k=0 ∨ k=1 := by
  omega

private theorem bounded_low_reflected_range
    (l c z : Nat) (lower : 6≤l)
    (gate : (l+c)/10=0) (image : z=l%10+(l+c)%10) :
    12≤z ∧ z≤18 := by
  have small : l+c<10 := by
    clear image z
    omega
  have lsmall : l<10 := by
    clear image z
    omega
  rw [Nat.mod_eq_of_lt lsmall,Nat.mod_eq_of_lt small] at image
  omega

private theorem bounded_low_shifted_range
    (z d v : Nat) (range : 12≤z ∧ z≤18) (db : d≤1)
    (image : v=(z+1)%10+(15+(z+d)/10)%10) :
    9≤v ∧ v≤15 := by
  have quotient : (z+d)/10=1 := by
    clear image v
    omega
  have nextquot : (z+1)/10=1 := by
    clear image v
    omega
  have remainder : (z+1)%10=z-9 := by
    clear image v
    omega
  rw [quotient,remainder] at image
  change v=(z-9)+6 at image
  omega

theorem bounded_ports
    (m n l z v A B C D c : Nat)
    (upper : m≤12)
    (ab : A≤1) (bb : B≤1) (cb : C≤1) (db : D≤1)
    (source_cut : (m+A)/10=1)
    (image66 : n=m%10+(m+A)%10)
    (image67 : l=(n+1)%10+(16+(n+B)/10)%10)
    (same67 : c=(l+C)/10)
    (image68 : z=l%10+(l+C)%10)
    (image69 : v=(z+1)%10+(15+c+(z+D)/10)%10) :
    (c=0 ∧ 9≤v ∧ v≤15) ∨ (c=1 ∧ 6≤v ∧ v≤12) := by
  have nrange := bounded_reflected_range m A n upper ab source_cut image66
  have lrange := bounded_shifted_range n B l nrange bb image67
  rcases bounded_middle_cut_cases l C c lrange.2 cb same67 with czero | cone
  · have gate : (l+C)/10=0 := by
      simpa only [czero] using same67.symm
    have zrange := bounded_low_reflected_range l C z lrange.1 gate image68
    have vrange := bounded_low_shifted_range z D v zrange db
      (by simpa only [czero,Nat.add_zero] using image69)
    exact Or.inl ⟨czero,vrange⟩
  · have gate : (l+C)/10=1 := by
      simpa only [cone] using same67.symm
    have zrange := bounded_reflected_range l C z lrange.2 cb gate image68
    have vrange := bounded_shifted_range z D v zrange db
      (by simpa only [cone] using image69)
    exact Or.inr ⟨cone,vrange⟩

#print axioms seven_rows
#print axioms sixth66_image
#print axioms sixth67_image
#print axioms sixth68_image
#print axioms fifth69_image
#print axioms bounded_ports
end W20ScalarT240.Terminal65ThirteenEightTenSevenSmall
