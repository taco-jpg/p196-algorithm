import P196.W20ScalarT240.Terminal5TenSixEightSeventhAlgebra
import P196.W20ScalarT240.Terminal13LowFifthAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def TailPort (b c i z : Nat) : Prop :=
  (b=0 ∧ c=1 ∧ z=10+i) ∨
  (b=1 ∧ c=0 ∧ z=12+i) ∨
  (b=1 ∧ c=1 ∧ z=14+i)

def return12 (z k : Nat) : Nat := (z+1)%10+(z+k)%10
def return13 (u m : Nat) : Nat := u%10+(3+(u+m)/10)%10

theorem image11_sixth (z k : Nat) :
    (step 11 [1,7,5,2,11,z] k).getD 5 0=return12 z k := by
  rfl

theorem image12_fifth (u m : Nat) :
    (step 12 [3,14,10,5,3,u] m).getD 4 0=return13 u m := by
  rfl

theorem late_tail (w d i j x y z : Nat)
    (wl : 1≤w) (wb : w≤3) (db : d≤1) (ib : i≤1) (jb : j≤1)
    (ximage : x=Terminal5TenSixEightSeventh.sixth9 w d)
    (yimage : y=Terminal5TenSixEightSeventh.sixth10 x i)
    (zimage : z=Terminal5TenSixEightSeventh.sixth11 y j) :
    z=2*w+8+i := by
  have quotient : (w+d)/10=0 := by omega
  have small : w+1<10 := by omega
  have xv : x=w+9 := by
    unfold Terminal5TenSixEightSeventh.sixth9 at ximage
    rw [quotient,Nat.mod_eq_of_lt small] at ximage
    change x=w+1+8 at ximage
    omega
  have yv : y+1=2*w+i := by
    unfold Terminal5TenSixEightSeventh.sixth10 at yimage
    rw [xv] at yimage
    omega
  have quotient2 : (y+j)/10=0 := by omega
  have small2 : y+1<10 := by omega
  have zv : z=y+9 := by
    unfold Terminal5TenSixEightSeventh.sixth11 at zimage
    rw [quotient2,Nat.mod_eq_of_lt small2] at zimage
    change z=y+1+8 at zimage
    omega
  omega

theorem tail_selected (b c d i j u v w x y z : Nat)
    (bb : b≤1) (cb : c≤1) (db : d≤1) (ib : i≤1) (jb : j≤1)
    (uimage : u=Terminal5TenSixEightSeventh.seventh6 15 9 0)
    (vimage : v=Terminal5TenSixEightSeventh.seventh7 10 u b)
    (wimage : w=Terminal5TenSixEightSeventh.seventh8 v c)
    (ximage : x=Terminal5TenSixEightSeventh.sixth9 w d)
    (yimage : y=Terminal5TenSixEightSeventh.sixth10 x i)
    (zimage : z=Terminal5TenSixEightSeventh.sixth11 y j)
    (zero : v=0 → c=1) :
    u=9 ∧ v=b ∧ TailPort b c i z := by
  have unine : u=9 := uimage
  have quotient : (9+b)/10=b := by omega
  have vb : v=b := by
    rw [unine] at vimage
    change v=(9+1)%10+(10+(9+b)/10)%10 at vimage
    rw [quotient] at vimage
    have low : (9+1)%10=0 := rfl
    rw [low,Nat.zero_add] at vimage
    omega
  have smallb : b<10 := by omega
  have smallbc : b+c<10 := by omega
  have wvalue : w=2*b+c := by
    unfold Terminal5TenSixEightSeventh.seventh8 at wimage
    rw [vb,Nat.mod_eq_of_lt smallb,Nat.mod_eq_of_lt smallbc] at wimage
    omega
  have zerob : b=0 → c=1 := by
    intro bzero
    exact zero (vb.trans bzero)
  have wl : 1≤w := by
    by_cases bzero : b=0
    · have cone := zerob bzero
      omega
    · omega
  have wb : w≤3 := by omega
  have value := late_tail w d i j x y z wl wb db ib jb ximage yimage zimage
  refine ⟨unine,vb,?_⟩
  unfold TailPort
  omega

theorem return13_small (u m : Nat) (ub : u≤8) (mb : m≤1) :
    return13 u m=u+3 := by
  have quotient : (u+m)/10=0 := by omega
  have small : u<10 := by omega
  simpa only [return13,quotient,Nat.mod_eq_of_lt small]

theorem return13_nine (m : Nat) (mb : m≤1) :
    return13 9 m=12+m := by
  have quotient : (9+m)/10=m := by omega
  have small : 3+m<10 := by omega
  unfold return13
  rw [quotient,Nat.mod_eq_of_lt small]
  omega

theorem return13_large (u m : Nat)
    (ul : 10≤u) (ub : u≤12) (mb : m≤1) :
    return13 u m=u-6 := by
  have quotient : (u+m)/10=1 := by omega
  unfold return13
  rw [quotient]
  change u%10+4=u-6
  omega

/-- All late cuts remain distinct. The fifth branch keeps the fresh phase12
cut m and the actual phase13 cut A correlated; omitted bits are free. -/
def ReturnPort (b c i k m K V A z u : Nat) : Prop :=
  (b=0 ∧ c=1 ∧ i=0 ∧ k=0 ∧ z=10 ∧ u=1 ∧ K=0 ∧ V=4 ∧ A=0) ∨
  (b=0 ∧ c=1 ∧ i=1 ∧ k=0 ∧ z=11 ∧ u=3 ∧ K=0 ∧ V=6) ∨
  (b=0 ∧ c=1 ∧ i=1 ∧ k=1 ∧ z=11 ∧ u=4 ∧ K=0 ∧ V=7 ∧ A=1) ∨
  (b=1 ∧ c=0 ∧ i=0 ∧ k=0 ∧ z=12 ∧ u=5 ∧ K=0 ∧ V=8 ∧ A=1) ∨
  (b=1 ∧ c=1 ∧ i=0 ∧ k=0 ∧ z=14 ∧ u=9 ∧ K=1 ∧ V=12+m ∧ A+m=1) ∨
  (b=1 ∧ c=1 ∧ i=0 ∧ k=1 ∧ z=14 ∧ u=10 ∧ K=0 ∧ V=4 ∧ A=0) ∨
  (b=1 ∧ c=1 ∧ i=1 ∧ k=1 ∧ z=15 ∧ u=12 ∧ K=0 ∧ V=6)

theorem return_selected (b c i k m K V A z u : Nat)
    (ib : i≤1) (kb : k≤1) (mb : m≤1)
    (tail : TailPort b c i z)
    (uimage : u=return12 z k) (vimage : V=return13 u m)
    (cover : Terminal13LowFifth.FifthCover K V A) :
    ReturnPort b c i k m K V A z u := by
  have ibits : i=0 ∨ i=1 := by omega
  have kbits : k=0 ∨ k=1 := by omega
  unfold Terminal13LowFifth.FifthCover at cover
  unfold ReturnPort
  rcases tail with ⟨bzero,cone,zvalue⟩ | ⟨bone,czero,zvalue⟩ | ⟨bone,cone,zvalue⟩
  · rcases ibits with izero | ione
    · rcases kbits with kzero | kone
      · have uv : u=1 := by rw [zvalue,izero,kzero] at uimage; exact uimage
        have vv : V=4 := by
          rw [uv,return13_small 1 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        have ka : K=0 ∧ A=0 := by omega
        exact Or.inl ⟨bzero,cone,izero,kzero,by omega,uv,ka.1,vv,ka.2⟩
      · have uv : u=2 := by rw [zvalue,izero,kone] at uimage; exact uimage
        have vv : V=5 := by
          rw [uv,return13_small 2 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        exfalso
        omega
    · rcases kbits with kzero | kone
      · have uv : u=3 := by rw [zvalue,ione,kzero] at uimage; exact uimage
        have vv : V=6 := by
          rw [uv,return13_small 3 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        have ka : K=0 := by omega
        exact Or.inr (Or.inl ⟨bzero,cone,ione,kzero,by omega,uv,ka,vv⟩)
      · have uv : u=4 := by rw [zvalue,ione,kone] at uimage; exact uimage
        have vv : V=7 := by
          rw [uv,return13_small 4 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        have ka : K=0 ∧ A=1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨bzero,cone,ione,kone,by omega,uv,ka.1,vv,ka.2⟩))
  · rcases ibits with izero | ione
    · rcases kbits with kzero | kone
      · have uv : u=5 := by rw [zvalue,izero,kzero] at uimage; exact uimage
        have vv : V=8 := by
          rw [uv,return13_small 5 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        have ka : K=0 ∧ A=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bone,czero,izero,kzero,by omega,uv,ka.1,vv,ka.2⟩)))
      · have uv : u=6 := by rw [zvalue,izero,kone] at uimage; exact uimage
        have vv : V=9 := by
          rw [uv,return13_small 6 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        exfalso
        omega
    · rcases kbits with kzero | kone
      · have uv : u=7 := by rw [zvalue,ione,kzero] at uimage; exact uimage
        have vv : V=10 := by
          rw [uv,return13_small 7 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        exfalso
        omega
      · have uv : u=8 := by rw [zvalue,ione,kone] at uimage; exact uimage
        have vv : V=11 := by
          rw [uv,return13_small 8 m (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        exfalso
        omega
  · rcases ibits with izero | ione
    · rcases kbits with kzero | kone
      · have uv : u=9 := by rw [zvalue,izero,kzero] at uimage; exact uimage
        have vv : V=12+m := by
          rw [uv,return13_nine m mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        have ka : K=1 ∧ A+m=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bone,cone,izero,kzero,by omega,uv,ka.1,vv,ka.2⟩))))
      · have uv : u=10 := by rw [zvalue,izero,kone] at uimage; exact uimage
        have vv : V=4 := by
          rw [uv,return13_large 10 m (by decide) (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        have ka : K=0 ∧ A=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bone,cone,izero,kone,by omega,uv,ka.1,vv,ka.2⟩)))))
    · rcases kbits with kzero | kone
      · have uv : u=11 := by rw [zvalue,ione,kzero] at uimage; exact uimage
        have vv : V=5 := by
          rw [uv,return13_large 11 m (by decide) (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        exfalso
        omega
      · have uv : u=12 := by rw [zvalue,ione,kone] at uimage; exact uimage
        have vv : V=6 := by
          rw [uv,return13_large 12 m (by decide) (by decide) mb] at vimage
          exact vimage
        clear uimage vimage ib kb
        have ka : K=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨bone,cone,ione,kone,by omega,uv,ka,vv⟩))))))

theorem return_values (b c i k m K V A z u : Nat) (mb : m≤1)
    (ports : ReturnPort b c i k m K V A z u) :
    (K=0 ∧ (V=4 ∨ V=6 ∨ V=7 ∨ V=8)) ∨
    (K=1 ∧ (V=12 ∨ V=13)) := by
  unfold ReturnPort at ports
  omega

theorem high13_port (b c i k m K V A z u : Nat)
    (ports : ReturnPort b c i k m K V A z u) (high : K=1) :
    b=1 ∧ c=1 ∧ i=0 ∧ k=0 ∧ z=14 ∧ u=9 ∧ V=12+m ∧ A+m=1 := by
  unfold ReturnPort at ports
  omega

#print axioms image11_sixth
#print axioms image12_fifth
#print axioms late_tail
#print axioms tail_selected
#print axioms return13_small
#print axioms return13_nine
#print axioms return13_large
#print axioms return_selected
#print axioms return_values
#print axioms high13_port
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturn
