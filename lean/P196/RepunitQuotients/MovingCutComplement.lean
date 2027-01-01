import P196.RenewalSourceObstructions.SourceRigidity.Padded

namespace Fusion196.MovingCutComplement
open Lychrel196 X07GuardBridge PaperX07Rigidity
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def num (k m a w z : Nat) : Nat := z + 10^k * (w + 10^m*a)

theorem step_blocks (k m a w z : Nat) (hk : 0<k)
    (ha : a<10^k) (hal : 10^(k-1)≤a)
    (hw : w<10^m) (hz : z<10^k) :
    step (num k m a w z) =
      (z+R k a)+10^k*(w+R m w+10^m*(a+R k z)) := by
  unfold num step
  rw [ordinary_reverse_three_blocks k m k z w a hz hw ha hk hal]
  simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  ac_rfl

theorem step_carries (k m a w z a' u z' l h g d : Nat)
    (hk:0<k) (ha:a<10^k) (hal:10^(k-1)≤a)
    (hw:w<10^m) (hz:z<10^k)
    (hl:z+R k a=z'+10^k*l)
    (hm:w+R m w+l=u+10^m*h)
    (hh:a+R k z+h=10^g*a'+d) :
    step (num k m a w z)=num k (m+g) a' (u+10^m*d) z' := by
  rw [step_blocks k m a w z hk ha hal hw hz,hl]
  calc
    z' + 10^k*l + 10^k*(w+R m w+10^m*(a+R k z))
        = z'+10^k*((w+R m w+l)+10^m*(a+R k z)) := by
          simp only [Nat.mul_add]; ac_rfl
    _ = z'+10^k*(u+10^m*(a+R k z+h)) := by
          rw [hm]; simp only [Nat.mul_add]; ac_rfl
    _ = num k (m+g) a' (u+10^m*d) z' := by
          rw [hh]; unfold num; rw [Nat.pow_add]
          simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl

def actualInner (m l k : Nat) : Nat :=
  if l=0 then 10^m-1-k else k

def nextK (m k : Nat) : Nat := 10^m-2-k-R m k

def innerResidue (m l k : Nat) : Nat :=
  if l=0 then nextK m k else k+R m k+1

theorem inner_carry (m l k : Nat) (hl:l≤1)
    (hk:k<10^m) (hg:k+R m k+1<10^m) :
    actualInner m l k+R m (actualInner m l k)+l =
      innerResidue m l k+10^m*(1-l) := by
  have hr:=reverse_complement m k hk
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hh:l=0∨l=1:=by omega
  rcases hh with rfl|rfl
  · simp only [actualInner,innerResidue,nextK,if_true,Nat.add_zero,Nat.sub_zero,Nat.one_mul,Nat.mul_one]
    omega
  · simp [actualInner,innerResidue]

theorem inner_next (m l k g : Nat) (hl:l≤1) (hg:g≤1)
    (_hk:k<10^m) (hs:k+R m k+1<10^m) :
    innerResidue m l k+10^m*(9*l*g) =
      actualInner (m+g) (1-l) (nextK m k) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hh:l=0∨l=1:=by omega
  have gg:g=0∨g=1:=by omega
  rcases hh with rfl|rfl <;> rcases gg with rfl|rfl <;>
    simp only [innerResidue,actualInner,nextK,Nat.pow_succ,Nat.add_zero,Nat.sub_zero,
      Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.sub_self,
      if_true,if_false,show ¬(1:Nat)=0 by decide] <;> omega

theorem normalized_step (k m a z K a' z' l g : Nat)
    (hk:0<k) (ha:a<10^k) (hal:10^(k-1)≤a)
    (hz:z<10^k) (hK:K<10^m) (hguard:K+R m K+1<10^m)
    (hl:l≤1) (hg:g≤1)
    (hlo:z+R k a=z'+10^k*l)
    (hhi:a+R k z+(1-l)=10^g*a'+9*l*g) :
    step (num k m a (actualInner m l K) z) =
      num k (m+g) a' (actualInner (m+g) (1-l) (nextK m K)) z' := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hw:actualInner m l K<10^m:=by unfold actualInner; split <;> omega
  have h:=step_carries k m a (actualInner m l K) z a'
    (innerResidue m l K) z' l (1-l) g (9*l*g)
    hk ha hal hw hz (by simpa using hlo) (inner_carry m l K hl hK hguard) hhi
  simpa only [inner_next m l K g hl hg hK hguard] using h

theorem peel_num (k m a j z u v : Nat) :
    num k (m+2) a (v+10*(j+10^m*u)) z =
      num (k+1) m (10*a+u) j (10^k*v+z) := by
  unfold num
  simp only [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.pow_succ,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  ac_rfl

theorem peel_rev (k a V u : Nat) (ha:a<10^k) (hv:V<10^k) (hu:u<10) :
    R (k+1) (V+10^k*u)=u+10*R k V ∧
    R (k+1) (10*a+u)=R k a+10^k*u := by
  constructor
  · rw [reverse_blocks k 1 V u hv (by simpa using hu),reverse_one,Nat.mod_eq_of_lt hu]
  · have q:=reverse_blocks 1 k u a (by simpa using hu) ha
    rw [reverse_one,Nat.mod_eq_of_lt hu] at q
    simpa [Nat.add_comm,Nat.pow_one] using q

theorem peel_charges (k a V u : Nat) (ha:a<10^k) (hv:V<10^k) (hu:u<10) :
    ((R (k+1) (V+10^k*u):Nat):Int) - ((10*a+u:Nat):Int)
      = 10*((R k V:Nat):Int) - 10*(a:Int) ∧
    ((V+10^k*u:Nat):Int) - ((R (k+1) (10*a+u):Nat):Int)
      = (V:Int)-(R k a:Int) := by
  obtain ⟨h1,h2⟩:=peel_rev k a V u ha hv hu
  rw [h1,h2]
  omega

#print axioms Fusion196.MovingCutComplement.step_blocks
#print axioms Fusion196.MovingCutComplement.step_carries
#print axioms Fusion196.MovingCutComplement.inner_carry
#print axioms Fusion196.MovingCutComplement.inner_next
#print axioms Fusion196.MovingCutComplement.normalized_step
#print axioms Fusion196.MovingCutComplement.peel_num
#print axioms Fusion196.MovingCutComplement.peel_charges
end Fusion196.MovingCutComplement
