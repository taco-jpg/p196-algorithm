import P196.Dynamics.RepunitQuotients.WholeReturns.WholeGGFFF
namespace Fusion196.VariableGuardComplement
open Lychrel196 X07GuardBridge Fusion196.WholeGGFFF PaperX07Rigidity
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def val (m a w b : Nat) : Nat := C m a (10^m-1-w) b
def S (m w : Nat) : Nat := w+R m w

theorem flat_no_wrap (m a w b : Nat) (ha:0<a) (ha':a<10)
    (hb:b<10) (hw:w<10^m) (_hs:a+b≤8)
    (h:S m w+1<10^m) :
    step (val m a w b)=val m (a+b+1) (S m w+1) (a+b) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hk:10^m-1-w<10^m:=by omega
  have hr:=reverse_complement m w hw
  have hrb:=paddedReverse_lt m w
  unfold val
  rw [step_C _ _ _ _ ha ha' hk hb]
  unfold C S at *
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

theorem flat_wrap (m a w b : Nat) (ha:0<a) (ha':a<10)
    (hb:b<10) (hw:w<10^m) (_hs:a+b≤9)
    (h:10^m≤S m w+1) :
    S m w+1-10^m<10^m ∧
    step (val m a w b)=val m (a+b) (S m w+1-10^m) (a+b) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hk:10^m-1-w<10^m:=by omega
  have hr:=reverse_complement m w hw
  have hrb:=paddedReverse_lt m w
  have hS:S m w+1<2*10^m:=by unfold S;omega
  refine ⟨by omega,?_⟩
  unfold val
  rw [step_C _ _ _ _ ha ha' hk hb]
  unfold C S at *
  omega

theorem grow_ordinary (m a w b : Nat) (ha:0<a) (ha':a<10)
    (hb:b<10) (hw:w<10^m) (hs:10≤a+b) :
    (18-(a+b))*10^m+S m w<10^(m+1) ∧
    step (val m a w b)=val (m+1) 1
      ((18-(a+b))*10^m+S m w) (a+b-10) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hk:10^m-1-w<10^m:=by omega
  have hr:=reverse_complement m w hw
  have hrb:=paddedReverse_lt m w
  have hsum:18-(a+b)+(a+b)=18:=by omega
  have hm: (18-(a+b))*10^m+(a+b)*10^m=18*10^m:=by
    rw [←Nat.add_mul,hsum]
  have hcap:(18-(a+b))*10^m≤8*10^m:=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_,?_⟩
  · unfold S
    rw [Nat.pow_succ]
    omega
  · unfold val
    rw [step_C _ _ _ _ ha ha' hk hb]
    unfold C S
    rw [Nat.pow_succ]
    rw [Nat.mul_comm (10^m) (a+b)]
    omega

theorem grow_nine (m a w b : Nat) (ha:0<a) (ha':a<10)
    (hb:b<10) (hw:w<10^m) (hs:a+b=9)
    (h:S m w+1<10^m) :
    9*10^m+S m w+1<10^(m+1) ∧
    step (val m a w b)=val (m+1) 1 (9*10^m+S m w+1) 9 := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hk:10^m-1-w<10^m:=by omega
  have hr:=reverse_complement m w hw
  have hrb:=paddedReverse_lt m w
  refine ⟨?_,?_⟩
  · rw [Nat.pow_succ];omega
  · unfold val
    rw [step_C _ _ _ _ ha ha' hk hb,hs]
    unfold S at h
    unfold C S
    rw [Nat.pow_succ]
    omega

theorem safe_of_neq (m a w b : Nat) (ha:0<a) (ha':a<10)
    (hb:b<10) (hw:w<10^m) (h:a≠b∨w≠R m w) :
    ¬Palindrome (val m a w b) := by
  rcases h with h|h
  · exact nonpal_C _ _ _ _ ha ha' (by omega) hb h
  · intro bad
    unfold Palindrome val at bad
    rw [reverse_C _ _ _ _ ha ha' (by omega) hb] at bad
    have hr:=reverse_complement m w hw
    have hrb:=paddedReverse_lt m w
    have hc:10^m-1-w<10^m:=by omega
    unfold C at bad
    have hab:a=b:=by omega
    rw [hab] at bad
    omega

#print axioms Fusion196.VariableGuardComplement.flat_no_wrap
#print axioms Fusion196.VariableGuardComplement.flat_wrap
#print axioms Fusion196.VariableGuardComplement.grow_ordinary
#print axioms Fusion196.VariableGuardComplement.grow_nine
#print axioms Fusion196.VariableGuardComplement.safe_of_neq
end Fusion196.VariableGuardComplement
