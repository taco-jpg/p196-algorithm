
import CompressedRankBridge
import P196.Foundations.SafeComponent
namespace Fusion196.StrictGFInduced
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def shellWord (L K l h:Nat):List Block := [(1,l),(L,K),(1,h)]
def shell (L K l h:Nat):Nat := num (shellWord L K l h)
theorem shell_num (L K l h:Nat):
    shell L K l h=l+10*K+10^(L+1)*h := by
  simp only [shell,shellWord,num,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.pow_succ,Nat.pow_one]
  ac_rfl
theorem rev_digit (d:Nat)(hd:d<10):paddedReverse 1 d=d := by
  have he:d=0∨d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9 := by omega
  rcases he with h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide +kernel
theorem shell_bound (L K l h:Nat)(hk:K<10^L)(hl:l<10)(hh:h<10):Bounded (shellWord L K l h) := by
  exact ⟨hl,hk,hh,trivial⟩
theorem shell_full (L K l h:Nat)(hk:K<10^L)(hl:l<10)(hh:h<10)(h0:0<h):Full (shellWord L K l h) := by
  exact full_cons _ _ _ hl (full_cons _ _ _ hk (full_single 1 h (by decide) (by change 1≤h;omega) hh))
theorem shell_rev (L K l h:Nat)(hk:K<10^L)(hl:l<10)(hh:h<10)(h0:0<h):
    reverse10 (shell L K l h)=h+10*paddedReverse L K+10^(L+1)*l := by
  change reverse10 (num (shellWord L K l h))=_
  rw [actual_reverse _ (shell_bound _ _ _ _ hk hl hh) (shell_full _ _ _ _ hk hl hh h0)]
  simp only [shellWord,backwards,scale_eq,width,rev_digit h hh,rev_digit l hl,Nat.pow_succ,Nat.pow_one,
    Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.zero_add]
  ac_rfl
theorem shell_step (L K l h:Nat)(hk:K<10^L)(hl:l<10)(hh:h<10)(h0:0<h):
    step (shell L K l h)=l+h+10*(K+paddedReverse L K)+10^(L+1)*(l+h) := by
  rw [step,shell_rev _ _ _ _ hk hl hh h0,shell_num]
  simp only [Nat.mul_add]
  ac_rfl
theorem shell_safe (L K l h:Nat)(hk:K<10^L)(hl:l<10)(hh:h<10)(h0:0<h)(hne:l≠h):
    ¬Palindrome (shell L K l h) := by
  intro hp
  unfold Palindrome at hp
  rw [shell_rev _ _ _ _ hk hl hh h0,shell_num] at hp
  have he:=congrArg (fun z:Nat=>z%10) hp
  change (h+10*paddedReverse L K+10^(L+1)*l)%10=(l+10*K+10^(L+1)*h)%10 at he
  simp only [Nat.pow_succ,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.mul_zero,Nat.zero_mod,
    Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hh] at he
  exact hne he.symm

def S (L K:Nat):Nat := K+paddedReverse L K-10^L
def nextK (L K:Nat):Nat := 7*10^L+S L K+paddedReverse L (S L K)+1
theorem s_bound (L K:Nat)(hk:K<10^L):S L K<10^L := by
  have hr:=paddedReverse_lt L K
  unfold S
  omega
theorem next_bound (L K:Nat)(hk:K<10^L):nextK L K<10^(L+1) := by
  have hs:=s_bound L K hk
  have hr:=paddedReverse_lt L (S L K)
  unfold nextK
  rw [Nat.pow_succ]
  omega
theorem macro_F (L K:Nat)(hk:K<10^L)(hg:10^L≤K+paddedReverse L K):
    step (shell L K 0 8)=shell L (S L K) 8 9 := by
  rw [shell_step _ _ _ _ hk (by decide) (by decide) (by decide),shell_num]
  unfold S
  rw [Nat.pow_succ]
  omega
theorem macro_G (L K:Nat)(hk:K<10^L):
    step (shell L (S L K) 8 9)=shell (L+1) (nextK L K) 7 1 := by
  rw [shell_step _ _ _ _ (s_bound _ _ hk) (by decide) (by decide) (by decide),shell_num]
  unfold nextK
  simp only [Nat.pow_succ]
  omega
theorem macro_common (L K:Nat)(hk:K<10^L):
    step (shell (L+1) (nextK L K) 7 1)=step (shell (L+1) (nextK L K) 0 8) := by
  rw [shell_step _ _ _ _ (next_bound _ _ hk) (by decide) (by decide) (by decide),
    shell_step _ _ _ _ (next_bound _ _ hk) (by decide) (by decide) (by decide)]
theorem append_macro (root L K:Nat)(hk:K<10^L)(hg:10^L≤K+paddedReverse L K)
    (hc:SafeComponent.Connected step Palindrome root (shell L K 0 8)):
    SafeComponent.Connected step Palindrome root (shell (L+1) (nextK L K) 0 8) := by
  have h1:=hc.forward (shell_safe L K 0 8 hk (by decide) (by decide) (by decide) (by decide))
  rw [macro_F _ _ hk hg] at h1
  have h2:=h1.forward (shell_safe L (S L K) 8 9 (s_bound _ _ hk) (by decide) (by decide) (by decide) (by decide))
  rw [macro_G _ _ hk] at h2
  have h3:=h2.forward (shell_safe (L+1) (nextK L K) 7 1 (next_bound _ _ hk) (by decide) (by decide) (by decide) (by decide))
  rw [macro_common _ _ hk] at h3
  exact h3.backward (shell_safe (L+1) (nextK L K) 0 8 (next_bound _ _ hk) (by decide) (by decide) (by decide) (by decide))

theorem powered_large (n:Nat):n<10^(n+1) := by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [Nat.pow_succ]
    omega
theorem always_overflow_exists (L:Nat)(K:Nat→Nat)
    (hB:∀ t,K t<10^(L+t))
    (hG:∀ t,10^(L+t)≤K t+paddedReverse (L+t) (K t))
    (hN:∀ t,K (t+1)=nextK (L+t) (K t)):
    ∃ n:Nat,0<n ∧ IsLychrel n := by
  let root:=shell L (K 0) 0 8
  have hc:∀ t,SafeComponent.Connected step Palindrome root (shell (L+t) (K t) 0 8) := by
    intro t
    induction t with
    | zero=>exact .refl
    | succ t ih=>
      rw [show L+(t+1)=(L+t)+1 by omega,hN]
      exact append_macro _ _ _ (hB t) (hG t) ih
  apply SafeComponent.original_positive_existence_of_unbounded_component root
  intro B
  refine ⟨shell (L+B) (K B) 0 8,hc B,?_⟩
  rw [shell_num]
  have h:=powered_large B
  have hp:10^(B+1)≤10^(L+B+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega
#print axioms macro_F
#print axioms macro_G
#print axioms append_macro
#print axioms always_overflow_exists


-- Autonomous padded inner map.  The extra bit t is actual overflow.
def tbit (L s:Nat):Nat := if 10^L≤s+paddedReverse L s+1 then 1 else 0
def vpart (L s:Nat):Nat := s+paddedReverse L s+1-tbit L s*10^L
def kfrom (L s:Nat):Nat := 7*10^L+s+paddedReverse L s+1
def good (L s:Nat):Prop :=
  3*10^L≤tbit L s*10^L+vpart L s+10*paddedReverse L (vpart L s)+7+tbit L s
def nextS (L s:Nat):Nat :=
  tbit L s*10^L+vpart L s+10*paddedReverse L (vpart L s)+7+tbit L s-3*10^L

theorem tbit_bound (L s:Nat):tbit L s≤1 := by
  unfold tbit
  split <;> omega
theorem vpart_balance (L s:Nat):
    vpart L s+tbit L s*10^L=s+paddedReverse L s+1 := by
  unfold vpart tbit
  split <;> simp_all <;> omega
theorem vpart_bound (L s:Nat)(hs:s<10^L):vpart L s<10^L := by
  have hr:=paddedReverse_lt L s
  unfold vpart tbit
  split <;> simp_all <;> omega
theorem kfrom_bound (L s:Nat)(hs:s<10^L):kfrom L s<10^(L+1) := by
  have hr:=paddedReverse_lt L s
  unfold kfrom
  rw [Nat.pow_succ]
  omega
theorem kfrom_rev (L s:Nat)(hs:s<10^L):
    paddedReverse (L+1) (kfrom L s)=10*paddedReverse L (vpart L s)+7+tbit L s := by
  have hb:=tbit_bound L s
  have hv:=vpart_bound L s hs
  have he:=vpart_balance L s
  let w:List Block := [(L,vpart L s),(1,7+tbit L s)]
  have hw:Bounded w := by
    exact ⟨hv,by change 7+tbit L s<10;omega,trivial⟩
  have hnum:num w=kfrom L s := by
    dsimp [w,num,kfrom]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_add]
    rw [Nat.mul_comm (10^L) (tbit L s)]
    omega
  have hr:=padded_num w hw
  rw [hnum] at hr
  change paddedReverse (L+1) (kfrom L s)=backwards w at hr
  rw [hr]
  simp only [w,backwards,scale_eq,width,Nat.pow_one,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.zero_add,
    rev_digit _ (by omega : 7+tbit L s<10)]
  omega
theorem kfrom_good (L s:Nat)(hs:s<10^L)(hg:good L s):
    10^(L+1)≤kfrom L s+paddedReverse (L+1) (kfrom L s) := by
  rw [kfrom_rev _ _ hs,Nat.pow_succ]
  have he:=vpart_balance L s
  unfold good at hg
  unfold kfrom
  omega
theorem nextS_eq (L s:Nat)(hs:s<10^L):
    nextS L s=S (L+1) (kfrom L s) := by
  unfold S nextS
  rw [kfrom_rev _ _ hs,Nat.pow_succ]
  have he:=vpart_balance L s
  unfold kfrom
  omega
theorem induced_exists (L:Nat)(s:Nat→Nat)
    (hB:∀t,s t<10^(L+t))(hG:∀t,good (L+t) (s t))
    (hN:∀t,s (t+1)=nextS (L+t) (s t)):
    ∃ n:Nat,0<n ∧ IsLychrel n := by
  let k:Nat→Nat := fun t=>kfrom (L+t) (s t)
  apply always_overflow_exists (L+1) k
  · intro t
    rw [show L+1+t=L+t+1 by omega]
    exact kfrom_bound _ _ (hB t)
  · intro t
    rw [show L+1+t=L+t+1 by omega]
    exact kfrom_good _ _ (hB t) (hG t)
  · intro t
    change kfrom (L+(t+1)) (s (t+1))=nextK (L+1+t) (kfrom (L+t) (s t))
    rw [hN,nextS_eq _ _ (hB t),show L+(t+1)=L+1+t by omega,show L+t+1=L+1+t by omega]
    rfl
#print axioms kfrom_rev
#print axioms induced_exists

end Fusion196.StrictGFInduced
