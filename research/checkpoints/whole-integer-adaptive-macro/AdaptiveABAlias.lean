import CompressedRankBridge
import WholeAdaptiveK
import P196.Foundations.SafeComponent

namespace Fusion196.AdaptiveABAlias
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true

def G : Nat→Nat
  | 0 => 0
  | k+1 => 1+100000000*G k

theorem gp (k:Nat) : 10^(8*k)=1+99999999*G k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 8*(k+1)=8*k+8 by omega,Nat.pow_add,ih]
    simp only [G,show (10:Nat)^8=100000000 by decide,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one]
    omega

theorem gadd (k:Nat) : G (k+1)=G k+10^(8*k) := by
  rw [gp]
  simp only [G]
  omega

def rep (k a:Nat) := a*G k

theorem rep_succ (k a:Nat) : rep (k+1) a=a+100000000*rep k a := by
  simp only [rep,G,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  ac_rfl

theorem rep_bound (k a:Nat) (ha:a<100000000) : rep k a<10^(8*k) := by
  induction k with
  | zero => simp [rep,G]
  | succ k ih =>
    rw [rep_succ,show 8*(k+1)=8*k+8 by omega,Nat.pow_add,show (10:Nat)^8=100000000 by decide]
    rw [Nat.mul_comm (10^(8*k)) 100000000]
    omega

theorem rep_reverse (k a:Nat) (ha:a<100000000) :
    paddedReverse (8*k) (rep k a)=rep k (paddedReverse 8 a) := by
  induction k with
  | zero => simp [rep,G,paddedReverse,DecimalDigits.value]
  | succ k ih =>
    rw [rep_succ,show 8*(k+1)=8+8*k by omega]
    rw [show (100000000:Nat)=10^8 by decide]
    rw [reverse_blocks 8 (8*k) a (rep k a) (by simpa using ha) (rep_bound k a ha),ih]
    unfold rep
    rw [gadd,Nat.mul_add]
    ac_rfl

structure Form where
  pl : Nat
  p : Nat
  a : Nat
  ml : Nat
  m : Nat
  b : Nat
  zl : Nat
  z : Nat

def wf (w:Form) (k:Nat) : List Block :=
  [(w.zl,w.z),(8*k,rep k w.b),(w.ml,w.m),(8*k,rep k w.a),(w.pl,w.p)]

def back (w:Form) : Form :=
  ⟨w.zl,paddedReverse w.zl w.z,paddedReverse 8 w.b,
   w.ml,paddedReverse w.ml w.m,paddedReverse 8 w.a,
   w.pl,paddedReverse w.pl w.p⟩

def Valid (w:Form) : Prop :=
  0<w.pl ∧ 10^(w.pl-1)≤w.p ∧ w.p<10^w.pl ∧
  w.a<100000000 ∧ w.m<10^w.ml ∧ w.b<100000000 ∧ w.z<10^w.zl
instance (w:Form) : Decidable (Valid w) := by unfold Valid; infer_instance

structure Poly where
  c2 : Nat
  c1 : Nat
  c0 : Nat
  deriving DecidableEq

def eval (p:Poly) (k:Nat) : Nat := p.c2*G k*G k+p.c1*G k+p.c0

def coeff (w:Form) : Poly :=
  let M:=10^w.ml
  let Z:=10^w.zl
  let D:=99999999
  ⟨w.p*M*Z*D*D+w.a*M*Z*D,
   2*w.p*M*Z*D+w.a*M*Z+w.m*Z*D+w.b*Z,
   w.p*M*Z+w.m*Z+w.z⟩

def addPoly (p q:Poly) : Poly := ⟨p.c2+q.c2,p.c1+q.c1,p.c0+q.c0⟩

theorem eval_add (p q:Poly) (k:Nat) :
    eval (addPoly p q) k=eval p k+eval q k := by
  unfold eval addPoly
  simp only [Nat.add_mul]
  ac_rfl

theorem wf_bound (w:Form) (k:Nat) (h:Valid w) : Bounded (wf w k) := by
  obtain ⟨_,_,hp,ha,hm,hb,hz⟩:=h
  exact ⟨hz,rep_bound k _ hb,hm,rep_bound k _ ha,hp,True.intro⟩

theorem wf_full (w:Form) (k:Nat) (h:Valid w) : Full (wf w k) := by
  obtain ⟨hl,hlp,hp,ha,hm,hb,hz⟩:=h
  exact full_cons _ _ _ hz (full_cons _ _ _ (rep_bound k _ hb)
    (full_cons _ _ _ hm (full_cons _ _ _ (rep_bound k _ ha) (full_single _ _ hl hlp hp))))

theorem wf_eval (w:Form) (k:Nat) : num (wf w k)=eval (coeff w) k := by
  simp only [wf,num,coeff,eval,rep]
  rw [gp]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.mul_zero]
  rw [show 2*w.p*10^w.ml*10^w.zl*99999999 =
    w.p*10^w.ml*10^w.zl*99999999+w.p*10^w.ml*10^w.zl*99999999 by
      rw [show (2:Nat)=1+1 by decide]; simp only [Nat.add_mul,Nat.one_mul]]
  simp only [Nat.add_mul,Nat.mul_assoc]
  ac_rfl

theorem wf_back (w:Form) (k:Nat) (ha:w.a<100000000) (hb:w.b<100000000) :
    backwards (wf w k)=num (wf (back w) k) := by
  simp only [wf,backwards,back,scale,num]
  rw [rep_reverse k w.a ha,rep_reverse k w.b hb]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.mul_zero]
  ac_rfl

theorem step_form (w z:Form) (k:Nat) (h:Valid w)
    (he:addPoly (coeff w) (coeff (back w))=coeff z) :
    step (num (wf w k))=num (wf z k) := by
  rw [step,actual_reverse _ (wf_bound w k h) (wf_full w k h)]
  have ha:w.a<100000000:=h.2.2.2.1
  have hb:w.b<100000000:=h.2.2.2.2.2.1
  rw [wf_back w k ha hb,wf_eval,wf_eval,wf_eval,←eval_add,he]

theorem nonpal_gt (w:Form) (k:Nat) (h:Valid w)
    (h2:(coeff (back w)).c2≤(coeff w).c2)
    (h1:(coeff (back w)).c1≤(coeff w).c1)
    (h0:(coeff (back w)).c0<(coeff w).c0) :
    ¬Palindrome (num (wf w k)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (wf_bound w k h) (wf_full w k h)] at hp
  have ha:w.a<100000000:=h.2.2.2.1
  have hb:w.b<100000000:=h.2.2.2.2.2.1
  rw [wf_back w k ha hb,wf_eval,wf_eval] at hp
  have h2a:=Nat.mul_le_mul_right (G k) h2
  have h2b:=Nat.mul_le_mul_right (G k) h2a
  have h1a:=Nat.mul_le_mul_right (G k) h1
  unfold eval at hp
  omega

theorem nonpal_lt (w:Form) (k:Nat) (h:Valid w)
    (h2:(coeff w).c2≤(coeff (back w)).c2)
    (h1:(coeff w).c1≤(coeff (back w)).c1)
    (h0:(coeff w).c0<(coeff (back w)).c0) :
    ¬Palindrome (num (wf w k)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (wf_bound w k h) (wf_full w k h)] at hp
  have ha:w.a<100000000:=h.2.2.2.1
  have hb:w.b<100000000:=h.2.2.2.2.2.1
  rw [wf_back w k ha hb,wf_eval,wf_eval] at hp
  have h2a:=Nat.mul_le_mul_right (G k) h2
  have h2b:=Nat.mul_le_mul_right (G k) h2a
  have h1a:=Nat.mul_le_mul_right (G k) h1
  unfold eval at hp
  omega

def a0 : Form := ⟨4,1579,99992002,9,999951006,300003,7,55000⟩
def a1 : Form := ⟨5,15855,220033,8,551166,220033,7,54751⟩
def a2 : Form := ⟨5,31600,550055,8,1212321,550055,7,110602⟩
def a3 : Form := ⟨6,522011,11001100,8,13355331,11001100,6,111215⟩
def a4 : Form := ⟨7,1034122,11111111,8,26710662,11111111,6,221440⟩
def b0 : Form := ⟨4,1428,95959595,6,959893,30303030,9,303030000⟩
def b1 : Form := ⟨4,1429,26262626,8,26292729,26262626,7,2628241⟩
def b2 : Form := ⟨4,2857,52525252,8,52585458,52525252,7,5257482⟩
def b3 : Form := ⟨2,57,5050505,10,505170917,5050505,7,515064⟩
def b4 : Form := ⟨6,103102,1010101,8,2428242,1010101,6,20139⟩
def b5 : Form := ⟨7,1034122,11111111,8,26710662,11111111,6,221440⟩

theorem a0_valid : Valid a0 := by decide
theorem a1_valid : Valid a1 := by decide
theorem a2_valid : Valid a2 := by decide
theorem a3_valid : Valid a3 := by decide
theorem a4_valid : Valid a4 := by decide
theorem b0_valid : Valid b0 := by decide
theorem b1_valid : Valid b1 := by decide
theorem b2_valid : Valid b2 := by decide
theorem b3_valid : Valid b3 := by decide
theorem b4_valid : Valid b4 := by decide
theorem b5_valid : Valid b5 := by decide
theorem a0_step (k:Nat) : step (num (wf a0 k))=num (wf a1 k) := by
  apply step_form _ _ _ a0_valid
  decide
theorem a0_safe (k:Nat) : ¬Palindrome (num (wf a0 k)) := by
  apply nonpal_gt _ _ a0_valid <;> decide
theorem a1_step (k:Nat) : step (num (wf a1 k))=num (wf a2 k) := by
  apply step_form _ _ _ a1_valid
  decide
theorem a1_safe (k:Nat) : ¬Palindrome (num (wf a1 k)) := by
  apply nonpal_gt _ _ a1_valid <;> decide
theorem a2_step (k:Nat) : step (num (wf a2 k))=num (wf a3 k) := by
  apply step_form _ _ _ a2_valid
  decide
theorem a2_safe (k:Nat) : ¬Palindrome (num (wf a2 k)) := by
  apply nonpal_gt _ _ a2_valid <;> decide
theorem a3_step (k:Nat) : step (num (wf a3 k))=num (wf a4 k) := by
  apply step_form _ _ _ a3_valid
  decide
theorem a3_safe (k:Nat) : ¬Palindrome (num (wf a3 k)) := by
  apply nonpal_gt _ _ a3_valid <;> decide
theorem b0_step (k:Nat) : step (num (wf b0 k))=num (wf b1 k) := by
  apply step_form _ _ _ b0_valid
  decide
theorem b0_safe (k:Nat) : ¬Palindrome (num (wf b0 k)) := by
  apply nonpal_gt _ _ b0_valid <;> decide
theorem b1_step (k:Nat) : step (num (wf b1 k))=num (wf b2 k) := by
  apply step_form _ _ _ b1_valid
  decide
theorem b1_safe (k:Nat) : ¬Palindrome (num (wf b1 k)) := by
  apply nonpal_gt _ _ b1_valid <;> decide
theorem b2_step (k:Nat) : step (num (wf b2 k))=num (wf b3 k) := by
  apply step_form _ _ _ b2_valid
  decide
theorem b2_safe (k:Nat) : ¬Palindrome (num (wf b2 k)) := by
  apply nonpal_gt _ _ b2_valid <;> decide
theorem b3_step (k:Nat) : step (num (wf b3 k))=num (wf b4 k) := by
  apply step_form _ _ _ b3_valid
  decide
theorem b3_safe (k:Nat) : ¬Palindrome (num (wf b3 k)) := by
  apply nonpal_gt _ _ b3_valid <;> decide
theorem b4_step (k:Nat) : step (num (wf b4 k))=num (wf b5 k) := by
  apply step_form _ _ _ b4_valid
  decide
theorem b4_safe (k:Nat) : ¬Palindrome (num (wf b4 k)) := by
  apply nonpal_lt _ _ b4_valid <;> decide
theorem common_safe (k:Nat) : ¬Palindrome (num (wf a4 k)) := by
  apply nonpal_gt _ _ a4_valid <;> decide

theorem common_future (k:Nat) :
    orbit (num (wf a0 k)) 4=num (wf a4 k) ∧
    orbit (num (wf b0 k)) 5=num (wf a4 k) ∧
    (∀j,j<4→¬Palindrome (orbit (num (wf a0 k)) j)) ∧
    (∀j,j<5→¬Palindrome (orbit (num (wf b0 k)) j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · change step (step (step (step (num (wf a0 k)))))=_
    rw [a0_step,a1_step,a2_step,a3_step]
  · change step (step (step (step (step (num (wf b0 k))))))=_
    rw [b0_step,b1_step,b2_step,b3_step,b4_step]
    rfl
  · intro j hj
    have hc:j=0∨j=1∨j=2∨j=3:=by omega
    rcases hc with rfl|rfl|rfl|rfl
    · exact a0_safe k
    · change ¬Palindrome (step (num (wf a0 k)))
      rw [a0_step];exact a1_safe k
    · change ¬Palindrome (step (step (num (wf a0 k))))
      rw [a0_step,a1_step];exact a2_safe k
    · change ¬Palindrome (step (step (step (num (wf a0 k)))))
      rw [a0_step,a1_step,a2_step];exact a3_safe k
  · intro j hj
    have hc:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact b0_safe k
    · change ¬Palindrome (step (num (wf b0 k)))
      rw [b0_step];exact b1_safe k
    · change ¬Palindrome (step (step (num (wf b0 k))))
      rw [b0_step,b1_step];exact b2_safe k
    · change ¬Palindrome (step (step (step (num (wf b0 k)))))
      rw [b0_step,b1_step,b2_step];exact b3_safe k
    · change ¬Palindrome (step (step (step (step (num (wf b0 k))))))
      rw [b0_step,b1_step,b2_step,b3_step];exact b4_safe k

theorem true_widths (k:Nat) :
    Full (wf a0 k) ∧ Full (wf b0 k) ∧ Full (wf a4 k) ∧
    width (wf a0 k)=20+16*k ∧ width (wf b0 k)=19+16*k ∧
    width (wf a4 k)=21+16*k := by
  refine ⟨wf_full _ _ a0_valid,wf_full _ _ b0_valid,wf_full _ _ a4_valid,?_,?_,?_⟩
  · simp [wf,width,a0]; omega
  · simp [wf,width,b0]; omega
  · simp [wf,width,a4]; omega

theorem component (k:Nat) : SafeComponent.Connected step Palindrome
    (num (wf a0 k)) (num (wf b0 k)) := by
  let root:=num (wf a0 k)
  have h0:SafeComponent.Connected step Palindrome root root:=.refl
  have h1:=SafeComponent.Connected.forward h0 (a0_safe k)
  change SafeComponent.Connected step Palindrome root (step (num (wf a0 k))) at h1
  rw [a0_step] at h1
  have h2:=SafeComponent.Connected.forward h1 (a1_safe k)
  rw [a1_step] at h2
  have h3:=SafeComponent.Connected.forward h2 (a2_safe k)
  rw [a2_step] at h3
  have h4:=SafeComponent.Connected.forward h3 (a3_safe k)
  rw [a3_step] at h4
  have hB4:SafeComponent.Connected step Palindrome root (step (num (wf b4 k))) := by
    rw [b4_step]
    exact h4
  have hB4':=SafeComponent.Connected.backward hB4 (b4_safe k)
  have hB3:SafeComponent.Connected step Palindrome root (step (num (wf b3 k))) := by
    rw [b3_step];exact hB4'
  have hB3':=SafeComponent.Connected.backward hB3 (b3_safe k)
  have hB2:SafeComponent.Connected step Palindrome root (step (num (wf b2 k))) := by
    rw [b2_step];exact hB3'
  have hB2':=SafeComponent.Connected.backward hB2 (b2_safe k)
  have hB1:SafeComponent.Connected step Palindrome root (step (num (wf b1 k))) := by
    rw [b1_step];exact hB2'
  have hB1':=SafeComponent.Connected.backward hB1 (b1_safe k)
  have hB0:SafeComponent.Connected step Palindrome root (step (num (wf b0 k))) := by
    rw [b0_step];exact hB1'
  exact SafeComponent.Connected.backward hB0 (b0_safe k)

#print axioms Fusion196.AdaptiveABAlias.common_future
#print axioms Fusion196.AdaptiveABAlias.common_safe
#print axioms Fusion196.AdaptiveABAlias.true_widths
#print axioms Fusion196.AdaptiveABAlias.component


end Fusion196.AdaptiveABAlias
