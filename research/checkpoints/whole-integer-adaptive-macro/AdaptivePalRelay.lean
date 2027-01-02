import CompressedRankBridge
import WholeAdaptiveK
import AdaptiveABAlias
import P196.Foundations.SafeComponent

namespace Fusion196.AdaptivePalRelay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true

def G : Nat→Nat
  | 0 => 0
  | k+1 => 1+100*G k

theorem gp (k:Nat) : 10^(2*k)=1+99*G k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,Nat.pow_add,ih]
    simp only [G,show (10:Nat)^2=100 by decide,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one]
    omega

theorem gadd (k:Nat) : G (k+1)=G k+10^(2*k) := by
  rw [gp]
  simp only [G]
  omega

def rep (k a:Nat) := a*G k

theorem rep_succ (k a:Nat) : rep (k+1) a=a+100*rep k a := by
  simp only [rep,G,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  ac_rfl

theorem rep_bound (k a:Nat) (ha:a<100) : rep k a<10^(2*k) := by
  induction k with
  | zero => simp [rep,G]
  | succ k ih =>
    rw [rep_succ,show 2*(k+1)=2*k+2 by omega,Nat.pow_add,show (10:Nat)^2=100 by decide]
    rw [Nat.mul_comm (10^(2*k)) 100]
    omega

theorem rep_reverse (k a:Nat) (ha:a<100) :
    paddedReverse (2*k) (rep k a)=rep k (paddedReverse 2 a) := by
  induction k with
  | zero => simp [rep,G,paddedReverse,DecimalDigits.value]
  | succ k ih =>
    rw [rep_succ,show 2*(k+1)=2+2*k by omega]
    rw [show (100:Nat)=10^2 by decide]
    rw [reverse_blocks 2 (2*k) a (rep k a) (by simpa using ha) (rep_bound k a ha),ih]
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
  [(w.zl,w.z),(2*k,rep k w.b),(w.ml,w.m),(2*k,rep k w.a),(w.pl,w.p)]

def back (w:Form) : Form :=
  ⟨w.zl,paddedReverse w.zl w.z,paddedReverse 2 w.b,
   w.ml,paddedReverse w.ml w.m,paddedReverse 2 w.a,
   w.pl,paddedReverse w.pl w.p⟩

def Valid (w:Form) : Prop :=
  0<w.pl ∧ 10^(w.pl-1)≤w.p ∧ w.p<10^w.pl ∧
  w.a<100 ∧ w.m<10^w.ml ∧ w.b<100 ∧ w.z<10^w.zl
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
  let D:=99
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
  rw [show 2*w.p*10^w.ml*10^w.zl*99 =
    w.p*10^w.ml*10^w.zl*99+w.p*10^w.ml*10^w.zl*99 by
      rw [show (2:Nat)=1+1 by decide]; simp only [Nat.add_mul,Nat.one_mul]]
  simp only [Nat.add_mul,Nat.mul_assoc]
  ac_rfl

theorem wf_back (w:Form) (k:Nat) (ha:w.a<100) (hb:w.b<100) :
    backwards (wf w k)=num (wf (back w) k) := by
  simp only [wf,backwards,back,scale,num]
  rw [rep_reverse k w.a ha,rep_reverse k w.b hb]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.mul_zero]
  ac_rfl

theorem step_form (w z:Form) (k:Nat) (h:Valid w)
    (he:addPoly (coeff w) (coeff (back w))=coeff z) :
    step (num (wf w k))=num (wf z k) := by
  rw [step,actual_reverse _ (wf_bound w k h) (wf_full w k h)]
  have ha:w.a<100:=h.2.2.2.1
  have hb:w.b<100:=h.2.2.2.2.2.1
  rw [wf_back w k ha hb,wf_eval,wf_eval,wf_eval,←eval_add,he]

theorem nonpal_gt (w:Form) (k:Nat) (h:Valid w)
    (h2:(coeff (back w)).c2≤(coeff w).c2)
    (h1:(coeff (back w)).c1≤(coeff w).c1)
    (h0:(coeff (back w)).c0<(coeff w).c0) :
    ¬Palindrome (num (wf w k)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (wf_bound w k h) (wf_full w k h)] at hp
  have ha:w.a<100:=h.2.2.2.1
  have hb:w.b<100:=h.2.2.2.2.2.1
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
  have ha:w.a<100:=h.2.2.2.1
  have hb:w.b<100:=h.2.2.2.2.2.1
  rw [wf_back w k ha hb,wf_eval,wf_eval] at hp
  have h2a:=Nat.mul_le_mul_right (G k) h2
  have h2b:=Nat.mul_le_mul_right (G k) h2a
  have h1a:=Nat.mul_le_mul_right (G k) h1
  unfold eval at hp
  omega
def a0 : Form := ⟨7,1034122,11,14,11111126710662,11,12,111111221440⟩
def a1 : Form := ⟨7,1475343,22,14,22222392728283,22,12,222223435741⟩
def a2 : Form := ⟨7,2950686,44,14,44444775555576,44,12,444446871482⟩
def a3 : Form := ⟨7,5792472,88,14,88889451111153,88,12,888893732074⟩
def a4 : Form := ⟨9,104948468,77,14,77778022223088,77,11,77776475049⟩
def a5 : Form := ⟨10,1045523146,55,14,55658344443966,55,11,55641324450⟩
def b0 : Form := ⟨10,1044623047,55,14,54668344443867,55,11,54651315450⟩
def b1 : Form := ⟨10,1589754612,11,14,12351788882532,11,11,12054579851⟩
def b2 : Form := ⟨10,3179509114,22,14,24704677754064,22,11,24219159702⟩
def b3 : Form := ⟨10,5259028238,44,14,49309255518138,44,11,48338219415⟩
def b4 : Form := ⟨11,10408156576,88,14,97627411047177,88,11,96666428940⟩

theorem a0_valid : Valid a0 := by decide
theorem a0_safe (k:Nat) : ¬Palindrome (num (wf a0 k)) := by
  apply nonpal_gt _ _ a0_valid <;> decide

theorem a0_step (k:Nat) : step (num (wf a0 k))=num (wf a1 k) := by
  apply step_form _ _ _ a0_valid
  decide

theorem a1_valid : Valid a1 := by decide
theorem a1_safe (k:Nat) : ¬Palindrome (num (wf a1 k)) := by
  apply nonpal_gt _ _ a1_valid <;> decide

theorem a1_step (k:Nat) : step (num (wf a1 k))=num (wf a2 k) := by
  apply step_form _ _ _ a1_valid
  decide

theorem a2_valid : Valid a2 := by decide
theorem a2_safe (k:Nat) : ¬Palindrome (num (wf a2 k)) := by
  apply nonpal_gt _ _ a2_valid <;> decide

theorem a2_step (k:Nat) : step (num (wf a2 k))=num (wf a3 k) := by
  apply step_form _ _ _ a2_valid
  decide

theorem a3_valid : Valid a3 := by decide
theorem a3_safe (k:Nat) : ¬Palindrome (num (wf a3 k)) := by
  apply nonpal_gt _ _ a3_valid <;> decide

theorem a3_step (k:Nat) : step (num (wf a3 k))=num (wf a4 k) := by
  apply step_form _ _ _ a3_valid
  decide

theorem a4_valid : Valid a4 := by decide
theorem a4_safe (k:Nat) : ¬Palindrome (num (wf a4 k)) := by
  apply nonpal_lt _ _ a4_valid <;> decide

theorem a4_step (k:Nat) : step (num (wf a4 k))=num (wf a5 k) := by
  apply step_form _ _ _ a4_valid
  decide

theorem a5_valid : Valid a5 := by decide
theorem a5_safe (k:Nat) : ¬Palindrome (num (wf a5 k)) := by
  apply nonpal_gt _ _ a5_valid <;> decide

theorem b0_valid : Valid b0 := by decide
theorem b0_safe (k:Nat) : ¬Palindrome (num (wf b0 k)) := by
  apply nonpal_gt _ _ b0_valid <;> decide

theorem b0_step (k:Nat) : step (num (wf b0 k))=num (wf b1 k) := by
  apply step_form _ _ _ b0_valid
  decide

theorem b1_valid : Valid b1 := by decide
theorem b1_safe (k:Nat) : ¬Palindrome (num (wf b1 k)) := by
  apply nonpal_gt _ _ b1_valid <;> decide

theorem b1_step (k:Nat) : step (num (wf b1 k))=num (wf b2 k) := by
  apply step_form _ _ _ b1_valid
  decide

theorem b2_valid : Valid b2 := by decide
theorem b2_safe (k:Nat) : ¬Palindrome (num (wf b2 k)) := by
  apply nonpal_gt _ _ b2_valid <;> decide

theorem b2_step (k:Nat) : step (num (wf b2 k))=num (wf b3 k) := by
  apply step_form _ _ _ b2_valid
  decide

theorem b3_valid : Valid b3 := by decide
theorem b3_safe (k:Nat) : ¬Palindrome (num (wf b3 k)) := by
  apply nonpal_gt _ _ b3_valid <;> decide

theorem b3_step (k:Nat) : step (num (wf b3 k))=num (wf b4 k) := by
  apply step_form _ _ _ b3_valid
  decide

theorem b4_valid : Valid b4 := by decide
theorem b4_safe (k:Nat) : ¬Palindrome (num (wf b4 k)) := by
  apply nonpal_gt _ _ b4_valid <;> decide

theorem same_next (k:Nat) : step (num (wf a5 k))=step (num (wf b0 k)) := by
  unfold step
  rw [actual_reverse _ (wf_bound _ _ a5_valid) (wf_full _ _ a5_valid),
    actual_reverse _ (wf_bound _ _ b0_valid) (wf_full _ _ b0_valid)]
  rw [wf_back a5 k (by decide) (by decide),wf_back b0 k (by decide) (by decide)]
  simp only [wf_eval,←eval_add]
  rw [show addPoly (coeff a5) (coeff (back a5)) =
      addPoly (coeff b0) (coeff (back b0)) by decide]

theorem relay (k:Nat) : SafeComponent.Connected step Palindrome
    (num (wf a0 k)) (num (wf b4 k)) := by
  let root:=num (wf a0 k)
  have ha0:SafeComponent.Connected step Palindrome root root:=.refl
  have ha1:=SafeComponent.Connected.forward ha0 (a0_safe k)
  change SafeComponent.Connected step Palindrome root (step (num (wf a0 k))) at ha1
  rw [a0_step] at ha1
  have ha2:=SafeComponent.Connected.forward ha1 (a1_safe k)
  rw [a1_step] at ha2
  have ha3:=SafeComponent.Connected.forward ha2 (a2_safe k)
  rw [a2_step] at ha3
  have ha4:=SafeComponent.Connected.forward ha3 (a3_safe k)
  rw [a3_step] at ha4
  have ha5:=SafeComponent.Connected.forward ha4 (a4_safe k)
  rw [a4_step] at ha5
  have hc:=SafeComponent.Connected.forward ha5 (a5_safe k)
  rw [same_next] at hc
  have hb0:=SafeComponent.Connected.backward hc (b0_safe k)
  have hb1:=SafeComponent.Connected.forward hb0 (b0_safe k)
  rw [b0_step] at hb1
  have hb2:=SafeComponent.Connected.forward hb1 (b1_safe k)
  rw [b1_step] at hb2
  have hb3:=SafeComponent.Connected.forward hb2 (b2_safe k)
  rw [b2_step] at hb3
  have hb4:=SafeComponent.Connected.forward hb3 (b3_safe k)
  rw [b3_step] at hb4
  exact hb4

theorem widths (k:Nat) :
    Full (wf a0 k) ∧ Full (wf a5 k) ∧ Full (wf b0 k) ∧ Full (wf b4 k) ∧
    width (wf a0 k)=33+4*k ∧ width (wf a5 k)=35+4*k ∧
    width (wf b0 k)=35+4*k ∧ width (wf b4 k)=36+4*k := by
  refine ⟨wf_full _ _ a0_valid,wf_full _ _ a5_valid,wf_full _ _ b0_valid,wf_full _ _ b4_valid,?_,?_,?_,?_⟩
  all_goals simp [wf,width,a0,a5,b0,b4]; omega


theorem g2_g8 (k:Nat) : G (4*k)=1010101*Fusion196.AdaptiveABAlias.G k := by
  have h2:=gp (4*k)
  have h8:=Fusion196.AdaptiveABAlias.gp k
  rw [show 2*(4*k)=8*k by omega] at h2
  omega

theorem link_original (k:Nat) :
    num (wf a0 (4*k+1))=
      num (Fusion196.AdaptiveABAlias.wf Fusion196.AdaptiveABAlias.a4 (k+1)) := by
  rw [wf_eval,Fusion196.AdaptiveABAlias.wf_eval]
  have hG:G (4*k+1)=1+101010100*Fusion196.AdaptiveABAlias.G k := by
    rw [G,g2_g8]
    omega
  rw [eval,Fusion196.AdaptiveABAlias.eval,hG,Fusion196.AdaptiveABAlias.G]
  simp only [coeff,a0,Fusion196.AdaptiveABAlias.coeff,Fusion196.AdaptiveABAlias.a4]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.one_mul]
  rw [Nat.mul_left_comm (Fusion196.AdaptiveABAlias.G k) 100000000,
      Nat.mul_left_comm (Fusion196.AdaptiveABAlias.G k) 101010100]
  omega

#print axioms Fusion196.AdaptivePalRelay.link_original
#print axioms Fusion196.AdaptivePalRelay.relay
#print axioms Fusion196.AdaptivePalRelay.widths
#print axioms Fusion196.AdaptivePalRelay.same_next
end Fusion196.AdaptivePalRelay
