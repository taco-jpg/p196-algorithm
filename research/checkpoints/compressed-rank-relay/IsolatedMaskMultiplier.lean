import CompressedRankBridge
namespace Fusion196.IsolatedMaskMultiplier
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def len : Bool → Nat
 | false => 1
 | true => 2

inductive Mask
 | blank : Nat → Mask
 | atom : Bool → Mask
 | wrap : Bool → Nat → Mask → Mask

def wid : Mask → Nat
 | .blank w => w
 | .atom k => len k
 | .wrap k g s => 2*len k+2*(g+4)+wid s

def val (a : Bool → Nat) : Mask → Nat
 | .blank _ => 0
 | .atom k => a k
 | .wrap k g s => a k + 10^(len k+g+4)*val a s + 10^(len k+2*(g+4)+wid s)*a k

def root (g : Nat) (s : Mask) := Mask.wrap false g s

theorem join_lt (p q x y : Nat) (hx:x<10^p) (hy:y<10^q) :
    x+10^p*y<10^(p+q) := by
  have h:=num_lt [(p,x),(q,y)] (show Bounded [(p,x),(q,y)] from ⟨hx,hy,True.intro⟩)
  simpa [num,width] using h

theorem sandwich_lt (c g w a v : Nat) (ha:a<10^c) (hv:v<10^w) :
    a+10^(c+g)*v+10^(c+2*g+w)*a<10^(2*c+2*g+w) := by
  have h1:=join_lt w (g+c) v a hv (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
  have h2:=join_lt (c+g) (w+g+c) a (v+10^(w+g)*a)
    (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))) (by
      have hh:=join_lt (w+g) c v a (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))) ha
      simpa [Nat.add_assoc] using hh)
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add] at h2
  have hA:c+g+(w+g+c)=2*c+2*g+w:=by omega
  have hB:c+g+(w+g)=c+2*g+w:=by omega
  rwa [hA,hB,←Nat.add_assoc] at h2

theorem val_lt (s : Mask) (t : Nat) (ht:t≤4) (a:Bool→Nat)
    (ha:∀ k,a k<10^(len k+t)) : val a s <10^(wid s+t) := by
  induction s with
  | blank w => simp [val,wid,Nat.pow_pos]
  | atom k => exact ha k
  | wrap k g s ih =>
    have h:=sandwich_lt (len k+t) (g+4-t) (wid s+t) (a k) (val a s) (ha k) ih
    have h1:len k+t+(g+4-t)=len k+g+4:=by omega
    have h2:len k+t+2*(g+4-t)+(wid s+t)=len k+2*(g+4)+wid s:=by omega
    have h3:2*(len k+t)+2*(g+4-t)+(wid s+t)=2*len k+2*(g+4)+wid s+t:=by omega
    simpa [val,wid,h1,h2,h3] using h

theorem sandwich_reverse (c g w a v:Nat) (ha:a<10^c) (hv:v<10^w) :
  paddedReverse (2*c+2*g+w) (a+10^(c+g)*v+10^(c+2*g+w)*a) =
    paddedReverse c a + 10^(c+g)*paddedReverse w v +
      10^(c+2*g+w)*paddedReverse c a := by
  have h1:c+g+(w+g+c)=2*c+2*g+w:=by omega
  have h2:c+g+(w+g)=c+2*g+w:=by omega
  have h3:w+g+c+g=c+2*g+w:=by omega
  have hx:a<10^(c+g):=Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  have hy:v<10^(w+g):=Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  have hz:=join_lt (w+g) c v a hy ha
  have he:a+10^(c+g)*v+10^(c+2*g+w)*a=a+10^(c+g)*(v+10^(w+g)*a):=by
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,h2,←Nat.add_assoc]
  rw [he,←h1,reverse_blocks (c+g) (w+g+c) _ _ hx hz,
    reverse_blocks (w+g) c _ _ hy ha,reverse_high_zeros w g v hv,reverse_high_zeros c g a ha]
  simp only [←Nat.mul_assoc,←Nat.pow_add,h3]

theorem reverse_val (s : Mask) (t : Nat) (ht:t≤4) (a:Bool→Nat)
  (ha:∀ k,a k<10^(len k+t)) :
  paddedReverse (wid s+t) (val a s)= val (fun k=>paddedReverse (len k+t) (a k)) s := by
  induction s with
  | blank w => simp [val,wid,reverse_zero]
  | atom k => rfl
  | wrap k g s ih =>
    have h:=sandwich_reverse (len k+t) (g+4-t) (wid s+t) (a k) (val a s) (ha k) (val_lt s t ht a ha)
    have h1:len k+t+(g+4-t)=len k+g+4:=by omega
    have h2:len k+t+2*(g+4-t)+(wid s+t)=len k+2*(g+4)+wid s:=by omega
    have h3:2*(len k+t)+2*(g+4-t)+(wid s+t)=2*len k+2*(g+4)+wid s+t:=by omega
    rw [h1,h2,h3,ih] at h
    simpa only [val,wid] using h

theorem val_add (s:Mask) (a b:Bool→Nat) :
  val a s + val b s = val (fun k=>a k+b k) s := by
  induction s with
  | blank _ => rfl
  | atom _ => rfl
  | wrap k g s ih =>
    simp only [val,Nat.mul_add]
    rw [←ih,Nat.mul_add]
    ac_rfl

theorem val_mul (s:Mask) (n:Nat) (a:Bool→Nat) :
  n*val a s=val (fun k=>n*a k) s := by
  induction s with
  | blank _ => simp [val]
  | atom _ => rfl
  | wrap k g s ih =>
    simp only [val,Nat.mul_add,←ih]
    ac_rfl

theorem full_root (g : Nat) (s : Mask) (t:Nat) (ht:t≤4)
  (a:Bool→Nat) (ha:∀k,a k<10^(len k+t)) (hl:10^t≤a false) :
  Full [(wid (root g s)+t,val a (root g s))] := by
  have hw:0<wid (root g s)+t:=by simp [root,wid,len];omega
  have hb:=val_lt (root g s) t ht a ha
  have h1:=Nat.mul_le_mul_left (10^(len false+2*(g+4)+wid s)) hl
  rw [←Nat.pow_add] at h1
  have he:len false+2*(g+4)+wid s+t=wid (root g s)+t-1:=by simp [root,wid,len];omega
  rw [he] at h1
  apply full_single _ _ hw _ hb
  change 10^(wid (root g s)+t-1) ≤ a false + 10^(len false+g+4)*val a s + 10^(len false+2*(g+4)+wid s)*a false
  omega

theorem physical_reverse (g:Nat) (s:Mask) (t:Nat) (ht:t≤4)
    (a:Bool→Nat) (ha:∀k,a k<10^(len k+t)) (hl:10^t≤a false) :
    reverse10 (val a (root g s)) = val (fun k=>paddedReverse (len k+t) (a k)) (root g s) := by
  have hf:=full_root g s t ht a ha hl
  have he:=actual_reverse [(wid (root g s)+t,val a (root g s))]
    (show Bounded [(wid (root g s)+t,val a (root g s))] from ⟨val_lt _ t ht a ha,True.intro⟩) hf
  simpa [num,backwards,scale,reverse_val (root g s) t ht a ha] using he

def coeff (u v:Nat) : Bool→Nat := fun k => if k then v else u
def e : Bool→Nat := coeff 1 10
def b : Bool→Nat := coeff 1 11
def a0 := coeff 99 990
def a1 := coeff 198 1089
def a2 := coeff 1089 10890
def d0 := coeff 198 1980
def d1 := coeff 1089 2871
def common := coeff 10890 20691
def joined := coeff 20691 216711
def repick (c:Nat) := coeff (990*c) (10890*c)

theorem val_ext (s:Mask) (a b:Bool→Nat) (h:∀k,a k=b k) : val a s=val b s := by
  rw [show a=b from funext h]

theorem step_val (g:Nat) (s:Mask) (t:Nat) (ht:t≤4)
  (a b:Bool→Nat) (ha:∀k,a k<10^(len k+t)) (hl:10^t≤a false)
  (h:∀k,a k+paddedReverse (len k+t) (a k)=b k) :
  step (val a (root g s))=val b (root g s) := by
  rw [step,physical_reverse g s t ht a ha hl,val_add]
  exact val_ext _ _ _ h

theorem first (g:Nat) (s:Mask) :
  step (val a0 (root g s))=val a1 (root g s) := by
  apply step_val g s 1 (by decide)
  · intro k;cases k <;> decide
  · decide
  · intro k;cases k <;> decide +kernel

theorem second (g:Nat) (s:Mask) :
  step (val a1 (root g s))=val a2 (root g s) := by
  apply step_val g s 2 (by decide)
  · intro k;cases k <;> decide
  · decide
  · intro k;cases k <;> decide +kernel

theorem third (g:Nat) (s:Mask) :
  step (val a2 (root g s))=val common (root g s) := by
  apply step_val g s 3 (by decide)
  · intro k;cases k <;> decide
  · decide
  · intro k;cases k <;> decide +kernel

theorem doubled_first (g:Nat) (s:Mask) :
  step (val d0 (root g s))=val d1 (root g s) := by
  apply step_val g s 2 (by decide)
  · intro k;cases k <;> decide
  · decide
  · intro k;cases k <;> decide +kernel

theorem doubled_second (g:Nat) (s:Mask) :
  step (val d1 (root g s))=val common (root g s) := by
  apply step_val g s 3 (by decide)
  · intro k;cases k <;> decide
  · decide
  · intro k;cases k <;> decide +kernel

theorem common_next (g:Nat) (s:Mask) :
  step (val common (root g s))=val joined (root g s) := by
  apply step_val g s 4 (by decide)
  · intro k;cases k <;> decide
  · decide
  · intro k;cases k <;> decide +kernel

theorem repick_next (g c:Nat) (s:Mask) (hlo:12≤c) (hhi:c≤18) :
  step (val (repick c) (root g s))=val joined (root g s) := by
  have hc:c=12∨c=13∨c=14∨c=15∨c=16∨c=17∨c=18:=by omega
  apply step_val g s 4 (by decide)
  · intro k;cases k <;> simp [repick,coeff,len] <;> omega
  · simp [repick,coeff];omega
  · intro k
    rcases hc with hh|hh|hh|hh|hh|hh|hh <;> subst c <;> cases k <;> decide +kernel

theorem input_eq (s:Mask) : val a0 s=99*val e s := by
  rw [val_mul]
  apply val_ext
  intro k;cases k<;>rfl

theorem double_eq (s:Mask) : val d0 s=2*val a0 s := by
  rw [val_mul]
  apply val_ext
  intro k;cases k<;>rfl

theorem eleven_eq (s:Mask) : val a2 s=11*val a0 s := by
  rw [val_mul]
  apply val_ext
  intro k;cases k<;>rfl

theorem repick_eq (s:Mask) (c:Nat) : val (repick c) s=(990*c)*val b s := by
  rw [val_mul]
  apply val_ext
  intro k;cases k
  · simp [repick,b,coeff]
  · simp [repick,b,coeff,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem root_mod (g:Nat) (s:Mask) (a:Bool→Nat) :
  val a (root g s)%10=a false%10 := by
  simp only [root,val]
  rw [show len false+g+4=(len false+g+3)+1 by omega,
    show len false+2*(g+4)+wid s=(len false+2*(g+4)+wid s-1)+1 by omega]
  simp [Nat.pow_succ,Nat.add_mod,Nat.mul_mod]

theorem safe_mod (g:Nat) (s:Mask) (t:Nat) (ht:t≤4)
  (a:Bool→Nat) (ha:∀k,a k<10^(len k+t)) (hl:10^t≤a false)
  (hn:a false%10 ≠ paddedReverse (len false+t) (a false)%10) :
  ¬Palindrome (val a (root g s)) := by
  intro h
  change reverse10 (val a (root g s))=val a (root g s) at h
  rw [physical_reverse g s t ht a ha hl] at h
  have he:=congrArg (fun x:Nat=>x%10) h
  change val (fun k=>paddedReverse (len k+t) (a k)) (root g s)%10=val a (root g s)%10 at he
  rw [root_mod,root_mod] at he
  exact hn he.symm

def HasAsym : Mask→Prop
 | .blank _ => False
 | .atom k => k=true
 | .wrap k _ s => k=true∨HasAsym s

theorem val_lte (s:Mask) (a b:Bool→Nat) (h:∀k,a k≤b k) : val a s≤val b s := by
  induction s with
  | blank _ => exact Nat.le_refl 0
  | atom k => exact h k
  | wrap k g s ih =>
    simp only [val]
    exact Nat.add_le_add (Nat.add_le_add (h k) (Nat.mul_le_mul_left _ ih)) (Nat.mul_le_mul_left _ (h k))

theorem val_strict (s:Mask) (a b:Bool→Nat) (h:∀k,a k≤b k)
    (hs:HasAsym s) (hh:a true<b true) : val a s<val b s := by
  induction s with
  | blank _ => exact False.elim hs
  | atom k =>
    change k=true at hs
    subst k
    exact hh
  | wrap k g s ih =>
    simp only [val]
    rcases hs with he|hs
    · subst k
      have hl:=val_lte s a b h
      exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hh (Nat.mul_le_mul_left _ hl)) (Nat.mul_le_mul_left _ (h true))
    · have hl:=ih hs
      have hp:0<10^(len k+g+4):=Nat.pow_pos (by decide)
      have hx:=Nat.mul_lt_mul_of_pos_left hl hp
      exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (h k) hx) (Nat.mul_le_mul_left _ (h k))

theorem safe_input (g:Nat) (s:Mask) (hs:HasAsym s) :
  ¬Palindrome (val a0 (root g s)) := by
  intro hp
  change reverse10 (val a0 (root g s))=val a0 (root g s) at hp
  rw [physical_reverse g s 1 (by decide) a0 (by intro k;cases k <;> decide) (by decide)] at hp
  have hr:HasAsym (root g s):=Or.inr hs
  have he:=val_strict (root g s) (fun k=>paddedReverse (len k+1) (a0 k)) a0
    (by intro k;cases k<;>decide +kernel) hr (by decide +kernel)
  omega

theorem safe_other (g:Nat) (s:Mask) :
  ¬Palindrome (val a1 (root g s)) ∧
  ¬Palindrome (val a2 (root g s)) ∧
  ¬Palindrome (val d0 (root g s)) ∧
  ¬Palindrome (val d1 (root g s)) ∧
  ¬Palindrome (val common (root g s)) ∧
  ¬Palindrome (val joined (root g s)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact safe_mod g s 2 (by decide) a1 (by intro k;cases k<;>decide) (by decide) (by decide +kernel)
  · exact safe_mod g s 3 (by decide) a2 (by intro k;cases k<;>decide) (by decide) (by decide +kernel)
  · exact safe_mod g s 2 (by decide) d0 (by intro k;cases k<;>decide) (by decide) (by decide +kernel)
  · exact safe_mod g s 3 (by decide) d1 (by intro k;cases k<;>decide) (by decide) (by decide +kernel)
  · exact safe_mod g s 4 (by decide) common (by intro k;cases k<;>decide) (by decide) (by decide +kernel)
  · exact safe_mod g s 4 (by decide) joined (by intro k;cases k<;>decide) (by decide) (by decide +kernel)

theorem safe_repick (g c:Nat) (s:Mask) (hlo:12≤c) (hhi:c≤18) :
  ¬Palindrome (val (repick c) (root g s)) := by
  have hc:c=12∨c=13∨c=14∨c=15∨c=16∨c=17∨c=18:=by omega
  apply safe_mod g s 4 (by decide) (repick c)
  · intro k;cases k<;>simp [repick,coeff,len]<;>omega
  · simp [repick,coeff];omega
  · rcases hc with hh|hh|hh|hh|hh|hh|hh <;> subst c <;> decide +kernel

theorem original_multiplier (g:Nat) (s:Mask) :
  let n:=99*val e (root g s)
  step (step n)=11*n ∧ step (step (2*n))=step (step (step n)) := by
  dsimp only
  rw [←input_eq,←double_eq,first,second,eleven_eq]
  rw [←eleven_eq,third,doubled_first,doubled_second]
  exact ⟨rfl,rfl⟩

theorem original_repick (g c:Nat) (s:Mask) (hlo:12≤c) (hhi:c≤18) :
  step (990*c*val b (root g s)) = step (step (step (step (99*val e (root g s))))) := by
  rw [←repick_eq,←input_eq,first,second,third,common_next,repick_next g c s hlo hhi]

theorem full_widths (g:Nat) (s:Mask) :
  Full [(wid (root g s)+1,val a0 (root g s))] ∧
  Full [(wid (root g s)+2,val a1 (root g s))] ∧
  Full [(wid (root g s)+3,val a2 (root g s))] ∧
  Full [(wid (root g s)+2,val d0 (root g s))] ∧
  Full [(wid (root g s)+3,val d1 (root g s))] ∧
  Full [(wid (root g s)+4,val common (root g s))] ∧
  Full [(wid (root g s)+4,val joined (root g s))] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact full_root g s 1 (by decide) a0 (by intro k;cases k<;>decide) (by decide)
  · exact full_root g s 2 (by decide) a1 (by intro k;cases k<;>decide) (by decide)
  · exact full_root g s 3 (by decide) a2 (by intro k;cases k<;>decide) (by decide)
  · exact full_root g s 2 (by decide) d0 (by intro k;cases k<;>decide) (by decide)
  · exact full_root g s 3 (by decide) d1 (by intro k;cases k<;>decide) (by decide)
  · exact full_root g s 4 (by decide) common (by intro k;cases k<;>decide) (by decide)
  · exact full_root g s 4 (by decide) joined (by intro k;cases k<;>decide) (by decide)

theorem full_repick (g c:Nat) (s:Mask) (hlo:12≤c) (hhi:c≤18) :
  Full [(wid (root g s)+4,val (repick c) (root g s))] := by
  apply full_root g s 4 (by decide) (repick c)
  · intro k;cases k<;>simp [repick,coeff,len]<;>omega
  · simp [repick,coeff];omega

#print axioms original_multiplier
#print axioms original_repick
#print axioms safe_input
#print axioms safe_other
#print axioms safe_repick
#print axioms full_widths
#print axioms full_repick
end Fusion196.IsolatedMaskMultiplier
