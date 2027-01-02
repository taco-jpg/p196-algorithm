import NonuniformSignedOracle

namespace Fusion196.MixedWidthSignedOracle
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.SignedBlockOracle (T H Z rad out blk out_le blk_balance blk_bound tail h_pos)
open Fusion196.NonuniformSignedOracle (R K K_balance top_rev)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Each local width is p_i+1, including the actual top block.
There is no common lower bound other than one digit. -/
def span (p : Nat→Nat) : Nat→Nat
  | 0 => p 0+1
  | d+1 => p 0+1+span (tail p) d
def sc (p : Nat→Nat) (d : Nat) := 10^(span p d)
theorem sc_zero (p : Nat→Nat) : sc p 0=H (p 0) := rfl
theorem sc_succ (p : Nat→Nat) (d : Nat) : sc p (d+1)=H (p 0)*sc (tail p) d := by
  simp [sc,span,H,Nat.pow_add]

/-- The real subtraction bit entering the top block. -/
def topIn (x y : Nat→Nat) (u : Nat) : Nat→Nat
  | 0 => u
  | d+1 => topIn (tail x) (tail y) (out (x 0) (y 0) u) d

def Valid (p x y : Nat→Nat) (d : Nat) : Prop :=
  ∀ i,i≤d → x i<H (p i) ∧ y i<H (p i) ∧ (x i=0∨y i=0)
def Top (p x y : Nat→Nat) (u d : Nat) : Prop :=
  T (p d)≤x d-topIn x y u d

theorem valid_tail (p x y : Nat→Nat) (d : Nat)
    (h:Valid p x y (d+1)) : Valid (tail p) (tail x) (tail y) d := by
  intro i hi
  exact h (i+1) (by omega)
theorem top_tail (p x y : Nat→Nat) (u d : Nat)
    (h:Top p x y u (d+1)) :
    Top (tail p) (tail x) (tail y) (out (x 0) (y 0) u) d := h

theorem local_rev (k x y u : Nat)
    (hx:x<H k) (hy:y<H k) (hu:u≤1) (hxy:x=0∨y=0) :
    R k (blk (H k) x y u)+R k y+K k (x+y)*u+out x y u =
      R k x+H k*u+K k (x+y)*out x y u := by
  simpa [Fusion196.NonuniformSignedOracle.R,Z,rad,H] using Fusion196.NonuniformSignedOracle.local_rev k 0 x y u hx hy hu hxy

def v (p f : Nat→Nat) : Nat→Nat
  | 0 => f 0
  | d+1 => f 0+H (p 0)*v (tail p) (tail f) d
def vr (p f : Nat→Nat) : Nat→Nat
  | 0 => R (p 0) (f 0)
  | d+1 => R (p 0) (f 0)*sc (tail p) d+vr (tail p) (tail f) d

def plus (p x y : Nat→Nat) (u : Nat) : Nat→Nat
  | 0 => 0
  | d+1 => K (p 0) (x 0+y 0)*out (x 0) (y 0) u*sc (tail p) d+
      plus (tail p) (tail x) (tail y) (out (x 0) (y 0) u) d
def minus (p x y : Nat→Nat) (u : Nat) : Nat→Nat
  | 0 => K (p 0) (x 0+y 0)*u
  | d+1 => K (p 0) (x 0+y 0)*u*sc (tail p) d+
      minus (tail p) (tail x) (tail y) (out (x 0) (y 0) u) d

def pack (p x y : Nat→Nat) (u : Nat) : Nat→List Block
  | 0 => [(p 0+1,x 0-u)]
  | d+1 => (p 0+1,blk (H (p 0)) (x 0) (y 0) u)::
      pack (tail p) (tail x) (tail y) (out (x 0) (y 0) u) d

theorem pack_width (p x y : Nat→Nat) (u d : Nat) :
    width (pack p x y u d)=span p d := by
  induction d generalizing p x y u with
  | zero => simp [pack,width,span]
  | succ d ih => simp [pack,width,span,ih]

theorem pack_scale (p x y : Nat→Nat) (u d : Nat) :
    scale (pack p x y u d)=sc p d := by
  rw [scale_eq,pack_width,sc]

theorem pack_good (p x y : Nat→Nat) (u d : Nat)
    (hu:u≤1) (h:Valid p x y d) (ht:Top p x y u d) :
    Bounded (pack p x y u d) ∧ Full (pack p x y u d) := by
  induction d generalizing p x y u with
  | zero =>
    obtain ⟨hx,_,_⟩:=h 0 (by omega)
    have hlo:T (p 0)≤x 0-u:=ht
    have hhi:x 0-u<H (p 0):=by omega
    have ht':10^(p 0+1-1)≤x 0-u:=by
      rw [show p 0+1-1=p 0 by omega]; exact hlo
    exact ⟨⟨hhi,True.intro⟩,full_single (p 0+1) (x 0-u) (by omega) ht' hhi⟩
  | succ d ih =>
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hb:=blk_bound (H (p 0)) (x 0) (y 0) u (h_pos _) hx hy hu hxy
    obtain ⟨hB,hF⟩:=ih (tail p) (tail x) (tail y) (out (x 0) (y 0) u)
      (out_le _ _ _) (valid_tail p x y d h) (top_tail p x y u d ht)
    exact ⟨⟨hb,hB⟩,full_cons (p 0+1) _ _ hb hF⟩

theorem pack_num (p x y : Nat→Nat) (u d : Nat)
    (hu:u≤1) (h:Valid p x y d) (ht:Top p x y u d) :
    num (pack p x y u d)+v p y d+u=v p x d := by
  induction d generalizing p x y u with
  | zero =>
    obtain ⟨_,_,hxy⟩:=h 0 (by omega)
    have hlo:T (p 0)≤x 0-u:=ht
    have hT:0<T (p 0):=Nat.pow_pos (by decide)
    have hy:y 0=0:=hxy.resolve_left (by omega)
    simp [pack,num,v,hy] <;> omega
  | succ d ih =>
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hb:=blk_balance (H (p 0)) (x 0) (y 0) u (h_pos _) hx hy hu hxy
    have hn:=ih (tail p) (tail x) (tail y) (out (x 0) (y 0) u)
      (out_le _ _ _) (valid_tail p x y d h) (top_tail p x y u d ht)
    have hh:=congrArg (fun t=>H (p 0)*t) hn
    simp only [Nat.mul_add] at hh
    change blk (H (p 0)) (x 0) (y 0) u+
      H (p 0)*num (pack (tail p) (tail x) (tail y) (out (x 0) (y 0) u) d)+
      (y 0+H (p 0)*v (tail p) (tail y) d)+u =
      x 0+H (p 0)*v (tail p) (tail x) d
    omega

/-- Telescoping the padded local reverse contributions at their real
reflected positions. The width is allowed to change at every anchor. -/
theorem pack_rev (p x y : Nat→Nat) (u d : Nat)
    (hu:u≤1) (h:Valid p x y d) (ht:Top p x y u d) :
    backwards (pack p x y u d)+vr p y d+minus p x y u d=
      vr p x d+plus p x y u d+sc p d*u := by
  induction d generalizing p x y u with
  | zero =>
    obtain ⟨_,_,hxy⟩:=h 0 (by omega)
    have hlo:T (p 0)≤x 0-u:=ht
    have hT:0<T (p 0):=Nat.pow_pos (by decide)
    have hy:y 0=0:=hxy.resolve_left (by omega)
    have r0:R (p 0) 0=0:=reverse_zero _
    simpa [pack,backwards,scale,vr,minus,plus,sc_zero,hy,r0] using
      top_rev (p 0) (x 0) u hu
  | succ d ih =>
    let P:=H (p 0)
    let W:=sc (tail p) d
    let e:=out (x 0) (y 0) u
    let C:=K (p 0) (x 0+y 0)
    let low:=blk P (x 0) (y 0) u
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hl:=local_rev (p 0) (x 0) (y 0) u hx hy hu hxy
    change R (p 0) low+R (p 0) (y 0)+C*u+e=
      R (p 0) (x 0)+P*u+C*e at hl
    have ht' :=ih (tail p) (tail x) (tail y) e
      (out_le _ _ _) (valid_tail p x y d h) (top_tail p x y u d ht)
    change backwards (pack (tail p) (tail x) (tail y) e d)+
      vr (tail p) (tail y) d+minus (tail p) (tail x) (tail y) e d =
      vr (tail p) (tail x) d+plus (tail p) (tail x) (tail y) e d+W*e at ht'
    have hm:=congrArg (fun t=>W*t) hl
    simp only [Nat.mul_add] at hm
    have h1:W*R (p 0) (y 0)=R (p 0) (y 0)*W:=by ac_rfl
    have h2:W*(C*u)=C*u*W:=by ac_rfl
    have h3:W*R (p 0) (x 0)=R (p 0) (x 0)*W:=by ac_rfl
    have h4:W*(P*u)=P*W*u:=by ac_rfl
    have h5:W*(C*e)=C*e*W:=by ac_rfl
    rw [h1,h2,h3,h4,h5] at hm
    simp only [pack,backwards,pack_scale,vr,plus,minus,sc_succ]
    change backwards (pack (tail p) (tail x) (tail y) e d)+W*R (p 0) low+
      (R (p 0) (y 0)*W+vr (tail p) (tail y) d)+
      (C*u*W+minus (tail p) (tail x) (tail y) e d) =
      R (p 0) (x 0)*W+vr (tail p) (tail x) d+
      (C*e*W+plus (tail p) (tail x) (tail y) e d)+P*W*u
    omega

def N (p x y : Nat→Nat) (d : Nat) := v p x d-v p y d

theorem true_width (p x y : Nat→Nat) (d : Nat)
    (h:Valid p x y d) (ht:Top p x y 0 d) :
    0<span p d ∧ 10^(span p d-1)≤N p x y d ∧ N p x y d<10^(span p d) := by
  have hf:=(pack_good p x y 0 d (by decide) h ht).2
  have hn:=pack_num p x y 0 d (by decide) h ht
  have he:num (pack p x y 0 d)=N p x y d:=by unfold N; omega
  unfold Full at hf
  rw [he,pack_width] at hf
  exact hf

theorem numeric_oracle (p x y : Nat→Nat) (d : Nat)
    (h:Valid p x y d) (ht:Top p x y 0 d) :
    reverse10 (N p x y d)+vr p y d+minus p x y 0 d=
      vr p x d+plus p x y 0 d := by
  obtain ⟨hb,hf⟩:=pack_good p x y 0 d (by decide) h ht
  have hn:=pack_num p x y 0 d (by decide) h ht
  have he:num (pack p x y 0 d)=N p x y d:=by unfold N; omega
  have hr:=pack_rev p x y 0 d (by decide) h ht
  rw [←he,actual_reverse _ hb hf]
  simpa using hr

theorem step_oracle (p x y : Nat→Nat) (d : Nat)
    (h:Valid p x y d) (ht:Top p x y 0 d) :
    step (N p x y d)+v p y d+vr p y d+minus p x y 0 d=
      v p x d+vr p x d+plus p x y 0 d := by
  have hr:=numeric_oracle p x y d h ht
  have hn:=pack_num p x y 0 d (by decide) h ht
  have he:num (pack p x y 0 d)=N p x y d:=by unfold N; omega
  rw [he] at hn
  unfold step
  omega

theorem palindrome_iff_balance (p x y : Nat→Nat) (d : Nat)
    (h:Valid p x y d) (ht:Top p x y 0 d) :
    Palindrome (N p x y d) ↔
      v p x d+vr p y d+minus p x y 0 d=
      v p y d+vr p x d+plus p x y 0 d := by
  have hr:=numeric_oracle p x y d h ht
  have hn:=pack_num p x y 0 d (by decide) h ht
  have he:num (pack p x y 0 d)=N p x y d:=by unfold N; omega
  rw [he] at hn
  unfold Palindrome
  constructor <;> intro hp <;> omega

#print axioms local_rev
#print axioms true_width
#print axioms numeric_oracle
#print axioms step_oracle
#print axioms palindrome_iff_balance
end Fusion196.MixedWidthSignedOracle
