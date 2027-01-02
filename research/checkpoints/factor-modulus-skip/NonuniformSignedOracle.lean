import SignedBlockOracle

namespace Fusion196.NonuniformSignedOracle
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.SignedBlockOracle (T H Z rad hz_rad h_pos rad_pos out blk out_le blk_balance blk_bound tail)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Padded amplitude reversal: amplitudes may have leading zeros,
trailing zeros, and arbitrary nonpalindromic digits. -/
def R (k c : Nat) := paddedReverse (k+1) c
def K (k c : Nat) := H k+R k c-R k (c-1)

private theorem rlt (k c : Nat) : R k c<H k := paddedReverse_lt (k+1) c
theorem K_balance (k c : Nat) : K k c+R k (c-1)=H k+R k c := by
  have h:=rlt k (c-1)
  unfold K
  omega

theorem K_gt_rev (k c : Nat) : R k c<K k c := by
  have h:=K_balance k c
  have h2:=rlt k (c-1)
  omega

theorem lt_rad (k z c : Nat) (hc:c<H k) : c<rad k z := by
  have hz:=hz_rad k z
  have hZ:1≤Z z := Nat.pow_pos (by decide)
  have hp:H k≤H k*Z z := by simpa using Nat.mul_le_mul_left (H k) hZ
  omega

theorem pad_rev (k z c : Nat) (hc:c<H k) :
    paddedReverse (k+1+z) c=Z z*R k c := by
  exact reverse_high_zeros (k+1) z c hc

/-- The local reversal with actual incoming/outgoing subtraction borrows.
The amplitude can vary from one block to the next. -/
theorem local_rev (k z x y u : Nat)
    (hx:x<H k) (hy:y<H k) (hu:u≤1) (hxy:x=0∨y=0) :
    paddedReverse (k+1+z) (blk (rad k z) x y u)+Z z*R k y+
      Z z*K k (x+y)*u+out x y u =
      Z z*R k x+rad k z*u+Z z*K k (x+y)*out x y u := by
  have hxP:=lt_rad k z x hx
  have hyP:=lt_rad k z y hy
  have hP:=rad_pos k z
  have hH:=h_pos k
  have hZ:=hz_rad k z
  have hZ' : Z z*H k=rad k z := by rw [Nat.mul_comm,hZ]
  have r0:R k 0=0 := reverse_zero _
  by_cases hx0:x=0
  · subst x
    simp only [Nat.zero_add,r0,Nat.mul_zero,Nat.zero_add]
    by_cases hy0:y=0
    · subst y
      rcases (show u=0∨u=1 by omega) with h|h <;> subst u
      · simp [blk,out,r0,reverse_zero]
      · have hv:out 0 0 1=1 := by decide
        have hp:blk (rad k z) 0 0 1=rad k z-1 := by simp [blk,hv]
        rw [hv,hp,show paddedReverse (k+1+z) (rad k z-1)=rad k z-1 from reverse_nines _]
        simp only [r0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add]
        omega
    · have hv:out 0 y u=1 := by unfold out; exact if_pos (by omega)
      have hp:blk (rad k z) 0 y u=rad k z-(y+u) := by simp [blk,hv]
      rw [hv,hp]
      rcases (show u=0∨u=1 by omega) with h|h <;> subst u
      · have h1:=reverse_complement (k+1+z) (y-1) (by change y-1<rad k z; omega)
        change paddedReverse (k+1+z) (rad k z-1-(y-1))+
          paddedReverse (k+1+z) (y-1)+1=rad k z at h1
        rw [show rad k z-1-(y-1)=rad k z-y by omega,
          pad_rev k z (y-1) (by omega)] at h1
        have h2:=congrArg (fun t=>Z z*t) (K_balance k y)
        simp only [Nat.mul_add,hZ'] at h2
        simp only [Nat.add_zero,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
        omega
      · have h1:=reverse_complement (k+1+z) y hyP
        change paddedReverse (k+1+z) (rad k z-1-y)+paddedReverse (k+1+z) y+1=rad k z at h1
        rw [show rad k z-1-y=rad k z-(y+1) by omega,pad_rev k z y hy] at h1
        simp only [Nat.mul_one]
        omega
  · have hy0:y=0 := hxy.resolve_left hx0
    subst y
    have hv:out x 0 u=0 := by unfold out; exact if_neg (by omega)
    have hp:blk (rad k z) x 0 u=x-u := by simp [blk,hv]
    rw [hv,hp]
    rcases (show u=0∨u=1 by omega) with h|h <;> subst u
    · simp [r0,pad_rev k z x hx]
    · have h1:=congrArg (fun t=>Z z*t) (K_balance k x)
      simp only [Nat.mul_add,hZ'] at h1
      rw [pad_rev k z (x-1) (by omega)]
      simp only [r0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add]
      omega

theorem top_rev (k x u : Nat) (hu:u≤1) :
    paddedReverse (k+1) (x-u)+K k x*u=R k x+H k*u := by
  rcases (show u=0∨u=1 by omega) with h|h <;> subst u
  · simp [R]
  · simpa [R,Nat.mul_one,Nat.add_comm] using K_balance k x

/-- Variable decimal gap widths (k+1+z_i), measured from each
signed amplitude to the next. -/
def span (k : Nat) (z : Nat→Nat) : Nat→Nat
  | 0 => 0
  | d+1 => k+1+z 0+span k (tail z) d

def prod (k : Nat) (z : Nat→Nat) (d : Nat) := 10^(span k z d)

theorem prod_zero (k : Nat) (z : Nat→Nat) : prod k z 0=1 := rfl
theorem prod_succ (k : Nat) (z : Nat→Nat) (d : Nat) :
    prod k z (d+1)=rad k (z 0)*prod k (tail z) d := by
  simp [prod,span,rad,Nat.pow_add]

def v (k : Nat) (z f : Nat→Nat) : Nat→Nat
  | 0 => f 0
  | d+1 => f 0+rad k (z 0)*v k (tail z) (tail f) d

def vr (k : Nat) (z f : Nat→Nat) : Nat→Nat
  | 0 => R k (f 0)
  | d+1 => R k (f 0)*prod k z (d+1)+vr k (tail z) (tail f) d

/-- Explicit positive and negative parts of the signed weighted borrow
jump. At the top boundary the outgoing bit is zero. -/
def debtPlus (k : Nat) (z x y : Nat→Nat) (u : Nat) : Nat→Nat
  | 0 => 0
  | d+1 => K k (x 0+y 0)*out (x 0) (y 0) u*prod k z (d+1)+
      debtPlus k (tail z) (tail x) (tail y) (out (x 0) (y 0) u) d

def debtMinus (k : Nat) (z x y : Nat→Nat) (u : Nat) : Nat→Nat
  | 0 => K k (x 0+y 0)*u
  | d+1 => K k (x 0+y 0)*u*prod k z (d+1)+
      debtMinus k (tail z) (tail x) (tail y) (out (x 0) (y 0) u) d

def pack (k : Nat) (z x y : Nat→Nat) (u : Nat) : Nat→List Block
  | 0 => [(k+1,x 0-u)]
  | d+1 => (k+1+z 0,blk (rad k (z 0)) (x 0) (y 0) u)::
      pack k (tail z) (tail x) (tail y) (out (x 0) (y 0) u) d

def Valid (k : Nat) (x y : Nat→Nat) (d : Nat) : Prop :=
  ∀ i,i≤d → x i<H k ∧ y i<H k ∧ (x i=0∨y i=0)

theorem valid_tail (k : Nat) (x y : Nat→Nat) (d : Nat)
    (h:Valid k x y (d+1)) : Valid k (tail x) (tail y) d := by
  intro i hi
  exact h (i+1) (by omega)

theorem pack_width (k : Nat) (z x y : Nat→Nat) (u d : Nat) :
    width (pack k z x y u d)=k+1+span k z d := by
  induction d generalizing z x y u with
  | zero => simp [pack,width,span]
  | succ d ih =>
    simp only [pack,width,ih,span]
    omega

theorem pack_scale (k : Nat) (z x y : Nat→Nat) (u d : Nat) :
    scale (pack k z x y u d)=H k*prod k z d := by
  rw [scale_eq,pack_width]
  exact Nat.pow_add 10 (k+1) (span k z d)

theorem pack_good (k : Nat) (z x y : Nat→Nat) (u d : Nat)
    (hu:u≤1) (h:Valid k x y d) (ht:T k≤x d-1) :
    Bounded (pack k z x y u d) ∧ Full (pack k z x y u d) := by
  induction d generalizing z x y u with
  | zero =>
    obtain ⟨hx,_,_⟩:=h 0 (by omega)
    have hT : 0<T k:=Nat.pow_pos (by decide)
    have hlo:T k≤x 0-u := by omega
    have hhi:x 0-u<H k := by omega
    have ht' : 10^(k+1-1)≤x 0-u := by rw [show k+1-1=k by omega]; exact hlo
    exact ⟨⟨hhi,True.intro⟩,full_single (k+1) (x 0-u) (by omega) ht' hhi⟩
  | succ d ih =>
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hb:=blk_bound (rad k (z 0)) (x 0) (y 0) u (rad_pos k (z 0))
      (lt_rad k (z 0) _ hx) (lt_rad k (z 0) _ hy) hu hxy
    have ht':T k≤tail x d-1 := ht
    obtain ⟨hB,hF⟩:=ih (tail z) (tail x) (tail y) (out (x 0) (y 0) u)
      (out_le _ _ _) (valid_tail k x y d h) ht'
    exact ⟨⟨hb,hB⟩,full_cons (k+1+z 0) (blk (rad k (z 0)) (x 0) (y 0) u) _ hb hF⟩

theorem pack_num (k : Nat) (z x y : Nat→Nat) (u d : Nat)
    (hu:u≤1) (h:Valid k x y d) (ht:T k≤x d-1) :
    num (pack k z x y u d)+v k z y d+u=v k z x d := by
  induction d generalizing z x y u with
  | zero =>
    obtain ⟨_,_,hxy⟩:=h 0 (by omega)
    have hT:0<T k:=Nat.pow_pos (by decide)
    have hy:y 0=0:=hxy.resolve_left (by omega)
    simp [pack,num,v,hy] <;> omega
  | succ d ih =>
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hb:=blk_balance (rad k (z 0)) (x 0) (y 0) u (rad_pos k (z 0))
      (lt_rad k (z 0) _ hx) (lt_rad k (z 0) _ hy) hu hxy
    have ht':T k≤tail x d-1 := ht
    have hn:=ih (tail z) (tail x) (tail y) (out (x 0) (y 0) u)
      (out_le _ _ _) (valid_tail k x y d h) ht'
    have hh:=congrArg (fun t=>rad k (z 0)*t) hn
    simp only [Nat.mul_add] at hh
    change blk (rad k (z 0)) (x 0) (y 0) u+
      rad k (z 0)*num (pack k (tail z) (tail x) (tail y) (out (x 0) (y 0) u) d)+
      (y 0+rad k (z 0)*v k (tail z) (tail y) d)+u =
      x 0+rad k (z 0)*v k (tail z) (tail x) d
    omega

/-- Telescope the exact signed local reversal. No uniform amplitude,
uniform gap or reciprocal pattern is assumed. -/
theorem pack_rev (k : Nat) (z x y : Nat→Nat) (u d : Nat)
    (hu:u≤1) (h:Valid k x y d) (ht:T k≤x d-1) :
    backwards (pack k z x y u d)+vr k z y d+debtMinus k z x y u d=
      vr k z x d+debtPlus k z x y u d+H k*u*prod k z d := by
  induction d generalizing z x y u with
  | zero =>
    obtain ⟨_,_,hxy⟩:=h 0 (by omega)
    have hT:0<T k:=Nat.pow_pos (by decide)
    have hy:y 0=0:=hxy.resolve_left (by omega)
    have r0:R k 0=0:=reverse_zero _
    simpa [pack,backwards,scale,vr,debtMinus,debtPlus,prod_zero,hy,r0] using top_rev k (x 0) u hu
  | succ d ih =>
    let P:=rad k (z 0)
    let e:=out (x 0) (y 0) u
    let w:=prod k (tail z) d
    let Q:=H k
    let ZZ:=Z (z 0)
    let C:=K k (x 0+y 0)
    let low:=blk P (x 0) (y 0) u
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hloc:=local_rev k (z 0) (x 0) (y 0) u hx hy hu hxy
    have ht':T k≤tail x d-1 := ht
    have htail:=ih (tail z) (tail x) (tail y) e
      (out_le _ _ _) (valid_tail k x y d h) ht'
    change paddedReverse (k+1+z 0) low+ZZ*R k (y 0)+ZZ*C*u+e =
      ZZ*R k (x 0)+P*u+ZZ*C*e at hloc
    change backwards (pack k (tail z) (tail x) (tail y) e d)+
      vr k (tail z) (tail y) d+debtMinus k (tail z) (tail x) (tail y) e d =
      vr k (tail z) (tail x) d+debtPlus k (tail z) (tail x) (tail y) e d+Q*e*w at htail
    have hQZ:Q*ZZ=P := hz_rad _ _
    have hmul:=congrArg (fun t=>(Q*w)*t) hloc
    simp only [Nat.mul_add] at hmul
    have hA : (Q*w)*(ZZ*R k (y 0))=R k (y 0)*(P*w) := by rw [←hQZ]; ac_rfl
    have hB : (Q*w)*(ZZ*C*u)=C*u*(P*w) := by rw [←hQZ]; ac_rfl
    have hC : (Q*w)*e=Q*e*w := by ac_rfl
    have hD : (Q*w)*(ZZ*R k (x 0))=R k (x 0)*(P*w) := by rw [←hQZ]; ac_rfl
    have hE : (Q*w)*(P*u)=Q*u*(P*w) := by ac_rfl
    have hF : (Q*w)*(ZZ*C*e)=C*e*(P*w) := by rw [←hQZ]; ac_rfl
    rw [hA,hB,hC,hD,hE,hF] at hmul
    simp only [pack,backwards,pack_scale,vr,debtMinus,debtPlus,prod_succ]
    change backwards (pack k (tail z) (tail x) (tail y) e d)+
      (Q*w)*paddedReverse (k+1+z 0) low+
      (R k (y 0)*(P*w)+vr k (tail z) (tail y) d)+
      (C*u*(P*w)+debtMinus k (tail z) (tail x) (tail y) e d) =
      R k (x 0)*(P*w)+vr k (tail z) (tail x) d+
      (C*e*(P*w)+debtPlus k (tail z) (tail x) (tail y) e d)+Q*u*(P*w)
    omega

def N (k : Nat) (z x y : Nat→Nat) (d : Nat) := v k z x d-v k z y d

theorem true_width (k : Nat) (z x y : Nat→Nat) (d : Nat)
    (h:Valid k x y d) (ht:T k≤x d-1) :
    0<k+1+span k z d ∧
    10^(k+1+span k z d-1)≤N k z x y d ∧
    N k z x y d<10^(k+1+span k z d) := by
  have hF:=(pack_good k z x y 0 d (by decide) h ht).2
  have hN:=pack_num k z x y 0 d (by decide) h ht
  have hnum:num (pack k z x y 0 d)=N k z x y d:=by unfold N; omega
  unfold Full at hF
  rw [hnum,pack_width] at hF
  exact hF

/-- Exact original decimal reversal with arbitrary variable amplitudes
and arbitrary variable gaps. Both sides are nonnegative balances. -/
theorem numeric_oracle (k : Nat) (z x y : Nat→Nat) (d : Nat)
    (h:Valid k x y d) (ht:T k≤x d-1) :
    reverse10 (N k z x y d)+vr k z y d+debtMinus k z x y 0 d=
      vr k z x d+debtPlus k z x y 0 d := by
  obtain ⟨hb,hf⟩:=pack_good k z x y 0 d (by decide) h ht
  have hn:=pack_num k z x y 0 d (by decide) h ht
  have hnum:num (pack k z x y 0 d)=N k z x y d := by unfold N; omega
  have hr:=pack_rev k z x y 0 d (by decide) h ht
  rw [←hnum,actual_reverse _ hb hf]
  simpa using hr

theorem step_oracle (k : Nat) (z x y : Nat→Nat) (d : Nat)
    (h:Valid k x y d) (ht:T k≤x d-1) :
    step (N k z x y d)+v k z y d+vr k z y d+debtMinus k z x y 0 d=
      v k z x d+vr k z x d+debtPlus k z x y 0 d := by
  have hr:=numeric_oracle k z x y d h ht
  have hn:=pack_num k z x y 0 d (by decide) h ht
  have hnum:num (pack k z x y 0 d)=N k z x y d := by unfold N; omega
  rw [hnum] at hn
  unfold step
  omega

theorem palindrome_iff_balance (k : Nat) (z x y : Nat→Nat) (d : Nat)
    (h:Valid k x y d) (ht:T k≤x d-1) :
    Palindrome (N k z x y d) ↔
      v k z x d+vr k z y d+debtMinus k z x y 0 d=
      v k z y d+vr k z x d+debtPlus k z x y 0 d := by
  have hr:=numeric_oracle k z x y d h ht
  have hn:=pack_num k z x y 0 d (by decide) h ht
  have hnum:num (pack k z x y 0 d)=N k z x y d := by unfold N; omega
  rw [hnum] at hn
  unfold Palindrome
  constructor <;> intro hI <;> omega

#print axioms local_rev
#print axioms true_width
#print axioms numeric_oracle
#print axioms step_oracle
#print axioms palindrome_iff_balance
end Fusion196.NonuniformSignedOracle
