import CompressedRankBridge

namespace Fusion196.SignedBlockOracle
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def T (k : Nat) := 10^k
def H (k : Nat) := 10^(k+1)
def Z (z : Nat) := 10^z
def rad (k z : Nat) := 10^(k+1+z)
def gain (k z : Nat) := (H k+T k)*(rad k z-1)

theorem hz_rad (k z : Nat) : H k*Z z=rad k z := by
  simp [H,Z,rad,Nat.pow_add]
theorem h_pos (k : Nat) : 0<H k := Nat.pow_pos (by decide)
theorem rad_pos (k z : Nat) : 0<rad k z := Nat.pow_pos (by decide)
theorem gain_eq (k z : Nat) : gain k z=11*T k*(rad k z-1) := by
  have h : H k=10*T k := by simp [H,T,Nat.pow_succ,Nat.mul_comm]
  unfold gain
  rw [show H k+T k=11*T k by omega]

/-- Zero, or a true width-(k+1) palindromic amplitude whose decrement
retains that width and whose units are nonzero. -/
def Amp (k x : Nat) : Prop :=
  x=0 ∨ (T k≤x-1 ∧ x<H k ∧ x%10≠0 ∧ paddedReverse (k+1) x=x)

theorem amp_lt (k x : Nat) (hx : Amp k x) : x<H k := by
  rcases hx with h|h
  · rw [h]; exact h_pos k
  · exact h.2.1

theorem amp_lt_rad (k z x : Nat) (hx : Amp k x) : x<rad k z := by
  have h:=amp_lt k x hx
  have he:=hz_rad k z
  have hZ : 1≤Z z := Nat.pow_pos (by decide)
  have hle : H k≤H k*Z z := by
    simpa using Nat.mul_le_mul_left (H k) hZ
  omega

theorem pad_amp_rev (k z x : Nat) (hx : Amp k x) :
    paddedReverse (k+1+z) x=Z z*x := by
  rcases hx with h|h
  · simp [h,reverse_zero]
  · have hr:=reverse_high_zeros (k+1) z x h.2.1
    simpa [Z,h.2.2.2] using hr

theorem pad_amp_pred (k z x : Nat) (hx : Amp k x) (hpos : 0<x) :
    paddedReverse (k+1+z) (x-1)+Z z*T k=Z z*x := by
  rcases hx with h|h
  · omega
  · have hp:=reverse_predecessor_unit k x h.2.2.1
    rw [h.2.2.2] at hp
    have h1:=congrArg (fun v=>Z z*v) hp
    simp only [Nat.mul_add] at h1
    have hb:=h.2.1
    have hr:=reverse_high_zeros (k+1) z (x-1) (by change x-1<H k; omega)
    change paddedReverse (k+1+z) (x-1)=Z z*paddedReverse (k+1) (x-1) at hr
    rw [hr]
    exact h1

def out (x y u : Nat) := if x<y+u then 1 else 0
def blk (P x y u : Nat) := x+P*out x y u-(y+u)

theorem out_le (x y u : Nat) : out x y u≤1 := by
  unfold out
  split <;> decide

theorem blk_balance (P x y u : Nat) (_hP:0<P) (_hx:x<P) (hy:y<P)
    (hu:u≤1) (_hxy:x=0 ∨ y=0) :
    blk P x y u+y+u=x+P*out x y u := by
  unfold blk out
  split <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] <;> omega

theorem blk_bound (P x y u : Nat) (_hP:0<P) (hx:x<P) (hy:y<P)
    (hu:u≤1) (_hxy:x=0 ∨ y=0) : blk P x y u<P := by
  unfold blk out
  split <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] <;> omega

theorem local_rev (k z x y u : Nat)
    (hx:Amp k x) (hy:Amp k y) (hu:u≤1) (hxy:x=0 ∨ y=0) :
    paddedReverse (k+1+z) (blk (rad k z) x y u)+Z z*y+(Z z*T k)*u+out x y u =
      Z z*x+(rad k z+Z z*T k)*out x y u := by
  have hP:=rad_pos k z
  have hxP:=amp_lt_rad k z x hx
  have hyP:=amp_lt_rad k z y hy
  by_cases hx0:x=0
  · subst x
    by_cases hy0:y=0
    · subst y
      have hu':u=0 ∨ u=1 := by omega
      rcases hu' with h|h <;> subst u
      · simp [blk,out,reverse_zero]
      · have hv:out 0 0 1=1 := by decide
        have hp:blk (rad k z) 0 0 1=rad k z-1 := by simp [blk,hv]
        rw [hv,hp]
        simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
        have hr:paddedReverse (k+1+z) (rad k z-1)=rad k z-1 := reverse_nines _
        rw [hr]
        omega
    · have hv:out 0 y u=1 := by unfold out; exact if_pos (by omega)
      have hp:blk (rad k z) 0 y u=rad k z-(y+u) := by simp [blk,hv]
      rw [hv,hp]
      have hu':u=0 ∨ u=1 := by omega
      rcases hu' with h|h <;> subst u
      · have h1:=reverse_complement (k+1+z) (y-1) (by change y-1<rad k z; omega)
        change paddedReverse (k+1+z) (rad k z-1-(y-1))+
          paddedReverse (k+1+z) (y-1)+1=rad k z at h1
        rw [show rad k z-1-(y-1)=rad k z-y by omega] at h1
        have h2:=pad_amp_pred k z y hy (by omega)
        simp only [Nat.add_zero,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
        omega
      · have h1:=reverse_complement (k+1+z) y hyP
        change paddedReverse (k+1+z) (rad k z-1-y)+paddedReverse (k+1+z) y+1=rad k z at h1
        rw [show rad k z-1-y=rad k z-(y+1) by omega,pad_amp_rev k z y hy] at h1
        simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add]
        omega
  · have hy0:y=0 := hxy.resolve_left hx0
    subst y
    have hv:out x 0 u=0 := by unfold out; exact if_neg (by omega)
    have hp:blk (rad k z) x 0 u=x-u := by simp [blk,hv]
    rw [hv,hp]
    have hu':u=0 ∨ u=1 := by omega
    rcases hu' with h|h <;> subst u
    · simp [pad_amp_rev k z x hx]
    · have h:=pad_amp_pred k z x hx (by omega)
      simpa using h

theorem top_rev (k x u : Nat) (hx:Amp k x) (hpos:0<x) (hu:u≤1) :
    paddedReverse (k+1) (x-u)+T k*u=x := by
  rcases hx with h|h
  · omega
  · rcases (show u=0 ∨ u=1 by omega) with he|he <;> subst u
    · simp [h.2.2.2]
    · simpa [T] using (reverse_predecessor_unit k x h.2.2.1).trans h.2.2.2

def tail (f : Nat → Nat) : Nat → Nat := fun i=>f (i+1)
def v (P : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | d+1 => f 0+P*v P (tail f) d
def vr (P : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | d+1 => f 0*P^(d+1)+vr P (tail f) d
def debt (P : Nat) (x y : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => out (x 0) (y 0) u*P^d+debt P (tail x) (tail y) (out (x 0) (y 0) u) d

def pack (k z : Nat) (x y : Nat → Nat) (u : Nat) : Nat → List Block
  | 0 => [(k+1,x 0-u)]
  | d+1 => (k+1+z,blk (rad k z) (x 0) (y 0) u)::
      pack k z (tail x) (tail y) (out (x 0) (y 0) u) d

def Valid (k : Nat) (x y : Nat → Nat) (d : Nat) : Prop :=
  ∀ i,i≤d → Amp k (x i) ∧ Amp k (y i) ∧ (x i=0 ∨ y i=0)

theorem valid_tail (k : Nat) (x y : Nat → Nat) (d : Nat)
    (h:Valid k x y (d+1)) : Valid k (tail x) (tail y) d := by
  intro i hi
  exact h (i+1) (by omega)

theorem pack_scale (k z : Nat) (x y : Nat → Nat) (u d : Nat) :
    scale (pack k z x y u d)=H k*(rad k z)^d := by
  induction d generalizing x y u with
  | zero => simp [pack,scale,H]
  | succ d ih =>
    simp only [pack,scale,ih,Nat.pow_succ]
    change rad k z*(H k*rad k z^d)=H k*(rad k z^d*rad k z)
    ac_rfl

theorem pack_good (k z : Nat) (x y : Nat → Nat) (u d : Nat)
    (hu:u≤1) (h:Valid k x y d) (ht:0<x d) :
    Bounded (pack k z x y u d) ∧ Full (pack k z x y u d) := by
  induction d generalizing x y u with
  | zero =>
    obtain ⟨hx,_,_⟩:=h 0 (by omega)
    rcases hx with hx|hx
    · omega
    · have hlo : T k≤x 0-u := by omega
      have hhi : x 0-u<H k := by omega
      exact ⟨⟨hhi,True.intro⟩,full_single (k+1) (x 0-u) (by omega) hlo hhi⟩
  | succ d ih =>
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hb:=blk_bound (rad k z) (x 0) (y 0) u (rad_pos k z)
      (amp_lt_rad k z _ hx) (amp_lt_rad k z _ hy) hu hxy
    have ht':0<tail x d := ht
    obtain ⟨hB,hF⟩:=ih (tail x) (tail y) (out (x 0) (y 0) u)
      (out_le _ _ _) (valid_tail k x y d h) ht'
    exact ⟨⟨hb,hB⟩,full_cons (k+1+z) (blk (rad k z) (x 0) (y 0) u) _ hb hF⟩

theorem pack_num (k z : Nat) (x y : Nat → Nat) (u d : Nat)
    (hu:u≤1) (h:Valid k x y d) (ht:0<x d) :
    num (pack k z x y u d)+v (rad k z) y d+u=v (rad k z) x d := by
  induction d generalizing x y u with
  | zero =>
    obtain ⟨_,_,hxy⟩:=h 0 (by omega)
    have hy:y 0=0 := hxy.resolve_left (by omega)
    simp [pack,num,v,hy] <;> omega
  | succ d ih =>
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hb:=blk_balance (rad k z) (x 0) (y 0) u (rad_pos k z)
      (amp_lt_rad k z _ hx) (amp_lt_rad k z _ hy) hu hxy
    have ht':0<tail x d := ht
    have hn:=ih (tail x) (tail y) (out (x 0) (y 0) u)
      (out_le _ _ _) (valid_tail k x y d h) ht'
    have hh:=congrArg (fun v=>rad k z*v) hn
    simp only [Nat.mul_add] at hh
    change blk (rad k z) (x 0) (y 0) u+
      rad k z*num (pack k z (tail x) (tail y) (out (x 0) (y 0) u) d)+
      (y 0+rad k z*v (rad k z) (tail y) d)+u =
      x 0+rad k z*v (rad k z) (tail x) d
    omega

theorem pack_rev (k z : Nat) (x y : Nat → Nat) (u d : Nat)
    (hu:u≤1) (h:Valid k x y d) (ht:0<x d) :
    backwards (pack k z x y u d)+vr (rad k z) y d+T k*u*(rad k z)^d=
      vr (rad k z) x d+gain k z*debt (rad k z) x y u d := by
  induction d generalizing x y u with
  | zero =>
    obtain ⟨hx,_,hxy⟩:=h 0 (by omega)
    have hy:y 0=0 := hxy.resolve_left (by omega)
    simpa [pack,backwards,scale,vr,debt,hy] using top_rev k (x 0) u hx ht hu
  | succ d ih =>
    let P:=rad k z
    let e:=out (x 0) (y 0) u
    let w:=P^d
    let Q:=H k
    let TT:=T k
    let ZZ:=Z z
    let low:=blk P (x 0) (y 0) u
    obtain ⟨hx,hy,hxy⟩:=h 0 (by omega)
    have hlocal:=local_rev k z (x 0) (y 0) u hx hy hu hxy
    have ht':0<tail x d := ht
    have htail:=ih (tail x) (tail y) e (out_le _ _ _) (valid_tail k x y d h) ht'
    change paddedReverse (k+1+z) low+ZZ*y 0+(ZZ*TT)*u+e =
      ZZ*x 0+(P+ZZ*TT)*e at hlocal
    change backwards (pack k z (tail x) (tail y) e d)+vr P (tail y) d+TT*e*w =
      vr P (tail x) d+gain k z*debt P (tail x) (tail y) e d at htail
    have hQZ : Q*ZZ=P := hz_rad k z
    have h1:=congrArg (fun v=>(Q*w)*v) hlocal
    simp only [Nat.mul_add] at h1
    have hA : (Q*w)*(ZZ*x 0)=x 0*(w*P) := by rw [←hQZ]; ac_rfl
    have hB : (Q*w)*(ZZ*y 0)=y 0*(w*P) := by rw [←hQZ]; ac_rfl
    have hC : (Q*w)*((ZZ*TT)*u)=TT*u*(w*P) := by rw [←hQZ]; ac_rfl
    have hD : (Q*w)*e=Q*(e*w) := by ac_rfl
    have hE : (Q*w)*((P+ZZ*TT)*e)=((Q+TT)*P)*(e*w) := by
      simp only [Nat.add_mul,Nat.mul_add]
      rw [←hQZ]
      ac_rfl
    rw [hA,hB,hC,hD,hE] at h1
    have hP:0<P:=rad_pos k z
    have hG : gain k z+(Q+TT)=(Q+TT)*P := by
      have hh:=congrArg (fun v=>(Q+TT)*v) (Nat.sub_add_cancel (show 1≤P by omega))
      simpa only [Nat.mul_add,Nat.mul_one] using hh
    have hGM:=congrArg (fun v=>v*(e*w)) hG
    simp only [Nat.add_mul] at hGM
    have hT : TT*e*w=TT*(e*w) := Nat.mul_assoc _ _ _
    rw [hT] at htail
    simp only [Nat.add_mul] at h1
    simp only [pack,backwards,pack_scale,vr,debt,Nat.pow_succ,Nat.mul_add]
    change backwards (pack k z (tail x) (tail y) e d)+
      (Q*w)*paddedReverse (k+1+z) low+(y 0*(w*P)+vr P (tail y) d)+TT*u*(w*P)=
      x 0*(w*P)+vr P (tail x) d+
        (gain k z*(e*w)+gain k z*debt P (tail x) (tail y) e d)
    omega

theorem v_congr (P : Nat) (f g : Nat → Nat) (d : Nat)
    (h:∀ i,i≤d → f i=g i) : v P f d=v P g d := by
  induction d generalizing f g with
  | zero => exact h 0 (by omega)
  | succ d ih =>
    simp only [v,h 0 (by omega)]
    rw [ih (tail f) (tail g) (fun i hi=>h (i+1) (by omega))]

theorem v_snoc (P : Nat) (f : Nat → Nat) (d : Nat) :
    v P f (d+1)=v P f d+f (d+1)*P^(d+1) := by
  induction d generalizing f with
  | zero =>
    simp [v,tail,Nat.mul_comm]
  | succ d ih =>
    change f 0+P*v P (tail f) (d+1)=(f 0+P*v P (tail f) d)+f (d+2)*P^(d+2)
    rw [ih (tail f)]
    simp [tail,Nat.mul_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

theorem vr_reflected (P : Nat) (f : Nat → Nat) (d : Nat) :
    vr P f d=v P (fun i=>f (d-i)) d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [vr,ih (tail f),v_snoc]
    have hp:v P (fun i=>tail f (d-i)) d=v P (fun i=>f (d+1-i)) d := by
      apply v_congr
      intro i hi
      unfold tail
      rw [show d-i+1=d+1-i by omega]
    rw [hp,show d+1-(d+1)=0 by omega]
    omega

def N (k z : Nat) (x y : Nat → Nat) (d : Nat) := v (rad k z) x d-v (rad k z) y d

/-- The actual reverse identity for arbitrary signs and admissible amplitudes. -/
theorem numeric_oracle (k z : Nat) (x y : Nat → Nat) (d : Nat)
    (h:Valid k x y d) (ht:0<x d) :
    reverse10 (N k z x y d)+vr (rad k z) y d =
      vr (rad k z) x d+11*T k*(rad k z-1)*debt (rad k z) x y 0 d := by
  obtain ⟨hb,hf⟩:=pack_good k z x y 0 d (by decide) h ht
  have hn:=pack_num k z x y 0 d (by decide) h ht
  have hnum:num (pack k z x y 0 d)=N k z x y d := by unfold N; omega
  have hr:=pack_rev k z x y 0 d (by decide) h ht
  rw [←hnum,actual_reverse _ hb hf,←gain_eq]
  simpa using hr

/-- Exact original reverse-add of an anti-reciprocal coefficient tape. -/
theorem anti_oracle (k z : Nat) (x y : Nat → Nat) (d : Nat)
    (h:Valid k x y d) (ht:0<x d)
    (ha:∀ i,i≤d → x i=y (d-i))
    (hb:∀ i,i≤d → y i=x (d-i)) :
    step (N k z x y d)=11*T k*(rad k z-1)*debt (rad k z) x y 0 d := by
  have h1:=numeric_oracle k z x y d h ht
  have h2:=pack_num k z x y 0 d (by decide) h ht
  have hn:num (pack k z x y 0 d)=N k z x y d := by unfold N; omega
  rw [hn] at h2
  have hx:vr (rad k z) x d=v (rad k z) y d := by
    rw [vr_reflected]
    apply v_congr
    intro i hi
    exact (hb i hi).symm
  have hy:vr (rad k z) y d=v (rad k z) x d := by
    rw [vr_reflected]
    apply v_congr
    intro i hi
    exact (ha i hi).symm
  rw [hx,hy] at h1
  unfold step
  omega

#print axioms local_rev
#print axioms pack_rev
#print axioms numeric_oracle
#print axioms anti_oracle
end Fusion196.SignedBlockOracle
