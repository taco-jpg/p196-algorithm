import P196.Dynamics.CommonFutures.AdjacentWidths.BlockAlias

/-! Pal5 complementary block antecedent, original decimal step.
The companion analytic proof identifies the exact numeric target with
the existing inner-rank-doubling family. -/
namespace Fusion196.Pal5ComplementAncestor
open Lychrel196 DecimalDigits Fusion196.AdjacentBlockAlias
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def five (_ : Nat) : Nat := 5
def four (_ : Nat) : Nat := 4
def comp (x : Nat → Nat) (i : Nat) : Nat := 9-x i

theorem comp_value (x : Nat → Nat) (L : Nat) (hx : ∀ i, i<L → x i≤9) :
    value x L+value (comp x) L+1=10^L := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    have hr := ih (fun i hi => hx i (by omega))
    have hd : x L+(comp x) L=9 := by
      unfold comp
      have := hx L (by omega)
      omega
    have hm := congrArg (fun n : Nat => n*10^L) hd
    simp only [Nat.add_mul] at hm
    simp only [value,Nat.pow_succ]
    omega

theorem refl_comp_value (x : Nat → Nat) (L : Nat) (hx : ∀ i, i<L → x i≤9) :
    value (reflected x L) L+value (reflected (comp x) L) L+1=10^L :=
  comp_value (reflected x L) L (fun i hi => hx _ (by omega))

theorem refl_twice_value (x : Nat → Nat) (L : Nat) :
    value (reflected (reflected x L) L) L=value x L := by
  apply value_congr
  intro i hi
  unfold reflected
  congr 1
  omega

theorem pal_pad_step (p : Nat → Nat) (L s : Nat)
    (hL : 0<L) (hp : ∀ i, i<L → p i≤9)
    (hlead : 0<p (L-1))
    (hpal : value (reflected p L) L=value p L) :
    step (10^s*value p L)=(10^s+1)*value p L := by
  let d := cat zeroD s p
  have hb : ∀ i, i<s+L → d i≤9 :=
    catBound (by simp [zeroD]) hp
  have hv : value d (s+L)=10^s*value p L := by
    simp [d,valCat,zeroVal]
  have hr : value (reflected d (s+L)) (s+L)=value p L := by
    simp [d,revValCat,zeroRev,hpal]
  rw [← hv]
  unfold step
  rw [reverse10_value d _ hb (Or.inr (catLead hL hlead)), hv, hr]
  simp [Nat.add_mul]

def repWord (x : Nat → Nat) (s : Nat) : Nat → Nat → Nat
  | 0 => zeroD
  | k+1 => cat x s (repWord x s k)

def geom (Z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1+Z*geom Z k

theorem geom_add (Z k : Nat) : geom Z (k+1)=geom Z k+Z^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    calc
      geom Z (k+1+1) = 1+Z*geom Z (k+1) := rfl
      _ = 1+Z*(geom Z k+Z^k) := by rw [ih]
      _ = (1+Z*geom Z k)+Z^(k+1) := by rw [Nat.mul_add,Nat.pow_succ,Nat.mul_comm (Z^k) Z, Nat.add_assoc]
      _ = geom Z (k+1)+Z^(k+1) := rfl

theorem geom_power (Z k : Nat) (hz : 0<Z) :
    (Z-1)*geom Z k+1=Z^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have hz' : (Z-1)+1=Z := by omega
    have hm := congrArg (fun x : Nat => Z*x) ih
    simp only [Nat.mul_add,Nat.mul_one] at hm
    simp only [geom,Nat.mul_add,Nat.mul_one,Nat.pow_succ]
    have hA : (Z-1)*(Z*geom Z k)=Z*((Z-1)*geom Z k) := by ac_rfl
    rw [hA,Nat.mul_comm (Z^k) Z]
    omega

theorem rep_value (x : Nat → Nat) (s k : Nat) :
    value (repWord x s k) (k*s)=value x s*geom (10^s) k := by
  induction k with
  | zero => simp [geom,value]
  | succ k ih =>
    have he : (k+1)*s=s+k*s := by
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [he,repWord,valCat,ih,geom]
    simp only [Nat.mul_add,Nat.mul_one]
    ac_rfl

theorem rep_rev (x : Nat → Nat) (s k : Nat) :
    value (reflected (repWord x s k) (k*s)) (k*s)=
      value (reflected x s) s*geom (10^s) k := by
  induction k with
  | zero => simp [geom,value]
  | succ k ih =>
    have he : (k+1)*s=s+k*s := by
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    have hp : 10^(k*s)=(10^s)^k := by rw [Nat.mul_comm,Nat.pow_mul]
    rw [he,repWord,revValCat,ih,geom_add,hp]
    simp only [Nat.mul_add]
    ac_rfl

theorem rep_bound (x : Nat → Nat) (s k : Nat) (hx : ∀ i, i<s → x i≤9) :
    ∀ i,i<k*s→repWord x s k i≤9 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have he : (k+1)*s=s+k*s := by
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [he,repWord]
    exact catBound hx ih

def palWord (x : Nat → Nat) (m a : Nat) : Nat → Nat :=
  cat x m (cat five a (reflected x m))

theorem pal_value (x : Nat → Nat) (m a : Nat) :
    value (palWord x m a) (m+(a+m)) =
      value x m +10^m*value five a+
        (10^m*10^a)*value (reflected x m) m := by
  simp only [palWord,valCat,Nat.mul_add]
  ac_rfl

theorem pal_reflected (x : Nat → Nat) (m a : Nat) :
    value (reflected (palWord x m a) (m+(a+m))) (m+(a+m)) =
      value (palWord x m a) (m+(a+m)) := by
  rw [pal_value]
  simp only [palWord,revValCat,refl_twice_value,Nat.pow_add,Nat.mul_add]
  have h : value (reflected five a) a=value five a := rfl
  rw [h]
  ac_rfl

theorem pal_bound (x : Nat → Nat) (m a : Nat) (hx : ∀ i, i<m → x i≤9) :
    ∀ i, i<m+(a+m) → palWord x m a i≤9 :=
  catBound hx (catBound (by simp [five]) (fun i hi => hx _ (by omega)))

theorem pal_lead (x : Nat → Nat) (m a : Nat) (hm : 0<m) (hx : 0<x 0) :
    0<palWord x m a (m+(a+m)-1) := by
  have hl : 0<reflected x m (m-1) := by
    unfold reflected
    simpa using hx
  exact catLead (by omega) (catLead hm hl)

/-- D in LSD-index orientation, its literal MSD reading in the
palindrome is 5^a 0^(t+1) 4 9^t. -/
def D (a t : Nat) : Nat → Nat :=
  cat five a (cat zeroD (t+1) (cat four 1 nineD))
def slen (a t : Nat) : Nat := a+((t+1)+(1+t))
def tile (a t : Nat) : Nat → Nat :=
  cat (D a t) (slen a t) (comp (D a t))

theorem D_bound (a t : Nat) : ∀ i, i<slen a t → D a t i≤9 :=
  catBound (by simp [five]) (catBound (by simp [zeroD])
    (catBound (by simp [four]) (by simp [nineD])))

theorem D_val (a t : Nat) :
    value (D a t) (slen a t)+6*(10^a*10^(t+1)) =
      10^(slen a t)+value five a := by
  have hn := nineVal t
  have h4 : value four 1=4 := by decide
  have hv : value (D a t) (slen a t) =
      value five a+10^a*(10^(t+1)*(4+10*value nineD t)) := by
    simp [D,slen,valCat,zeroVal,h4]
  have hm : 4+10*value nineD t+6=10^(t+1) := by
    rw [Nat.pow_succ]
    omega
  have hprod := congrArg (fun n : Nat => (10^a*10^(t+1))*n) hm
  simp only [Nat.mul_add] at hprod
  have hp : 10^(slen a t)= (10^a*10^(t+1))*10^(t+1) := by
    have he : slen a t=(a+(t+1))+(t+1) := by simp [slen]; omega
    rw [he,Nat.pow_add,Nat.pow_add]
  rw [hv,hp]
  have hr : 10^a*(10^(t+1)*(4+10*value nineD t)) =
      (10^a*10^(t+1))*4+(10^a*10^(t+1))*(10*value nineD t) := by
    rw [← Nat.mul_assoc,Nat.mul_add]
  rw [hr]
  have h6 : 6*(10^a*10^(t+1))=(10^a*10^(t+1))*6 := by ac_rfl
  rw [h6]
  omega

theorem D_rev (a t : Nat) :
    value (reflected (D a t) (slen a t)) (slen a t)+1 =
      value five a*(10^(t+1)*10^(t+1))+5*10^t := by
  have h4 : value (reflected four 1) 1=4 := by decide
  have h5 : value (reflected five a) a=value five a := rfl
  have hn := nineVal t
  have hv : value (reflected (D a t) (slen a t)) (slen a t)=
      value nineD t+10^t*4+10^((t+1)+(1+t))*value five a := by
    have hn' := nineRev t
    have he : value (reflected nineD t) t = value nineD t := by omega
    simp [D,slen,revValCat,zeroRev,h4,h5,he]
  rw [hv,show (t+1)+(1+t)=(t+1)+(t+1) by omega,Nat.pow_add]
  have hM : (10^(t+1)*10^(t+1))*value five a =
      value five a*(10^(t+1)*10^(t+1)) := by ac_rfl
  rw [hM]
  omega

#print axioms D_val
#print axioms D_rev
#print axioms pal_pad_step
#print axioms rep_value
#print axioms rep_rev

theorem tile_factor (p e Z : Nat) (h : p+e+1=Z) :
    p+Z*e=(Z-1)*(e+1) := by
  have hZ : (Z-1)+1=Z := by omega
  have hh : (Z-1)*(e+1)+(e+1)=Z*(e+1) := by
    calc
      _ = ((Z-1)+1)*(e+1) := by simp [Nat.add_mul]
      _ = _ := by rw [hZ]
  simp only [Nat.mul_add,Nat.mul_one] at hh ⊢
  omega

theorem tile_value (a t : Nat) :
    value (tile a t) (slen a t+slen a t) =
      (10^(slen a t)-1)*(10^(slen a t)-value (D a t) (slen a t)) := by
  have h := comp_value (D a t) (slen a t) (D_bound a t)
  rw [show 10^(slen a t)-value (D a t) (slen a t)=
    value (comp (D a t)) (slen a t)+1 by omega]
  unfold tile
  rw [valCat]
  exact tile_factor _ _ _ h

theorem tile_rev (a t : Nat) :
    value (reflected (tile a t) (slen a t+slen a t)) (slen a t+slen a t) =
      (10^(slen a t)-1)*(value (reflected (D a t) (slen a t)) (slen a t)+1) := by
  have h := refl_comp_value (D a t) (slen a t) (D_bound a t)
  unfold tile
  rw [revValCat]
  exact tile_factor _ _ _ (by omega)

theorem mul_pred_sq (Z : Nat) (hz : 0<Z) :
    (Z+1)*(Z-1)=Z*Z-1 := by
  have hh : (Z+1)*(Z-1)+(Z+1)=(Z+1)*Z := by
    calc
      _ = (Z+1)*((Z-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤Z)]
  have he : (Z+1)*Z=Z*Z+Z := by simp [Nat.add_mul]
  rw [he] at hh
  have hpos : 0<Z*Z := Nat.mul_pos hz hz
  have hplus : (Z+1)*(Z-1)+1=Z*Z := by omega
  have hsub := Nat.sub_add_cancel (show 1≤Z*Z by omega)
  omega

def bodyLen (a t k : Nat) : Nat := k*(slen a t+slen a t)
def body (a t k : Nat) : Nat → Nat := repWord (tile a t) (slen a t+slen a t) k

theorem body_factor (a t k : Nat) :
    (10^(slen a t)+1)*value (body a t k) (bodyLen a t k) =
      (10^(bodyLen a t k)-1)*(10^(slen a t)-value (D a t) (slen a t)) := by
  let Z := 10^(slen a t)
  have hz : 0<Z := Nat.pow_pos (by decide)
  have hZZ : 10^(slen a t+slen a t)=Z*Z := by simp [Z,Nat.pow_add]
  have hP : 10^(bodyLen a t k)=(Z*Z)^k := by
    unfold bodyLen
    rw [Nat.mul_comm k (slen a t+slen a t),Nat.pow_mul,hZZ]
  have hg := geom_power (Z*Z) k (Nat.mul_pos hz hz)
  have hg' : (Z*Z-1)*geom (Z*Z) k=10^(bodyLen a t k)-1 := by omega
  have hv := rep_value (tile a t) (slen a t+slen a t) k
  rw [tile_value,hZZ] at hv
  change value (body a t k) (bodyLen a t k) =
    (Z-1)*(Z-value (D a t) (slen a t))*geom (Z*Z) k at hv
  rw [hv]
  change (Z+1)*((Z-1)*(Z-value (D a t) (slen a t))*geom (Z*Z) k) = _
  calc
    _ = ((Z+1)*(Z-1))*geom (Z*Z) k*(Z-value (D a t) (slen a t)) := by ac_rfl
    _ = _ := by rw [mul_pred_sq Z hz,hg']

theorem body_rev_factor (a t k : Nat) :
    (10^(slen a t)+1)*value (reflected (body a t k) (bodyLen a t k)) (bodyLen a t k) =
      (10^(bodyLen a t k)-1)*(value (reflected (D a t) (slen a t)) (slen a t)+1) := by
  let Z := 10^(slen a t)
  have hz : 0<Z := Nat.pow_pos (by decide)
  have hZZ : 10^(slen a t+slen a t)=Z*Z := by simp [Z,Nat.pow_add]
  have hP : 10^(bodyLen a t k)=(Z*Z)^k := by
    unfold bodyLen
    rw [Nat.mul_comm k (slen a t+slen a t),Nat.pow_mul,hZZ]
  have hg := geom_power (Z*Z) k (Nat.mul_pos hz hz)
  have hg' : (Z*Z-1)*geom (Z*Z) k=10^(bodyLen a t k)-1 := by omega
  have hv := rep_rev (tile a t) (slen a t+slen a t) k
  rw [tile_rev,hZZ] at hv
  change value (reflected (body a t k) (bodyLen a t k)) (bodyLen a t k) =
    (Z-1)*(value (reflected (D a t) (slen a t)) (slen a t)+1)*geom (Z*Z) k at hv
  rw [hv]
  change (Z+1)*((Z-1)*(value (reflected (D a t) (slen a t)) (slen a t)+1)*geom (Z*Z) k) = _
  calc
    _ = ((Z+1)*(Z-1))*geom (Z*Z) k*(value (reflected (D a t) (slen a t)) (slen a t)+1) := by ac_rfl
    _ = _ := by rw [mul_pred_sq Z hz,hg']

def Pword (a t k : Nat) : Nat → Nat := palWord (body a t k) (bodyLen a t k) a
def plen (a t k : Nat) : Nat := bodyLen a t k+(a+bodyLen a t k)
def P (a t k : Nat) : Nat := value (Pword a t k) (plen a t k)

theorem body_bound (a t k : Nat) : ∀ i, i<bodyLen a t k → body a t k i≤9 :=
  rep_bound _ _ _ (catBound (D_bound a t) (by
    intro i hi
    unfold comp
    omega))

theorem body_head (a t k : Nat) (ha : 0<a) (hk : 0<k) : body a t k 0=5 := by
  have hs : 0<slen a t := by simp [slen]; omega
  cases k with
  | zero => omega
  | succ n =>
    have hn : slen a t ≠ 0 := by omega
    simp [body,repWord,tile,cat,hs,hn,D,ha,five]

theorem antecedent_step (a t k : Nat) (ha : 0<a) (hk : 0<k) :
    step (10^(slen a t)*P a t k) =
      (10^(slen a t)+1)*P a t k := by
  have hm : 0<bodyLen a t k := Nat.mul_pos hk (by simp [slen]; omega)
  have hb := pal_bound (body a t k) (bodyLen a t k) a (body_bound a t k)
  have hl := pal_lead (body a t k) (bodyLen a t k) a hm (by rw [body_head a t k ha hk]; decide)
  have hpal := pal_reflected (body a t k) (bodyLen a t k) a
  exact pal_pad_step _ _ _ (by simp [plen]; omega) hb hl hpal

/-- Exact finite ancestral edge. Here a is the outer 5-repunit
length, t+1 the zero guard, s=a+2(t+1), m=2ks.
The displayed coefficient is A(ZR²+1)+BT( R/2+6 )(R−1),
with T=10^(t+1), Z=10^s, R=10^m, B=10^a. -/
theorem numeric_image (a t k : Nat) :
    (10^(slen a t)+1)*P a t k =
      value five a*(10^(slen a t)*10^(bodyLen a t k)*10^(bodyLen a t k)+1)+
      (10^a*(5*10^t))*(10^(bodyLen a t k)+12)*(10^(bodyLen a t k)-1) := by
  let A := value five a
  let B := 10^a
  let T := 10^(t+1)
  let J := 5*10^t
  let Z := 10^(slen a t)
  let R := 10^(bodyLen a t k)
  let S := R-1
  let C := Z-value (D a t) (slen a t)
  let K := value (reflected (D a t) (slen a t)) (slen a t)+1
  have hZ : Z=B*T*T := by
    have he : slen a t=(a+(t+1))+(t+1) := by simp [slen]; omega
    simp [Z,B,T,he,Nat.pow_add,Nat.mul_assoc]
  have hD := D_val a t
  have hc0 := comp_value (D a t) (slen a t) (D_bound a t)
  have hC : C+A=6*(B*T) := by
    dsimp [C,A,B,T,Z]
    omega
  have hK : K=A*(T*T)+J := D_rev a t
  have hR : S+1=R := by
    have hr : 0<R := Nat.pow_pos (by decide)
    dsimp [S]
    omega
  have hJ : 6*(B*T)=B*J*12 := by
    dsimp [B,T,J]
    rw [Nat.pow_succ]
    have h60 : 6*10=5*12 := by decide
    calc
      _ = (6*10)*(10^a*10^t) := by ac_rfl
      _ = _ := by rw [h60]; ac_rfl
  have hmC := congrArg (fun n : Nat => S*n) (hC.trans hJ)
  simp only [Nat.mul_add] at hmC
  have hmRA := congrArg (fun n : Nat => n*A) hR
  simp only [Nat.add_mul,Nat.one_mul] at hmRA
  have hmZ := congrArg (fun n : Nat => Z*R*A*n) hR
  simp only [Nat.mul_add,Nat.mul_one] at hmZ
  have hx : (Z+1)*value (body a t k) (bodyLen a t k)=S*C := body_factor a t k
  have hy : (Z+1)*value (reflected (body a t k) (bodyLen a t k)) (bodyLen a t k)=S*K := body_rev_factor a t k
  have hP : P a t k =
      value (body a t k) (bodyLen a t k)+R*A+
        (R*B)*value (reflected (body a t k) (bodyLen a t k)) (bodyLen a t k) :=
    pal_value _ _ _
  change (Z+1)*P a t k=A*(Z*R*R+1)+(B*J)*(R+12)*S
  rw [hP, Nat.mul_add (Z+1), Nat.mul_add (Z+1)]
  have h1 : (Z+1)*(R*A)=Z*R*A+R*A := by simp [Nat.add_mul,Nat.mul_assoc]
  have h2 : (Z+1)*(R*B*value (reflected (body a t k) (bodyLen a t k)) (bodyLen a t k)) =
      (R*B)*((Z+1)*value (reflected (body a t k) (bodyLen a t k)) (bodyLen a t k)) := by ac_rfl
  rw [hx,h1,h2,hy,hK]
  have h3 : (R*B)*(S*(A*(T*T)+J)) =
      Z*R*A*S+R*B*S*J := by
    simp only [Nat.mul_add]
    rw [hZ]
    congr 1 <;> ac_rfl
  rw [h3]
  have hmC' : S*C+S*A=B*J*12*S := by
    rw [show B*J*12*S=S*(B*J*12) by ac_rfl]
    exact hmC
  have h4 : A*(Z*R*R+1)=Z*R*A*R+A := by
    simp only [Nat.mul_add,Nat.mul_one]
    congr 1 <;> ac_rfl
  have h5 : B*J*(R+12)*S=R*B*S*J+B*J*12*S := by
    rw [Nat.mul_add,Nat.add_mul]
    congr 1 <;> ac_rfl
  rw [h4,h5]
  omega

theorem literal_F (a t k : Nat) (ha : 0<a) (hk : 0<k) :
    step (10^(slen a t)*P a t k) =
      value five a*(10^(slen a t)*10^(bodyLen a t k)*10^(bodyLen a t k)+1)+
      (10^a*(5*10^t))*(10^(bodyLen a t k)+12)*(10^(bodyLen a t k)-1) :=
  (antecedent_step a t k ha hk).trans (numeric_image a t k)

#print axioms antecedent_step
#print axioms numeric_image
#print axioms literal_F
end Fusion196.Pal5ComplementAncestor

