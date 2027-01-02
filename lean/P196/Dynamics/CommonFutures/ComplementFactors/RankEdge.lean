import P196.Dynamics.CommonFutures.ComplementFactors.Pal5Ancestor

/-! Exact even-parameter nonpalindromic complement-factor edge.
This proves a literal same-future equality, with adjacent distinct
factor ranks and one extra source digit. It does not assert that
arbitrary numbers of the same factor rank are in one component. -/
namespace Fusion196.ComplementFactorRankEdge
open Lychrel196 DecimalDigits Fusion196.AdjacentBlockAlias
open Fusion196.Pal5ComplementAncestor (repWord rep_value rep_rev rep_bound geom geom_add geom_power)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def c (t : Nat) : Nat := 2*t+2
def r (t : Nat) : Nat := 2*t+3
def U (t : Nat) : Nat := 10^(2*t)
def G (t : Nat) : Nat := geom 100 t
def A (t : Nat) : Nat := 100*U t
def T (t : Nat) : Nat := 1000*U t
def H (t : Nat) : Nat := 1100*G t+12
def B (t : Nat) : Nat := 8800*G t+89
def J (t : Nat) : Nat := 1100*G t+11
def K (t : Nat) : Nat := H t*T t+B t

theorem U_eq (t : Nat) : U t=99*G t+1 := by
  have h := geom_power 100 t (by decide)
  have e : U t=100^t := by
    unfold U
    rw [Nat.pow_mul]
  rw [e]
  simpa [G] using h.symm

theorem T_eq (t : Nat) : T t=10^(r t) := by
  unfold T U r
  rw [Nat.pow_add]
  simp [Nat.mul_comm]

theorem A_eq (t : Nat) : A t=10^(c t) := by
  unfold A U c
  rw [Nat.pow_add]
  simp [Nat.mul_comm]

theorem T_A (t : Nat) : T t=10*A t := by simp [T,A,←Nat.mul_assoc]

theorem A_J (t : Nat) : A t=9*J t+1 := by
  have := U_eq t
  unfold A J
  omega

def block (lo md hi t : Nat) : Nat → Nat :=
  cat (blk lo) 1 (cat (repWord (blk md) 2 t) (t*2) (blk hi))

def blen (t h : Nat) : Nat := 1+(t*2+h)

theorem block_value (lo md hi t h : Nat)
    (hl : value (blk lo) 1=lo) (hm : value (blk md) 2=md)
    (hh : value (blk hi) h=hi) :
    value (block lo md hi t) (blen t h)=lo+10*(md*G t+U t*hi) := by
  have hpow : 10^(t*2)=U t := by rw [Nat.mul_comm]; rfl
  simp [block,blen,valCat,rep_value,hl,hm,hh,hpow,G]

theorem block_reverse (lo md hi t h rl rm rh : Nat)
    (hl : value (reflected (blk lo) 1) 1=rl)
    (hm : value (reflected (blk md) 2) 2=rm)
    (hh : value (reflected (blk hi) h) h=rh) :
    value (reflected (block lo md hi t) (blen t h)) (blen t h)=
      rh+10^h*(rm*G t)+(10^h*U t)*rl := by
  have hpow : 10^(t*2)=U t := by rw [Nat.mul_comm]; rfl
  simp only [block,blen,revValCat,rep_rev,hl,hm,hh,G,Nat.pow_add,hpow]
  ac_rfl

theorem block_bound (lo md hi t h : Nat) :
    ∀ i,i<blen t h → block lo md hi t i≤9 :=
  catBound (blkBound _ _) (catBound (rep_bound _ _ _ (blkBound _ _)) (blkBound _ _))

def xword (t : Nat) : Nat → Nat := block 2 50 5 t
def yword (t : Nat) : Nat → Nat := block 2 43 85 t
def zword (t : Nat) : Nat → Nat := block 5 6 9 t
def X (t : Nat) : Nat := 5450*G t+52
def Y (t : Nat) : Nat := 84580*G t+852
def Z (t : Nat) : Nat := 8970*G t+95
def XR (t : Nat) : Nat := 20300*G t+250
def YR (t : Nat) : Nat := 23200*G t+258
def ZR (t : Nat) : Nat := 5550*G t+59

theorem xval (t : Nat) : value (xword t) (r t)=X t := by
  have h := block_value 2 50 5 t 2 (by decide) (by decide) (by decide)
  have e : blen t 2=r t := by simp [blen,r]; omega
  rw [e] at h
  unfold xword X
  rw [h]
  have hu := U_eq t
  omega

theorem yval (t : Nat) : value (yword t) (r t)=Y t := by
  have h := block_value 2 43 85 t 2 (by decide) (by decide) (by decide)
  have e : blen t 2=r t := by simp [blen,r]; omega
  rw [e] at h
  unfold yword Y
  rw [h]
  have hu := U_eq t
  omega

theorem zval (t : Nat) : value (zword t) (c t)=Z t := by
  have h := block_value 5 6 9 t 1 (by decide) (by decide) (by decide)
  have e : blen t 1=c t := by simp [blen,c]; omega
  rw [e] at h
  unfold zword Z
  rw [h]
  have hu := U_eq t
  omega

theorem xrev (t : Nat) : value (reflected (xword t) (r t)) (r t)=XR t := by
  have h := block_reverse 2 50 5 t 2 2 5 50 (by decide) (by decide) (by decide)
  have e : blen t 2=r t := by simp [blen,r]; omega
  rw [e] at h
  unfold xword XR
  rw [h]
  have hu := U_eq t
  omega

theorem yrev (t : Nat) : value (reflected (yword t) (r t)) (r t)=YR t := by
  have h := block_reverse 2 43 85 t 2 2 34 58 (by decide) (by decide) (by decide)
  have e : blen t 2=r t := by simp [blen,r]; omega
  rw [e] at h
  unfold yword YR
  rw [h]
  have hu := U_eq t
  omega

theorem zrev (t : Nat) : value (reflected (zword t) (c t)) (c t)=ZR t := by
  have h := block_reverse 5 6 9 t 1 5 60 9 (by decide) (by decide) (by decide)
  have e : blen t 1=c t := by simp [blen,c]; omega
  rw [e] at h
  unfold zword ZR
  rw [h]
  have hu := U_eq t
  omega

def shortWord (t : Nat) : Nat → Nat :=
  cat (xword t) (r t) (cat (yword t) (r t) (zword t))
def L (t : Nat) : Nat := r t+(r t+c t)
def N (t : Nat) : Nat := value (shortWord t) (L t)

theorem short_value (t : Nat) :
    N t=X t+T t*(Y t+T t*Z t) := by
  simp [N,shortWord,L,valCat,xval,yval,zval,T_eq]

theorem short_reverse (t : Nat) :
    reverse10 (N t)=ZR t+A t*YR t+(A t*T t)*XR t := by
  have ex : blen t 2=r t := by simp [blen,r]; omega
  have ez : blen t 1=c t := by simp [blen,c]; omega
  have hxb : ∀ i,i<r t→xword t i≤9 := by
    rw [← ex]; exact block_bound _ _ _ _ _
  have hyb : ∀ i,i<r t→yword t i≤9 := by
    rw [← ex]; exact block_bound _ _ _ _ _
  have hzb : ∀ i,i<c t→zword t i≤9 := by
    rw [← ez]; exact block_bound _ _ _ _ _
  have hlead : 0<zword t (c t-1) := by
    have hi : 1+t*2≤c t-1 := by simp [c]; omega
    have hindex : c t-1-(1+t*2)=0 := by simp [c]; omega
    unfold zword block
    have h1 : ¬c t-1<1 := by simp [c]
    have h2 : ¬c t-1-1<t*2 := by simp [c]; omega
    have h3 : c t-1-1-t*2=0 := by simp [c]; omega
    simp [cat,h1,h2,h3,blk]
  unfold N shortWord L
  rw [reverse10_value _ _ (catBound hxb (catBound hyb hzb))
    (Or.inr (catLead (by simp [c,r]; omega) (catLead (by simp [c]) hlead)))]
  simp only [shortWord,L,revValCat,xrev,yrev,zrev,Nat.pow_add]
  rw [← A_eq,← T_eq]
  ac_rfl

theorem short_factor (t : Nat) :
    N t=(T t-1)*(Z t*T t+Z t+Y t+1) := by
  have hs : X t+Y t+Z t+1=T t := by
    have hu := U_eq t
    unfold X Y Z T
    omega
  have h : N t+(Z t*T t+Z t+Y t+1)=T t*(Z t*T t+Z t+Y t+1) := by
    rw [short_value]
    calc
      _ = (X t+Y t+Z t+1)+T t*(Z t*T t+Z t+Y t) := by
        simp only [Nat.mul_add]
        ac_rfl
      _ = _ := by rw [hs]; simp [Nat.mul_add]; ac_rfl
  have ht : 0<T t := by unfold T U; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hmul : (T t-1)*(Z t*T t+Z t+Y t+1)+(Z t*T t+Z t+Y t+1)=
      T t*(Z t*T t+Z t+Y t+1) := by
    calc
      _ = ((T t-1)+1)*(Z t*T t+Z t+Y t+1) := by simp [Nat.add_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤T t)]
  omega

theorem short_image (t : Nat) : step (N t)=K t*(10*T t-1) := by
  let V := 2030*G t+25
  let W := 2320*G t+25
  have hx : XR t=10*V := by simp [XR,V]; omega
  have hy : YR t=10*W+8 := by simp [YR,W]; omega
  have hv : Z t+V=10*H t := by simp [Z,V,H]; omega
  have hw : Y t+W+H t+1=10*B t := by simp [Y,W,H,B]; omega
  have hs : X t+ZR t+8*A t+B t=T t := by
    have hu := U_eq t
    unfold X ZR A B T
    omega
  have hrev : A t*YR t+(A t*T t)*XR t =
      T t*W+8*A t+T t*T t*V := by
    rw [hx,hy,T_A]
    simp only [Nat.mul_add]
    ac_rfl
  have h : step (N t)+K t=10*T t*K t := by
    unfold step
    rw [short_reverse,short_value]
    unfold K
    calc
      _ = (X t+T t*(Y t+T t*Z t)+ZR t)+
          (A t*YR t+(A t*T t)*XR t)+(H t*T t+B t) := by ac_rfl
      _ = _ := by
        rw [hrev]
        calc
          _ = T t*T t*(Z t+V)+T t*(Y t+W+H t)+(X t+ZR t+8*A t+B t) := by
            simp only [Nat.mul_add]
            ac_rfl
          _ = _ := by
            rw [hv,hs]
            calc
              _ = T t*T t*(10*H t)+T t*(Y t+W+H t+1) := by simp [Nat.mul_add]; ac_rfl
              _ = _ := by rw [hw]; simp only [Nat.mul_add]; ac_rfl
  have ht : 0<T t := by unfold T U; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hmul : K t*(10*T t-1)+K t=10*T t*K t := by
    calc
      _ = K t*((10*T t-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤10*T t),Nat.mul_comm]
  omega

#print axioms short_factor
#print axioms short_image

def constant (d : Nat) (_ : Nat) : Nat := d

theorem constant_value (d L : Nat) :
    value (constant d) L=d*geom 10 L := by
  induction L with
  | zero => simp [value,geom]
  | succ k ih =>
    rw [value,ih,geom_add]
    simp [constant,Nat.mul_add]

theorem one_rep (t : Nat) : geom 10 (c t)=J t := by
  have h := geom_power 10 (c t) (by decide)
  have hA := A_eq t
  have hJ := A_J t
  omega

theorem ones_value (t : Nat) : value (constant 1) (c t)=J t := by
  rw [constant_value,one_rep]
  simp

theorem eights_value (t : Nat) : value (constant 8) (c t)=8*J t := by
  rw [constant_value,one_rep]

def wideCore (t : Nat) : Nat → Nat :=
  cat (constant 8) (c t) (cat (blk 99) 2 (constant 1))
def wideWord (t : Nat) : Nat → Nat := cat zeroD (r t) (wideCore t)
def WL (t : Nat) : Nat := r t+(c t+(2+c t))
def M (t : Nat) : Nat := value (wideWord t) (WL t)

theorem wide_value (t : Nat) :
    M t=T t*(8*J t+A t*(99+100*J t)) := by
  have h99 : value (blk 99) 2=99 := by decide
  simp [M,WL,wideWord,wideCore,valCat,zeroVal,h99,ones_value,eights_value,T_eq,A_eq]

theorem wide_bound (t : Nat) : ∀ i,i<WL t → wideWord t i≤9 :=
  catBound (by simp [zeroD])
    (catBound (by simp [constant]) (catBound (blkBound _ _) (by simp [constant])))

theorem wide_lead (t : Nat) : 0<wideWord t (WL t-1) := by
  have hc : 0<c t := by simp [c]
  exact catLead (by omega) (catLead (by omega) (catLead hc (by simp [constant])))

theorem wide_reverse (t : Nat) :
    reverse10 (M t)=J t+A t*(99+100*8*J t) := by
  unfold M
  rw [reverse10_value _ _ (wide_bound t) (Or.inr (wide_lead t))]
  have h99 : value (reflected (blk 99) 2) 2=99 := by decide
  have h1 : value (reflected (constant 1) (c t)) (c t)=J t := ones_value t
  have h8 : value (reflected (constant 8) (c t)) (c t)=8*J t := eights_value t
  simp only [wideWord,wideCore,WL,revValCat,zeroRev,Nat.mul_zero,Nat.add_zero,h99,h1,h8,Nat.pow_add]
  rw [← A_eq]
  simp only [Nat.mul_add]
  ac_rfl

theorem wide_factor (t : Nat) : M t=H t*T t*(10*T t-1) := by
  have hA := A_J t
  have hT := T_A t
  have hH : H t=J t+1 := rfl
  have hQ : 10*T t=100*A t := by rw [hT]; ac_rfl
  have ht : 0<T t := by unfold T U; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have h :
      (8*J t+A t*(99+100*J t))+H t=10*T t*H t := by
    rw [hH,hQ]
    calc
      _ = A t+A t*(99+100*J t) := by omega
      _ = _ := by
        simp only [Nat.mul_add,Nat.mul_one]
        have h : A t*(100*J t)=(100*A t)*J t := by ac_rfl
        rw [h]
        omega
  have h' : H t*(10*T t-1)+H t=10*T t*H t := by
    calc
      _ = H t*((10*T t-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤10*T t),Nat.mul_comm]
  have hh : 8*J t+A t*(99+100*J t)=H t*(10*T t-1) := by omega
  rw [wide_value,hh]
  ac_rfl

theorem wide_reversed_factor (t : Nat) : reverse10 (M t)=B t*(10*T t-1) := by
  have hA := A_J t
  have hT := T_A t
  have hB : B t=8*J t+1 := by simp [B,J]; omega
  have hQ : 10*T t=100*A t := by rw [hT]; ac_rfl
  have ht : 0<T t := by unfold T U; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have h :
      (J t+A t*(99+100*8*J t))+B t=10*T t*B t := by
    rw [hB,hQ]
    calc
      _ = A t+A t*(99+100*8*J t) := by omega
      _ = _ := by
        simp only [Nat.mul_add,Nat.mul_one]
        have h : A t*(100*8*J t)=(100*A t)*(8*J t) := by ac_rfl
        rw [h]
        omega
  have h' : B t*(10*T t-1)+B t=10*T t*B t := by
    calc
      _ = B t*((10*T t-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤10*T t),Nat.mul_comm]
  rw [wide_reverse]
  omega

theorem exact_same_future (t : Nat) :
    step (N t)=step (M t) := by
  rw [short_image]
  unfold step
  rw [wide_reversed_factor,wide_factor]
  simp only [K,Nat.add_mul,Nat.mul_assoc]

#print axioms wide_factor
#print axioms wide_reversed_factor
#print axioms exact_same_future

def outLow (t : Nat) : Nat → Nat := cat (constant 1) (c t) (blk 9)
def outMid (t : Nat) : Nat → Nat := cat (constant 7) (c t) (blk 8)
def outHigh (_t : Nat) : Nat → Nat := cat (blk 20) 2 (constant 1)
def outWord (t : Nat) : Nat → Nat :=
  cat (outLow t) (r t) (cat (outMid t) (r t) (outHigh t))
def OL (t : Nat) : Nat := r t+(r t+r t)

theorem out_low_value (t : Nat) : value (outLow t) (r t)=J t+9*A t := by
  have he : r t=c t+1 := by simp [r,c]
  have hd : value (blk 9) 1=9 := by decide
  rw [he]
  simp [outLow,valCat,ones_value,hd,A_eq,Nat.mul_comm]

theorem out_mid_value (t : Nat) : value (outMid t) (r t)=7*J t+8*A t := by
  have he : r t=c t+1 := by simp [r,c]
  have hd : value (blk 8) 1=8 := by decide
  rw [he]
  simp [outMid,valCat,constant_value,one_rep,hd,A_eq,Nat.mul_comm]

theorem out_high_value (t : Nat) : value (outHigh t) (r t)=10*H t := by
  have hc : 0<c t := by simp [c]
  have e : r t=2+(c t-1) := by simp [r,c]; omega
  have h20 : value (blk 20) 2=20 := by decide
  have hpre : J t=1+10*geom 10 (c t-1) := by
    calc
      _ = geom 10 (c t) := (one_rep t).symm
      _ = geom 10 ((c t-1)+1) := by congr 1 <;> omega
      _ = _ := by rw [geom]
  have hmul : H t=J t+1 := rfl
  rw [e]
  simp only [outHigh,valCat,h20,constant_value,Nat.one_mul]
  omega

theorem out_value (t : Nat) : value (outWord t) (OL t)=K t*(10*T t-1) := by
  have h : value (outWord t) (OL t) =
      J t+9*A t+T t*((7*J t+8*A t)+T t*(10*H t)) := by
    simp [outWord,OL,valCat,out_low_value,out_mid_value,out_high_value,T_eq]
  have hA := A_J t
  have hT := T_A t
  have hB : B t=8*J t+1 := by simp [B,J]; omega
  have hH : H t=J t+1 := rfl
  have h1 : 7*J t+8*A t+H t+1=10*B t := by omega
  have h2 : J t+9*A t+B t=T t := by omega
  have ht : 0<T t := by unfold T U; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have heq : value (outWord t) (OL t)+K t=10*T t*K t := by
    rw [h]
    unfold K
    calc
      _ = T t*T t*(10*H t)+T t*(7*J t+8*A t+H t)+(J t+9*A t+B t) := by
        simp only [Nat.mul_add]
        ac_rfl
      _ = _ := by
        rw [h2]
        calc
          _ = T t*T t*(10*H t)+T t*(7*J t+8*A t+H t+1) := by simp [Nat.mul_add]; ac_rfl
          _ = _ := by rw [h1]; simp only [Nat.mul_add]; ac_rfl
  have hmul : K t*(10*T t-1)+K t=10*T t*K t := by
    calc
      _ = K t*((10*T t-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤10*T t),Nat.mul_comm]
  omega

theorem short_safe (t : Nat) : ¬Palindrome (N t) := by
  intro hp
  have h : reverse10 (N t)%10=N t%10 := congrArg (fun x : Nat => x%10) hp
  rw [short_reverse,short_value] at h
  have hT : T t%10=0 := by simp [T,Nat.mul_mod]
  have hA : A t%10=0 := by simp [A,Nat.mul_mod]
  have hx : X t%10=2 := by
    unfold X
    omega
  have hz : ZR t%10=9 := by
    unfold ZR
    omega
  simp [Nat.add_mod,Nat.mul_mod,hT,hA,hx,hz] at h

theorem wide_safe (t : Nat) : ¬Palindrome (M t) := by
  intro hp
  have h : reverse10 (M t)%10=M t%10 := congrArg (fun x : Nat => x%10) hp
  rw [wide_reversed_factor,wide_factor] at h
  have hT : T t%10=0 := by simp [T,Nat.mul_mod]
  have hq : (10*T t-1)%10=9 := by
    have ht : 0<T t := by unfold T U; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega
  have hB : B t%10=9 := by unfold B; omega
  simp [Nat.mul_mod,hT,hq,hB] at h

theorem out_bound (t : Nat) : ∀ i,i<OL t → outWord t i≤9 := by
  have e : r t=c t+1 := by simp [r,c]
  have e' : r t=2+(c t-1) := by simp [r,c]; omega
  unfold OL outWord
  apply catBound
  · rw [e]; exact catBound (by simp [constant]) (blkBound _ _)
  · apply catBound
    · rw [e]; exact catBound (by simp [constant]) (blkBound _ _)
    · rw [e']; exact catBound (blkBound _ _) (by simp [constant])

theorem out_lead (t : Nat) : 0<outWord t (OL t-1) := by
  have hc : 0<c t-1 := by simp [c]
  have e : r t=2+(c t-1) := by simp [r,c]; omega
  unfold outWord OL
  apply catLead (by simp [r]; omega)
  apply catLead (by simp [r])
  rw [e]
  exact catLead hc (by simp [constant])

theorem image_safe (t : Nat) : ¬Palindrome (K t*(10*T t-1)) := by
  rw [← out_value]
  intro hp
  have hi : c t-1<OL t := by simp [OL,c,r]; omega
  have h := (palindrome_value_iff (outWord t) (OL t) (out_bound t)
    (Or.inr (out_lead t))).mp hp _ hi
  have he0 : outWord t (c t-1)=1 := by
    have h1 : c t-1<r t := by simp [c,r]
    have h2 : c t-1<c t := by simp [c]
    simp [outWord,outLow,cat,constant,h1,h2]
  have he1 : outWord t (OL t-1-(c t-1))=2 := by
    have h1 : OL t-1-(c t-1)=r t+r t+1 := by simp [OL,c,r]; omega
    rw [h1]
    have hr : 1<r t := by simp [r]
    have h2 : ¬r t+r t+1<r t := by omega
    have h3 : r t+r t+1-r t=r t+1 := by omega
    have h4 : ¬r t+1<r t := by omega
    have h5 : r t+1-r t=1 := by omega
    simp [outWord,cat,h2,h3,h4,h5,outHigh,blk]
  rw [he0,he1] at h
  omega

theorem both_sources_safe (t : Nat) :
    ¬Palindrome (N t) ∧ ¬Palindrome (M t) ∧ ¬Palindrome (step (N t)) := by
  refine ⟨short_safe t,wide_safe t,?_⟩
  rw [short_image]
  exact image_safe t

#print axioms both_sources_safe
end Fusion196.ComplementFactorRankEdge

