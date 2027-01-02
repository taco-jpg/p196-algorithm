import P196.Dynamics.CommonFutures.ComplementFactors.RankCrossings.Even

/-! Odd-to-even constant-count rank crossing. Strict matched shadows
certified using the original numeric carry recurrence; no all-time orbit
or inter-family component return is asserted. -/
namespace Fusion196.ConstantRankCrossing.Odd
open Lychrel196 DecimalDigits DecimalQuantitativeMass Fusion196.AdjacentBlockAlias
open Fusion196.Pal5ComplementAncestor (comp comp_value pal_pad_step geom geom_power geom_add repWord rep_value)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Actual strict G shadow, with width growth and both boundary digits. -/
theorem strict_g_shadow (d p a : Nat→Nat) (L : Nat) (hL : 0<L)
    (db : ∀ i,i<L→d i≤9) (dl : 0<d (L-1))
    (pb : ∀ i,i<L→p i≤9) (pp : ∀ i,i<L→0<p i)
    (ps : ∀ i,i<L→p i=p (L-1-i))
    (ab : ∀ i,i<L→a i≤1) (asym : ∀ i,i<L→a i=a (L-1-i))
    (ast : ∀ i,i<L→a i=0→p i≤8)
    (a0 : a 0=1)
    (hq : ∀ i,i<L→columnSum d L i=p i+9*a i) :
    step (step (value d L))=11*value p L := by
  let q:=columnSum d L
  let w:=extended q L
  let z:=cat zeroD 1 p
  have cb:=carry_bounded q L (columnSum_bounded d L db)
  have ce : ∀ i,i<L→carry q (i+1)=a i := by
    intro i hi
    have h1:=cb i (by omega)
    have h2:=cb (i+1) (by omega)
    have h3:=output_bounded q i
    have ha:=ab i hi
    have hp:=pp i hi
    have he : q i=p i+9*a i := hq i hi
    -- retain the original column equality with the given q.
    have h' := column_equation q i
    rw [he] at h'
    by_cases ha0 : a i=0
    · have hlow:=ast i hi ha0;omega
    · omega
  have hlast : a (L-1)=1 := by
    rw [asym _ (by omega),show L-1-(L-1)=0 by omega,a0]
  have cg : carry q L=1 := by
    rw [show L=(L-1)+1 by omega]
    exact (ce (L-1) (by omega)).trans hlast
  have wf : step (value d L)=value w (L+1) := by
    rw [step_value d L db (Or.inr dl)]
    exact (value_extended q L).symm
  have wb : ∀ i,i<L+1→w i≤9 := by
    intro i hi
    unfold w extended
    split
    · exact output_bounded _ _
    · rw [cg];decide
  have wl : 0<w (L+1-1) := by simp [w,extended,cg]
  have zb : ∀ i,i<L+1→z i≤9 := by
    rw [show L+1=1+L by omega]
    exact catBound (by simp [zeroD]) pb
  have zp : 0<z (L+1-1) := by
    rw [show L+1=1+L by omega]
    exact catLead hL (pp _ (by omega))
  have we : ∀ i,0<i→i<L→w i+a i=p i+a (i-1) := by
    intro i hi0 hi
    have h:=column_equation q i
    have ci : carry q i=a (i-1) := by
      rw [←ce (i-1) (by omega),Nat.sub_add_cancel (by omega)]
    have he : q i=p i+9*a i := hq i hi
    rw [he,ce i hi,ci] at h
    simp only [w,extended,hi,if_true]
    omega
  have we0 : w 0+1=p 0 := by
    have h:=column_equation q 0
    have he : q 0=p 0+9*a 0 := hq 0 hL
    rw [he,ce 0 hL,a0] at h
    simp only [carry,Nat.add_zero] at h
    simp [w,extended,hL]
    omega
  have eqcol : ∀ i,i<L+1→columnSum w (L+1) i=columnSum z (L+1) i := by
    intro i hi
    by_cases hi0 : i=0
    · subst i
      unfold columnSum reflected
      rw [show L+1-1-0=L by omega]
      have hwL : w L=1 := by simp [w,extended,cg]
      have hz0 : z 0=0 := by simp [z,cat,zeroD]
      have hzL : z L=p 0 := by
        have h : z L=p (L-1) := by simp [z,cat,show ¬L<1 by omega]
        rw [h,ps _ (by omega),show L-1-(L-1)=0 by omega]
      rw [hwL,hz0,hzL]
      omega
    · by_cases hiL : i=L
      · subst i
        have hw := columnSum_symmetric w (L+1) L (by omega)
        have hz := columnSum_symmetric z (L+1) L (by omega)
        simp only [Nat.add_sub_cancel,Nat.sub_self] at hw hz
        rw [hw,hz]
        unfold columnSum reflected
        have hwL : w L=1 := by simp [w,extended,cg]
        have hz0 : z 0=0 := by simp [z,cat,zeroD]
        have hzL : z L=p 0 := by
          have h : z L=p (L-1) := by simp [z,cat,show ¬L<1 by omega]
          rw [h,ps _ (by omega),show L-1-(L-1)=0 by omega]
        rw [show L+1-1-0=L by omega,hwL,hz0,hzL]
        omega
      · have hiI : i<L := by omega
        have hj0 : 0<L-i := by omega
        have hjI : L-i<L := by omega
        have hwi:=we i (by omega) hiI
        have hwj:=we (L-i) hj0 hjI
        have ha1 : a (L-i)=a (i-1) := by rw [asym _ hjI,show L-1-(L-i)=i-1 by omega]
        have ha2 : a (L-i-1)=a i := by rw [asym _ (by omega),show L-1-(L-i-1)=i by omega]
        have hp1 : p (L-i)=p (i-1) := by rw [ps _ hjI,show L-1-(L-i)=i-1 by omega]
        have hp2 : p (L-i-1)=p i := by rw [ps _ (by omega),show L-1-(L-i-1)=i by omega]
        rw [ha1,ha2,hp1] at hwj
        unfold columnSum reflected
        rw [show L+1-1-i=L-i by omega]
        have hzI : z i=p (i-1) := by simp [z,cat,show ¬i<1 by omega]
        have hzJ : z (L-i)=p i := by simp [z,cat,show ¬L-i<1 by omega,hp2]
        rw [hzI,hzJ]
        omega
  have sw : step (value w (L+1))=value (columnSum w (L+1)) (L+1) := by
    rw [step_value _ _ wb (Or.inr wl)]
    exact value_output _ _
  have sz : step (value z (L+1))=value (columnSum z (L+1)) (L+1) := by
    rw [step_value _ _ zb (Or.inr zp)]
    exact value_output _ _
  have hzv : value z (L+1)=10*value p L := by
    rw [show L+1=1+L by omega]
    simp [z,valCat,zeroVal]
  have hpal : value (reflected p L) L=value p L := by
    apply value_congr
    intro i hi
    exact (ps i hi).symm
  calc
    _ = step (value w (L+1)) := by rw [wf]
    _ = step (value z (L+1)) := by rw [sw,sz];exact value_congr _ _ _ eqcol
    _ = _ := by rw [hzv];exact pal_pad_step p L 1 hL pb (pp _ (by omega)) hpal

def r (t : Nat) := 2*t+1
def R (t : Nat) := 10^(r t)
def L (t : Nat) := 2*r t+1
def x (t h i : Nat) : Nat :=
  if i=0 then h else if i=r t-1 then h-2 else if i%2=1 then 10-h else h-1
def p (t h i : Nat) : Nat :=
  if i<r t then x t h i else if i=r t then 20-2*h else x t h (2*r t-i)
def a (t i : Nat) : Nat :=
  let j:=min i (2*r t-i)
  if j=0 then 1 else if t<j ∧ j<r t then 1 else 0

theorem xbound (t h : Nat) (hh : 6≤h) (hh9 : h≤9) :
    ∀ i,i<r t→0<x t h i∧x t h i≤9 := by
  intro i hi;unfold x
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem xpair (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (i : Nat) (hi : 0<i) (hir : i<r t) :
    x t h i+x t h (r t-i)=(if i=1 ∨ i=r t-1 then 8 else 9) := by
  have h1 : x t h 1=10-h := by
    have he : 1≠r t-1 := by simp [r];omega
    simp [x,he]
  have hlast : x t h (r t-1)=h-2 := by
    have he : r t-1≠0 := by simp [r];omega
    simp [x,he]
  by_cases hi1 : i=1
  · subst i
    rw [h1,hlast]
    simp
    omega
  · by_cases hil : i=r t-1
    · rw [hil,hlast,show r t-(r t-1)=1 by omega,h1]
      simp
      omega
    · have hj0 : r t-i≠0 := by omega
      have hjlast : r t-i≠r t-1 := by omega
      simp only [x,show i≠0 by omega,hj0,hil,hjlast,hi1,if_false,or_self]
      have he : i+(r t-i)=r t := by omega
      have hm : (i%2+(r t-i)%2)%2=1 := by
        rw [←Nat.add_mod,he]
        simp [r]
      by_cases hpar : i%2=1
      · have hjpar : (r t-i)%2=0 := by omega
        simp [hpar,hjpar];omega
      · have hpar0 : i%2=0 := by omega
        have hjpar : (r t-i)%2=1 := by omega
        simp [hpar0,hjpar];omega

theorem pbound (t h : Nat) (hh : 6≤h) (hh9 : h≤9) :
    ∀ i,i<L t→p t h i≤9 := by
  intro i hi;unfold p
  split <;> rename_i he
  · exact (xbound t h hh hh9 _ he).2
  · split <;> rename_i hmid
    · omega
    · exact (xbound t h hh hh9 _ (by simp [L] at hi;omega)).2

theorem ppos (t h : Nat) (hh : 6≤h) (hh9 : h≤9) :
    ∀ i,i<L t→0<p t h i := by
  intro i hi;unfold p
  split <;> rename_i he
  · exact (xbound t h hh hh9 _ he).1
  · split <;> rename_i hmid
    · omega
    · exact (xbound t h hh hh9 _ (by simp [L] at hi;omega)).1

theorem psym (t h : Nat) (i : Nat) (hi : i<L t) : p t h i=p t h (L t-1-i) := by
  rw [show L t-1-i=2*r t-i by simp [L]]
  unfold p
  by_cases hil : i<r t
  · simp [hil,show ¬2*r t-i<r t by omega,show 2*r t-i≠r t by omega,
      show 2*r t-(2*r t-i)=i by omega]
  · by_cases him : i=r t
    · subst i; simp [show 2*r t-r t=r t by omega]
    · simp [hil,him,show 2*r t-i<r t by simp [L] at hi;omega]

theorem abound (t i : Nat) : a t i≤1 := by
  dsimp [a]
  split
  · decide
  · split <;> decide
theorem asymm (t i : Nat) (hi : i<L t) : a t i=a t (L t-1-i) := by
  rw [show L t-1-i=2*r t-i by simp [L]]
  have he : 2*r t-(2*r t-i)=i := by simp [L] at hi;omega
  simp only [a,he,Nat.min_comm]
theorem a0 (t : Nat) : a t 0=1 := by simp [a]
theorem aleft (t i : Nat) (hi : i<r t) (hi0 : 0<i) :
    a t i=(if t<i then 1 else 0) := by
  have hm : min i (2*r t-i)=i := Nat.min_eq_left (by omega)
  simp [a,hm,show i≠0 by omega,hi]
theorem acenter (t : Nat) : a t (r t)=0 := by
  simp [a,show 2*r t-r t=r t by omega,show r t≠0 by simp [r]]

theorem p_strict (t h : Nat) (hh : 6≤h) (hh9 : h≤9) :
    ∀ i,i<L t→a t i=0→p t h i≤8 := by
  intro i hi ha
  have hi0 : i≠0 := by intro he;subst i;rw [a0] at ha;omega
  have hlast : i≠L t-1 := by
    intro he;subst i
    rw [asymm _ _ (by omega),show L t-1-(L t-1)=0 by omega,a0] at ha
    omega
  unfold p
  split <;> rename_i he
  · unfold x
    simp only [hi0,if_false]
    split <;> try omega
    split <;> omega
  · split <;> rename_i hm
    · omega
    · unfold x
      have hz : 2*r t-i≠0 := by
        intro h;apply hlast;simp [L] at *;omega
      simp only [hz,if_false]
      split <;> try omega
      split <;> omega

def b (t h k i : Nat) :=
  if i=0 then k-h else if i≤t then 9-x t h i else 0
def midB (t h k i : Nat) :=
  if i=0 then 10-h else if i=1 then b t h k i-1 else b t h k i
def nw (t h k : Nat) := cat (comp (b t h k)) (r t)
    (cat (midB t h k) (r t) (blk k))
def N (t h k : Nat) := value (nw t h k) (L t)
def Q (t h : Nat) := value (p t h) (L t)

theorem bbound (t h k : Nat) (hh : 6≤h) (hh9 : h≤9) (hk : k≤9) :
    ∀ i,i<r t→b t h k i≤9 := by
  intro i hi
  by_cases h0 : i=0
  · simp [b,h0];omega
  · by_cases hlow : i≤t
    · simp [b,h0,hlow]
    · simp [b,h0,hlow]

theorem nwbound (t h k : Nat) (hh : 6≤h) (hh9 : h≤9) (hk : k≤9) :
    ∀ i,i<L t→nw t h k i≤9 := by
  rw [show L t=r t+(r t+1) by simp [L] <;> omega]
  unfold nw
  apply catBound (by intro i hi;unfold comp;omega)
  apply catBound _ (blkBound _ _)
  intro i hi
  have hb:=bbound t h k hh hh9 hk i hi
  by_cases h0 : i=0
  · simp [midB,h0];omega
  · by_cases h1 : i=1
    · subst i
      have hb1:=bbound t h k hh hh9 hk 1 hi
      simp only [midB,show (1:Nat)≠0 by decide,if_false,if_true]
      omega
    · simp [midB,h0,h1,hb]

theorem nwlead (t h k : Nat) (hk9 : k≤9) :
    nw t h k (L t-1)=k := by
  have he : L t-1=r t+r t := by simp [L] <;> omega
  rw [he]
  simp [nw,cat,show ¬r t+r t<r t by omega,show r t+r t-r t=r t by omega,blk,Nat.mod_eq_of_lt (by omega : k<10)]

theorem nw_low (t h k i : Nat) (hi : i<r t) :
    nw t h k i=9-b t h k i := by simp [nw,cat,comp,hi]
theorem nw_mid (t h k i : Nat) (hi : i<r t) :
    nw t h k (r t+i)=midB t h k i := by
  simp [nw,cat,show ¬r t+i<r t by omega,show r t+i-r t=i by omega,hi]

theorem raw_left (t h k i : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) (hi : i<r t) :
    columnSum (nw t h k) (L t) i=p t h i+9*a t i := by
  unfold columnSum reflected
  rw [nw_low _ _ _ _ hi]
  by_cases hi0 : i=0
  · subst i
    rw [Nat.sub_zero,nwlead t h k hk9,a0]
    simp [b,p,x,show 0<r t by simp [r]]
    omega
  · have hm : 2*r t-i=r t+(r t-i) := by omega
    rw [show L t-1-i=2*r t-i by simp [L],hm,nw_mid _ _ _ _ (by omega)]
    rw [aleft _ _ hi (by omega)]
    simp only [p,hi,if_true]
    by_cases hlow : i≤t
    · have hhigh : ¬r t-i≤t := by simp [r];omega
      have hn1 : r t-i≠1 := by simp [r];omega
      have hn0 : r t-i≠0 := by omega
      simp [show ¬t<i by omega,midB,hn0,hn1,b,hi0,hhigh,hlow]
      have hp:=(xbound t h hh hh9 i hi).2
      omega
    · have hlow' : r t-i≤t := by simp [r] at *;omega
      have hn0 : r t-i≠0 := by omega
      have hp:=xpair t h ht hh hh9 i (by omega) hi
      have hpx:=(xbound t h hh hh9 (r t-i) (by omega)).2
      have hb0 : b t h k i=0 := by simp [b,hi0,hlow]
      have hb1 : b t h k (r t-i)=9-x t h (r t-i) := by simp [b,hn0,hlow']
      rw [hb0,show (if t<i then 1 else 0)=1 by simp [show t<i by omega]]
      by_cases hil : i=r t-1
      · have he : r t-i=1 := by omega
        have hn : x t h 1=10-h := by
          have h1 : 1≠r t-1 := by simp [r];omega
          simp [x,h1]
        have hb1' : b t h k 1=9-x t h 1 := by simpa [he] using hb1
        have hmB : midB t h k (r t-i)=(9-x t h (r t-i))-1 := by
          simp [midB,he,hb1']
        rw [hmB]
        have hp' : x t h i+x t h (r t-i)=8 := by simpa [hil] using hp
        have hpx8 : x t h (r t-i)≤8 := by rw [he,hn];omega
        omega
      · have hn1 : r t-i≠1 := by omega
        have hmB : midB t h k (r t-i)=9-x t h (r t-i) := by simp [midB,hn0,hn1,hb1]
        rw [hmB]
        simp [hil,show i≠1 by omega] at hp
        omega

theorem raw_all (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) :
    ∀ i,i<L t→columnSum (nw t h k) (L t) i=p t h i+9*a t i := by
  intro i hi
  by_cases hleft : i<r t
  · exact raw_left t h k i ht hh hh9 hk hk9 hleft
  · by_cases hmid : i=r t
    · subst i
      unfold columnSum reflected
      rw [show L t-1-r t=r t by simp [L] <;> omega,
        show r t=r t+0 by omega,nw_mid _ _ _ _ (by simp [r])]
      simp [midB,p,acenter,show ¬r t+0<r t by omega]
      omega
    · have hj : L t-1-i<r t := by simp [L] at *;omega
      rw [columnSum_symmetric _ _ _ hi,raw_left t h k _ ht hh hh9 hk hk9 hj,
        ←psym t h i hi,←asymm t i hi]

theorem odd_two_clock (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) :
    step (step (N t h k))=11*Q t h := by
  unfold N Q
  exact strict_g_shadow (nw t h k) (p t h) (a t) (L t)
    (by simp [L]) (nwbound _ _ _ hh hh9 hk9) (by rw [nwlead _ _ _ hk9];omega)
    (pbound _ _ hh hh9) (ppos _ _ hh hh9) (psym _ _) (fun i _=>abound _ _)
    (asymm _) (p_strict _ _ hh hh9) (a0 _) (raw_all _ _ _ ht hh hh9 hk hk9)

def Bval (t h k : Nat) := value (b t h k) (r t)
def Xval (t h : Nat) := value (reflected (x t h) (r t)) (r t)
def Wval (t h : Nat) := value (x t h) (r t)

theorem xone (t h : Nat) (_ht : 0<t) : x t h 1=10-h := by
  have h1 : 1≠r t-1 := by simp [r];omega
  simp [x,h1]

theorem mid_balance (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) (hk : h≤k) :
    value (midB t h k) (r t)+k=Bval t h k := by
  have hr : r t=(r t-2+1)+1 := by simp [r];omega
  have hb1 : b t h k 1=h-1 := by
    simp [b,show 1≤t by omega,xone t h ht]
    omega
  have htail : value (fun i=>midB t h k (i+1+1)) (r t-2)=
      value (fun i=>b t h k (i+1+1)) (r t-2) := by
    apply value_congr
    intro i hi
    simp [midB]
  unfold Bval
  rw [hr,value_shift,value_shift,value_shift,value_shift]
  rw [show midB t h k 0=10-h by simp [midB],show midB t h k (0+1)=b t h k 1-1 by simp [midB],show b t h k 0=k-h by simp [b],hb1]
  rw [htail]
  simp only [Nat.mul_add]
  omega

theorem odd_N_factor (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) :
    N t h k=(R t-1)*(k*R t+Bval t h k+1) := by
  let Z:=R t
  let b0:=Bval t h k
  let lo:=value (comp (b t h k)) (r t)
  let md:=value (midB t h k) (r t)
  let C:=k*Z+b0+1
  have hb : lo+b0+1=Z := by
    have he:=comp_value _ _ (bbound t h k hh hh9 hk9)
    simpa [lo,b0,Bval,Z,R,Nat.add_comm] using he
  have hm : md+k=b0 := mid_balance _ _ _ ht hh hh9 hk
  have hv : N t h k=lo+Z*(md+Z*k) := by
    unfold N nw
    rw [show L t=r t+(r t+1) by simp [L] <;> omega,valCat,valCat]
    have h1 : value (blk k) 1=k := ConstantRankCrossing.blk1_val _ hk9
    rw [h1]
    rfl
  have hN : N t h k+C=Z*C := by
    rw [hv]
    have hm' := congrArg (fun u : Nat=>Z*u) hm
    simp only [Nat.mul_add] at hm'
    have hh' : Z*k=k*Z := Nat.mul_comm _ _
    rw [hh'] at hm'
    have he : Z*(Z*k)=k*Z*Z := by ac_rfl
    simp only [Nat.mul_add]
    rw [he]
    simp only [C,Nat.mul_add,Nat.mul_one]
    rw [show Z*(k*Z)=k*Z*Z by ac_rfl]
    omega
  have hz : 0<Z := Nat.pow_pos (by decide)
  have hc : (Z-1)*C+C=Z*C := by
    calc _ = ((Z-1)+1)*C := by simp [Nat.add_mul]
         _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤Z)]
  change N t h k=(Z-1)*C
  omega

theorem Qvalue (t h : Nat) :
    Q t h=Wval t h+R t*((20-2*h)+10*Xval t h) := by
  let d:=cat (x t h) (r t) (cat (ConstantRankCrossing.K (20-2*h)) 1 (reflected (x t h) (r t)))
  have he : value (p t h) (L t)=value d (L t) := by
    apply value_congr
    intro i hi
    unfold p d
    by_cases hleft : i<r t
    · simp [cat,hleft]
    · by_cases hmid : i=r t
      · subst i;simp [cat,ConstantRankCrossing.K]
      · have hgt : ¬i-r t<1 := by omega
        simp [cat,hleft,hmid,hgt,reflected,show r t-1-(i-r t-1)=2*r t-i by simp [L] at hi;omega]
  unfold Q
  rw [he,show L t=r t+(1+r t) by simp [L] <;> omega]
  simp [d,valCat,ConstantRankCrossing.J_value,ConstantRankCrossing.J,geom,Wval,Xval,R]

def pairWord (h i : Nat) := if i%2=0 then 2*h-2 else 20-2*h
theorem xmirror (t h i : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hi : i<r t) : x t h i+x t h (r t-1-i)=pairWord h i := by
  have hr : r t-1=2*t := by simp [r]
  have h1 : r t-1≠0 := by omega
  by_cases hi0 : i=0
  · subst i;simp [x,pairWord,r,show 2*t≠0 by omega] <;> omega
  · by_cases hil : i=r t-1
    · rw [hil,show r t-1-(r t-1)=0 by omega]
      simp [x,pairWord,h1,hr,show 2*t≠0 by omega] <;> omega
    · have hj0 : r t-1-i≠0 := by omega
      have hjlast : r t-1-i≠r t-1 := by omega
      have hm : (r t-1-i)%2=i%2 := by simp [r] at *;omega
      simp only [x,hi0,hil,hj0,hjlast,if_false,hm,pairWord]
      by_cases hpar : i%2=1
      · simp [hpar,show i%2≠0 by omega];omega
      · simp [hpar,show i%2=0 by omega];omega

theorem pair_eval (t h : Nat) :
    value (pairWord h) (2*t+1)=(2*h-2)*geom 100 (t+1)+10*(20-2*h)*geom 100 t := by
  induction t with
  | zero => simp [value,pairWord,geom]
  | succ t ih =>
    have he : 2*(t+1)+1=(2*t+1)+1+1 := by omega
    rw [he,value,value,ih]
    have ha : pairWord h (2*t+1)=20-2*h := by simp [pairWord]
    have hb : pairWord h (2*t+1+1)=2*h-2 := by simp [pairWord];omega
    rw [ha,hb]
    have hp1 : 10^(2*t+1)=10*100^t := by rw [Nat.pow_succ,Nat.pow_mul];ac_rfl
    have hp2 : 10^(2*t+1+1)=100^(t+1) := by
      rw [show 2*t+1+1=2*(t+1) by omega,Nat.pow_mul]
    rw [hp1,hp2,geom_add 100 (t+1),geom_add 100 t]
    simp only [Nat.mul_add]
    ac_rfl

theorem Xsum (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) :
    10*(Xval t h+Wval t h)+(20-2*h)=18*h*geom 100 (t+1) := by
  have he : Wval t h+Xval t h=value (pairWord h) (r t) := by
    unfold Wval Xval
    rw [←value_add]
    apply value_congr
    intro i hi
    exact xmirror t h i ht hh hh9 hi
  have hg : geom 100 (t+1)=1+100*geom 100 t := rfl
  have hc : 10*(2*h-2)+(20-2*h)=18*h := by omega
  rw [Nat.add_comm (Xval t h) (Wval t h),he,r,pair_eval]
  calc
    _ = 10*(2*h-2)*geom 100 (t+1)+(20-2*h)*(1+100*geom 100 t) := by
      simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.reduceMul]
      ac_rfl
    _ = _ := by rw [←hg,←Nat.add_mul,hc]

theorem odd_Q_factor (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) :
    11*Q t h=(10*R t-1)*(11*Xval t h+22-2*h) := by
  let Z:=R t
  let G:=geom 100 (t+1)
  let X:=Xval t h
  let W:=Wval t h
  let c:=20-2*h
  let M:=10*Z-1
  have hp : 100^(t+1)=10*Z := by
    unfold Z R r
    rw [show 100=10^2 by decide,←Nat.pow_mul,show 2*(t+1)=2*t+1+1 by omega,Nat.pow_succ]
    ac_rfl
  have hg:=geom_power 100 (t+1) (by decide)
  rw [hp] at hg
  change 99*G+1=10*Z at hg
  have hM : M=99*G := by omega
  have hM1 : M+1=10*Z := by omega
  have hS : 10*(X+W)+c=18*h*G := Xsum t h ht hh hh9
  have hs' : 110*(X+W)+11*c=2*h*M := by
    calc
      _ = 11*(10*(X+W)+c) := by simp [Nat.mul_add,←Nat.mul_assoc]
      _ = 11*(18*h*G) := by rw [hS]
      _ = (11*18)*h*G := by ac_rfl
      _ = (2*99)*h*G := by rfl
      _ = 2*h*M := by rw [hM];ac_rfl
  have hQ : Q t h=W+Z*(c+10*X) := Qvalue t h
  have hm := congrArg (fun n : Nat=>11*c*n) hM1
  simp only [Nat.mul_add,Nat.mul_one] at hm
  have he1 : 11*c*(10*Z)=110*Z*c := by
    calc _=(11*10)*Z*c := by ac_rfl
         _=_ := by rfl
  rw [he1] at hm
  have hu := congrArg (fun n : Nat=>110*X*n) hM1
  simp only [Nat.mul_add,Nat.mul_one] at hu
  have he2 : 110*X*(10*Z)=1100*Z*X := by
    calc _=(110*10)*Z*X := by ac_rfl
         _=_ := by rfl
  rw [he2] at hu
  have hc : 2*h+11*c=10*(22-2*h) := by omega
  have htgt : 10*(11*Q t h)=10*(M*(11*X+(22-2*h))) := by
    rw [hQ]
    calc
      _ = 110*W+110*Z*c+1100*Z*X := by simp only [Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul];ac_rfl
      _ = M*(110*X)+M*(2*h+11*c) := by
        simp only [Nat.mul_add]
        have h1 : M*(110*X)=110*X*M := by ac_rfl
        have h2 : M*(2*h)=2*h*M := by ac_rfl
        have h3 : M*(11*c)=11*c*M := by ac_rfl
        rw [h1,h2,h3]
        simp only [Nat.mul_add] at hs'
        omega
      _ = _ := by rw [hc];simp only [Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul];ac_rfl
  have hd:=Nat.mul_left_cancel (by decide : 0<10) htgt
  change 11*Q t h=M*(11*X+22-2*h)
  rw [show 11*X+22-2*h=11*X+(22-2*h) by omega]
  exact hd

def Rep (t h : Nat) := cat zeroD 1 (p t h)
theorem Rep_value (t h : Nat) : value (Rep t h) (L t+1)=10*Q t h := by
  rw [show L t+1=1+L t by omega]
  simp [Rep,valCat,zeroVal,Q]
theorem Rep_bound (t h : Nat) (hh : 6≤h) (hh9 : h≤9) :
    ∀ i,i<L t+1→Rep t h i≤9 := by
  rw [show L t+1=1+L t by omega]
  exact catBound (by simp [zeroD]) (pbound t h hh hh9)
theorem Rep_lead (t h : Nat) : Rep t h (L t+1-1)=h := by
  have he : L t-1=2*r t := by simp [L]
  have h0 : 0<r t := by simp [r]
  have hlast : p t h (L t-1)=h := by
    rw [he]
    simp [p,show ¬2*r t<r t by omega,show 2*r t≠r t by omega,x]
  simpa [Rep,cat,show ¬L t<1 by simp [L]] using hlast
theorem Rep_clock (t h : Nat) (hh : 6≤h) (hh9 : h≤9) : step (10*Q t h)=11*Q t h := by
  have he : value (reflected (p t h) (L t)) (L t)=Q t h := by
    unfold Q;apply value_congr;intro i hi;exact (psym _ _ _ hi).symm
  exact pal_pad_step (p t h) (L t) 1 (by simp [L]) (pbound _ _ hh hh9)
    (ppos _ _ hh hh9 _ (Nat.sub_lt (by simp [L]) (by decide))) he

theorem old_carry (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) : ∀ i,i<L t→carry (columnSum (nw t h k) (L t)) (i+1)=a t i := by
  let q:=columnSum (nw t h k) (L t)
  have hb:=carry_bounded q (L t) (columnSum_bounded _ _ (nwbound _ _ _ hh hh9 hk9))
  intro i hi
  have he:=column_equation q i
  have hq:=raw_all _ _ _ ht hh hh9 hk hk9 i hi
  change q i=p t h i+9*a t i at hq
  rw [hq] at he
  have hp:=ppos _ _ hh hh9 _ hi
  have hb1:=hb i (by omega)
  have hb2:=hb (i+1) (by omega)
  have hd:=output_bounded q i
  have ha:=abound t i
  change carry q (i+1)=a t i
  by_cases h0 : a t i=0
  · have hp1:=p_strict _ _ hh hh9 i hi h0
    omega
  · omega

theorem old_growth (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) :
    carry (columnSum (nw t h k) (L t)) (L t)=1 := by
  have he:=old_carry t h k ht hh hh9 hk hk9 (L t-1) (by simp [L] <;> omega)
  rw [show L t-1+1=L t by simp [L] <;> omega,asymm _ _ (by simp [L] <;> omega),
    show L t-1-(L t-1)=0 by omega,a0] at he
  exact he

theorem N_safe (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) : ¬Palindrome (N t h k) := by
  intro hp
  have hs:=(palindrome_value_iff (nw t h k) (L t) (nwbound _ _ _ hh hh9 hk9)
    (Or.inr (by rw [nwlead _ _ _ hk9];omega))).mp hp
  have h0:=hs 0 (by simp [L])
  have h1:=hs 1 (by simp [L,r] <;> omega)
  have raw0:=raw_all t h k ht hh hh9 hk hk9 0 (by simp [L])
  have raw1:=raw_all t h k ht hh hh9 hk hk9 1 (by simp [L,r] <;> omega)
  unfold columnSum reflected at raw0 raw1
  rw [h0] at raw0
  rw [h1] at raw1
  have ha : a t 1=0 := by rw [aleft _ _ (by simp [r];omega) (by decide)];simp [show ¬t<1 by omega]
  have hp1 : p t h 1=10-h := by simp [p,show 1<r t by simp [r];omega,xone t h ht]
  simp [p,x,a0,show 0<r t by simp [r]] at raw0
  rw [ha,hp1] at raw1
  omega

theorem N1_safe (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) : ¬Palindrome (step (N t h k)) := by
  let q:=columnSum (nw t h k) (L t)
  let w:=extended q (L t)
  have cg:=old_growth t h k ht hh hh9 hk hk9
  have hw : step (N t h k)=value w (L t+1) := by
    unfold N
    rw [step_value _ _ (nwbound _ _ _ hh hh9 hk9) (Or.inr (by rw [nwlead _ _ _ hk9];omega)),←value_extended]
  have wb : ∀ i,i<L t+1→w i≤9 := by intro i hi;unfold w extended;split;exact output_bounded _ _;rw [cg];decide
  have wl : w (L t+1-1)=1 := by
    change carry q (L t)=1 at cg
    simp [w,extended,cg]
  have hq0 : q 0=h+9 := by
    have he:=raw_all t h k ht hh hh9 hk hk9 0 (by simp [L])
    simp [q,p,x,a0,show 0<r t by simp [r]] at *
    exact he
  have ho:=column_equation q 0
  have hc:=old_carry t h k ht hh hh9 hk hk9 0 (by simp [L])
  rw [a0] at hc
  change carry q 1=1 at hc
  rw [hc,hq0] at ho
  simp only [carry,Nat.add_zero] at ho
  have w0 : w 0+1=h := by simp [w,extended,show 0<L t by simp [L]];omega
  intro hp
  rw [hw] at hp
  have h:=(palindrome_value_iff w (L t+1) wb (Or.inr (by rw [wl];decide))).mp hp 0 (by omega)
  rw [Nat.sub_zero,wl] at h
  omega

theorem rep_head (t h : Nat) : columnSum (Rep t h) (L t+1) 0=h := by
  unfold columnSum reflected
  rw [show L t+1-1-0=L t+1-1 by omega,Rep_lead]
  simp [Rep,cat,zeroD]

theorem rep_before_head (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) :
    columnSum (Rep t h) (L t+1) (L t-1)=10 := by
  unfold columnSum reflected
  have he : L t+1-1-(L t-1)=1 := by simp [L];omega
  rw [he]
  have h1 : Rep t h 1=h := by simp [Rep,cat,p,x,show 0<r t by simp [r]]
  have h2 : Rep t h (L t-1)=10-h := by
    have hL : ¬L t-1<1 := by simp [L,r];omega
    have he : L t-1-1=L t-2 := by omega
    have hRep : Rep t h (L t-1)=p t h (L t-2) := by simp [Rep,cat,hL,he]
    have hp : p t h (L t-2)=p t h 1 := by
      have hpos : 2≤L t := by simp [L,r];omega
      rw [psym _ _ _ (by omega),show L t-1-(L t-2)=1 by omega]
    rw [hRep,hp]
    simp [p,show 1<r t by simp [r];omega,xone t h ht]
  rw [h1,h2]
  omega

theorem Rep_carry (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) :
    carry (columnSum (Rep t h) (L t+1)) (L t+1)=(if h=9 then 1 else 0) := by
  let q:=columnSum (Rep t h) (L t+1)
  have hb:=carry_bounded q (L t+1) (columnSum_bounded _ _ (Rep_bound _ _ hh hh9))
  have he : q (L t-1)=10 := rep_before_head t h ht hh hh9
  have hc1 : carry q (L t)=1 := by
    have hprev:=hb (L t-1) (by omega)
    calc
      _=carry q ((L t-1)+1) := by rw [show L t-1+1=L t by simp [L] <;> omega]
      _=(q (L t-1)+carry q (L t-1))/10 := rfl
      _=_ := by rw [he];omega
  have hqL : q (L t)=h := by
    change columnSum (Rep t h) (L t+1) (L t)=h
    rw [columnSum_symmetric _ _ _ (by omega),show L t+1-1-L t=0 by omega,rep_head]
  change carry q (L t+1)=_
  rw [carry,hqL,hc1]
  split <;> omega

theorem Rep_safe (t h : Nat) (hh : 6≤h) (hh9 : h≤9) : ¬Palindrome (10*Q t h) := by
  intro hp
  have he:=Rep_clock t h hh hh9
  unfold Palindrome at hp
  unfold step at he
  rw [hp] at he
  have hq : 0<Q t h := value_positive _ _ (by simp [L]) (ppos _ _ hh hh9 _ (Nat.sub_lt (by simp [L]) (by decide)))
  omega

theorem Q_next_safe (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) :
    ¬Palindrome (11*Q t h) := by
  intro hp
  have hpal : Palindrome (step (value (Rep t h) (L t+1))) := by
    rw [Rep_value,Rep_clock _ _ hh hh9];exact hp
  have hc:=Rep_carry t h ht hh hh9
  by_cases h9 : h=9
  · rw [if_pos h9] at hc
    have he:=(step_palindrome_iff_overflow _ _ (by omega) (Rep_bound _ _ hh hh9)
      (by rw [Rep_lead];omega) hc).mp hpal
    rw [rep_head] at he
    omega
  · rw [if_neg h9] at hc
    have he:=(step_palindrome_iff_no_overflow _ _ (by omega) (Rep_bound _ _ hh hh9)
      (by rw [Rep_lead];omega) hc).mp hpal (L t-1) (by omega)
    rw [rep_before_head _ _ ht hh hh9] at he
    omega

theorem N_width (t h k : Nat) (hh : 6≤h) (hh9 : h≤9) (hk : h≤k) (hk9 : k≤9) :
    decimalLength (N t h k)=L t :=
  decimalLength_value _ _ (nwbound _ _ _ hh hh9 hk9) (Or.inr (by rw [nwlead _ _ _ hk9];omega))
theorem N1_width (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) :
    decimalLength (step (N t h k))=L t+1 := by
  let q:=columnSum (nw t h k) (L t)
  let w:=extended q (L t)
  have cg:=old_growth t h k ht hh hh9 hk hk9
  have hw : step (N t h k)=value w (L t+1) := by
    unfold N
    rw [step_value _ _ (nwbound _ _ _ hh hh9 hk9) (Or.inr (by rw [nwlead _ _ _ hk9];omega)),←value_extended]
  have wb : ∀ i,i<L t+1→w i≤9 := by intro i hi;unfold w extended;split;exact output_bounded _ _;rw [cg];decide
  have wl : 0<w (L t+1-1) := by
    change carry q (L t)=1 at cg
    simp [w,extended,cg]
  rw [hw,decimalLength_value _ _ wb (Or.inr wl)]

theorem N2_width (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) :
    decimalLength (11*Q t h)=L t+1+(if h=9 then 1 else 0) := by
  let q:=columnSum (Rep t h) (L t+1)
  have cg:=Rep_carry t h ht hh hh9
  rw [←Rep_clock _ _ hh hh9,←Rep_value,step_value _ _ (Rep_bound _ _ hh hh9)
    (Or.inr (by rw [Rep_lead];omega))]
  by_cases h9 : h=9
  · rw [if_pos h9] at cg ⊢
    rw [←value_extended]
    have hb : ∀ i,i<L t+1+1→extended q (L t+1) i≤9 := by
      intro i hi;unfold extended;split;exact output_bounded _ _;change carry (columnSum (Rep t h) (L t+1)) (L t+1)≤9;rw [cg];decide
    have hl : 0<extended q (L t+1) (L t+1+1-1) := by simp [extended,q,cg]
    exact decimalLength_value _ _ hb (Or.inr hl)
  · rw [if_neg h9] at cg ⊢
    rw [cg]
    simp only [Nat.zero_mul,Nat.add_zero]
    exact decimalLength_value _ _ (fun i _=>output_bounded _ i)
      (Or.inr (output_leading_positive _ _ (by omega) (by rw [Rep_lead];omega) cg))

theorem odd_rank_crossing (t h k : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9)
    (hk : h≤k) (hk9 : k≤9) :
    step (step (N t h k))=11*Q t h ∧ step (10*Q t h)=11*Q t h ∧
    ¬Palindrome (N t h k) ∧ ¬Palindrome (step (N t h k)) ∧
    ¬Palindrome (11*Q t h) ∧ ¬Palindrome (10*Q t h) :=
  ⟨odd_two_clock _ _ _ ht hh hh9 hk hk9,Rep_clock _ _ hh hh9,
    N_safe _ _ _ ht hh hh9 hk hk9,N1_safe _ _ _ ht hh hh9 hk hk9,
    Q_next_safe _ _ ht hh hh9,Rep_safe _ _ hh hh9⟩

def bodyDigit (h i : Nat) := if i%2=0 then h-1 else 10-h

theorem body_eval (t h : Nat) (hh : 6≤h) (hh9 : h≤9) :
    value (bodyDigit h) (2*t)=(99-9*h)*geom 100 t := by
  induction t with
  | zero => simp [value,geom]
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega,value,value,ih]
    have hp0 : 10^(2*t)=100^t := by rw [Nat.pow_mul]
    have hp1 : 10^(2*t+1)=10*100^t := by rw [Nat.pow_succ,hp0,Nat.mul_comm]
    rw [hp0,hp1]
    have he : bodyDigit h (2*t)=h-1 := by simp [bodyDigit]
    have ho : bodyDigit h (2*t+1)=10-h := by simp [bodyDigit]
    rw [he,ho,geom_add 100 t]
    have hc : h-1+10*(10-h)=99-9*h := by omega
    rw [←hc]
    simp only [Nat.mul_add, Nat.add_mul, ←Nat.mul_assoc, Nat.reduceMul]
    ac_rfl

theorem Xclosed (t h : Nat) (ht : 0<t) (hh : 6≤h) (hh9 : h≤9) :
    Xval t h+1=h*100^t+(99-9*h)*geom 100 t := by
  let d:=reflected (x t h) (r t)
  let e:=fun i => if i=0 then 1 else 0
  have he : value e (2*t)=1 := by
    rw [show 2*t=(2*t-1)+1 by omega,value_shift]
    have hf : value (fun i => e (i+1)) (2*t-1)=0 := by
      calc
        _=value zeroD (2*t-1) := by apply value_congr;intro i hi;simp [e,zeroD]
        _=0 := zeroVal _
    rw [hf]
    simp [e]
  have hbody : value d (2*t)+1=value (bodyDigit h) (2*t) := by
    rw [←he,←value_add]
    apply value_congr
    intro i hi
    have h0 : r t-1=2*t := by simp [r]
    have hj : 0<2*t-i := by omega
    have hjp : (2*t-i)%2=i%2 := by omega
    by_cases hzero : i=0
    · subst i;simp [d,e,reflected,x,h0,bodyDigit,show 2*t≠0 by omega];omega
    · simp [d,e,reflected,x,h0,hzero,show 2*t-i≠0 by omega,show 2*t-i≠2*t by omega,hjp,bodyDigit]
      by_cases hp : i%2=0
      · simp [hp]
      · simp [hp,show i%2=1 by omega]
  have htopp : d (2*t)=h := by simp [d,reflected,r,x]
  have hp : 10^(2*t)=100^t := by rw [Nat.pow_mul]
  change value d (r t)+1=_
  rw [show r t=2*t+1 by rfl,value]
  change value d (2*t)+d (2*t)*10^(2*t)+1=_
  rw [hp,htopp,←body_eval _ _ hh hh9,←hbody]
  ac_rfl

theorem next_dense_overlap (t k : Nat) (ht : 0<t) (hk : 9≤k) (hk9 : k≤9) :
    step (step (N t 9 k))=(10*R t-1)*(10*R t+(100^t-10)+1) := by
  rw [odd_two_clock _ _ _ ht (by decide) (by decide) hk hk9,odd_Q_factor _ _ ht (by decide) (by decide)]
  have hx:=Xclosed t 9 ht (by decide) (by decide)
  have hg:=geom_power 100 t (by decide)
  have hh : 100≤100^t := by
    cases t with
    | zero => omega
    | succ n => rw [Nat.pow_succ];have := Nat.pow_pos (a:=100) (n:=n) (by decide);omega
  have hhR : R t=10*100^t := by unfold R r;rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_comm]
  have hcoef : 11*Xval t 9+22-2*9=10*R t+(100^t-10)+1 := by
    rw [hhR];omega
  rw [hcoef]

#print axioms next_dense_overlap
#print axioms odd_N_factor
#print axioms odd_Q_factor
#print axioms odd_rank_crossing
#print axioms N_width
#print axioms N1_width
#print axioms N2_width
#print axioms strict_g_shadow
#print axioms odd_two_clock
end Fusion196.ConstantRankCrossing.Odd
