import P196.Dynamics.CommonFutures.ComplementFactors.RankCrossings.Plus

/-! A disjoint literal plus-7s source coalesces after exactly two original
clocks with the minus-6s source. Unlike their common image, this alternate
source lacks the old minus factor. This is not a repeated rank gain. -/
namespace Fusion196.PlusRankCrossing.DuplicateSource
open Lychrel196 DecimalDigits DecimalQuantitativeMass
open Fusion196.AdjacentBlockAlias Fusion196.PlusRankCrossing
open Fusion196.Pal5ComplementAncestor (comp comp_value refl_comp_value refl_twice_value geom geom_power mul_pred_sq)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Vblocks (s : Nat) (H : Nat→Nat) : List (Nat→Nat) :=
 [nineD,comp (reflected H s),nineD,H,nineD]
def Vword (s : Nat) (H : Nat→Nat) := tape s (Vblocks s H)
def V (s : Nat) (H : Nat→Nat) := value (Vword s H) (5*s)
def VR (s : Nat) (H : Nat→Nat) := value (reflected (Vword s H) (5*s)) (5*s)
def C (s : Nat) := B s*(1+T s^2+T s^4)

theorem Vbound (s : Nat) (H : Nat→Nat) (hH : ∀ i,i<s→H i≤9) :
    ∀ i,i<5*s→Vword s H i≤9 := by
  change ∀ i,i<(Vblocks s H).length*s→tape s (Vblocks s H) i≤9
  apply tape_bound
  intro x hx i hi
  simp only [Vblocks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h
  all_goals subst x
  all_goals first | exact hH _ hi | (unfold comp; omega) | exact (show (9:Nat)≤9 by decide)

theorem Vlead (s : Nat) (H : Nat→Nat) (hs : 0<s) :
    0<Vword s H (5*s-1) :=
  tape_lead s [nineD,comp (reflected H s),nineD,H] nineD hs (by simp [nineD])

theorem Vsafe (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    ¬Palindrome (V s H) := by
  intro hp
  have h := (palindrome_value_iff (Vword s H) (5*s) (Vbound s H hH)
    (Or.inr (Vlead s H hs))).mp hp s (by omega)
  have h0 : Vword s H s=9-H (s-1) := by
    simp [Vword,Vblocks,tape,cat,comp,reflected,show ¬s<s by omega,hs]
  have h1 : Vword s H (5*s-1-s)=H (s-1) := by
    rw [show 5*s-1-s=3*s+(s-1) by omega]
    unfold Vword
    rw [tape_index s (Vblocks s H) 3 (s-1) (by simp [Vblocks]) (by omega)]
    rfl
  rw [h0,h1] at h
  have hh:=hH (s-1) (by omega)
  omega

theorem Vval (s : Nat) (H : Nat→Nat) :
    V s H = evalB (T s) [B s,value (comp (reflected H s)) s,B s,value H s,B s] := by
  unfold V Vword
  change value (tape s (Vblocks s H)) ((Vblocks s H).length*s)=_
  rw [tape_value]
  rfl

theorem VRval (s : Nat) (H : Nat→Nat) :
    VR s H=evalB (T s) [B s,value (reflected H s) s,B s,
      value (reflected (comp (reflected H s)) s) s,B s] := by
  unfold VR Vword
  change value (reflected (tape s (Vblocks s H)) ((Vblocks s H).length*s)) ((Vblocks s H).length*s)=_
  rw [tape_reverse]
  rfl

theorem Vsum (s : Nat) (H : Nat→Nat) (hH : ∀ i,i<s→H i≤9) :
    V s H+VR s H=evalB (T s) [2*B s,B s,2*B s,B s,2*B s] := by
  have hn:=nineVal s
  have h1:=comp_value (reflected H s) s (fun i hi=>hH _ (by omega))
  have h2:=refl_comp_value (reflected H s) s (fun i hi=>hH _ (by omega))
  rw [refl_twice_value] at h2
  have a : value (comp (reflected H s)) s+value (reflected H s) s=B s := by simp [B];omega
  have b : value H s+value (reflected (comp (reflected H s)) s) s=B s := by simp [B];omega
  rw [Vval,VRval,←eval_zip _ _ _ (by rfl)]
  simp only [List.zipWith,a,b,Nat.two_mul]

def Sblocks (t : Nat) : List (Nat→Nat) := [Lword t,zeroD,nineD,zeroD,nineD]
def Slen (t : Nat) := 5*(t+1)+1
def Sword (t : Nat) := cat (tape (t+1) (Sblocks t)) (5*(t+1)) (blk 1)
def S (t : Nat) := value (Sword t) (Slen t)
def SR (t : Nat) := value (reflected (Sword t) (Slen t)) (Slen t)

theorem Sbound (t : Nat) : ∀ i,i<Slen t→Sword t i≤9 := by
  apply catBound _ (blkBound _ _)
  change ∀ i,i<(Sblocks t).length*(t+1)→tape (t+1) (Sblocks t) i≤9
  apply tape_bound
  intro x hx i hi
  simp only [Sblocks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h
  all_goals subst x
  all_goals first | exact (show (9:Nat)≤9 by decide) | exact (show (0:Nat)≤9 by decide) |
    (rw [show t+1=1+t by omega] at hi; exact catBound (blkBound _ _) (by simp [nineD]) i hi)

theorem Slead (t : Nat) : 0<Sword t (Slen t-1) :=
  catLead (by decide) (by decide)

theorem Sval (t : Nat) : S t=evalB (T (t+1)) [value (Lword t) (t+1),0,B (t+1),0,B (t+1),1] := by
  unfold S Sword Slen
  rw [valCat]
  change value (tape (t+1) (Sblocks t)) ((Sblocks t).length*(t+1))+
      10^(5*(t+1))*value (blk 1) 1=_
  rw [tape_value,show 10^(5*(t+1))=T (t+1)^5 by rw [Nat.mul_comm,Nat.pow_mul];rfl]
  have h1 : value (blk 1) 1=1 := by decide
  rw [h1]
  simp only [Sblocks,List.map_cons,List.map_nil,zeroVal,Nat.mul_one]
  let a : List Nat := [value (Lword t) (t+1),0,B (t+1),0,B (t+1)]
  have he:=eval_append (T (t+1)) a [1]
  change evalB (T (t+1)) (a++[1])=evalB (T (t+1)) a+T (t+1)^5*1 at he
  rw [Nat.mul_one] at he
  exact he.symm

theorem SRval (t : Nat) : SR t=1+10*evalB (T (t+1))
    [B (t+1),0,B (t+1),0,value (reflected (Lword t) (t+1)) (t+1)] := by
  unfold SR Sword Slen
  rw [revValCat]
  have h1 : value (reflected (blk 1) 1) 1=1 := by decide
  rw [h1]
  change 1+10*value (reflected (tape (t+1) (Sblocks t)) ((Sblocks t).length*(t+1)))
    ((Sblocks t).length*(t+1))=_
  rw [tape_reverse]
  have hn : value (reflected nineD (t+1)) (t+1)=B (t+1) := rfl
  simp [Sblocks,zeroRev,hn,T]

theorem Vsum_S (t : Nat) (H : Nat→Nat) (hH : ∀ i,i<t+1→H i≤9) :
    V (t+1) H+VR (t+1) H=S t := by
  rw [Vsum _ _ hH,Sval]
  let Z:=T (t+1)
  let b:=B (t+1)
  let l:=value (Lword t) (t+1)
  have hb : b+1=Z := nineVal (t+1)
  have hl : l+2=Z := L_val t
  have h : Rel Z 0 0 [2*b,b,2*b,b,2*b,0] [l,0,b,0,b,1] := by
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0) <;> omega
  have hh:=rel_eval h
  simpa [Z,b,l,evalB] using hh

theorem Ssum (t : Nat) : S t+SR t=11*C (t+1) := by
  rw [Sval,SRval]
  let Z:=T (t+1)
  let b:=B (t+1)
  let l:=value (Lword t) (t+1)
  let lr:=value (reflected (Lword t) (t+1)) (t+1)
  let q:=10^t
  have hb : b+1=Z := nineVal (t+1)
  have hl : l+2=Z := L_val t
  have hr : lr+1=9*q := L_rev t
  have hZ : Z=10*q := by simp [Z,q,T,Nat.pow_succ,Nat.mul_comm]
  have h : Rel Z 0 0 [l+10*b+1,0,11*b,0,b+10*lr,1] [11*b,0,11*b,0,11*b,0] := by
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=1) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0) <;> omega
  have he:=rel_eval h
  simp only [Nat.add_zero] at he
  change evalB Z [l,0,b,0,b,1]+(1+10*evalB Z [b,0,b,0,lr])=_
  calc
    _ = evalB Z [l+10*b+1,0,11*b,0,b+10*lr,1] := by
      simp only [evalB,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,
        show 11*b=b+10*b by omega]
      ac_rfl
    _ = _ := by
      rw [he]
      change evalB Z [11*b,0,11*b,0,11*b,0]=11*(b*(1+Z^2+Z^4))
      simp only [evalB,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add]
      ac_rfl

def dup (d : Nat→Nat) (l g : Nat) := cat d l (cat zeroD g d)
def dupLen (l g : Nat) := l+(g+l)
theorem dup_val (d : Nat→Nat) (l g : Nat) :
    value (dup d l g) (dupLen l g)=(10^(l+g)+1)*value d l := by
  simp only [dup,dupLen,valCat,zeroVal,Nat.zero_add,Nat.pow_add,Nat.add_mul,Nat.one_mul]
  ac_rfl
theorem dup_rval (d : Nat→Nat) (l g : Nat) :
    value (reflected (dup d l g) (dupLen l g)) (dupLen l g)=
      (10^(l+g)+1)*value (reflected d l) l := by
  simp only [dup,dupLen,revValCat,zeroRev,Nat.mul_zero,Nat.add_zero,Nat.pow_add,Nat.add_mul,Nat.one_mul]
  ac_rfl
theorem dup_bound (d : Nat→Nat) (l g : Nat) (hd : ∀ i,i<l→d i≤9) :
    ∀ i,i<dupLen l g→dup d l g i≤9 :=
  catBound hd (catBound (by simp [zeroD]) hd)
theorem dup_lead (d : Nat→Nat) (l g : Nat) (hl : 0<l) (hp : 0<d (l-1)) :
    0<dup d l g (dupLen l g-1) :=
  catLead (by omega) (catLead hl hp)
theorem dup_reverse (d : Nat→Nat) (l g : Nat)
    (hl : 0<l) (hb : ∀ i,i<l→d i≤9) (hp : 0<d (l-1)) :
    reverse10 ((10^(l+g)+1)*value d l)=(10^(l+g)+1)*value (reflected d l) l := by
  rw [←dup_val,reverse10_value _ _ (dup_bound _ _ _ hb) (Or.inr (dup_lead _ _ _ hl hp)),dup_rval]

def M (s : Nat) (H : Nat→Nat) := (T s^7+1)*V s H
def M1 (t : Nat) := (T (t+1)^7+1)*S t

theorem M_reverse (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    reverse10 (M s H)=(T s^7+1)*VR s H := by
  have h := dup_reverse (Vword s H) (5*s) (2*s) (by omega) (Vbound s H hH) (Vlead s H hs)
  have he : 10^(5*s+2*s)=T s^7 := by rw [show 5*s+2*s=7*s by omega,Nat.mul_comm,Nat.pow_mul];rfl
  rw [he] at h
  exact h

theorem M1_reverse (t : Nat) : reverse10 (M1 t)=(T (t+1)^7+1)*SR t := by
  have h := dup_reverse (Sword t) (Slen t) (2*(t+1)-1)
    (by simp [Slen]) (Sbound t) (Slead t)
  have he : 10^(Slen t+(2*(t+1)-1))=T (t+1)^7 := by
    rw [show Slen t+(2*(t+1)-1)=7*(t+1) by simp [Slen];omega,Nat.mul_comm,Nat.pow_mul]
    rfl
  rw [he] at h
  exact h

theorem M_clock (t : Nat) (H : Nat→Nat) (hH : ∀ i,i<t+1→H i≤9) :
    step (M (t+1) H)=M1 t := by
  unfold step
  rw [M_reverse _ _ (by omega) hH]
  unfold M M1
  rw [←Nat.mul_add,Vsum_S _ _ hH]

theorem M1_clock (t : Nat) : step (M1 t)=N2 (t+1) := by
  unfold step
  rw [M1_reverse]
  unfold M1
  rw [←Nat.mul_add,Ssum]
  unfold N2 P C
  ac_rfl

theorem M_safe (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    ¬Palindrome (M s H) := by
  intro hp
  unfold Palindrome at hp
  rw [M_reverse _ _ hs hH] at hp
  unfold M at hp
  have he := Nat.mul_left_cancel (by omega : 0<T s^7+1) hp
  apply Vsafe s H hs hH
  unfold Palindrome
  unfold V
  rw [reverse10_value _ _ (Vbound s H hH) (Or.inr (Vlead s H hs))]
  exact he

theorem S_safe (t : Nat) : ¬Palindrome (S t) := by
  intro hp
  have h := (palindrome_value_iff (Sword t) (Slen t) (Sbound t)
    (Or.inr (Slead t))).mp hp 0 (by simp [Slen])
  have h0 : Sword t 0=8 := by simp [Sword,Sblocks,tape,cat,Lword,blk]
  have h1 : Sword t (Slen t-1-0)=1 := by simp [Sword,Slen,cat,blk]
  rw [h0,h1] at h
  omega

theorem M1_safe (t : Nat) : ¬Palindrome (M1 t) := by
  intro hp
  unfold Palindrome at hp
  rw [M1_reverse] at hp
  unfold M1 at hp
  have he:=Nat.mul_left_cancel (by omega : 0<T (t+1)^7+1) hp
  apply S_safe t
  unfold Palindrome S
  rw [reverse10_value _ _ (Sbound t) (Or.inr (Slead t))]
  exact he

theorem M_width (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    decimalLength (M s H)=12*s := by
  have he : 10^(5*s+2*s)=T s^7 := by rw [show 5*s+2*s=7*s by omega,Nat.mul_comm,Nat.pow_mul];rfl
  unfold M V
  rw [←he,←dup_val,decimalLength_value _ _ (dup_bound _ _ _ (Vbound s H hH))
    (Or.inr (dup_lead _ _ _ (by omega) (Vlead s H hs)))]
  simp [dupLen]
  omega

theorem M1_width (t : Nat) : decimalLength (M1 t)=12*(t+1)+1 := by
  have he : 10^(Slen t+(2*(t+1)-1))=T (t+1)^7 := by
    rw [show Slen t+(2*(t+1)-1)=7*(t+1) by simp [Slen];omega,Nat.mul_comm,Nat.pow_mul]
    rfl
  unfold M1 S
  rw [←he,←dup_val,decimalLength_value _ _ (dup_bound _ _ _ (Sbound t))
    (Or.inr (dup_lead _ _ _ (by simp [Slen]) (Slead t)))]
  simp [dupLen,Slen]
  omega

theorem C_factor (s : Nat) : (T s+1)*C s=T s^6-1 := by
  let Z:=T s
  let b:=B s
  let g:=1+Z^2+Z^4
  have hz : 0<Z := Nat.pow_pos (by decide)
  have hb : b+1=Z := nineVal s
  have hb' : b=Z-1 := by omega
  have hG : geom (Z*Z) 3=g := by
    simp only [geom,g,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.mul_zero,Nat.add_zero]
    ac_rfl
  have hp := geom_power (Z*Z) 3 (Nat.mul_pos hz hz)
  rw [hG,show (Z*Z)^3=Z^6 by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl] at hp
  change (Z+1)*(b*g)=Z^6-1
  rw [←Nat.mul_assoc,hb',mul_pred_sq Z hz]
  omega

theorem plus_factor (s : Nat) : T s^7+1=(T s+1)*(1+T s*C s) := by
  let Z:=T s
  let c:=C s
  have hC : (Z+1)*c=Z^6-1 := C_factor s
  have hz : 0<Z^6 := Nat.pow_pos (Nat.pow_pos (by decide))
  have h := congrArg (fun n : Nat=>Z*n) (show (Z+1)*c+1=Z^6 by omega)
  simp only [Nat.mul_add,Nat.mul_one] at h
  have he : (Z+1)*(1+Z*c)=Z+1+Z*((Z+1)*c) := by
    simp only [Nat.mul_add,Nat.mul_one]
    ac_rfl
  change Z^7+1=(Z+1)*(1+Z*c)
  rw [he,Nat.pow_succ,Nat.mul_comm (Z^6) Z]
  omega

theorem V_ge_C (s : Nat) (H : Nat→Nat) : C s≤V s H := by
  rw [Vval]
  have h : V s H = C s+T s*value (comp (reflected H s)) s+
      T s^3*value H s := by
    rw [Vval]
    simp only [C,evalB,Nat.pow_succ,Nat.pow_zero,Nat.mul_add,Nat.add_mul,
      Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    ac_rfl
  rw [←Vval,h]
  omega

theorem C_pal (s : Nat) (hs : 0<s) : Palindrome (C s) := by
  have hv : value (pack nineD nineD s s s) (plen s s s)=C s := by
    rw [packVal]
    have h2 : 10^(s+s)=T s^2 := by rw [show s+s=2*s by omega,Nat.mul_comm,Nat.pow_mul];rfl
    have h4 : 10^(s+s+s+s)=T s^4 := by rw [show s+s+s+s=4*s by omega,Nat.mul_comm,Nat.pow_mul];rfl
    rw [h2,h4]
    simp only [C,B,Nat.mul_add,Nat.mul_one]
    ac_rfl
  have hr : value (reflected (pack nineD nineD s s s) (plen s s s)) (plen s s s)=C s := by
    rw [packRev]
    have hn : value (reflected nineD s) s=value nineD s := rfl
    rw [hn]
    rw [←packVal]
    exact hv
  unfold Palindrome
  rw [←hv,reverse10_value _ _ (packBound (by simp [nineD]) (by simp [nineD]))
    (Or.inr (packLead hs (by simp [nineD]))),hr,hv]

theorem V_gt_C (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    C s<V s H := by
  have h:=V_ge_C s H
  have hne : V s H≠C s := by
    intro he
    apply Vsafe s H hs hH
    rw [he]
    exact C_pal s hs
  omega

theorem V_lt_twoC (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    V s H<2*C s := by
  let Z:=T s
  let b:=B s
  have hb : b+1=Z := nineVal s
  have hp : 1<Z := by
    unfold Z T
    cases s with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have : 0<10^k := Nat.pow_pos (by decide)
      omega
  have h1 := comp_value (Vword s H) (5*s) (Vbound s H hH)
  have he : 10^(5*s)=Z^5 := by rw [Nat.mul_comm,Nat.pow_mul];rfl
  rw [he] at h1
  have h2 : V s H<Z^5 := by unfold V;omega
  have hb1 : Z≤2*b := by omega
  have hm:=Nat.mul_le_mul_right (Z^4) hb1
  have hh : Z^5≤2*C s := by
    change Z^5≤2*(b*(1+Z^2+Z^4))
    rw [Nat.pow_succ,Nat.mul_comm (Z^4) Z]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    have hprod : 2*(b*Z^4)=2*b*Z^4 := by ac_rfl
    rw [hprod]
    omega
  omega

theorem old_factor_absent (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    ¬(T s^6-1 ∣ M s H) := by
  intro h
  rw [←C_factor s] at h
  unfold M at h
  rw [plus_factor,Nat.mul_assoc] at h
  have hd:=Nat.dvd_of_mul_dvd_mul_left (by omega : 0<T s+1) h
  have he : C s ∣ (T s*C s)*V s H := by
    rw [show T s*C s*V s H=C s*(T s*V s H) by ac_rfl]
    exact Nat.dvd_mul_right _ _
  rw [Nat.add_mul,Nat.one_mul] at hd
  have hv := (Nat.dvd_add_iff_left he).mpr hd
  obtain ⟨k,hk⟩ := hv
  have hgt := V_gt_C s H hs hH
  have hlt := V_lt_twoC s H hs hH
  have hk2 : 2≤k := by
    by_cases hh : 2≤k
    · exact hh
    · have hk1 : k≤1 := by omega
      have hh' := Nat.mul_le_mul_left (C s) hk1
      simp only [Nat.mul_one] at hh'
      omega
  have hh' := Nat.mul_le_mul_left (C s) hk2
  rw [Nat.mul_comm (C s) 2] at hh'
  omega

theorem disjoint_plus_crossing (t : Nat) (H J : Nat→Nat)
    (hH : ∀ i,i<t+2→H i≤9) (hJ : ∀ i,i<t+2→J i≤9) :
    step (step (M (t+2) H))=step (step (N0 (t+2) J)) ∧
      ¬Palindrome (M (t+2) H) ∧ ¬Palindrome (step (M (t+2) H)) ∧
      ¬Palindrome (step (step (M (t+2) H))) ∧
      ¬(T (t+2)^6-1 ∣ M (t+2) H) := by
  have hm:=M_clock (t+1) H hH
  have hm2:=M1_clock (t+1)
  have hf:=first_clock (t+1) J hJ
  have hg:=second_clock (t+1)
  refine ⟨?_,M_safe _ _ (by omega) hH,?_,?_,old_factor_absent _ _ (by omega) hH⟩
  · rw [hm,hm2,hf,hg]
  · rw [hm]; exact M1_safe _
  · rw [hm,hm2]; exact N2_safe t

#print axioms M_clock
#print axioms M1_clock
#print axioms M_safe
#print axioms M1_safe
#print axioms M_width
#print axioms M1_width
#print axioms old_factor_absent
#print axioms disjoint_plus_crossing
end Fusion196.PlusRankCrossing.DuplicateSource
