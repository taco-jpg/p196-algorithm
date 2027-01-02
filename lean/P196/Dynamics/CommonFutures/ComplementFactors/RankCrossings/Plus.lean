import P196.Dynamics.CommonFutures.ComplementFactors.Pal5Ancestor

/-! A safe original first-overlap crossing from a minus rank 6s to a
coexisting plus rank 7s. All clocks here are literal; no iteration of
the rank change is claimed. -/
namespace Fusion196.PlusRankCrossing
open Lychrel196 DecimalDigits Fusion196.AdjacentBlockAlias
open Fusion196.Pal5ComplementAncestor (comp comp_value refl_comp_value refl_twice_value tile_factor pal_pad_step mul_pred_sq geom geom_power)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def evalB (T : Nat) : List Nat → Nat
 | [] => 0
 | x::xs => x+T*evalB T xs

def tape (s : Nat) : List (Nat → Nat) → Nat → Nat
 | [] => zeroD
 | x::xs => cat x s (tape s xs)

theorem eval_append (T : Nat) (a b : List Nat) :
    evalB T (a++b)=evalB T a+T^a.length*evalB T b := by
  induction a with
  | nil => simp [evalB]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, evalB, ih, Nat.mul_add, Nat.pow_succ]
    ac_rfl

theorem tape_value (s : Nat) (a : List (Nat → Nat)) :
    value (tape s a) (a.length*s)=evalB (10^s) (a.map (fun x => value x s)) := by
  induction a with
  | nil => simp [value,evalB]
  | cons x xs ih =>
    rw [show (x::xs).length*s=s+xs.length*s by simp only [List.length_cons,Nat.succ_mul]; omega]
    simp only [tape,valCat,ih,List.map_cons,evalB]

theorem tape_reverse (s : Nat) (a : List (Nat → Nat)) :
    value (reflected (tape s a) (a.length*s)) (a.length*s)=
      evalB (10^s) (a.reverse.map (fun x => value (reflected x s) s)) := by
  induction a with
  | nil => simp [value,evalB]
  | cons x xs ih =>
    have he : (x::xs).length*s=s+xs.length*s := by simp only [List.length_cons,Nat.succ_mul]; omega
    have hp : 10^(xs.length*s)=(10^s)^xs.length := by rw [Nat.mul_comm,Nat.pow_mul]
    rw [he]
    simp [tape,revValCat,ih,List.reverse_cons,eval_append,evalB,hp]

theorem tape_bound (s : Nat) (a : List (Nat → Nat))
    (h : ∀ x ∈ a, ∀ i,i<s→x i≤9) :
    ∀ i,i<a.length*s→tape s a i≤9 := by
  induction a with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    rw [show (x::xs).length*s=s+xs.length*s by simp only [List.length_cons,Nat.succ_mul]; omega]
    exact catBound (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem tape_lead (s : Nat) (a : List (Nat → Nat)) (x : Nat→Nat)
    (hs : 0<s) (hx : 0<x (s-1)) :
    0<tape s (a++[x]) ((a++[x]).length*s-1) := by
  induction a with
  | nil =>
    have hi : s-1<s := by omega
    simp [tape,cat,hi,hx]
  | cons y ys ih =>
    have he : (y::(ys++[x])).length*s=s+(ys++[x]).length*s := by
      simp only [List.length_cons,Nat.succ_mul]; omega
    have hp : 0<(ys++[x]).length*s := Nat.mul_pos (by simp) hs
    rw [show (y::ys)++[x]=y::(ys++[x]) by rfl,he]
    exact catLead hp ih

theorem eval_zip (T : Nat) (a b : List Nat) (h : a.length=b.length) :
    evalB T (List.zipWith (·+·) a b)=evalB T a+evalB T b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [evalB]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have hh : xs.length=ys.length := by simpa using h
      simp only [List.zipWith,evalB,ih ys hh,Nat.mul_add]
      ac_rfl

theorem eval_scale (T c : Nat) (a : List Nat) :
    evalB T (a.map (fun x=>c*x))=c*evalB T a := by
  induction a with
  | nil => simp [evalB]
  | cons x xs ih => simp only [List.map_cons,evalB,ih,Nat.mul_add]; ac_rfl

inductive Rel (T : Nat) : Nat → Nat → List Nat → List Nat → Prop where
 | nil (c : Nat) : Rel T c c [] []
 | cons {cl cr dl dr x y : Nat} {xs ys : List Nat} :
     x+cl+T*dr=y+cr+T*dl →
     Rel T dl dr xs ys → Rel T cl cr (x::xs) (y::ys)

theorem rel_eval {T cl cr : Nat} {a b : List Nat} (h : Rel T cl cr a b) :
    evalB T a+cl=evalB T b+cr := by
  induction h with
  | nil c => simp [evalB]
  | @cons cl cr dl dr x y xs ys he hr ih =>
    have hm := congrArg (fun z : Nat=>T*z) ih
    simp only [Nat.mul_add] at hm
    simp only [evalB]
    omega

def T (s : Nat) := 10^s
def B (s : Nat) := value nineD s
def Lword (_t : Nat) : Nat→Nat := cat (blk 8) 1 nineD

theorem one_val (s : Nat) (hs : 0<s) : value (blk 1) s=1 := by
  cases s with
  | zero => omega
  | succ t =>
    induction t with
    | zero => decide
    | succ t ih =>
      have hp : 1<10^(t+1) := by
        rw [Nat.pow_succ]
        have : 0<10^t := Nat.pow_pos (by decide)
        omega
      have hz : blk 1 (t+1)=0 := by simp [blk,Nat.div_eq_of_lt hp]
      rw [value,ih (by omega),hz]
      simp
theorem one_rev (t : Nat) : value (reflected (blk 1) (t+1)) (t+1)=10^t := by
  have hv : value (reflected (cat (blk 1) 1 zeroD) (1+t)) (1+t)=10^t := by
    have h : value (reflected (blk 1) 1) 1=1 := by decide
    simp [revValCat,zeroRev,h]
  rw [show t+1=1+t by omega]
  rw [← hv]
  apply value_congr
  intro i hi
  unfold reflected cat
  by_cases hh : 1+t-1-i<1
  · simp [hh]
  · have hp : 1<10^(1+t-1-i) := by
      have he : 1+t-1-i=(1+t-1-i-1)+1 := by omega
      rw [he,Nat.pow_succ]
      have : 0<10^(1+t-1-i-1) := Nat.pow_pos (by decide)
      omega
    simp [hh,zeroD,blk,Nat.div_eq_of_lt hp]

theorem L_val (t : Nat) : value (Lword t) (t+1)+2=T (t+1) := by
  have h8 : value (blk 8) 1=8 := by decide
  have hn := nineVal t
  rw [show t+1=1+t by omega,show T (1+t)=10*10^t by simp [T,Nat.pow_add]]
  simp only [Lword,valCat,h8]
  omega
theorem L_rev (t : Nat) : value (reflected (Lword t) (t+1)) (t+1)+1=9*10^t := by
  have h8 : value (reflected (blk 8) 1) 1=8 := by decide
  have hn := nineRev t
  rw [show t+1=1+t by omega]
  simp only [Lword,revValCat,h8]
  omega

def N0blocks (s : Nat) (H : Nat→Nat) : List (Nat→Nat) :=
 [nineD,comp (reflected H s),nineD,zeroD,comp H,zeroD,zeroD,
  reflected H s,zeroD,nineD,H,nineD]
def N0word (s : Nat) (H : Nat→Nat) := tape s (N0blocks s H)
def N0 (s : Nat) (H : Nat→Nat) := value (N0word s H) (12*s)
def N1blocks (t : Nat) : List (Nat→Nat) :=
 [Lword t,zeroD,nineD,blk 1,nineD,zeroD,zeroD,nineD,zeroD,Lword t,zeroD,nineD]
def N1word (t : Nat) := cat (tape (t+1) (N1blocks t)) (12*(t+1)) (blk 1)
def N1 (t : Nat) := value (N1word t) (12*(t+1)+1)

theorem N0bound (s : Nat) (H : Nat→Nat) (hH : ∀ i,i<s→H i≤9) :
    ∀ i,i<12*s→N0word s H i≤9 := by
  change ∀ i,i<(N0blocks s H).length*s→tape s (N0blocks s H) i≤9
  apply tape_bound
  intro x hx i hi
  simp only [N0blocks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst x
  all_goals first | exact hH _ hi | (unfold reflected; exact hH _ (by omega)) | (unfold comp; omega) | exact (show (9:Nat)≤9 by decide) | exact (show (0:Nat)≤9 by decide)

theorem N0lead (s : Nat) (H : Nat→Nat) (hs : 0<s) :
    0<N0word s H (12*s-1) := by
  exact tape_lead s [nineD,comp (reflected H s),nineD,zeroD,comp H,zeroD,zeroD,
    reflected H s,zeroD,nineD,H] nineD hs (by simp [nineD])

theorem N1bound (t : Nat) : ∀ i,i<12*(t+1)+1→N1word t i≤9 := by
  apply catBound _ (blkBound _ _)
  change ∀ i,i<(N1blocks t).length*(t+1)→tape (t+1) (N1blocks t) i≤9
  apply tape_bound
  intro x hx i hi
  simp only [N1blocks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst x
  all_goals first | exact blkBound _ _ _ hi | (simp [nineD,zeroD]; done) |
    (rw [show t+1=1+t by omega] at hi; exact catBound (blkBound _ _) (by simp [nineD]) i hi)

theorem N1lead (t : Nat) : 0<N1word t (12*(t+1)+1-1) :=
  catLead (by decide) (by decide)

theorem N0_image_raw (s : Nat) (H : Nat→Nat) (hs : 0<s)
    (hH : ∀ i,i<s→H i≤9) :
    step (N0 s H)=evalB (T s)
      [2*B s,B s,2*B s,0,B s,0,0,B s,0,2*B s,B s,2*B s] := by
  have hc := comp_value H s hH
  have hcr := refl_comp_value H s hH
  have hc' := comp_value (reflected H s) s (fun i hi=>hH _ (by omega))
  have hcr' := refl_comp_value (reflected H s) s (fun i hi=>hH _ (by omega))
  rw [refl_twice_value] at hcr'
  have hn := nineVal s
  have a : value (comp H) s+value H s=B s := by simp [B]; omega
  have b : value (reflected (comp H) s) s+value (reflected H s) s=B s := by simp [B]; omega
  have c : value (comp (reflected H s)) s+value (reflected H s) s=B s := by simp [B]; omega
  have d : value (reflected (comp (reflected H s)) s) s+value H s=B s := by simp [B]; omega
  have hr : value (reflected nineD s) s=B s := rfl
  unfold step N0
  rw [reverse10_value _ _ (N0bound s H hH) (Or.inr (N0lead s H hs))]
  change value (tape s (N0blocks s H)) ((N0blocks s H).length*s)+
    value (reflected (tape s (N0blocks s H)) ((N0blocks s H).length*s)) ((N0blocks s H).length*s)=_
  rw [tape_value,tape_reverse,←eval_zip _ _ _ (by simp [N0blocks])]
  have b' : value (reflected H s) s+value (reflected (comp H) s) s=B s := by omega
  have d' : value H s+value (reflected (comp (reflected H s)) s) s=B s := by omega
  simp only [N0blocks,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.map_cons,List.map_nil,List.map_append,List.zipWith,zeroVal,zeroRev,hr,refl_twice_value,
    a,b',c,d',Nat.two_mul,Nat.add_comm 0,Nat.add_zero,Nat.zero_add]
  rfl

theorem N1val (t : Nat) :
    N1 t=evalB (T (t+1))
      [value (Lword t) (t+1),0,B (t+1),1,B (t+1),0,0,B (t+1),0,
        value (Lword t) (t+1),0,B (t+1),1] := by
  unfold N1 N1word
  rw [valCat]
  change value (tape (t+1) (N1blocks t)) ((N1blocks t).length*(t+1))+
      10^(12*(t+1))*value (blk 1) 1=_
  rw [tape_value,show 10^(12*(t+1))=T (t+1)^12 by rw [Nat.mul_comm,Nat.pow_mul]; rfl]
  have h1 : value (blk 1) 1=1 := by decide
  rw [h1]
  have h1' : value (blk 1) (t+1)=1 := one_val _ (by omega)
  simp only [N1blocks,List.map_cons,List.map_nil,zeroVal,h1',Nat.mul_one]
  let a : List Nat := [value (Lword t) (t+1),0,B (t+1),1,B (t+1),0,0,B (t+1),0,
    value (Lword t) (t+1),0,B (t+1)]
  have he := eval_append (T (t+1)) a [1]
  change evalB (T (t+1)) (a++[1])=evalB (T (t+1)) a+T (t+1)^12*1 at he
  rw [Nat.mul_one] at he
  exact he.symm

theorem raw_normal (t : Nat) :
    evalB (T (t+1))
      [2*B (t+1),B (t+1),2*B (t+1),0,B (t+1),0,0,B (t+1),0,2*B (t+1),B (t+1),2*B (t+1)]=N1 t := by
  rw [N1val]
  let Z:=T (t+1)
  let b:=B (t+1)
  let l:=value (Lword t) (t+1)
  have hb : b+1=Z := nineVal (t+1)
  have hl : l+2=Z := L_val t
  have h : Rel Z 0 0 [2*b,b,2*b,0,b,0,0,b,0,2*b,b,2*b,0]
      [l,0,b,1,b,0,0,b,0,l,0,b,1] := by
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0) <;> omega
  have he := rel_eval h
  simp only [Nat.add_zero] at he
  -- A final padded zero does not contribute to the value.
  simpa [Z,b,l,evalB] using he

theorem first_clock (t : Nat) (H : Nat→Nat) (hH : ∀ i,i<t+1→H i≤9) :
    step (N0 (t+1) H)=N1 t :=
  (N0_image_raw (t+1) H (by omega) hH).trans (raw_normal t)

def P (s : Nat) := B s*(1+T s^2+T s^4)*(1+T s^7)
def N2 (s : Nat) := 11*P s

theorem N1rev (t : Nat) :
    reverse10 (N1 t)=1+10*evalB (T (t+1))
      [B (t+1),0,value (reflected (Lword t) (t+1)) (t+1),0,B (t+1),0,0,B (t+1),
        10^t,B (t+1),0,value (reflected (Lword t) (t+1)) (t+1)] := by
  unfold N1
  rw [reverse10_value _ _ (N1bound t) (Or.inr (N1lead t))]
  unfold N1word
  rw [revValCat]
  have h1 : value (reflected (blk 1) 1) 1=1 := by decide
  rw [h1]
  change 1+10*value (reflected (tape (t+1) (N1blocks t)) ((N1blocks t).length*(t+1)))
    ((N1blocks t).length*(t+1))=_
  rw [tape_reverse]
  have hn : value (reflected nineD (t+1)) (t+1)=B (t+1) := rfl
  simp [N1blocks,zeroRev,one_rev,hn,T]

theorem second_clock (t : Nat) : step (N1 t)=N2 (t+1) := by
  let Z:=T (t+1)
  let b:=B (t+1)
  let l:=value (Lword t) (t+1)
  let lr:=value (reflected (Lword t) (t+1)) (t+1)
  let q:=10^t
  have hb : b+1=Z := nineVal (t+1)
  have hl : l+2=Z := L_val t
  have hr : lr+1=9*q := L_rev t
  have hZ : Z=10*q := by simp [Z,q,T,Nat.pow_succ,Nat.mul_comm]
  have h : Rel Z 0 0 [l+10*b+1,0,b+10*lr,1,11*b,0,0,11*b,10*q,l+10*b,0,b+10*lr,1]
      [11*b,0,11*b,0,11*b,0,0,11*b,0,11*b,0,11*b,0] := by
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=1) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=1) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0) <;> omega
  have he:=rel_eval h
  simp only [Nat.add_zero] at he
  unfold step
  rw [N1rev,N1val]
  change evalB Z [l,0,b,1,b,0,0,b,0,l,0,b,1]+
    (1+10*evalB Z [b,0,lr,0,b,0,0,b,q,b,0,lr])=_
  have hh : 1+10*evalB Z [b,0,lr,0,b,0,0,b,q,b,0,lr] =
      evalB Z [1+10*b,0,10*lr,0,10*b,0,0,10*b,10*q,10*b,0,10*lr,0] := by
    rw [←eval_scale]
    simp only [List.map_cons,List.map_nil,Nat.mul_zero]
    simp only [evalB,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    omega
  calc
    _ = evalB Z [l+10*b+1,0,b+10*lr,1,11*b,0,0,11*b,10*q,l+10*b,0,b+10*lr,1] := by
      rw [hh,←eval_zip _ _ _ (by rfl)]
      simp only [List.zipWith,Nat.zero_add,Nat.add_zero,show b+10*b=11*b by omega]
      rw [show l+(1+10*b)=l+10*b+1 by omega]
    _ = _ := by
      rw [he]
      change evalB Z [11*b,0,11*b,0,11*b,0,0,11*b,0,11*b,0,11*b,0]=
        11*(b*(1+Z^2+Z^4)*(1+Z^7))
      simp only [evalB,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add]
      ac_rfl

theorem tape_index (s : Nat) (a : List (Nat→Nat)) (j i : Nat)
    (hj : j<a.length) (hi : i<s) :
    tape s a (j*s+i)=(a[j]'hj) i := by
  induction a generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [tape,cat,hi]
    | succ j =>
      have h' : j<xs.length := by simpa using hj
      have he : (j+1)*s+i=s+(j*s+i) := by rw [Nat.add_mul,Nat.one_mul]; omega
      rw [he]
      simp only [tape,cat,show ¬s+(j*s+i)<s by omega,if_false,show s+(j*s+i)-s=j*s+i by omega]
      exact ih j h'

theorem N0_safe (s : Nat) (H : Nat→Nat) (hs : 0<s)
    (hH : ∀ i,i<s→H i≤9) : ¬Palindrome (N0 s H) := by
  intro hp
  have h := (palindrome_value_iff (N0word s H) (12*s)
    (N0bound s H hH) (Or.inr (N0lead s H hs))).mp hp s (by omega)
  have h0 : N0word s H s=9-H (s-1) := by
    simp [N0word,N0blocks,tape,cat,comp,reflected,show ¬s<s by omega,hs]
  have h1 : N0word s H (12*s-1-s)=H (s-1) := by
    rw [show 12*s-1-s=10*s+(s-1) by omega]
    unfold N0word
    rw [tape_index s (N0blocks s H) 10 (s-1) (by simp [N0blocks]) (by omega)]
    rfl
  rw [h0,h1] at h
  have hh:=hH (s-1) (by omega)
  omega

theorem N1_safe (t : Nat) : ¬Palindrome (N1 t) := by
  intro hp
  have h := (palindrome_value_iff (N1word t) (12*(t+1)+1)
    (N1bound t) (Or.inr (N1lead t))).mp hp 0 (by omega)
  have h0 : N1word t 0=8 := by simp [N1word,N1blocks,tape,cat,Lword,blk]
  have h1 : N1word t (12*(t+1)+1-1-0)=1 := by simp [N1word,cat,blk]
  rw [h0,h1] at h
  omega


theorem tape_comp (s : Nat) (a : List (Nat→Nat)) (i : Nat) (hi : i<a.length*s) :
    tape s (a.map comp) i=comp (tape s a) i := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have he : (x::xs).length*s=s+xs.length*s := by simp only [List.length_cons,Nat.succ_mul]; omega
    rw [he] at hi
    by_cases h : i<s
    · simp [tape,cat,comp,h]
    · simp only [List.map_cons,tape,cat,h,if_false]
      rw [ih (i-s) (by omega)]
      simp [comp,cat,h]

def Ablocks (s : Nat) (H : Nat→Nat) : List (Nat→Nat) :=
  [zeroD,reflected H s,zeroD,nineD,H,nineD]
def A (s : Nat) (H : Nat→Nat) := value (tape s (Ablocks s H)) (6*s)

theorem A_bound (s : Nat) (H : Nat→Nat) (hH : ∀ i,i<s→H i≤9) :
    ∀ i,i<6*s→tape s (Ablocks s H) i≤9 := by
  change ∀ i,i<(Ablocks s H).length*s→tape s (Ablocks s H) i≤9
  apply tape_bound
  intro x hx i hi
  simp only [Ablocks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h
  all_goals subst x
  all_goals first | exact hH _ hi | (unfold reflected; exact hH _ (by omega)) | simp [nineD,zeroD]

theorem N0_factor (s : Nat) (H : Nat→Nat) (hH : ∀ i,i<s→H i≤9) :
    N0 s H=(T s^6-1)*(A s H+1) := by
  let a := Ablocks s H
  have ha : a.length=6 := rfl
  have he : N0blocks s H=(a.map comp)++a := rfl
  have hc : value (tape s (a.map comp)) (6*s)=value (comp (tape s a)) (6*s) := by
    apply value_congr
    intro i hi
    exact tape_comp s a i (by rwa [ha])
  have hp : 10^(6*s)=T s^6 := by rw [Nat.mul_comm,Nat.pow_mul];rfl
  have hv : N0 s H=value (tape s (a.map comp)) (6*s)+T s^6*A s H := by
    unfold N0 N0word
    change value (tape s (N0blocks s H)) ((N0blocks s H).length*s)=_
    rw [he,tape_value,List.map_append,eval_append]
    rw [←tape_value,←tape_value]
    simp [a,Ablocks,A,ha,hp,T,Nat.mul_comm,Nat.pow_mul]
  have hh:=comp_value (tape s a) (6*s) (A_bound s H hH)
  rw [hv,hc]
  exact tile_factor _ _ _ (by rw [←hp]; change value (comp (tape s a)) (6*s)+value (tape s a) (6*s)+1=_; omega)

def sixWord (x : Nat→Nat) (h g k : Nat) :=
  cat (pack x x h g h) (plen h g h) (cat zeroD k (pack x x h g h))
def sixLen (h g k : Nat) := plen h g h+(k+plen h g h)

theorem six_bound (x : Nat→Nat) (h g k : Nat) (hx : ∀ i,i<h→x i≤9) :
    ∀ i,i<sixLen h g k→sixWord x h g k i≤9 :=
  catBound (packBound hx hx) (catBound (by simp [zeroD]) (packBound hx hx))

theorem six_lead (x : Nat→Nat) (h g k : Nat) (hh : 0<h) (hx : 0<x (h-1)) :
    0<sixWord x h g k (sixLen h g k-1) := by
  have hp : 0<plen h g h := by simp [plen]; omega
  exact catLead (by omega) (catLead hp (packLead hh hx))

theorem six_value (x : Nat→Nat) (h g k s : Nat)
    (e : h+g=2*s) (e' : plen h g h+k=7*s) :
    value (sixWord x h g k) (sixLen h g k)=
      value x h*(1+T s^2+T s^4)*(1+T s^7) := by
  have h2 : 10^(h+g)=T s^2 := by rw [e,Nat.mul_comm,Nat.pow_mul];rfl
  have h4 : 10^(h+g+h+g)=T s^4 := by
    have he : h+g+h+g=4*s := by omega
    rw [he,Nat.mul_comm,Nat.pow_mul];rfl
  have h7 : 10^(plen h g h+k)=T s^7 := by rw [e',Nat.mul_comm,Nat.pow_mul];rfl
  simp only [sixWord,sixLen,valCat,zeroVal,packVal,h2,h4,Nat.zero_add]
  have hp : 10^(plen h g h)*10^k=T s^7 := by rw [←Nat.pow_add,h7]
  rw [←Nat.mul_assoc _ (10^k),hp]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  ac_rfl

theorem six_reverse (x : Nat→Nat) (h g k s : Nat)
    (e : h+g=2*s) (e' : plen h g h+k=7*s) :
    value (reflected (sixWord x h g k) (sixLen h g k)) (sixLen h g k)=
      value (reflected x h) h*(1+T s^2+T s^4)*(1+T s^7) := by
  have h2 : 10^(h+g)=T s^2 := by rw [e,Nat.mul_comm,Nat.pow_mul];rfl
  have h4 : 10^(h+g+h+g)=T s^4 := by
    have he : h+g+h+g=4*s := by omega
    rw [he,Nat.mul_comm,Nat.pow_mul];rfl
  have h7 : 10^(k+plen h g h)=T s^7 := by rw [Nat.add_comm k,e',Nat.mul_comm,Nat.pow_mul];rfl
  simp only [sixWord,sixLen,revValCat,zeroRev,packRev,h2,h4,h7,Nat.mul_zero,Nat.add_zero]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  ac_rfl

def Cword (t : Nat) := cat (blk 89) 2 (cat nineD t (blk 10))
def Ch (t : Nat) := 2+(t+2)
theorem Cval (t : Nat) : value (Cword t) (Ch t)=11*B (t+2) := by
  have h89 : value (blk 89) 2=89 := by decide
  have h10 : value (blk 10) 2=10 := by decide
  have h1:=nineVal t
  have h2:=nineVal (t+2)
  rw [Nat.pow_add] at h2
  simp only [Cword,Ch,valCat,h89,h10,B] 
  omega

theorem Crev (t : Nat) : value (reflected (Cword t) (Ch t)) (Ch t)=99*B (t+2) := by
  have h98 : value (reflected (blk 89) 2) 2=98 := by decide
  have h01 : value (reflected (blk 10) 2) 2=1 := by decide
  have h1:=nineRev t
  have h2:=nineVal (t+2)
  rw [Nat.pow_add] at h2
  simp only [Cword,Ch,revValCat,h98,h01,B,Nat.pow_add]
  omega

theorem Cbound (t : Nat) : ∀ i,i<Ch t→Cword t i≤9 :=
  catBound (blkBound _ _) (catBound (by simp [nineD]) (blkBound _ _))
theorem Clead (t : Nat) : 0<Cword t (Ch t-1) :=
  catLead (by omega) (catLead (by decide) (by decide))

def N2word (t : Nat) := sixWord (Cword t) (Ch t) t (2*t+2)
def N2len (t : Nat) := sixLen (Ch t) t (2*t+2)

theorem N2val (t : Nat) : value (N2word t) (N2len t)=N2 (t+2) := by
  unfold N2word N2len
  rw [six_value _ _ _ _ (t+2) (by simp [Ch]; omega) (by simp [Ch,plen]; omega),Cval]
  unfold N2 P
  ac_rfl

theorem N2rev (t : Nat) : reverse10 (N2 (t+2))=99*P (t+2) := by
  rw [←N2val t]
  unfold N2word N2len
  rw [reverse10_value _ _ (six_bound _ _ _ _ (Cbound t))
    (Or.inr (six_lead _ _ _ _ (by simp [Ch]; omega) (Clead t)))]
  rw [six_reverse _ _ _ _ (t+2) (by simp [Ch]; omega) (by simp [Ch,plen]; omega),Crev]
  unfold P
  ac_rfl

theorem P_pos (s : Nat) (hs : 0<s) : 0<P s := by
  have h:=nineVal s
  have hp : 1<10^s := by
    cases s with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have : 0<10^k := Nat.pow_pos (by decide)
      omega
  have hb : 0<B s := by simp [B]; omega
  unfold P
  exact Nat.mul_pos (Nat.mul_pos hb (by omega)) (by omega)

theorem N2_safe (t : Nat) : ¬Palindrome (N2 (t+2)) := by
  intro h
  unfold Palindrome at h
  rw [N2rev] at h
  unfold N2 at h
  have hp:=P_pos (t+2) (by omega)
  omega

def Pword (s : Nat) := sixWord nineD s s (2*s)
def Plen (s : Nat) := sixLen s s (2*s)
theorem Pval (s : Nat) : value (Pword s) (Plen s)=P s := by
  unfold Pword Plen
  rw [six_value _ _ _ _ s (by omega) (by simp [plen]; omega)]
  rfl
theorem Prev (s : Nat) : value (reflected (Pword s) (Plen s)) (Plen s)=P s := by
  unfold Pword Plen
  rw [six_reverse _ _ _ _ s (by omega) (by simp [plen]; omega)]
  rfl

theorem pal_rep_source (s : Nat) (hs : 0<s) : step (10*P s)=N2 s := by
  have hv := pal_pad_step (Pword s) (Plen s) 1 (by simp [Plen,sixLen,plen]; omega)
    (six_bound _ _ _ _ (by simp [nineD]))
    (six_lead _ _ _ _ hs (by simp [nineD])) (by rw [Pval,Prev])
  rw [Pval] at hv
  change step (10*P s)=11*P s at hv
  exact hv

theorem rep_source_safe (s : Nat) (hs : 0<s) : ¬Palindrome (10*P s) := by
  intro h
  have he := pal_rep_source s hs
  unfold step Palindrome at *
  rw [h,N2] at he
  have hp:=P_pos s hs
  omega

open DecimalQuantitativeMass
theorem width0 (s : Nat) (H : Nat→Nat) (hs : 0<s) (hH : ∀ i,i<s→H i≤9) :
    decimalLength (N0 s H)=12*s :=
  decimalLength_value _ _ (N0bound s H hH) (Or.inr (N0lead s H hs))
theorem width1 (t : Nat) : decimalLength (N1 t)=12*(t+1)+1 :=
  decimalLength_value _ _ (N1bound t) (Or.inr (N1lead t))
theorem width2 (t : Nat) : decimalLength (N2 (t+2))=12*(t+2)+2 := by
  rw [←N2val t]
  unfold N2word N2len
  rw [decimalLength_value _ _ (six_bound _ _ _ _ (Cbound t))
    (Or.inr (six_lead _ _ _ _ (by simp [Ch]; omega) (Clead t)))]
  simp [sixLen,Ch,plen]
  omega

theorem safe_crossing (t : Nat) (H : Nat→Nat) (hH : ∀ i,i<t+2→H i≤9) :
    step (step (N0 (t+2) H))=N2 (t+2) ∧
      step (10*P (t+2))=N2 (t+2) ∧
      ¬Palindrome (N0 (t+2) H) ∧ ¬Palindrome (step (N0 (t+2) H)) ∧
      ¬Palindrome (N2 (t+2)) ∧ ¬Palindrome (10*P (t+2)) := by
  have hf := first_clock (t+1) H hH
  have hg := second_clock (t+1)
  change step (N0 (t+2) H)=N1 (t+1) at hf
  change step (N1 (t+1))=N2 (t+2) at hg
  refine ⟨?_, pal_rep_source _ (by omega),N0_safe _ _ (by omega) hH,?_,
    N2_safe t,rep_source_safe _ (by omega)⟩
  · rw [hf]; exact hg
  · rw [hf]; exact N1_safe _

theorem exact_plus_factor (s : Nat) :
    N2 s=(T s^7+1)*(11*B s*(1+T s^2+T s^4)) := by
  unfold N2 P
  ac_rfl

theorem retained_minus_factor (s : Nat) :
    N2 s=(T s^6-1)*(11*(1+T s*(B s*(1+T s^2+T s^4)))) := by
  let Z:=T s
  let b:=B s
  let g:=1+Z^2+Z^4
  let S:=b*g
  let Q:=1+Z*S
  have hz : 0<Z := Nat.pow_pos (by decide)
  have hb : b+1=Z := nineVal s
  have hb' : b=Z-1 := by omega
  have hG : geom (Z*Z) 3=g := by
    simp only [geom,g,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.mul_zero,Nat.add_zero]
    ac_rfl
  have hP := geom_power (Z*Z) 3 (Nat.mul_pos hz hz)
  rw [hG] at hP
  have hp : (Z*Z)^3=Z^6 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  rw [hp] at hP
  have hS : (Z+1)*S+1=Z^6 := by
    change (Z+1)*(b*g)+1=Z^6
    rw [←Nat.mul_assoc,hb',mul_pred_sq Z hz]
    exact hP
  have hQ : (Z+1)*Q=Z^7+1 := by
    have hm:=congrArg (fun n : Nat=>Z*n) hS
    simp only [Nat.mul_add,Nat.mul_one] at hm
    calc
      _ = Z+1+Z*((Z+1)*S) := by simp only [Q,Nat.mul_add,Nat.mul_one]; ac_rfl
      _ = _ := by rw [Nat.pow_succ,Nat.mul_comm (Z^6) Z]; omega
  change 11*(S*(1+Z^7))=(Z^6-1)*(11*Q)
  rw [Nat.add_comm 1 (Z^7),←hQ]
  have hS' : (Z+1)*S=Z^6-1 := by omega
  calc
    _ = ((Z+1)*S)*(11*Q) := by ac_rfl
    _ = _ := by rw [hS']

theorem widthRep (s : Nat) (hs : 0<s) : decimalLength (10*P s)=12*s+1 := by
  let w:=cat zeroD 1 (Pword s)
  have hv : value w (1+Plen s)=10*P s := by simp [w,valCat,zeroVal,Pval]
  have hb : ∀ i,i<1+Plen s→w i≤9 :=
    catBound (by simp [zeroD]) (six_bound _ _ _ _ (by simp [nineD]))
  have hl : 0<w (1+Plen s-1) := by
    exact catLead (by simp [Plen,sixLen,plen]; omega)
      (six_lead _ _ _ _ hs (by simp [nineD]))
  rw [←hv,decimalLength_value _ _ hb (Or.inr hl)]
  simp [Plen,sixLen,plen]
  omega

#print axioms exact_plus_factor
#print axioms retained_minus_factor
#print axioms widthRep
#print axioms first_clock
#print axioms second_clock
#print axioms N0_factor
#print axioms N2rev
#print axioms safe_crossing
#print axioms width0
#print axioms width1
#print axioms width2
end Fusion196.PlusRankCrossing
