import ReverseMaskPalRelay
namespace Fusion196.DenseSpeciesRoleSwap
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def hh (r:Nat) := 2*r+4
def len : Bool → Nat → Nat
 | false,r => 2*r+3
 | true,r => 2*r+4
def M (r:Nat) := 10^(hh r)-1

inductive Mask
 | blank : Nat → Mask
 | atom : Bool → Nat → Mask
 | wrap : Bool → Nat → Nat → Mask → Mask

def wid : Mask → Nat
 | .blank w => w
 | .atom k r => len k r
 | .wrap k r g s => 2*len k r+2*(g+6)+wid s

def val (a : Bool → Nat → Nat) : Mask → Nat
 | .blank _ => 0
 | .atom k r => a k r
 | .wrap k r g s => a k r + 10^(len k r+g+6)*val a s + 10^(len k r+2*(g+6)+wid s)*a k r

def root (r g : Nat) (s : Mask) := Mask.wrap true r g s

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

theorem val_lt (s : Mask) (t : Nat) (ht:t≤6) (a:Bool→Nat→Nat)
    (ha:∀ k r,a k r<10^(len k r+t)) : val a s <10^(wid s+t) := by
  induction s with
  | blank w => simp [val,wid,Nat.pow_pos]
  | atom k r => exact ha k r
  | wrap k r g s ih =>
    have h:=sandwich_lt (len k r+t) (g+6-t) (wid s+t) (a k r) (val a s) (ha k r) ih
    have h1:len k r+t+(g+6-t)=len k r+g+6:=by omega
    have h2:len k r+t+2*(g+6-t)+(wid s+t)=len k r+2*(g+6)+wid s:=by omega
    have h3:2*(len k r+t)+2*(g+6-t)+(wid s+t)=2*len k r+2*(g+6)+wid s+t:=by omega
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

theorem reverse_val (s : Mask) (t : Nat) (ht:t≤6) (a:Bool→Nat→Nat)
  (ha:∀ k r,a k r<10^(len k r+t)) :
  paddedReverse (wid s+t) (val a s)= val (fun k r=>paddedReverse (len k r+t) (a k r)) s := by
  induction s with
  | blank w => simp [val,wid,reverse_zero]
  | atom k r => rfl
  | wrap k r g s ih =>
    have h:=sandwich_reverse (len k r+t) (g+6-t) (wid s+t) (a k r) (val a s) (ha k r) (val_lt s t ht a ha)
    have h1:len k r+t+(g+6-t)=len k r+g+6:=by omega
    have h2:len k r+t+2*(g+6-t)+(wid s+t)=len k r+2*(g+6)+wid s:=by omega
    have h3:2*(len k r+t)+2*(g+6-t)+(wid s+t)=2*len k r+2*(g+6)+wid s+t:=by omega
    rw [h1,h2,h3,ih] at h
    simpa only [val,wid] using h

theorem val_add (s:Mask) (a b:Bool→Nat→Nat) :
  val a s + val b s = val (fun k r=>a k r+b k r) s := by
  induction s with
  | blank _ => rfl
  | atom _ => rfl
  | wrap k r g s ih =>
    simp only [val,Nat.mul_add]
    rw [←ih,Nat.mul_add]
    ac_rfl

theorem val_mul (s:Mask) (n:Nat) (a:Bool→Nat→Nat) :
  n*val a s=val (fun k r=>n*a k r) s := by
  induction s with
  | blank _ => simp [val]
  | atom _ => rfl
  | wrap k r g s ih =>
    simp only [val,Nat.mul_add,←ih]
    ac_rfl


theorem root_bounds (r g : Nat) (s : Mask) (t:Nat) (ht:t≤5)
  (a:Bool→Nat→Nat) (ha:∀ k r,a k r<10^(len k r+(t+1)))
  (hlo:10^(len true r+t-1)≤a true r) (hhi:a true r<10^(len true r+t)) :
  0<wid (root r g s)+t ∧
  10^(wid (root r g s)+t-1)≤val a (root r g s) ∧
  val a (root r g s)<10^(wid (root r g s)+t) := by
  have h1:0<wid (root r g s)+t:=by simp [root,wid,len];omega
  have hv:=val_lt s (t+1) (by omega) a ha
  have hleft:a true r<10^(len true r+g+6):=Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
  have hinner:val a s<10^(wid s+g+6):=Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  have hprefix:=join_lt (len true r+g+6) (wid s+g+6) (a true r) (val a s) hleft hinner
  have he:len true r+g+6+(wid s+g+6)=len true r+2*(g+6)+wid s:=by omega
  rw [he] at hprefix
  have hupper:=join_lt (len true r+2*(g+6)+wid s) (len true r+t)
    (a true r+10^(len true r+g+6)*val a s) (a true r) hprefix hhi
  have he2:len true r+2*(g+6)+wid s+(len true r+t)=wid (root r g s)+t:=by simp [root,wid];omega
  rw [he2] at hupper
  have hl:=Nat.mul_le_mul_left (10^(len true r+2*(g+6)+wid s)) hlo
  rw [←Nat.pow_add] at hl
  have he3:len true r+2*(g+6)+wid s+(len true r+t-1)=wid (root r g s)+t-1:=by simp [root,wid,len];omega
  rw [he3] at hl
  refine ⟨h1,?_,?_⟩
  · change 10^(wid (root r g s)+t-1)≤a true r+10^(len true r+g+6)*val a s+10^(len true r+2*(g+6)+wid s)*a true r
    omega
  · exact hupper

theorem M_pos (r:Nat) : 0<M r := by
  have hp:10000≤10^(hh r):=Nat.pow_le_pow_right (show 0<(10:Nat) from by decide) (show 4≤hh r from by unfold hh;omega)
  unfold M;omega

theorem M_lt (r p c:Nat) (hc:c≤10^p) : c*M r<10^(hh r+p) := by
  have hn:=Nat.mul_le_mul_right (M r) hc
  have hh':(10^p)*(10^(hh r)-1)+10^p=10^p*10^(hh r):=by
    have he:=congrArg (fun x:Nat =>10^p*x) (Nat.sub_add_cancel (show 1≤10^(hh r) from Nat.pow_pos (by decide)))
    simpa [Nat.mul_add] using he
  have hp:0<10^p:=Nat.pow_pos (by decide)
  unfold M at hn
  rw [Nat.pow_add,Nat.mul_comm (10^(hh r))]
  unfold M
  omega

theorem M_full_lower (r p c:Nat) (hp:0<p) (hc:10^(p-1)+1≤c)
  (hhp:p≤hh r) (hcU:c≤10^p) :
  10^(hh r+p-1)≤c*M r := by
  have hp':10^p≤10^(hh r):=Nat.pow_le_pow_right (by decide) hhp
  have hm:=Nat.mul_le_mul_right (M r) hc
  have h1:=congrArg (fun z:Nat=>z*(10^(p-1))) (Nat.sub_add_cancel (show 1≤10^(hh r) from Nat.pow_pos (by decide)))
  simp only [Nat.add_mul,Nat.one_mul] at h1
  have h2:10^(p-1)≤M r:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<10) (show p-1≤hh r-1 by omega)
    have hp2:(10:Nat)^(hh r)=10^(hh r-1)*10:=by
      calc
        (10:Nat)^(hh r)=10^((hh r-1)+1):=by congr 1
        _=10^(hh r-1)*10:=Nat.pow_succ _ _
    unfold M
    rw [hp2]
    have hp3:0<(10:Nat)^(hh r-1):=Nat.pow_pos (by decide)
    omega
  rw [show hh r+p-1=hh r+(p-1) by omega,Nat.pow_add]
  unfold M at hm h2 ⊢
  rw [Nat.add_mul,Nat.one_mul] at hm
  rw [Nat.mul_comm (10^(p-1))] at hm
  omega

theorem padded_factor (r p c:Nat) (hp:p≤hh r) (hc:0<c) (hU:c≤10^p) :
    paddedReverse (hh r+p) (c*M r) =
      (10^p-paddedReverse p (c-1))*M r := by
  let H:=10^(hh r)
  let Q:=10^p
  let W:=paddedReverse p (c-1)
  have hH:0<H:=Nat.pow_pos (by decide)
  have hQ:0<Q:=Nat.pow_pos (by decide)
  have hW:W<Q:=paddedReverse_lt _ _
  have hUH:c≤H:=Nat.le_trans hU (Nat.pow_le_pow_right (by decide) hp)
  have hlow:H-c<H:=by omega
  have hhi:c-1<10^p:=by omega
  have he:hh r=p+(hh r-p):=by omega
  have hHmul:Q*10^(hh r-p)=H:=by unfold Q H;rw [←Nat.pow_add,←he]
  have h1 := congrArg (fun t=>H*t) (Nat.sub_add_cancel (show 1≤c by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2 := congrArg (fun t=>t*c) (Nat.sub_add_cancel (show 1≤H by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  have hn:c*M r=H-c+H*(c-1):=by unfold M;change c*(H-1)=_;rw [Nat.mul_comm c];omega
  have hc1:=reverse_complement (hh r) (c-1) (by change c-1<H;omega)
  change paddedReverse (hh r) (H-1-(c-1))+paddedReverse (hh r) (c-1)+1=H at hc1
  rw [show H-1-(c-1)=H-c by omega] at hc1
  have hh0:=reverse_high_zeros p (hh r-p) (c-1) hhi
  rw [←he] at hh0
  rw [hh0] at hc1
  change paddedReverse (hh r) (H-c)+10^(hh r-p)*W+1=H at hc1
  have hz:=congrArg (fun t=>Q*t) hc1
  simp only [Nat.mul_add,Nat.mul_one] at hz
  rw [←Nat.mul_assoc Q (10^(hh r-p)) W,hHmul] at hz
  have h4 := congrArg (fun t=>H*t) (Nat.sub_add_cancel (show W≤Q by omega))
  simp only [Nat.mul_add] at h4
  have h5 := congrArg (fun t=>t*(Q-W)) (Nat.sub_add_cancel (show 1≤H by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h5
  rw [hn,reverse_blocks (hh r) p _ _ hlow hhi]
  change W+Q*paddedReverse (hh r) (H-c)=(Q-W)*(H-1)
  rw [Nat.mul_comm (Q-W)]
  rw [Nat.mul_comm Q H] at hz
  omega

def coef (a b:Nat) : Bool→Nat→Nat := fun k r=>(if k then a else b)*M r
def phi (p c:Nat):Nat := 10^p-paddedReverse p (c-1)
def coeff_rev (t a b:Nat) : Bool→Nat→Nat :=
  fun k r => (if k then phi t a else phi (t-1) b)*M r

theorem coeff_bound (t a b : Nat) (ht:0<t) (ha:a≤10^t) (hb:b≤10^(t-1)) :
  ∀k r,coef a b k r <10^(len k r+t) := by
  intro k r;cases k
  · have h:=M_lt r (t-1) b hb
    have he:hh r+(t-1)=len false r+t:=by simp [hh,len];omega
    simpa [coef,he] using h
  · have h:=M_lt r t a ha
    simpa [coef,len,hh] using h

theorem coeff_reverse (s:Mask) (t a b:Nat) (ht:0<t) (ht5:t≤5)
  (ha:0<a) (hb:0<b) (haU:a≤10^t) (hbU:b≤10^(t-1)) (hp:t≤4) :
  paddedReverse (wid s+t) (val (coef a b) s) =
  val (coeff_rev t a b) s := by
  rw [reverse_val s t (by omega) _ (coeff_bound t a b ht haU hbU)]
  have he:(fun k r=>paddedReverse (len k r+t) (coef a b k r))=coeff_rev t a b:=by
    funext k r
    cases k
    · have h:=padded_factor r (t-1) b (by unfold hh;omega) hb hbU
      have hd:hh r+(t-1)=len false r+t:=by simp [hh,len];omega
      simpa [coef,coeff_rev,phi,hd] using h
    · have h:=padded_factor r t a (by unfold hh;omega) ha haU
      simpa [coef,coeff_rev,phi,len,hh] using h
  rw [he]


open Fusion196.ReverseMaskPalRelay (shrink_full reverse_pad_mul10 reverse_actual_mul10)

theorem val_ext (s:Mask) (a b:Bool→Nat→Nat) (h:∀k r,a k r=b k r) :val a s=val b s:=by
  rw [show a=b from funext (fun k=>funext (h k))]

theorem coef_add (s:Mask) (a b c d:Nat) :
 val (coef a b) s+val (coef c d) s=val (coef (a+c) (b+d)) s := by
 rw [val_add]
 apply val_ext
 intro k r;cases k<;>simp [coef,Nat.add_mul]

theorem coef_mul (s:Mask) (n a b:Nat) :
 n*val (coef a b) s=val (coef (n*a) (n*b)) s:=by
 rw [val_mul]
 apply val_ext
 intro k r;cases k<;>simp [coef,Nat.mul_assoc]

theorem coef_rev' (s:Mask) (t a b:Nat) (ht:0<t) (ht4:t≤4)
 (ha:0<a) (hb:0<b) (haU:a≤10^t) (hbU:b≤10^(t-1)) :
 paddedReverse (wid s+t) (val (coef a b) s)=
 val (coef (phi t a) (phi (t-1) b)) s:=by
 rw [coeff_reverse s t a b ht (by omega) ha hb haU hbU ht4]
 apply val_ext
 intro k r;cases k<;>rfl

theorem coef_root_full (r g:Nat) (s:Mask) (t a b:Nat)
 (ht:0<t) (ht4:t≤4) (ha:10^(t-1)+1≤a) (haU:a≤10^t) (hbU:b≤10^t) :
 let w:=wid (root r g s)+t
 let n:=val (coef a b) (root r g s)
 0<w ∧ 10^(w-1)≤n ∧ n<10^w:=by
 dsimp
 apply root_bounds r g s t (by omega) (coef a b)
 · apply coeff_bound (t+1) a b (by omega)
   · exact Nat.le_trans haU (Nat.pow_le_pow_right (by decide) (by omega))
   · simpa using hbU
 · have hh':=M_full_lower r t a ht ha (by unfold hh;omega) haU
   simpa [coef,len,hh] using hh'
 · have hh':=M_lt r t a haU
   simpa [coef,len,hh] using hh'

theorem pad_extra (w n:Nat) (hw:0<w) (hl:10^(w-1)≤n) (hu:n<10^w) :
 paddedReverse (w+1) n=10*reverse10 n :=by
 rw [reverse_high_zeros w 1 n hu,reverse_canonical w n hw hl hu]

inductive D | d2 | d3 | d5 | d7 | d8 | d9

def d : D→Nat
 | .d2=>2 | .d3=>3 | .d5=>5 | .d7=>7 | .d8=>8 | .d9=>9
def dp : D→Nat
 | .d2=>36 | .d3=>32 | .d5=>121 | .d7=>187 | .d8=>165 | .d9=>143
def p : D→Nat
 | .d2=>2 | .d3=>2 | _=>3

def n0 (x:D) (s:Mask):=val (coef (10*d x) (d x)) s
def n1 (x:D) (s:Mask):=val (coef (9*d x+11) 11) s
def zz (x:D) (s:Mask):=val (coef (10*(18*d x+11)) 209) s
def nn (x:D) (s:Mask):=val (coef (dp x) (dp x)) s

theorem full0 (x:D) (r g:Nat) (s:Mask) :
 let w:=wid (root r g s)+2
 0<w ∧ 10^(w-1)≤n0 x (root r g s) ∧ n0 x (root r g s)<10^w :=by
 apply coef_root_full r g s 2 (10*d x) (d x) (by decide) (by decide)
 all_goals cases x<;>decide

theorem full1 (x:D) (r g:Nat) (s:Mask) :
 let w:=wid (root r g s)+2
 0<w ∧ 10^(w-1)≤n1 x (root r g s) ∧ n1 x (root r g s)<10^w :=by
 apply coef_root_full r g s 2 (9*d x+11) 11 (by decide) (by decide)
 all_goals cases x<;>decide

theorem fullz (x:D) (r g:Nat) (s:Mask) :
 let w:=wid (root r g s)+p x+1
 0<w ∧ 10^(w-1)≤zz x (root r g s) ∧ zz x (root r g s)<10^w :=by
 have he:wid (root r g s)+p x+1=wid (root r g s)+(p x+1):=by omega
 dsimp;rw [he]
 apply coef_root_full r g s (p x+1) (10*(18*d x+11)) 209
 all_goals cases x<;>decide

theorem fullnew (x:D) (r g:Nat) (s:Mask) :
 let w:=wid (root r g s)+p x
 0<w ∧ 10^(w-1)≤nn x (root r g s) ∧ nn x (root r g s)<10^w :=by
 apply coef_root_full r g s (p x) (dp x) (dp x)
 all_goals cases x<;>decide

theorem first (x:D) (r g:Nat) (s:Mask) :
 step (n0 x (root r g s))=n1 x (root r g s) :=by
 have h:=full0 x r g s
 dsimp at h
 rw [step,reverse_canonical _ _ h.1 h.2.1 h.2.2]
 simp only [n0,n1]
 rw [coef_rev' _ 2 _ _ (by decide) (by decide) (by cases x<;>decide) (by cases x<;>decide)
    (by cases x<;>decide) (by cases x<;>decide),coef_add]
 apply val_ext
 intro k r1
 cases k <;> simp only [coef, Bool.false_eq_true, if_false, if_true] <;> congr 1 <;> cases x <;> decide +kernel

theorem second (x:D) (r g:Nat) (s:Mask) :
 10*step (n1 x (root r g s))=zz x (root r g s) :=by
 have h:=full1 x r g s
 dsimp at h
 have hr:=pad_extra _ _ h.1 h.2.1 h.2.2
 rw [step,Nat.mul_add,←hr]
 rw [show wid (root r g s)+2+1=wid (root r g s)+3 by omega]
 simp only [n1,zz]
 rw [coef_rev' _ 3 _ _ (by decide) (by decide) (by cases x<;>decide) (by decide)
    (by cases x<;>decide) (by decide),coef_mul,coef_add]
 apply val_ext
 intro k r1
 cases k <;> simp only [coef, Bool.false_eq_true, if_false, if_true] <;> congr 1 <;> cases x <;> decide +kernel

theorem full2 (x:D) (r g:Nat) (s:Mask) :
 let w:=wid (root r g s)+p x
 let n:=step (n1 x (root r g s))
 0<w ∧ 10^(w-1)≤n ∧ n<10^w :=by
 dsimp
 have h:=fullz x r g s
 dsimp at h
 rw [←second x r g s] at h
 have hw:0<wid (root r g s)+p x:=by
   have hp:0<p x:=by cases x<;>decide
   omega
 exact ⟨hw,shrink_full _ _ hw h.2.1 h.2.2⟩

def fa (x:D):Nat := if p x=2 then 1 else 10

theorem third_scale (x:D) (r g:Nat) (s:Mask) :
 10*step (step (n1 x (root r g s)))=
 val (coef (10*(18*d x+11)+fa x*phi 4 (10*(18*d x+11))) (209+fa x*phi 3 209)) (root r g s) :=by
 have h:=full2 x r g s
 dsimp at h
 have hh:fa x*paddedReverse (wid (root r g s)+4) (zz x (root r g s))=
    10*reverse10 (step (n1 x (root r g s))) :=by
   by_cases hp:p x=2
   · have hr:=reverse_pad_mul10 _ _ h.1 h.2.1 h.2.2
     rw [←second x r g s,show wid (root r g s)+4=wid (root r g s)+p x+2 by omega,hr]
     simp [fa,hp]
   · have hp3:p x=3:=by cases x<;>simp [p] at hp ⊢
     have hz:=fullz x r g s
     dsimp at hz
     rw [hp3,show wid (root r g s)+3+1=wid (root r g s)+4 by omega] at hz
     rw [←reverse_canonical _ _ hz.1 hz.2.1 hz.2.2,←second x r g s,
       reverse_actual_mul10 _ _ h.1 h.2.1 h.2.2]
     simp [fa,hp]
 rw [step,Nat.mul_add,second x r g s,←hh]
 simp only [zz]
 rw [coef_rev' _ 4 _ _ (by decide) (by decide) (by cases x<;>decide) (by decide)
    (by cases x<;>decide) (by decide),coef_mul,coef_add]

theorem new_scale (x:D) (r g:Nat) (s:Mask) :
 10*step (nn x (root r g s))=
 val (coef (10*dp x+phi (p x+1) (dp x)) (10*dp x+phi (p x) (dp x))) (root r g s) :=by
 have h:=fullnew x r g s
 dsimp at h
 have hr:=pad_extra _ _ h.1 h.2.1 h.2.2
 rw [step,Nat.mul_add,←hr,show wid (root r g s)+p x+1=wid (root r g s)+(p x+1) by omega]
 simp only [nn]
 rw [coef_rev' _ (p x+1) _ _ (by omega) (by cases x<;>decide)
    (by cases x<;>decide) (by cases x<;>decide)
    (by cases x<;>decide) (by cases x<;>decide),coef_mul,coef_add,
    show p x+1-1=p x by omega]

theorem actual_swap (x:D) (r g:Nat) (s:Mask) :
 step (step (step (n0 x (root r g s))))=step (nn x (root r g s)) :=by
 rw [first x r g s]
 apply Nat.eq_of_mul_eq_mul_left (show 0<(10:Nat) by decide)
 rw [third_scale x r g s,new_scale x r g s]
 apply val_ext
 intro k r1
 cases k <;> simp only [coef, Bool.false_eq_true, if_false, if_true] <;> congr 1 <;> cases x <;> decide +kernel

#print axioms actual_swap
#print axioms full0
#print axioms full1
#print axioms full2
#print axioms fullnew

theorem root_mod (r g:Nat) (s:Mask) (a:Bool→Nat→Nat) :
 val a (root r g s)%10000=a true r%10000 :=by
 simp only [root,val]
 rw [show len true r+g+6=4+(len true r+g+6-4) by omega,
  show len true r+2*(g+6)+wid s=4+(len true r+2*(g+6)+wid s-4) by omega]
 simp [Nat.pow_add,Nat.add_mod,Nat.mul_mod]

theorem M_mod (r:Nat) : M r%10000=9999:=by
 have he:(10:Nat)^(hh r)=10000*10^(hh r-4):=by
  change 10^(hh r)=10^4*10^(hh r-4)
  rw [←Nat.pow_add]
  congr 1
  unfold hh
  omega
 have hp:0<(10:Nat)^(hh r-4):=Nat.pow_pos (by decide)
 have hh':10000*(10^(hh r-4)-1)+10000=10000*10^(hh r-4):=by
   have h:=congrArg (fun x:Nat=>10000*x) (Nat.sub_add_cancel (show 1≤10^(hh r-4) by omega))
   simpa [Nat.mul_add] using h
 have hM:M r=10000*(10^(hh r-4)-1)+9999:=by unfold M;rw [he];omega
 rw [hM]
 simp [Nat.add_mod,Nat.mul_mod]

theorem cap_mod (r g:Nat) (s:Mask) (a b:Nat) :
 val (coef a b) (root r g s)%10000=(a%10000*9999)%10000:=by
 rw [root_mod]
 simp [coef,Nat.mul_mod,M_mod]

theorem safe0 (x:D) (r g:Nat) (s:Mask) : ¬Palindrome (n0 x (root r g s)):=by
 intro hp
 change reverse10 (n0 x (root r g s))=n0 x (root r g s) at hp
 have h:=first x r g s
 rw [step,hp,←Nat.two_mul] at h
 simp only [n0,n1] at h
 rw [coef_mul] at h
 have he:=congrArg (fun z:Nat=>z%10000) h
 change val (coef (2*(10*d x)) (2*d x)) (root r g s)%10000=
   val (coef (9*d x+11) 11) (root r g s)%10000 at he
 rw [cap_mod,cap_mod] at he
 have hn:(2*(10*d x)%10000*9999)%10000≠((9*d x+11)%10000*9999)%10000:=by cases x<;>decide
 exact hn he

theorem safe1 (x:D) (r g:Nat) (s:Mask) : ¬Palindrome (n1 x (root r g s)):=by
 intro hp
 change reverse10 (n1 x (root r g s))=n1 x (root r g s) at hp
 have h:=second x r g s
 rw [step,hp,←Nat.two_mul,←Nat.mul_assoc] at h
 simp only [n1,zz] at h
 rw [coef_mul] at h
 have he:=congrArg (fun z:Nat=>z%10000) h
 change val (coef (20*(9*d x+11)) (20*11)) (root r g s)%10000=
   val (coef (10*(18*d x+11)) 209) (root r g s)%10000 at he
 rw [cap_mod,cap_mod] at he
 have hn:(20*(9*d x+11)%10000*9999)%10000≠(10*(18*d x+11)%10000*9999)%10000:=by cases x<;>decide
 exact hn he

def jc (x:D):Nat:= match x with
 | .d2=>83 | .d3=>119 | .d5=>1100 | .d7=>506 | .d8=>704 | .d9=>902
def jb (x:D):Nat:=if p x=2 then 407 else 2189
def q (x:D):Nat:= match x with
 | .d2=>2 | .d5=>4 | _=>3

theorem joint_scaled (x:D) (r g:Nat) (s:Mask) :
 10*step (step (n1 x (root r g s)))=
 val (coef (10*jc x) (jb x)) (root r g s) :=by
 rw [third_scale x r g s]
 apply val_ext
 intro k r1
 cases k <;> simp only [coef, Bool.false_eq_true, if_false, if_true] <;> congr 1 <;> cases x <;> decide +kernel

theorem safe2 (x:D) (r g:Nat) (s:Mask) :
 ¬Palindrome (step (n1 x (root r g s))):=by
 intro hp
 change reverse10 (step (n1 x (root r g s)))=step (n1 x (root r g s)) at hp
 have h:=joint_scaled x r g s
 rw [step,hp,←Nat.two_mul,←Nat.mul_assoc,Nat.mul_comm 10 2,Nat.mul_assoc,second x r g s] at h
 simp only [zz] at h
 rw [coef_mul] at h
 have he:=congrArg (fun z:Nat=>z%10000) h
 change val (coef (2*(10*(18*d x+11))) (2*209)) (root r g s)%10000=
   val (coef (10*jc x) (jb x)) (root r g s)%10000 at he
 rw [cap_mod,cap_mod] at he
 have hn:(2*(10*(18*d x+11))%10000*9999)%10000≠(10*jc x%10000*9999)%10000:=by cases x<;>decide
 exact hn he

theorem safe_new (x:D) (r g:Nat) (s:Mask) :
 ¬Palindrome (nn x (root r g s)):=by
 intro hp
 change reverse10 (nn x (root r g s))=nn x (root r g s) at hp
 have h:=joint_scaled x r g s
 rw [←first x r g s,actual_swap x r g s] at h
 rw [step,hp,←Nat.two_mul,←Nat.mul_assoc] at h
 simp only [nn] at h
 rw [coef_mul] at h
 have he:=congrArg (fun z:Nat=>z%10000) h
 change val (coef (20*dp x) (20*dp x)) (root r g s)%10000=
   val (coef (10*jc x) (jb x)) (root r g s)%10000 at he
 rw [cap_mod,cap_mod] at he
 have hn:(20*dp x%10000*9999)%10000≠(10*jc x%10000*9999)%10000:=by cases x<;>decide
 exact hn he

theorem M_full_lower2 (r p c:Nat) (hp:0<p) (hc:10^(p-1)+2≤c)
 (hhp:p-1≤hh r) :
 10^(hh r+p-1)≤c*M r := by
 have hH:2≤(10:Nat)^(hh r):=Nat.le_trans (by decide :2≤10^4) (Nat.pow_le_pow_right (show 0<(10:Nat) from by decide) (show 4≤hh r from by unfold hh;omega))
 have hm:=Nat.mul_le_mul_right (M r) hc
 have h1:=congrArg (fun z:Nat=>z*(10^(p-1))) (Nat.sub_add_cancel (show 1≤10^(hh r) by omega))
 simp only [Nat.add_mul,Nat.one_mul] at h1
 have h2:10^(p-1)≤2*M r:=by
   have h:=Nat.pow_le_pow_right (by decide : 0<10) hhp
   unfold M;omega
 rw [show hh r+p-1=hh r+(p-1) by omega,Nat.pow_add]
 unfold M at hm h2 ⊢
 rw [Nat.add_mul,Nat.mul_comm (10^(p-1))] at hm
 omega

theorem fulljointscaled (x:D) (r g:Nat) (s:Mask) :
 let w:=wid (root r g s)+q x+1
 let z:=val (coef (10*jc x) (jb x)) (root r g s)
 0<w ∧ 10^(w-1)≤z ∧ z<10^w:=by
 dsimp
 rw [show wid (root r g s)+q x+1=wid (root r g s)+(q x+1) by omega]
 apply root_bounds r g s (q x+1) (by cases x<;>decide)
 · apply coeff_bound (q x+2) (10*jc x) (jb x)
   all_goals cases x<;>decide
 · have h:=M_full_lower2 r (q x+1) (10*jc x) (by cases x<;>decide)
     (by cases x<;>decide) (by cases x<;>simp [q,hh]<;>omega)
   simpa [coef,len,hh] using h
 · have h:=M_lt r (q x+1) (10*jc x) (by cases x<;>decide)
   simpa [coef,len,hh] using h

theorem fulljoint (x:D) (r g:Nat) (s:Mask) :
 let w:=wid (root r g s)+q x
 let n:=step (step (n1 x (root r g s)))
 0<w ∧ 10^(w-1)≤n ∧ n<10^w:=by
 dsimp
 have h:=fulljointscaled x r g s
 dsimp at h
 rw [←joint_scaled x r g s] at h
 have hw:0<wid (root r g s)+q x:=by
   have hp:0<q x:=by cases x<;>decide
   omega
 exact ⟨hw,shrink_full _ _ hw h.2.1 h.2.2⟩

theorem safe_joint (x:D) (r g:Nat) (s:Mask) :
 ¬Palindrome (step (step (n1 x (root r g s)))):=by
 let n:=step (step (n1 x (root r g s)))
 let w:=wid (root r g s)+q x
 let z:=val (coef (10*jc x) (jb x)) (root r g s)
 have hz:10*n=z:=joint_scaled x r g s
 have hn:0<w ∧ 10^(w-1)≤n ∧ n<10^w:=fulljoint x r g s
 have hZ:0<w+1 ∧ 10^(w+1-1)≤z ∧ z<10^(w+1):=fulljointscaled x r g s
 intro hpal
 change reverse10 n=n at hpal
 have hq:q x≤4:=by cases x<;>decide
 have hr: paddedReverse (wid (root r g s)+5) z=10^(4-q x)*reverse10 n:=by
   rw [show wid (root r g s)+5=(w+1)+(4-q x) by unfold w;omega,
     reverse_high_zeros (w+1) (4-q x) z hZ.2.2,←reverse_canonical (w+1) z hZ.1 hZ.2.1 hZ.2.2,
     ←hz,reverse_actual_mul10 w n hn.1 hn.2.1 hn.2.2]
 rw [hpal] at hr
 have hEq:10*paddedReverse (wid (root r g s)+5) z=10^(4-q x)*z:=by rw [hr,←hz];ac_rfl
 unfold z at hEq
 rw [reverse_val (root r g s) 5 (by decide) _ (coeff_bound 5 (10*jc x) (jb x)
    (by decide) (by cases x<;>decide) (by cases x<;>decide)),val_mul,coef_mul] at hEq
 have he:=congrArg (fun a:Nat=>a%10000) hEq
 change val (fun k u=>10*paddedReverse (len k u+5) (coef (10*jc x) (jb x) k u)) (root r g s)%10000 =
   val (coef (10^(4-q x)*(10*jc x)) (10^(4-q x)*jb x)) (root r g s)%10000 at he
 rw [root_mod,cap_mod] at he
 have hrev:paddedReverse (len true r+5) (coef (10*jc x) (jb x) true r)=phi 4 (jc x)*M r:=by
   have hb:=M_lt r 4 (jc x) (by cases x<;>decide)
   have hel:len true r+5=1+(hh r+4):=by simp [len,hh];omega
   rw [hel]
   have hC:coef (10*jc x) (jb x) true r=(10*jc x)*M r:=rfl
   have h10:(10:Nat)*(jc x*M r)=10^1*(jc x*M r):=rfl
   rw [hC,Nat.mul_assoc,h10,reverse_low_zeros 1 (hh r+4) _ hb,
     padded_factor r 4 (jc x) (by unfold hh;omega) (by cases x<;>decide) (by cases x<;>decide)]
   rfl
 change (10*paddedReverse (len true r+5) (coef (10*jc x) (jb x) true r))%10000 = _ at he
 rw [hrev,←Nat.mul_assoc,Nat.mul_mod,M_mod] at he
 have hneq:((10*phi 4 (jc x))%10000*9999)%10000≠((10^(4-q x)*(10*jc x))%10000*9999)%10000:=by
   cases x<;>decide +kernel
 exact hneq he

#print axioms safe0
#print axioms safe1
#print axioms safe2
#print axioms safe_new
#print axioms safe_joint
#print axioms fulljoint
end Fusion196.DenseSpeciesRoleSwap
