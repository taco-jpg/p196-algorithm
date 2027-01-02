import CompressedRankBridge
import P196.Foundations.SafeComponent

namespace Fusion196.ReverseMaskPalRelay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev E := Bool × Bool
def sw (e:E):E := (e.2,e.1)
def lo : E := (true,false)
def hi : E := (false,true)
def ov : E := (true,true)
def bit (b:Bool):Nat := if b then 1 else 0
def C (k:Nat):Nat := 1089*k
def D (k:Nat):Nat := 1089*(10-k)
def nt (k:Nat) (e:E):Nat := C k * bit e.2
def rt (k:Nat) (e:E):Nat := D k * bit e.1
def yt (k:Nat) (e:E):Nat := nt k e + rt k e
def zt (k:Nat) (e:E):Nat := 10*yt k e + paddedReverse 5 (yt k (sw e))
def lc (k:Nat):Nat := if k=5 then 1881 else if k=6 then 8613 else if k=7 then 6435 else 2079
def hc (k:Nat):Nat := if k=5 then 1881 else if k=6 then 3168 else if k=7 then 5346 else 9702
def pt (k:Nat) (e:E):Nat :=
  if e.1 then (if e.2 then 108801 else 10*lc k) else (if e.2 then 10*hc k else 0)
def vt (k:Nat) (e:E):Nat := 11*pt k e
def ot (e:E):Nat := bit (e.1 && e.2)
def Allowed (k:Nat):Prop := k=5 ∨ k=6 ∨ k=7 ∨ k=9

private theorem pp (n:Nat):0<10^n := Nat.pow_pos (by decide)
private theorem ple (a b:Nat)(h:a≤b):10^a≤10^b := Nat.pow_le_pow_right (by decide : 0<10) h

def ev (p:Nat) (f:E→Nat):List E→Nat
 | [] => 0
 | a::as => f a+10^p*ev p f as

theorem ev_map (p:Nat) (f g:E→Nat)(xs:List E)(h: ∀ e, f e=g e):
    ev p f xs=ev p g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [ev,h a,ih]

theorem ev_comp (p:Nat) (f g:E→Nat)(xs:List E)(u:E→E)(h:∀e, f (u e)=g e):
    ev p f (xs.map u)=ev p g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,ev,h a,ih]

theorem ev_add (p:Nat)(f g:E→Nat)(xs:List E):
  ev p (fun e=>f e+g e) xs=ev p f xs+ev p g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [ev,ih,Nat.mul_add];omega

theorem ev_mul (p c:Nat)(f:E→Nat)(xs:List E):
  ev p (fun e=>c*f e) xs=c*ev p f xs := by
  induction xs with
  | nil => simp [ev]
  | cons a as ih => simp only [ev,ih,Nat.mul_add];rw [show 10^p*(c*ev p f as)=c*(10^p*ev p f as) by ac_rfl]

theorem ev_append_one (p:Nat)(f:E→Nat)(xs:List E)(a:E):
    ev p f (xs++[a])=ev p f xs+10^(p*xs.length)*f a := by
  induction xs with
  | nil => simp [ev]
  | cons b bs ih =>
    simp only [List.cons_append,List.length_cons,ev,ih,Nat.mul_add]
    rw [Nat.mul_one,Nat.pow_add]
    ac_rfl

theorem ev_pos_of_mem (p:Nat)(f:E→Nat)(xs:List E)(e:E)(hm:e∈xs)(h:0<f e):0<ev p f xs := by
  induction xs with
  | nil => simp at hm
  | cons a as ih =>
    simp only [List.mem_cons] at hm
    rcases hm with rfl|hm
    · simp only [ev];omega
    · have hp:=Nat.mul_pos (pp p) (ih hm)
      simp only [ev];omega

theorem ev_mod (p d:Nat)(f:E→Nat)(xs:List E)(a:E)(hd:d≤p):
    ev p f (a::xs)%10^d=f a%10^d := by
  simp only [ev]
  rw [show p=d+(p-d) by omega,Nat.pow_add]
  rw [show 10^d*10^(p-d)*ev (d+(p-d)) f xs=10^(p-d)*ev (d+(p-d)) f xs*10^d by ac_rfl]
  simp

def word (p d:Nat)(f:E→Nat):List E→E→List Block
 | [],a => [(d,f a)]
 | b::bs,a => (p,f b)::word p d f bs a

theorem word_num (p d:Nat)(f:E→Nat)(xs:List E)(a:E):
    num (word p d f xs a)=ev p f (xs++[a]) := by
  induction xs with
  | nil => simp [word,num,ev]
  | cons b bs ih => simp only [word,num,List.cons_append,ev,ih]

theorem word_width (p d:Nat)(f:E→Nat)(xs:List E)(a:E):
    width (word p d f xs a)=p*xs.length+d := by
  induction xs with
  | nil => simp [word,width]
  | cons b bs ih => simp only [word,width,ih,List.length_cons,Nat.mul_add,Nat.mul_one];omega

theorem word_bound (p d:Nat)(f:E→Nat)(xs:List E)(a:E)(h:∀e,f e<10^p)(ha:f a<10^d):
    Bounded (word p d f xs a) := by
  induction xs with
  | nil => exact ⟨ha,True.intro⟩
  | cons b bs ih => exact ⟨h b,ih⟩

theorem word_full (p d:Nat)(f:E→Nat)(xs:List E)(a:E)(h:∀e,f e<10^p)
    (hd:0<d)(hl:10^(d-1)≤f a)(ha:f a<10^d):
    Full (word p d f xs a) := by
  induction xs with
  | nil => exact full_single d _ hd hl ha
  | cons b bs ih => exact full_cons p (f b) _ (h b) ih

theorem word_back (p d:Nat)(f:E→Nat)(xs:List E)(a:E)(hd:d≤p)(h:∀e,f e<10^d):
    backwards (word p d f xs a)=ev p (fun e=>paddedReverse d (f e)) ((xs++[a]).reverse) := by
  induction xs with
  | nil => simp [word,backwards,scale,ev]
  | cons b bs ih =>
    simp only [word,backwards,ih,List.cons_append,List.reverse_cons]
    rw [ev_append_one,scale_eq,word_width]
    have hr:=reverse_high_zeros d (p-d) (f b) (h b)
    rw [show d+(p-d)=p by omega] at hr
    rw [hr]
    simp only [List.length_reverse,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    have he:10^(p*bs.length+d)*10^(p-d)=10^(p*(bs.length+1)):=by
      rw [←Nat.pow_add,Nat.mul_add,Nat.mul_one]
      congr 1
      omega
    rw [show 10^(p*bs.length+d)*(10^(p-d)*paddedReverse d (f b))=
      (10^(p*bs.length+d)*10^(p-d))*paddedReverse d (f b) by ac_rfl,he]

theorem padded_ev (p d:Nat)(f:E→Nat)(xs:List E)(a:E)(hd:d≤p)(h:∀e,f e<10^d):
    paddedReverse (p*xs.length+d) (ev p f (xs++[a]))=
      ev p (fun e=>paddedReverse d (f e)) ((xs++[a]).reverse) := by
  have hb:=word_bound p d f xs a (fun e=>Nat.lt_of_lt_of_le (h e) (ple d p hd)) (h a)
  have he:=padded_num _ hb
  rw [word_width,word_num,word_back p d f xs a hd h] at he
  exact he

theorem full_ev (p d:Nat)(f:E→Nat)(xs:List E)(a:E)(hd:0<d)
    (h:∀e,f e<10^p)(hl:10^(d-1)≤f a)(hh:f a<10^d):
    0<p*xs.length+d ∧ 10^(p*xs.length+d-1)≤ev p f (xs++[a]) ∧
      ev p f (xs++[a])<10^(p*xs.length+d) := by
  have he:=word_full p d f xs a h hd hl hh
  unfold Full at he
  rw [word_width,word_num] at he
  exact he

theorem shrink_full (a n:Nat)(ha:0<a)(hl:10^a≤10*n)(hh:10*n<10^(a+1)):
    10^(a-1)≤n ∧ n<10^a := by
  have he:10^a=10*10^(a-1):=by
    calc
      _=10^(a-1+1):=by congr 1 <;> omega
      _=_:=by rw [Nat.pow_succ];ac_rfl
  rw [he] at hl
  rw [Nat.pow_succ] at hh
  omega

theorem reverse_pad_mul10 (a n:Nat)(ha:0<a)(hl:10^(a-1)≤n)(hh:n<10^a):
    paddedReverse (a+2) (10*n)=10*reverse10 n := by
  rw [show a+2= (1+a)+1 by omega,reverse_high_zeros (1+a) 1 (10*n) (by rw [Nat.pow_add];simp;omega)]
  rw [show (10:Nat)*n=10^1*n by rfl,reverse_low_zeros 1 a n hh,reverse_canonical a n ha hl hh]

theorem reverse_actual_mul10 (a n:Nat)(ha:0<a)(hl:10^(a-1)≤n)(hh:n<10^a):
    reverse10 (10*n)=reverse10 n := by
  have hf:0<a+1 ∧ 10^((a+1)-1)≤10*n ∧ 10*n<10^(a+1):=by
    have he:10^a=10*10^(a-1):=by
      calc
        _=10^(a-1+1):=by congr 1 <;> omega
        _=_:=by rw [Nat.pow_succ];ac_rfl
    rw [Nat.pow_succ]
    simp only [Nat.add_sub_cancel]
    rw [he]
    exact ⟨by omega,by omega,by omega⟩
  rw [reverse_canonical (a+1) (10*n) hf.1 hf.2.1 hf.2.2,
    show a+1=1+a by omega,show (10:Nat)*n=10^1*n by rfl,
    reverse_low_zeros 1 a n hh,reverse_canonical a n ha hl hh]

theorem tile_bounds (k:Nat)(hk:Allowed k)(e:E) :
    nt k e<10^4 ∧ rt k e<10^4 ∧ yt k e<10^5 ∧
    zt k e<10^6 ∧ pt k e<10^6 ∧ vt k e<10^7 := by
  rcases e with ⟨a,b⟩
  rcases hk with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

theorem tile_n_rev (k:Nat)(hk:Allowed k)(e:E):
    paddedReverse 4 (nt k (sw e))=rt k e := by
  rcases e with ⟨a,b⟩
  rcases hk with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

theorem tile_y_debt (k:Nat)(hk:Allowed k)(e:E):
    paddedReverse 5 (yt k (sw e))+99099*ot e=10*yt k e := by
  rcases e with ⟨a,b⟩
  rcases hk with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

theorem tile_z_sum (k:Nat)(hk:Allowed k)(e:E):
    zt k e+paddedReverse 7 (zt k (sw e))=11*pt k e := by
  rcases e with ⟨a,b⟩
  rcases hk with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

theorem tile_p_rev (k:Nat)(hk:Allowed k)(e:E):
    paddedReverse 6 (pt k (sw e))=pt k e := by
  rcases e with ⟨a,b⟩
  rcases hk with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

theorem ends (k:Nat)(hk:Allowed k):
    1000≤nt k hi ∧ nt k hi<10000 ∧
    1000≤yt k hi ∧ yt k hi<10000 ∧
    100000≤zt k hi ∧ zt k hi<1000000 ∧
    10000≤pt k hi ∧ pt k hi<100000 ∧
    nt k lo%10=0 ∧ rt k lo%10≠0 ∧ pt k lo%10=0 ∧
    zt k lo%100≠paddedReverse 7 (zt k hi)%100 := by
  rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel

theorem ends_v (k:Nat)(hk:Allowed k)(h:k≠9):
    100000≤vt k hi ∧ vt k hi<1000000 ∧
    vt k lo%10^7≠paddedReverse 7 (vt k hi)%10^7 := by
  rcases hk with rfl|rfl|rfl|rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact False.elim (h rfl)

theorem ends_v9:
    1000000≤vt 9 hi ∧ vt 9 hi<10000000 ∧
    vt 9 lo%10^7≠(10*paddedReverse 7 (vt 9 hi))%10^7 := by decide +kernel

def es (xs:List E):List E := lo::(xs++[hi])
def rank (p:Nat)(xs:List E):Nat := p*(xs.length+1)
def N (p k:Nat)(xs:List E):Nat := ev p (nt k) (es xs)
def Q (p k:Nat)(xs:List E):Nat := ev p (pt k) (es xs)/10

theorem sym_pad (p d:Nat)(f g:E→Nat)(xs:List E)
    (hs:(es xs).reverse=(es xs).map sw)
    (hd:d≤p)(hb:∀e,f e<10^d)(hf:∀e,paddedReverse d (f (sw e))=g e):
    paddedReverse (rank p xs+d) (ev p f (es xs))=ev p g (es xs) := by
  have h:=padded_ev p d f (lo::xs) hi hd hb
  change paddedReverse (rank p xs+d) (ev p f (es xs)) =
    ev p (fun e=>paddedReverse d (f e)) ((es xs).reverse) at h
  rw [hs,ev_comp p (fun e=>paddedReverse d (f e)) g (es xs) sw hf] at h
  exact h

theorem full_role (p d:Nat)(f:E→Nat)(xs:List E)
    (hd:0<d)(hb:∀e,f e<10^p)(hl:10^(d-1)≤f hi)(hh:f hi<10^d):
    0<rank p xs+d ∧ 10^(rank p xs+d-1)≤ev p f (es xs) ∧
      ev p f (es xs)<10^(rank p xs+d) := by
  exact full_ev p d f (lo::xs) hi hd hb hl hh

theorem mod_role (p d : Nat)(f:E→Nat)(xs:List E)(hd:d≤p):
    ev p f (es xs)%10^d=f lo%10^d := ev_mod p d f (xs++[hi]) lo hd

theorem role_edge (p k:Nat)(xs:List E)(hp:7≤p)(hk:Allowed k)
    (hs:(es xs).reverse=(es xs).map sw)(hover:ov∈xs):
    let n:=N p k xs
    let P:=Q p k xs
    let a:=rank p xs+4
    0<n ∧ 0<P ∧ Palindrome P ∧
    10^(a-1)≤n ∧ n<10^a ∧ 10^a≤10*P ∧ 10*P<10^(a+1) ∧
    10^(a-1)≤step n ∧ step n<10^a ∧
    10^a≤step (step n) ∧ step (step n)<10^(a+1) ∧
    step (step (step n))=step (10*P) ∧
    ¬Palindrome n ∧ ¬Palindrome (step n) ∧ ¬Palindrome (step (step n)) ∧
    ¬Palindrome (10*P) ∧ ¬Palindrome (step (10*P)) ∧
    SafeComponent.Connected step Palindrome n (10*P) := by
  let esx:=es xs
  let r:=rank p xs
  let a:=r+4
  let n:=ev p (nt k) esx
  let y:=ev p (yt k) esx
  let rz:=ev p (fun e=>paddedReverse 5 (yt k (sw e))) esx
  let Z:=ev p (zt k) esx
  let Zr:=ev p (fun e=>paddedReverse 7 (zt k (sw e))) esx
  let P10:=ev p (pt k) esx
  let P:=P10/10
  let V10:=ev p (vt k) esx
  let Vr:=ev p (fun e=>paddedReverse 7 (vt k (sw e))) esx
  obtain ⟨hnlo,hnhi,hylo,hyhi,hzlo,hzhi,hplo,hphi,hnmod,hrmod,hpmod,hzmod⟩:=ends k hk
  have bn:∀e, nt k e<10^p:=fun e=>Nat.lt_of_lt_of_le (tile_bounds k hk e).1 (ple 4 p (by omega))
  have by_:∀e, yt k e<10^p:=fun e=>Nat.lt_of_lt_of_le (tile_bounds k hk e).2.2.1 (ple 5 p (by omega))
  have bz:∀e, zt k e<10^p:=fun e=>Nat.lt_of_lt_of_le (tile_bounds k hk e).2.2.2.1 (ple 6 p (by omega))
  have bp:∀e, pt k e<10^p:=fun e=>Nat.lt_of_lt_of_le (tile_bounds k hk e).2.2.2.2.1 (ple 6 p (by omega))
  have bv:∀e, vt k e<10^p:=fun e=>Nat.lt_of_lt_of_le (tile_bounds k hk e).2.2.2.2.2 (ple 7 p hp)
  have fn:=full_role p 4 (nt k) xs (by decide) bn hnlo hnhi
  have fy:=full_role p 4 (yt k) xs (by decide) by_ hylo hyhi
  have fZ:=full_role p 6 (zt k) xs (by decide) bz hzlo hzhi
  have fP:=full_role p 5 (pt k) xs (by decide) bp hplo hphi
  change 0<a ∧ 10^(a-1)≤n ∧ n<10^a at fn
  change 0<a ∧ 10^(a-1)≤y ∧ y<10^a at fy
  change 0<a+2 ∧ 10^(a+2-1)≤Z ∧ Z<10^(a+2) at fZ
  change 0<a+1 ∧ 10^(a+1-1)≤P10 ∧ P10<10^(a+1) at fP
  have rn:=sym_pad p 4 (nt k) (rt k) xs hs (by omega) (fun e=>(tile_bounds k hk e).1) (tile_n_rev k hk)
  change paddedReverse a n=ev p (rt k) esx at rn
  have rn':reverse10 n=ev p (rt k) esx:=(reverse_canonical a n fn.1 fn.2.1 fn.2.2).trans rn
  have hy:step n=y:=by
    unfold step
    rw [rn']
    exact (ev_add p (nt k) (rt k) esx).symm
  have hpy:=sym_pad p 5 (yt k) (fun e=>paddedReverse 5 (yt k (sw e))) xs hs (by omega)
    (fun e=>(tile_bounds k hk e).2.2.1) (fun _=>rfl)
  change paddedReverse (a+1) y=rz at hpy
  have hpy':rz=10*reverse10 y:=by
    rw [←hpy,reverse_high_zeros a 1 y fy.2.2,←reverse_canonical a y fy.1 fy.2.1 fy.2.2]
  have hZ:Z=10*y+rz:=by
    unfold Z y rz zt
    rw [ev_add,ev_mul]
  let z:=step y
  have hZ':Z=10*z:=by rw [hZ,hpy'];unfold z step;omega
  have fz:10^a≤z ∧ z<10^(a+1):=by
    have h1:=fZ.2.1
    have h2:=fZ.2.2
    rw [hZ'] at h1 h2
    exact shrink_full (a+1) z (by omega) h1 h2
  have hzr:=sym_pad p 7 (zt k) (fun e=>paddedReverse 7 (zt k (sw e))) xs hs hp
    (fun e=>Nat.lt_of_lt_of_le (tile_bounds k hk e).2.2.2.1 (ple 6 7 (by decide))) (fun _=>rfl)
  change paddedReverse (a+3) Z=Zr at hzr
  have hzr':Zr=10*reverse10 z:=by
    rw [←hzr,hZ']
    exact reverse_pad_mul10 (a+1) z (by omega) fz.1 fz.2
  have hPmod:P10%10=0:=by
    have he:=mod_role p 1 (pt k) xs (by omega)
    change P10%10=pt k lo%10 at he
    rw [he];exact hpmod
  have hP10:10*P=P10:=by
    have he:=Nat.mod_add_div P10 10
    unfold P
    omega
  have fp:10^(a-1)≤P ∧ P<10^a:=by
    have h1:=fP.2.1
    have h2:=fP.2.2
    rw [←hP10] at h1 h2
    exact shrink_full a P (by omega) h1 h2
  have hpr:=sym_pad p 6 (pt k) (pt k) xs hs (by omega)
    (fun e=>(tile_bounds k hk e).2.2.2.2.1) (tile_p_rev k hk)
  change paddedReverse (a+2) P10=P10 at hpr
  have hPal:Palindrome P:=by
    rw [←hP10,reverse_pad_mul10 a P (by omega) fp.1 fp.2] at hpr
    unfold Palindrome
    omega
  have hZsum:Z+Zr=11*P10:=by
    unfold Z Zr P10
    rw [←ev_add,ev_map p _ (fun e=>11*pt k e) _ (tile_z_sum k hk),ev_mul]
  have hzstep:step z=11*P:=by
    rw [hZ',hzr',←hP10] at hZsum
    unfold step
    omega
  have hPstep:step (10*P)=11*P:=by
    unfold step
    rw [reverse_actual_mul10 a P (by omega) fp.1 fp.2,hPal]
    omega
  have hn:¬Palindrome n:=by
    intro hc
    unfold Palindrome at hc
    rw [rn'] at hc
    have hm:=congrArg (fun t=>t%10) hc
    have h1:=mod_role p 1 (nt k) xs (by omega)
    have h2:=mod_role p 1 (rt k) xs (by omega)
    change ev p (rt k) esx %10=n%10 at hm
    change n%10=nt k lo%10 at h1
    change ev p (rt k) esx%10=rt k lo%10 at h2
    rw [h1,h2,hnmod] at hm
    exact hrmod hm
  have hySafe:¬Palindrome y:=by
    intro hc
    unfold Palindrome at hc
    have hd:rz+99099*ev p ot esx=10*y:=by
      unfold rz y
      rw [←ev_mul,←ev_add,ev_map p _ (fun e=>10*yt k e) _ (tile_y_debt k hk),ev_mul]
    have ho:ov∈esx:=by simp [esx,es,hover]
    have pos:=ev_pos_of_mem p ot esx ov ho (by decide)
    rw [hpy',hc] at hd
    omega
  have hzSafe:¬Palindrome z:=by
    intro hc
    unfold Palindrome at hc
    have he:Zr=Z:=by rw [hzr',hc,hZ']
    have hm:=congrArg (fun t=>t%100) he
    have h1:=mod_role p 2 (zt k) xs (by omega)
    have h2:=mod_role p 2 (fun e=>paddedReverse 7 (zt k (sw e))) xs (by omega)
    change Z%100=zt k lo%100 at h1
    change Zr%100=paddedReverse 7 (zt k hi)%100 at h2
    change Zr%100=Z%100 at hm
    rw [h1,h2] at hm
    exact hzmod hm.symm
  have hPsafe:¬Palindrome (10*P):=by
    intro hc
    unfold Palindrome at hc
    rw [reverse_actual_mul10 a P (by omega) fp.1 fp.2,hPal] at hc
    have pp0:=pp (a-1)
    omega
  have hV10:V10=10*(11*P):=by
    unfold V10 vt
    rw [ev_mul,show ev p (pt k) esx=P10 by rfl,←hP10]
    ac_rfl
  have hvr:=sym_pad p 7 (vt k) (fun e=>paddedReverse 7 (vt k (sw e))) xs hs hp
    (fun e=>(tile_bounds k hk e).2.2.2.2.2) (fun _=>rfl)
  change paddedReverse (a+3) V10=Vr at hvr
  have hvSafe:¬Palindrome (11*P):=by
    intro hc
    unfold Palindrome at hc
    by_cases hk9:k=9
    · subst k
      have fV:=full_role p 7 (vt 9) xs (by decide) bv ends_v9.1 ends_v9.2.1
      change 0<a+3 ∧ 10^(a+3-1)≤V10 ∧ V10<10^(a+3) at fV
      have fv:10^(a+1)≤11*P ∧ 11*P<10^(a+2):=by
        have h1:=fV.2.1
        have h2:=fV.2.2
        rw [hV10] at h1 h2
        exact shrink_full (a+2) (11*P) (by omega) h1 h2
      have hvr':Vr=reverse10 (11*P):=by
        rw [←hvr,hV10,show a+3=1+(a+2) by omega,show (10:Nat)*(11*P)=10^1*(11*P) by rfl,
          reverse_low_zeros 1 (a+2) _ fv.2,reverse_canonical (a+2) _ (by omega) fv.1 fv.2]
      have he:V10=10*Vr:=by rw [hV10,hvr',hc]
      have hm:=congrArg (fun t=>t%10^7) he
      have h1:=mod_role p 7 (vt 9) xs hp
      have h2:=mod_role p 7 (fun e=>paddedReverse 7 (vt 9 (sw e))) xs hp
      change V10%10^7=vt 9 lo%10^7 at h1
      change Vr%10^7=paddedReverse 7 (vt 9 hi)%10^7 at h2
      change V10%10^7=(10*Vr)%10^7 at hm
      rw [h1,Nat.mul_mod, h2,←Nat.mul_mod] at hm
      exact ends_v9.2.2 hm
    · have heV:=ends_v k hk hk9
      have fV:=full_role p 6 (vt k) xs (by decide) bv heV.1 heV.2.1
      change 0<a+2 ∧ 10^(a+2-1)≤V10 ∧ V10<10^(a+2) at fV
      have fv:10^a≤11*P ∧ 11*P<10^(a+1):=by
        have h1:=fV.2.1
        have h2:=fV.2.2
        rw [hV10] at h1 h2
        exact shrink_full (a+1) (11*P) (by omega) h1 h2
      have hvr':Vr=10*reverse10 (11*P):=by
        rw [←hvr,hV10]
        exact reverse_pad_mul10 (a+1) _ (by omega) fv.1 fv.2
      have he:V10=Vr:=by rw [hV10,hvr',hc]
      have hm:=congrArg (fun t=>t%10^7) he
      have h1:=mod_role p 7 (vt k) xs hp
      have h2:=mod_role p 7 (fun e=>paddedReverse 7 (vt k (sw e))) xs hp
      change V10%10^7=vt k lo%10^7 at h1
      change Vr%10^7=paddedReverse 7 (vt k hi)%10^7 at h2
      change V10%10^7=Vr%10^7 at hm
      rw [h1,h2] at hm
      exact heV.2.2 hm
  have hc:SafeComponent.Connected step Palindrome n (10*P):=by
    have h1:SafeComponent.Connected step Palindrome n (step n):=SafeComponent.Connected.forward SafeComponent.Connected.refl hn
    rw [hy] at h1
    have h2:SafeComponent.Connected step Palindrome n z:=SafeComponent.Connected.forward h1 hySafe
    have h3:SafeComponent.Connected step Palindrome n (step z):=SafeComponent.Connected.forward h2 hzSafe
    rw [hzstep,←hPstep] at h3
    exact SafeComponent.Connected.backward h3 hPsafe
  change 0<n ∧ 0<P ∧ Palindrome P ∧
    10^(a-1)≤n ∧ n<10^a ∧ 10^a≤10*P ∧ 10*P<10^(a+1) ∧
    10^(a-1)≤step n ∧ step n<10^a ∧
    10^a≤step (step n) ∧ step (step n)<10^(a+1) ∧
    step (step (step n))=step (10*P) ∧
    ¬Palindrome n ∧ ¬Palindrome (step n) ∧ ¬Palindrome (step (step n)) ∧
    ¬Palindrome (10*P) ∧ ¬Palindrome (step (10*P)) ∧
    SafeComponent.Connected step Palindrome n (10*P)
  rw [hy,show step y=z by rfl,hzstep,hPstep]
  have hp0:=pp (a-1)
  have hn0:0<n:=by omega
  have hP0:0<P:=by omega
  have hPlo:10^a≤10*P:=by rw [hP10];simpa using fP.2.1
  have hPhi:10*P<10^(a+1):=by rw [hP10];exact fP.2.2
  exact ⟨hn0,hP0,hPal,fn.2.1,fn.2.2,hPlo,hPhi,fy.2.1,fy.2.2,fz.1,fz.2,rfl,hn,hySafe,hzSafe,hPsafe,hvSafe,hc⟩

#print axioms role_edge


def edges (a:Bool):List Bool→Bool→List E
 | [],b => [(b,a)]
 | c::cs,b => (c,a)::edges c cs b

theorem edges_snoc (a b c:Bool)(xs:List Bool):
    edges a (xs++[c]) b=edges a xs c++[(b,c)] := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,edges,ih]

theorem edges_reverse (a b:Bool)(xs:List Bool):
    (edges a xs b).reverse=(edges b xs.reverse a).map sw := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    simp only [edges,List.reverse_cons,ih,edges_snoc,List.map_append,List.map_cons,List.map_nil,sw]

theorem edges_length (a b:Bool)(xs:List Bool):(edges a xs b).length=xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons c cs ih => simp only [edges,List.length_cons,ih]

def bitval (p:Nat):List Bool→Nat
 | [] => 0
 | b::bs => bit b+10^p*bitval p bs

theorem edges_eval (p k:Nat)(a b:Bool)(xs:List Bool):
    ev p (nt k) (edges a xs b)=C k*bit a+10^p*C k*bitval p xs := by
  induction xs generalizing a with
  | nil => simp [edges,ev,nt,bitval]
  | cons c cs ih =>
    simp only [edges,ev,nt,ih,bitval,Nat.mul_add]
    ac_rfl

theorem mask_es (xs:List Bool):
    es (edges true xs true)=edges false (true::(xs++[true])) false := by
  simp only [es,edges,edges_snoc,lo,hi]

theorem mask_sym (xs:List Bool)(hs:xs.reverse=xs):
    (es (edges true xs true)).reverse=(es (edges true xs true)).map sw := by
  have he: (true::(xs++[true])).reverse=true::(xs++[true]) := by
    simp [List.reverse_cons,List.reverse_append,hs]
  rw [mask_es,edges_reverse,he]

theorem mask_num (p k:Nat)(xs:List Bool):
    N p k (edges true xs true)=1089*k*10^p*bitval p (true::(xs++[true])) := by
  unfold N
  rw [mask_es,edges_eval]
  simp only [bit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.zero_add,C]
  ac_rfl

/-- True binary palindromic mask with an adjacent pair of ones, in a
base-10^p block encoding. The explicit numeric source is C·10^p·W. -/
theorem mask_role_edge (p k:Nat)(xs:List Bool)(hp:7≤p)(hk:Allowed k)
    (hs:xs.reverse=xs)(hover:ov∈edges true xs true):
    let n:=1089*k*10^p*bitval p (true::(xs++[true]))
    let P:=Q p k (edges true xs true)
    let a:=p*(xs.length+2)+4
    0<n ∧ 0<P ∧ Palindrome P ∧
    10^(a-1)≤n ∧ n<10^a ∧ 10^a≤10*P ∧ 10*P<10^(a+1) ∧
    10^(a-1)≤step n ∧ step n<10^a ∧
    10^a≤step (step n) ∧ step (step n)<10^(a+1) ∧
    step (step (step n))=step (10*P) ∧
    ¬Palindrome n ∧ ¬Palindrome (step n) ∧ ¬Palindrome (step (step n)) ∧
    ¬Palindrome (10*P) ∧ ¬Palindrome (step (10*P)) ∧
    SafeComponent.Connected step Palindrome n (10*P) := by
  have he:=role_edge p k (edges true xs true) hp hk (mask_sym xs hs) hover
  dsimp only at he ⊢
  rw [mask_num,rank,edges_length] at he
  exact he

#print axioms mask_role_edge

end Fusion196.ReverseMaskPalRelay
