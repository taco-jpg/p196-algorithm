import CompressedRankBridge
import P196.Foundations.SafeComponent

/-! Exact signed small-coefficient original reversal, with arbitrary
non-palindromic short amplitudes and actual top precision. -/
namespace Fusion196.SmallSignedBlock
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def tail {α : Type} (f : Nat→α) : Nat→α := fun i=>f (i+1)
def V (R : Nat) (c : Nat→Int) : Nat→Int
  | 0 => c 0
  | m+1 => c 0+(R:Int)*V R (tail c) m
def VR (R : Nat) (c : Nat→Int) : Nat→Int
  | 0 => c 0
  | m+1 => c 0*(R:Int)^(m+1)+VR R (tail c) m

def signed (c : Nat→Int) (b : Nat→Nat) (i : Nat) : Int :=
  c i-(b i:Int)
def block (r : Nat) (c : Nat→Int) (b : Nat→Nat) (i : Nat) : Nat :=
  (signed c b i+(10^r:Nat)*(b (i+1):Nat)).toNat
def shortRev (h : Nat) (c : Nat→Int) (b : Nat→Nat) (i : Nat) : Int :=
  if b (i+1)=0 then (paddedReverse h (signed c b i).toNat : Int)
  else -(paddedReverse h (-signed c b i-1).toNat : Int)
def response (h : Nat) (c : Nat→Int) (b : Nat→Nat) (i : Nat) : Int :=
  shortRev h c b i+(10^h:Nat)*((b (i+1):Int)-(b i:Int))

def pack (r h : Nat) (c : Nat→Int) (b : Nat→Nat) : Nat→List Block
  | 0 => [(h,(signed c b 0).toNat)]
  | m+1 => (r,block r c b 0)::pack r h (tail c) (tail b) m

def Valid (h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat) : Prop :=
  (∀ i,i≤m+1→b i≤1) ∧
  (∀ i,i≤m→ -(10^h:Nat)≤signed c b i ∧ signed c b i < (10^h:Nat) ∧
      (b (i+1)=0 ↔ 0≤signed c b i)) ∧
  b (m+1)=0 ∧ (10^(h-1):Nat)≤signed c b m

theorem valid_tail (h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat)
    (hv:Valid h c b (m+1)) : Valid h (tail c) (tail b) m := by
  rcases hv with ⟨hb,hc,ht,hl⟩
  refine ⟨fun i hi=>hb (i+1) (by omega),?_,ht,?_⟩
  · intro i hi
    exact hc (i+1) (by omega)
  · exact hl

theorem pack_scale (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat) :
    scale (pack r h c b m)=10^h*(10^r)^m := by
  induction m generalizing c b with
  | zero => simp [pack,scale]
  | succ m ih =>
    simp only [pack,scale,ih,Nat.pow_succ]
    ac_rfl

theorem pack_width (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat) :
    width (pack r h c b m)=r*m+h := by
  induction m generalizing c b with
  | zero => simp [pack,width]
  | succ m ih => simp [pack,width,ih,Nat.mul_succ];omega

private theorem block_fits (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (i : Nat)
    (hr:h≤r) (hb:b (i+1)≤1)
    (hs:-(10^h:Nat)≤signed c b i ∧ signed c b i<(10^h:Nat) ∧
      (b (i+1)=0 ↔ 0≤signed c b i)) :
    (block r c b i:Int)=signed c b i+(10^r:Nat)*(b (i+1):Nat) ∧
    block r c b i<10^r := by
  have hp:10^h≤10^r:=Nat.pow_le_pow_right (by decide : 0<10) hr
  have hp1:0<(10^r:Nat):=Nat.pow_pos (by decide)
  rcases hs with ⟨hlo,hhi,hiff⟩
  rcases (show b (i+1)=0 ∨ b (i+1)=1 by omega) with he|he
  · have h0:=hiff.mp he
    unfold block
    rw [he]
    simp only [Nat.mul_zero,Int.ofNat_zero,Int.mul_zero,Int.add_zero]
    rw [Int.toNat_of_nonneg h0]
    exact ⟨rfl,by omega⟩
  · have h0: signed c b i<0:=by
      by_cases hh:0≤signed c b i
      · have :=hiff.mpr hh;omega
      · omega
    have hn:0≤signed c b i+(10^r:Nat):=by omega
    unfold block
    rw [he]
    simp only [Nat.mul_one,Int.natCast_one,Int.mul_one]
    rw [Int.toNat_of_nonneg hn]
    exact ⟨rfl,by omega⟩

theorem pack_good (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat)
    (hr:h≤r) (hh:0<h) (hv:Valid h c b m) :
    Bounded (pack r h c b m) ∧ Full (pack r h c b m) := by
  induction m generalizing c b with
  | zero =>
    rcases hv with ⟨hb,hc,ht,hl⟩
    have hi:=hc 0 (by omega)
    have hp:1≤10^(h-1):=Nat.pow_pos (by decide)
    have h0:0≤signed c b 0:=by omega
    have he:(↑(signed c b 0).toNat:Int)=signed c b 0:=Int.toNat_of_nonneg h0
    have hlow:10^(h-1)≤(signed c b 0).toNat:=by omega
    have hhigh:(signed c b 0).toNat<10^h:=by omega
    exact ⟨⟨hhigh,trivial⟩,full_single _ _ hh hlow hhigh⟩
  | succ m ih =>
    have hf:=block_fits r h c b 0 hr (hv.1 1 (by omega)) (hv.2.1 0 (by omega))
    have htail:=ih (tail c) (tail b) (valid_tail h c b m hv)
    exact ⟨⟨hf.2,htail.1⟩,full_cons _ _ _ hf.2 htail.2⟩

theorem pack_num (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat)
    (hr:h≤r) (_hh:0<h) (hv:Valid h c b m) :
    (num (pack r h c b m):Int)+(b 0:Int)=V (10^r) c m := by
  induction m generalizing c b with
  | zero =>
    have hp:1≤10^(h-1):=Nat.pow_pos (by decide)
    have h0:0≤signed c b 0:=by have :=hv.2.2.2;omega
    change ((signed c b 0).toNat:Int)+(b 0:Int)=c 0
    rw [Int.toNat_of_nonneg h0]
    unfold signed
    omega
  | succ m ih =>
    have he:=(block_fits r h c b 0 hr (hv.1 1 (by omega)) (hv.2.1 0 (by omega))).1
    have htail:=ih (tail c) (tail b) (valid_tail h c b m hv)
    have H:=congrArg (fun z:Int=>(10^r:Nat)*z) htail
    simp only [Int.mul_add,tail] at H
    simp only [pack,num,V,Int.natCast_add,Int.natCast_mul,he,signed]
    omega

theorem block_reverse (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (i : Nat)
    (hr:h≤r) (hb:b (i+1)≤1)
    (hs:-(10^h:Nat)≤signed c b i ∧ signed c b i<(10^h:Nat) ∧
      (b (i+1)=0 ↔ 0≤signed c b i)) :
    (paddedReverse r (block r c b i):Int)=
      (10^(r-h):Nat)*shortRev h c b i+((10^r:Nat)-1:Nat)*(b (i+1):Nat) := by
  have hp:10^h≤10^r:=Nat.pow_le_pow_right (by decide : 0<10) hr
  have hp1:0<(10^r:Nat):=Nat.pow_pos (by decide)
  have he:=(block_fits r h c b i hr hb hs).1
  rcases hs with ⟨hlo,hhi,hiff⟩
  rcases (show b (i+1)=0 ∨ b (i+1)=1 by omega) with hd|hd
  · have h0:=hiff.mp hd
    have ha:(signed c b i).toNat<10^h:=by omega
    have hb1:block r c b i=(signed c b i).toNat:=by rw [hd] at he; simp at he;omega
    rw [hb1]
    unfold shortRev
    rw [if_pos hd,hd]
    have hrev:=reverse_high_zeros h (r-h) (signed c b i).toNat ha
    rw [show h+(r-h)=r by omega] at hrev
    rw [hrev]
    simp
  · have h0:signed c b i<0:=by
      by_cases hn:0≤signed c b i
      · have :=hiff.mpr hn;omega
      · omega
    let a:=(-signed c b i-1).toNat
    have hal:a<10^h:=by unfold a;omega
    have har:a<10^r:=by omega
    have hb1:block r c b i=10^r-1-a:=by
      rw [hd] at he
      simp at he
      unfold a
      omega
    rw [hb1]
    unfold shortRev
    rw [if_neg (by omega),hd]
    change (paddedReverse r (10^r-1-a):Int)=
      (10^(r-h):Nat)*(-(paddedReverse h a:Int))+(10^r-1:Nat)*(1:Nat)
    have hc:=reverse_complement r a har
    have hrp:=reverse_high_zeros h (r-h) a hal
    rw [show h+(r-h)=r by omega] at hrp
    rw [hrp] at hc
    simp only [Int.natCast_one,Int.mul_one,Int.mul_neg]
    omega

theorem response_tail (h : Nat) (c : Nat→Int) (b : Nat→Nat) :
    response h (tail c) (tail b)=tail (response h c b) := by
  funext i
  rfl

private theorem rev_alg (Z U R W p b c v : Int) (he:Z*U=R) :
    v+Z*b*W+Z*W*(U*p+(R-1)*b)=
      (p+Z*(b-c))*(W*R)+v+Z*c*(W*R) := by
  simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_one,Int.one_mul]
  rw [show Z*W*(U*p)=p*(W*R) by rw [←he];ac_rfl,
      show Z*W*(R*b)=Z*b*(W*R) by ac_rfl,
      show Z*W*b=Z*b*W by ac_rfl]
  omega

theorem pack_rev (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat)
    (hr:h≤r) (_hh:0<h) (hv:Valid h c b m) :
    (backwards (pack r h c b m):Int)=
      VR (10^r) (response h c b) m+(10^h:Nat)*(b 0:Nat)*(10^r:Nat)^m := by
  induction m generalizing c b with
  | zero =>
    have ht: b 1=0:=hv.2.2.1
    simp only [pack,backwards,scale,VR,Nat.zero_add,Nat.one_mul]
    unfold response shortRev
    rw [ht,if_pos rfl]
    simp only [Int.natCast_zero,Int.zero_sub,Int.mul_neg,Int.pow_zero,Nat.pow_zero,Int.natCast_one,Int.mul_one]
    omega
  | succ m ih =>
    have ht:=valid_tail h c b m hv
    have htail:=ih (tail c) (tail b) ht
    rw [response_tail] at htail
    have he:=block_reverse r h c b 0 hr (hv.1 1 (by omega)) (hv.2.1 0 (by omega))
    have hpower:10^h*10^(r-h)=10^r:=by rw [←Nat.pow_add,show h+(r-h)=r by omega]
    have hPower: (10^h:Nat)*(10^(r-h):Nat)=(10^r:Nat):=hpower
    have hp:0<10^r:=Nat.pow_pos (by decide)
    simp only [pack,backwards,pack_scale,Int.natCast_add,Int.natCast_mul,htail,he,VR,tail]
    rw [Int.natCast_pow (10^r) m]
    unfold response
    rw [show ((10^r-1:Nat):Int)=(10^r:Nat)-1 by omega,
      Int.pow_succ ((10^r:Nat):Int) m]
    have heq:((10^h:Nat):Int)*((10^(r-h):Nat):Int)=((10^r:Nat):Int):=by exact_mod_cast hPower
    exact rev_alg _ _ _ _ _ _ _ _ heq

theorem V_add (R : Nat) (c k : Nat→Int) (m : Nat) :
    V R (fun i=>c i+k i) m=V R c m+V R k m := by
  induction m generalizing c k with
  | zero => rfl
  | succ m ih =>
    change c 0+k 0+(R:Int)*V R (fun i=>tail c i+tail k i) m=
      c 0+(R:Int)*V R (tail c) m+(k 0+(R:Int)*V R (tail k) m)
    rw [ih,Int.mul_add]
    omega

theorem V_congr (R : Nat) (c k : Nat→Int) (m : Nat)
    (he:∀ i,i≤m→c i=k i) : V R c m=V R k m := by
  induction m generalizing c k with
  | zero => exact he 0 (by omega)
  | succ m ih =>
    unfold V
    rw [he 0 (by omega),ih (tail c) (tail k) (fun i hi=>he (i+1) (by omega))]

theorem V_snoc (R : Nat) (c : Nat→Int) (m : Nat) :
    V R c (m+1)=V R c m+c (m+1)*(R:Int)^(m+1) := by
  induction m generalizing c with
  | zero =>
    change c 0+(R:Int)*c 1=c 0+c 1*(R:Int)^1
    rw [show (1:Nat)=0+1 by decide,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_comm (R:Int)]
  | succ m ih =>
    change c 0+(R:Int)*V R (tail c) (m+1)=
      c 0+(R:Int)*V R (tail c) m+c (m+2)*(R:Int)^(m+2)
    rw [ih (tail c),Int.mul_add]
    change c 0+((R:Int)*V R (tail c) m+(R:Int)*(c (m+2)*(R:Int)^(m+1)))=_
    rw [show (R:Int)*(c (m+2)*(R:Int)^(m+1))=c (m+2)*(R:Int)^(m+2) by
      rw [show m+2=(m+1)+1 by omega,Int.pow_succ (R:Int) (m+1)];ac_rfl]
    omega

theorem VR_reflect (R : Nat) (c : Nat→Int) (m : Nat) :
    VR R c m=V R (fun i=>c (m-i)) m := by
  induction m generalizing c with
  | zero => simp [V,VR]
  | succ m ih =>
    rw [V_snoc]
    simp only [VR,ih,tail,show m+1-(m+1)=0 by omega]
    have hV:V R (fun i=>c (m+1-i)) m=V R (fun i=>c (m-i+1)) m:=by
      apply V_congr
      intro i hi
      congr 1
      omega
    rw [hV]
    omega

theorem actual_step (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat)
    (hr:h≤r) (hh:0<h) (hv:Valid h c b m) (hb0:b 0=0) :
    (step (num (pack r h c b m)):Int)=
      V (10^r) (fun i=>c i+response h c b (m-i)) m := by
  have hg:=pack_good r h c b m hr hh hv
  have hn:=pack_num r h c b m hr hh hv
  have hr1:=pack_rev r h c b m hr hh hv
  rw [hb0] at hn hr1
  simp only [Int.natCast_zero,Int.add_zero,Int.mul_zero,Int.zero_mul] at hn hr1
  rw [step,actual_reverse _ hg.1 hg.2,Int.natCast_add,hn,hr1,VR_reflect,←V_add]

#print axioms actual_step
#print axioms pack_rev
#print axioms pack_good
#print axioms pack_num
#print axioms block_reverse
end Fusion196.SmallSignedBlock
