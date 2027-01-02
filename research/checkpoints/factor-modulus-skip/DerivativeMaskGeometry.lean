import RunDerivativeOracle

namespace Fusion196.DerivativeMaskGeometry
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

def changeTop (a : Nat) (rs : List Run) : List Run :=
  match rs with
  | []=>[]
  | [(h,g)]=>[(h,g+a-3)]
  | (h,g)::r::rs=>(h,g)::changeTop a (r::rs)

theorem changeTop_mask (a : Nat) (rs : List Run) :
    mask (changeTop a rs)=mask rs := by
  induction rs with
  | nil=>rfl
  | cons z rs ih=>
    rcases z with ⟨h,g⟩
    cases rs with
    | nil=>simp [changeTop,mask_cons,mask,maskWord,num]
    | cons r rs=>
      simp only [changeTop,mask_cons,ih]

theorem changeTop_length (a h g : Nat) (rs : List Run) (ha:2≤a)
    (hr:Good (a+2) ((h,g)::rs)) :
    1+length (changeTop a ((h,g)::rs))=length ((h,g)::rs)+(a-2) := by
  induction rs generalizing h g with
  | nil=>
    have hg:=hr.2.1
    simp [changeTop,length]
    omega
  | cons z rs ih=>
    rcases z with ⟨h',g'⟩
    have he:=ih h' g' hr.2.2
    simp only [changeTop,length] at *
    omega

private theorem good_mono (a b : Nat) (rs : List Run) (hab:a≤b) (hr:Good b rs) :
    Good a rs := by
  induction rs with
  | nil=>trivial
  | cons z rs ih=>
    rcases z with ⟨h,g⟩
    exact ⟨by have :=hr.1;omega,by have :=hr.2.1;omega,ih hr.2.2⟩

theorem changeTop_good (a h g : Nat) (rs : List Run) (ha:2≤a)
    (hr:Good (a+2) ((h,g)::rs)) :
    Good (a+1) (changeTop a ((h,g)::rs)) := by
  induction rs generalizing h g with
  | nil=>
    have hh:=hr.1
    have hg:=hr.2.1
    simp only [changeTop,Good]
    exact ⟨by omega,by omega,True.intro⟩
  | cons z rs ih=>
    rcases z with ⟨h',g'⟩
    have hh:=hr.1
    have hg:=hr.2.1
    exact ⟨by omega,by omega,ih h' g' hr.2.2⟩

/-- A pal mask has equal true low and high zero stocks.  Its
topmost 9-run supplies a contiguous high interval. -/
def highGap : List Run → Nat
  | []=>0
  | [(_,g)]=>g
  | _::r::rs=>highGap (r::rs)

def highRun : List Run → Nat
  | []=>0
  | [(h,_)]=>h
  | _::r::rs=>highRun (r::rs)

theorem highest_pair_bound (h g : Nat) (rs : List Run) :
    let L:=length ((h,g)::rs)
    let G:=highGap ((h,g)::rs)
    let H:=highRun ((h,g)::rs)
    10^(L-G)-10^(L-G-H)≤mask ((h,g)::rs) ∧
      mask ((h,g)::rs)<10^(L-G) ∧ G+H≤L := by
  induction rs generalizing h g with
  | nil=>
    simp only [length,highGap,highRun,mask_cons,mask,maskWord,num,Nat.mul_zero,Nat.add_zero]
    rw [show h+g-g=h by omega,Nat.sub_self,Nat.pow_zero]
    exact ⟨Nat.le_refl _, by have :=pow_pos h;omega,by omega⟩
  | cons z rs ih=>
    rcases z with ⟨h',g'⟩
    let L:=length ((h',g')::rs)
    let G:=highGap ((h',g')::rs)
    let H:=highRun ((h',g')::rs)
    let P:=10^(h+g)
    let t:=mask ((h',g')::rs)
    obtain ⟨hlo,hhi,hG⟩:=ih h' g'
    change 10^(L-G)-10^(L-G-H)≤t at hlo
    change t<10^(L-G) at hhi
    change G+H≤L at hG
    change 10^(h+g+L-G)-10^(h+g+L-G-H)≤mask ((h,g)::(h',g')::rs) ∧
      mask ((h,g)::(h',g')::rs)<10^(h+g+L-G) ∧ G+H≤h+g+L
    rw [mask_cons]
    have hp1:10^(h+g+L-G)=P*10^(L-G):=by
      unfold P;rw [←Nat.pow_add,show h+g+(L-G)=h+g+L-G by omega]
    have hp2:10^(h+g+L-G-H)=P*10^(L-G-H):=by
      unfold P;rw [←Nat.pow_add,show h+g+(L-G-H)=h+g+L-G-H by omega]
    rw [hp1,hp2,←Nat.mul_sub_left_distrib]
    have hh:=Nat.mul_le_mul_left P hlo
    have hpositive : 0<10^h := pow_pos h
    have hP:10^h≤P:=Nat.pow_le_pow_right (by decide :0<10) (by omega)
    have hk:=Nat.mul_le_mul_left P (show t+1≤10^(L-G) by omega)
    simp only [Nat.mul_add,Nat.mul_one] at hk
    change P*(10^(L-G)-10^(L-G-H))≤10^h-1+P*t ∧
      10^h-1+P*t<P*10^(L-G) ∧ G+H≤h+g+L
    omega


theorem highest_run_good (c h g : Nat) (rs : List Run)
    (hr:Good c ((h,g)::rs)) : c≤highRun ((h,g)::rs) := by
  induction rs generalizing h g with
  | nil=>exact hr.1
  | cons z rs ih=>
    rcases z with ⟨h',g'⟩
    exact ih h' g' hr.2.2

/-- The physical high gap is j+1: the mask is symmetric at
padded M−1, but the run list includes the extra source leading
zero.  The actual high stock is then exactly at exponent L−1. -/
theorem mask_interval (a j h g : Nat) (rs : List Run)
    (ha:2≤a) (hr:Good (a+2) ((h,g)::rs))
    (hG:highGap ((h,g)::rs)=j+1) :
    let L:=length ((h,g)::rs)
    let Z:=10^j*mask ((h,g)::rs)
    a+3≤L ∧ 10^(L-1)-10^(L-a-3)≤Z ∧ Z<10^(L-1) := by
  let L:=length ((h,g)::rs)
  let G:=highGap ((h,g)::rs)
  let H:=highRun ((h,g)::rs)
  let t:=mask ((h,g)::rs)
  obtain ⟨hl,hu,hh⟩:=highest_pair_bound h g rs
  change 10^(L-G)-10^(L-G-H)≤t at hl
  change t<10^(L-G) at hu
  change G+H≤L at hh
  have hH:a+2≤H:=highest_run_good (a+2) h g rs hr
  have hGG:G=j+1:=hG
  have h1:=Nat.mul_le_mul_left (10^j) hl
  rw [Nat.mul_sub_left_distrib,←Nat.pow_add,←Nat.pow_add,
    show j+(L-G)=L-1 by omega,
    show j+(L-G-H)=L-1-H by omega] at h1
  have h2:=Nat.mul_lt_mul_of_pos_left hu (pow_pos j)
  rw [←Nat.pow_add,show j+(L-G)=L-1 by omega] at h2
  have h3:10^(L-1-H)≤10^(L-a-3):=
    Nat.pow_le_pow_right (by decide :0<10) (by omega)
  change a+3≤L ∧ 10^(L-1)-10^(L-a-3)≤10^j*t ∧ 10^j*t<10^(L-1)
  omega

#print axioms mask_interval
#print axioms changeTop_mask
#print axioms changeTop_length
#print axioms changeTop_good
#print axioms highest_pair_bound
end Fusion196.DerivativeMaskGeometry
