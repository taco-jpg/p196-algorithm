import IndependentGapRankRelay
import P196.Foundations.SafeComponent

namespace Fusion196.CentralPalCascade
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def U (v m : Nat) := 10^(2*v+m+2)
def W (v m : Nat) := 10^v*(10^m-1)
def poly (v m A B : Nat) := A*(U v m+1)+B*W v m

def word (v m a A B : Nat) : List Block :=
  [(v,A),(m,10^m-B),(a+2,B-1),(v-a,0),(a,A)]

theorem factor_blocks (H B : Nat) (hH:0<H) (hB:0<B) (hh:B<H) :
    H-B+H*(B-1)=(H-1)*B := by
  have h1:=congrArg (fun t=>H*t) (Nat.sub_add_cancel (show 1≤B by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun t=>t*B) (Nat.sub_add_cancel (show 1≤H by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  omega

theorem central_rev (d m B : Nat) (hd:0<d) (hm:d≤m)
    (hlo:10^(d-1)≤B-1) (hB:0<B) (hhi:B<10^d) :
    paddedReverse d (B-1)+10^d*paddedReverse m (10^m-B)=
      (10^m-1)*(10^d-paddedReverse d (B-1)) := by
  have hH:0<10^m:=Nat.pow_pos (by decide)
  have hbd:B<10^m := Nat.lt_of_lt_of_le hhi
    (Nat.pow_le_pow_right (by decide : 0<10) hm)
  let xs:List Block:=[(m,10^m-B),(d,B-1)]
  have hb:Bounded xs := ⟨by omega,by omega,True.intro⟩
  have hf:Full xs := full_cons m (10^m-B) _ (by omega) (full_single d (B-1) hd hlo (by omega))
  have hn:num xs=(10^m-1)*B := by
    change 10^m-B+10^m*(B-1+10^d*0)=(10^m-1)*B
    simp only [Nat.mul_zero,Nat.add_zero]
    exact factor_blocks _ _ hH hB hbd
  have hrev:=Fusion196.IndependentGapRankRelay.reverse_factor d (m-d) B hd hB
    (by rw [show d+(m-d)=m by omega]; exact hbd) hlo (by omega)
  rw [show d+(m-d)=m by omega,←hn,actual_reverse _ hb hf] at hrev
  simpa [xs,backwards,scale] using hrev

theorem power_u (v m a : Nat) (hav:a≤v) :
    10^v*(10^m*(10^(a+2)*10^(v-a)))=U v m := by
  unfold U
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  congr 1
  omega

theorem word_bound (v m a A B : Nat)
    (hav:a≤v) (hm:a+2≤m) (hA:A<10^a) (hB:0<B) (hhi:B<10^(a+2)) :
    Bounded (word v m a A B) := by
  have hAv:=Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide :0<10) hav)
  have hBm:=Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide :0<10) hm)
  exact ⟨hAv,by omega,by omega,Nat.pow_pos (by decide),hA,True.intro⟩

theorem word_full (v m a A B : Nat) (ha:0<a)
    (hav:a≤v) (hm:a+2≤m) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hB:0<B) (hhi:B<10^(a+2)) :
    Full (word v m a A B) := by
  have hAv:=Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide :0<10) hav)
  have hBm:=Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide :0<10) hm)
  unfold word
  exact full_cons _ _ _ hAv
    (full_cons _ _ _ (by omega) (full_cons _ _ _ (by omega)
      (full_cons _ _ _ (Nat.pow_pos (by decide)) (full_single a A ha hlo hA))))

theorem word_num (v m a A B : Nat)
    (hav:a≤v) (hm:a+2≤m) (hB:0<B) (hhi:B<10^(a+2)) :
    num (word v m a A B)=poly v m A B := by
  have hBm:=Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide :0<10) hm)
  have hc:=factor_blocks (10^m) B (Nat.pow_pos (by decide)) hB hBm
  have he:num (word v m a A B)=A+10^v*((10^m-B)+10^m*(B-1))+
      U v m*A := by
    simp only [word,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
    rw [←power_u v m a hav]
    ac_rfl
  rw [he,hc]
  unfold poly W
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem word_back (v m a A B : Nat)
    (hav:a≤v) (hm:a+2≤m) (hA:A<10^a)
    (hBlo:10^((a+2)-1)≤B-1) (hB:0<B) (hhi:B<10^(a+2)) :
    backwards (word v m a A B)=
      poly v m (paddedReverse a A) (10^(a+2)-paddedReverse (a+2) (B-1)) := by
  have hpow:10^(v-a)*10^a=10^v := by
    rw [←Nat.pow_add,show v-a+a=v by omega]
  have hAref:=reverse_high_zeros a (v-a) A hA
  rw [show a+(v-a)=v by omega] at hAref
  have he:backwards (word v m a A B)=
      paddedReverse a A+10^v*(paddedReverse (a+2) (B-1)+10^(a+2)*paddedReverse m (10^m-B))+
      U v m*paddedReverse a A := by
    simp only [word,backwards,scale,reverse_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      Nat.mul_one,Nat.one_mul,hAref,Nat.mul_add]
    rw [←power_u v m a hav,←hpow]
    ac_rfl
  rw [he,central_rev (a+2) m B (by omega) hm hBlo hB hhi]
  unfold poly W
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

/-- Exact original reversal of a separated central repunit packet. -/
theorem poly_rev (v m a A B : Nat) (ha:0<a)
    (hav:a≤v) (hm:a+2≤m) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hBlo:10^((a+2)-1)≤B-1) (hB:0<B) (hhi:B<10^(a+2)) :
    reverse10 (poly v m A B)=
      poly v m (paddedReverse a A) (10^(a+2)-paddedReverse (a+2) (B-1)) := by
  rw [←word_num v m a A B hav hm hB hhi,
    actual_reverse _ (word_bound v m a A B hav hm hA hB hhi)
      (word_full v m a A B ha hav hm hlo hA hB hhi)]
  exact word_back v m a A B hav hm hA hBlo hB hhi

theorem poly_add (v m A B C D : Nat) :
    poly v m A B+poly v m C D=poly v m (A+C) (B+D) := by
  simp [poly,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem poly_scale (v m k A B : Nat) :
    k*poly v m A B=poly v m (k*A) (k*B) := by
  simp [poly,Nat.mul_add,Nat.mul_assoc]
theorem W_pos (v m : Nat) (hm:6≤m) : 0<W v m := by
  have h:10≤10^m := Nat.pow_le_pow_right (by decide :0<10) (show 1≤m by omega)
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
theorem poly_lt (v m A B C D : Nat) (hm:6≤m) (hA:A≤C) (hB:B<D) :
    poly v m A B<poly v m C D := by
  have h1:=Nat.mul_le_mul_right (U v m+1) hA
  have h2:=Nat.mul_lt_mul_of_pos_right hB (W_pos v m hm)
  unfold poly
  omega

-- The exact cap data are finite decimal reversals of short coefficient blocks.
private theorem r29 : paddedReverse 2 29=92 := by decide +kernel
private theorem r110 : paddedReverse 3 110=11 := by decide +kernel
private theorem c3212 : 10^4-paddedReverse 4 (3212-1)=8877 := by decide +kernel
private theorem c10090 : 10^5-paddedReverse 5 (10090-1)=1999 := by decide +kernel
private theorem r220 : paddedReverse 3 220=22 := by decide +kernel
private theorem r440 : paddedReverse 3 440=44 := by decide +kernel
private theorem r880 : paddedReverse 3 880=88 := by decide +kernel
private theorem c10990 : 10^5-paddedReverse 5 (10990-1)=1099 := by decide +kernel
private theorem c21880 : 10^5-paddedReverse 5 (21880-1)=2188 := by decide +kernel
private theorem c43660 : 10^5-paddedReverse 5 (43660-1)=4366 := by decide +kernel
private theorem c87220 : 10^5-paddedReverse 5 (87220-1)=8722 := by decide +kernel
private theorem r121 : paddedReverse 3 121=121 := by decide +kernel
private theorem r242 : paddedReverse 3 242=242 := by decide +kernel
private theorem r484 : paddedReverse 3 484=484 := by decide +kernel
private theorem r968 : paddedReverse 3 968=869 := by decide +kernel
private theorem c12089 : 10^5-paddedReverse 5 (12089-1)=11979 := by decide +kernel
private theorem c24068 : 10^5-paddedReverse 5 (24068-1)=23958 := by decide +kernel
private theorem c48026 : 10^5-paddedReverse 5 (48026-1)=47916 := by decide +kernel
private theorem c95942 : 10^5-paddedReverse 5 (95942-1)=85041 := by decide +kernel

theorem rev_A (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 29 3212)=poly v m 92 8877 := by
  rw [poly_rev v m 2 29 3212 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r29,c3212]
theorem rev_B (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 110 10090)=poly v m 11 1999 := by
  rw [poly_rev v m 3 110 10090 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r110,c10090]

theorem rev_P1 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 110 10990)=poly v m 11 1099 := by
  rw [poly_rev v m 3 110 10990 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r110,c10990]
theorem rev_P2 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 220 21880)=poly v m 22 2188 := by
  rw [poly_rev v m 3 220 21880 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r220,c21880]
theorem rev_P4 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 440 43660)=poly v m 44 4366 := by
  rw [poly_rev v m 3 440 43660 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r440,c43660]
theorem rev_P8 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 880 87220)=poly v m 88 8722 := by
  rw [poly_rev v m 3 880 87220 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r880,c87220]

theorem rev_Y1 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 121 12089)=poly v m 121 11979 := by
  rw [poly_rev v m 3 121 12089 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r121,c12089]
theorem rev_Y2 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 242 24068)=poly v m 242 23958 := by
  rw [poly_rev v m 3 242 24068 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r242,c24068]
theorem rev_Y4 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 484 48026)=poly v m 484 47916 := by
  rw [poly_rev v m 3 484 48026 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r484,c48026]
theorem rev_Y8 (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (poly v m 968 95942)=poly v m 869 85041 := by
  rw [poly_rev v m 3 968 95942 (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide),r968,c95942]

def A0 (v m : Nat) := poly v m 29 3212
def B0 (v m : Nat) := poly v m 110 10090
def P1 (v m : Nat) := poly v m 11 1099
def P2 (v m : Nat) := poly v m 22 2188
def P4 (v m : Nat) := poly v m 44 4366
def P8 (v m : Nat) := poly v m 88 8722
def Y1 (v m : Nat) := poly v m 121 12089
def Y2 (v m : Nat) := poly v m 242 24068
def Y4 (v m : Nat) := poly v m 484 48026
def Y8 (v m : Nat) := poly v m 968 95942

theorem pal_Ps (v m : Nat) (hv:6≤v) (hm:6≤m) :
    Palindrome (P1 v m) ∧ Palindrome (P2 v m) ∧
    Palindrome (P4 v m) ∧ Palindrome (P8 v m) := by
  unfold Palindrome P1 P2 P4 P8
  refine ⟨?_,?_,?_,?_⟩
  · rw [poly_rev v m 2 11 1099 (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      show paddedReverse 2 11=11 by decide +kernel,
      show 10^4-paddedReverse 4 (1099-1)=1099 by decide +kernel]
  · rw [poly_rev v m 2 22 2188 (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      show paddedReverse 2 22=22 by decide +kernel,
      show 10^4-paddedReverse 4 (2188-1)=2188 by decide +kernel]
  · rw [poly_rev v m 2 44 4366 (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      show paddedReverse 2 44=44 by decide +kernel,
      show 10^4-paddedReverse 4 (4366-1)=4366 by decide +kernel]
  · rw [poly_rev v m 2 88 8722 (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      show paddedReverse 2 88=88 by decide +kernel,
      show 10^4-paddedReverse 4 (8722-1)=8722 by decide +kernel]

theorem cascade_steps (v m : Nat) (hv:6≤v) (hm:6≤m) :
    step (A0 v m)=Y1 v m ∧ step (B0 v m)=Y1 v m ∧
    step (10*P1 v m)=Y1 v m ∧ step (Y1 v m)=Y2 v m ∧
    step (10*P2 v m)=Y2 v m ∧ step (Y2 v m)=Y4 v m ∧
    step (10*P4 v m)=Y4 v m ∧ step (Y4 v m)=Y8 v m ∧
    step (10*P8 v m)=Y8 v m := by
  unfold A0 B0 P1 P2 P4 P8 Y1 Y2 Y4 Y8 step
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rev_A v m hv hm,poly_add]
  · rw [rev_B v m hv hm,poly_add]
  · rw [poly_scale,rev_P1 v m hv hm,poly_add]
  · rw [rev_Y1 v m hv hm,poly_add]
  · rw [poly_scale,rev_P2 v m hv hm,poly_add]
  · rw [rev_Y2 v m hv hm,poly_add]
  · rw [poly_scale,rev_P4 v m hv hm,poly_add]
  · rw [rev_Y4 v m hv hm,poly_add]
  · rw [poly_scale,rev_P8 v m hv hm,poly_add]

theorem cascade_safe (v m : Nat) (hv:6≤v) (hm:6≤m) :
    ¬Palindrome (A0 v m) ∧ ¬Palindrome (B0 v m) ∧
    ¬Palindrome (10*P1 v m) ∧ ¬Palindrome (Y1 v m) ∧
    ¬Palindrome (10*P2 v m) ∧ ¬Palindrome (Y2 v m) ∧
    ¬Palindrome (10*P4 v m) ∧ ¬Palindrome (Y4 v m) ∧
    ¬Palindrome (10*P8 v m) ∧ ¬Palindrome (Y8 v m) := by
  unfold A0 B0 P1 P2 P4 P8 Y1 Y2 Y4 Y8 Palindrome
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rev_A v m hv hm]
    exact Nat.ne_of_gt (poly_lt v m 29 3212 92 8877 hm (by decide) (by decide))
  · rw [rev_B v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 11 1999 110 10090 hm (by decide) (by decide))
  · rw [poly_scale,rev_P1 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 11 1099 110 10990 hm (by decide) (by decide))
  · rw [rev_Y1 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 121 11979 121 12089 hm (by decide) (by decide))
  · rw [poly_scale,rev_P2 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 22 2188 220 21880 hm (by decide) (by decide))
  · rw [rev_Y2 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 242 23958 242 24068 hm (by decide) (by decide))
  · rw [poly_scale,rev_P4 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 44 4366 440 43660 hm (by decide) (by decide))
  · rw [rev_Y4 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 484 47916 484 48026 hm (by decide) (by decide))
  · rw [poly_scale,rev_P8 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 88 8722 880 87220 hm (by decide) (by decide))
  · rw [rev_Y8 v m hv hm]
    exact Nat.ne_of_lt (poly_lt v m 869 85041 968 95942 hm (by decide) (by decide))

#print axioms poly_rev
#print axioms pal_Ps
#print axioms cascade_steps
#print axioms cascade_safe
end Fusion196.CentralPalCascade
