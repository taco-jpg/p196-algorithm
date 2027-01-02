import P196.RenewalSourceObstructions.SourceRigidity.Padded

/-! Shorter all-high actual G-shadow ancestor of a Pal1 source.
This finite alias is not a recurrent Lychrel construction. -/
namespace Fusion196.PalHighTailAlias
open Lychrel196 X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass
set_option autoImplicit false
set_option maxHeartbeats 0
set_option warningAsError true

def P (k x : Nat) : Nat :=
  paddedReverse k x+10^k*(9+10*x)
def N (k x : Nat) : Nat :=
  10^(k+1)*x+(10^(k+1)-1)
def L (k : Nat) : Nat := 2*k+1
def F (k x : Nat) : Nat := (10^(L k)-1)+P k x

theorem prefix_bounds (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    10^(k-1)≤x ∧ x<2*10^(k-1) ∧ x<10^k := by
  have h1:10^(k-1)=100*10^(k-3):=by
    rw [show k-1=2+(k-3) by omega,Nat.pow_add]
  have h2:10^k=1000*10^(k-3):=by
    calc 10^k=10^(3+(k-3)) := by congr 1;omega
         _=_ := by rw [Nat.pow_add]
  rw [h1,h2]
  omega

theorem p_bounds (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    10^(L k-1)≤P k x ∧ P k x<10^(L k) ∧
    2*10^(L k)≤11*P k x ∧ 11*P k x<3*10^(L k) := by
  have hx:=prefix_bounds k x hk hxlo hxhi
  have hw:=paddedReverse_lt k x
  have hlo:=Nat.mul_le_mul_left (10^(k+1)) hxlo
  have hhi:=Nat.mul_le_mul_left (10^(k+1)) (show x+1≤186*10^(k-3) by omega)
  have hpow:10^(L k)=1000*(10^(k+1)*10^(k-3)):=by
    unfold L
    rw [←Nat.pow_add,show 2*k+1=3+(k+1+(k-3)) by omega,Nat.pow_add]
  have hpow0:10^(L k-1)=100*(10^(k+1)*10^(k-3)):=by
    unfold L
    rw [←Nat.pow_add,show 2*k+1-1=2+(k+1+(k-3)) by omega,Nat.pow_add]
  have hm:10^(k+1)*(185*10^(k-3))=185*(10^(k+1)*10^(k-3)):=by ac_rfl
  have hn:10^(k+1)*(186*10^(k-3))=186*(10^(k+1)*10^(k-3)):=by ac_rfl
  rw [hm] at hlo;rw [hn,Nat.mul_add,Nat.mul_one] at hhi
  have hp:P k x=10^(k+1)*x+9*10^k+paddedReverse k x:=by
    unfold P
    rw [Nat.pow_succ]
    simp only [Nat.mul_add]
    ac_rfl
  rw [hpow,hpow0,hp]
  have hs:10^(k+1)=10*10^k:=by rw [Nat.pow_succ,Nat.mul_comm]
  have hsum:9*10^k+paddedReverse k x<10^(k+1):=by rw [hs];omega
  omega

theorem p_reverse (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    reverse10 (P k x)=P k x := by
  have hx:=prefix_bounds k x hk hxlo hxhi
  have hr:=ordinary_reverse_three_blocks k 1 k (paddedReverse k x) 9 x
    (paddedReverse_lt _ _) (by decide) hx.2.2 (by omega) hx.1
  change reverse10 (P k x)=paddedReverse k x+10^k*(paddedReverse 1 9+10*paddedReverse k (paddedReverse k x)) at hr
  rw [reverse_involution _ _ hx.2.2] at hr
  simpa [P,reverse_one] using hr

theorem p_units (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    P k x%10=1 := by
  have hx:=prefix_bounds k x hk hxlo hxhi
  have hX:x=(x-10^(k-1))+10^(k-1)*1:=by omega
  have hv:=reverse_blocks (k-1) 1 (x-10^(k-1)) 1 (by omega) (by decide)
  rw [←hX,show k-1+1=k by omega,reverse_one] at hv
  simp only [Nat.reduceMod,Nat.pow_one] at hv
  have hpow:10^k%10=0:=by
    rw [show k=k-1+1 by omega,Nat.pow_succ,Nat.mul_mod];simp
  unfold P
  rw [hv]
  simp [Nat.add_mod,Nat.mul_mod,hpow]

theorem n_bounds (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    10^(L k-1)≤N k x ∧ N k x<10^(L k) := by
  have hx:=prefix_bounds k x hk hxlo hxhi
  have hlo:=Nat.mul_le_mul_left (10^(k+1)) hx.1
  have hhi:=Nat.mul_le_mul_left (10^(k+1)) (show x+1≤10^k by omega)
  have hpow:10^(k+1)*10^k=10^(L k):=by rw [←Nat.pow_add];congr 1;unfold L;omega
  have hpow0:10^(k+1)*10^(k-1)=10^(L k-1):=by rw [←Nat.pow_add];congr 1;unfold L;omega
  rw [hpow0] at hlo
  rw [Nat.mul_add,Nat.mul_one,hpow] at hhi
  unfold N
  have hp:0<10^(k+1):=Nat.pow_pos (by decide)
  omega

theorem first_clock (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    step (N k x)=F k x := by
  have hx:=prefix_bounds k x hk hxlo hxhi
  have hn:=n_bounds k x hk hxlo hxhi
  have hr:=reverse_blocks (k+1) k (10^(k+1)-1) x
    (by have hp:0<10^(k+1):=Nat.pow_pos (by decide);omega) hx.2.2
  rw [show k+1+k=L k by unfold L;omega,Nat.add_comm (10^(k+1)-1),←N,reverse_nines] at hr
  have hrev:=reverse_canonical (L k) (N k x) (by unfold L;omega) hn.1 hn.2
  rw [hr] at hrev
  unfold step
  rw [hrev]
  unfold F P N
  have hp:0<10^(k+1):=Nat.pow_pos (by decide)
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.pow_add,show k+(k+1)=L k by unfold L;omega]
  rw [show 10^k*(9+10*x)=9*10^k+10^(k+1)*x by rw [Nat.pow_succ];simp only [Nat.mul_add];ac_rfl]
  have hpower:10^(k+1)=10*10^k:=by rw [Nat.pow_succ,Nat.mul_comm]
  have hpowle:10^k≤10^(L k):=Nat.pow_le_pow_right (by decide : 0<10) (by unfold L;omega)
  omega

theorem second_clock (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    step (F k x)=11*P k x := by
  have hp:=p_bounds k x hk hxlo hxhi
  have hu:=p_units k x hk hxlo hxhi
  have hpal:=p_reverse k x hk hxlo hxhi
  have hrev:=reverse_canonical (L k) (P k x) (by unfold L;omega) hp.1 hp.2.1
  rw [hpal] at hrev
  have hrpre:=reverse_predecessor_unit (L k-1) (P k x) (by omega)
  rw [show L k-1+1=L k by unfold L;omega,←hrev] at hrpre
  have hF : F k x= (P k x-1)+10^(L k)*1:=by
    unfold F
    have hg:0<10^(L k):=Nat.pow_pos (by decide)
    have hh:0<10^(L k-1):=Nat.pow_pos (by decide)
    omega
  have hflo:10^(L k)≤F k x:=by rw [hF];omega
  have hfhi:F k x<10^(L k+1):=by
    rw [hF,Nat.mul_one,Nat.pow_succ]
    omega
  have hrF:=reverse_canonical (L k+1) (F k x) (by omega) (by simpa) hfhi
  rw [hF,reverse_blocks (L k) 1 (P k x-1) 1 (by omega) (by decide),reverse_one] at hrF
  simp only [Nat.reduceMod,Nat.pow_one] at hrF
  unfold step
  rw [hF,hrF,Nat.mul_one]
  have hg:10^(L k)=10^(L k-1)*10:=by rw [←Nat.pow_succ];congr 1 <;> unfold L <;> omega
  omega

theorem rep_clock (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    step (10*P k x)=11*P k x := by
  have hp:=p_bounds k x hk hxlo hxhi
  have hrev:=reverse_canonical (L k) (P k x) (by unfold L;omega) hp.1 hp.2.1
  rw [p_reverse k x hk hxlo hxhi] at hrev
  have he:reverse10 (10*P k x)=paddedReverse (1+L k) (10*P k x):=by
    apply reverse_canonical
    · omega
    · rw [show 1+L k-1=1+(L k-1) by unfold L;omega,Nat.pow_add]
      exact Nat.mul_le_mul_left 10 hp.1
    · rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_left hp.2.1 (by decide)
  unfold step
  rw [he,show 10*P k x=10^1*P k x by rfl,reverse_low_zeros 1 (L k) _ hp.2.1,←hrev]
  omega


theorem pow_units (k : Nat) (hk:0<k) : 10^k%10=0 := by
  rw [show k=k-1+1 by omega,Nat.pow_succ,Nat.mul_mod]
  simp

theorem alias_safe (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    ¬Palindrome (N k x) ∧ ¬Palindrome (F k x) ∧
      ¬Palindrome (11*P k x) ∧ ¬Palindrome (10*P k x) := by
  have hn : N k x%10=9 := by
    unfold N
    have h1 : (10^(k+1)-1)%10=9 := by
      have hp:10^(k+1)%10=0:=pow_units _ (by omega)
      have hs:0<10^(k+1):=Nat.pow_pos (by decide)
      omega
    simp [Nat.add_mod,Nat.mul_mod,pow_units (k+1) (by omega),h1]
  have hp:=p_units k x hk hxlo hxhi
  have hf : F k x%10=0 := by
    unfold F
    have h1 : (10^(L k)-1)%10=9 := by
      have he:=pow_units (L k) (by unfold L;omega)
      have hz:0<10^(L k):=Nat.pow_pos (by decide)
      omega
    simp [Nat.add_mod,hp,h1]
  have hq : 11*P k x%10=1 := by simp [Nat.mul_mod,hp]
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    have hs:=first_clock k x hk hxlo hxhi
    unfold step at hs
    unfold Palindrome at he
    rw [he] at hs
    have ht:=congrArg (fun n:Nat=>n%10) hs
    simp [Nat.add_mod,hn,hf] at ht
  · intro he
    have hs:=second_clock k x hk hxlo hxhi
    unfold step at hs
    unfold Palindrome at he
    rw [he] at hs
    have ht:=congrArg (fun n:Nat=>n%10) hs
    simp [Nat.add_mod,hf,hq] at ht
  · let Q:=11*P k x
    let T:=10^(L k)
    have hb:=p_bounds k x hk hxlo hxhi
    have h1 : 2*T≤Q:=hb.2.2.1
    have h2 : Q<3*T:=hb.2.2.2
    have h3:Q=(Q-2*T)+T*2:=by omega
    have hr:=reverse_canonical (L k+1) Q (by omega)
      (by change T≤Q;omega) (by rw [Nat.pow_succ];change Q<T*10;omega)
    rw [h3] at hr
    change reverse10 ((Q-2*T)+10^(L k)*2)=paddedReverse (L k+1) ((Q-2*T)+10^(L k)*2) at hr
    rw [reverse_blocks (L k) 1 (Q-2*T) 2 (by change Q-2*T<T;omega) (by decide),reverse_one] at hr
    rw [←h3] at hr
    intro he
    change reverse10 Q=Q at he
    rw [he] at hr
    have ht:=congrArg (fun n:Nat=>n%10) hr
    change Q%10=_ at ht
    change Q%10=1 at hq
    simp [Nat.add_mod,Nat.mul_mod,hq] at ht
  · intro he
    have hs:=rep_clock k x hk hxlo hxhi
    unfold step at hs
    unfold Palindrome at he
    rw [he] at hs
    have ht:=congrArg (fun n:Nat=>n%10) hs
    simp [Nat.add_mod,Nat.mul_mod,hq] at ht

theorem width_from_bounds (k n : Nat) (hk:0<k)
    (hl:10^(k-1)≤n) (hh:n<10^k) : decimalLength n=k := by
  have hp:0<10^(k-1):=Nat.pow_pos (by decide)
  have hb:=decimalLength_bounds n (by omega)
  by_cases he:decimalLength n=k
  · exact he
  · rcases Nat.lt_or_gt_of_ne he with ht|ht
    · have le:10^(decimalLength n)≤10^(k-1):=
        Nat.pow_le_pow_right (by decide : 0<10) (by omega)
      omega
    · have le:10^k≤10^(decimalLength n-1):=
        Nat.pow_le_pow_right (by decide : 0<10) (by omega)
      omega

theorem alias_widths (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    decimalLength (N k x)=L k ∧ decimalLength (F k x)=L k+1 ∧
      decimalLength (11*P k x)=L k+1 ∧ decimalLength (10*P k x)=L k+1 := by
  have hn:=n_bounds k x hk hxlo hxhi
  have hp:=p_bounds k x hk hxlo hxhi
  refine ⟨width_from_bounds _ _ (by unfold L;omega) hn.1 hn.2,?_,?_,?_⟩
  · apply width_from_bounds _ _ (by omega)
    · unfold F
      simp only [Nat.add_sub_cancel]
      have hz:0<10^(L k-1):=Nat.pow_pos (by decide)
      omega
    · rw [Nat.pow_succ]
      unfold F
      omega
  · apply width_from_bounds _ _ (by omega)
    · simp only [Nat.add_sub_cancel];omega
    · rw [Nat.pow_succ];omega
  · apply width_from_bounds _ _ (by omega)
    · rw [Nat.add_sub_cancel,show L k=L k-1+1 by unfold L;omega,Nat.pow_succ]
      have hm:=Nat.mul_le_mul_left 10 hp.1
      simpa [Nat.mul_comm] using hm
    · rw [Nat.pow_succ,Nat.mul_comm (10^(L k)) 10]
      exact Nat.mul_lt_mul_of_pos_left hp.2.1 (by decide)

theorem safe_alias (k x : Nat) (hk:3≤k)
    (hxlo:185*10^(k-3)≤x) (hxhi:x<186*10^(k-3)) :
    step (step (N k x))=step (10*P k x) ∧
    ¬Palindrome (N k x) ∧ ¬Palindrome (step (N k x)) ∧
    ¬Palindrome (10*P k x) ∧ ¬Palindrome (step (10*P k x)) := by
  rw [first_clock k x hk hxlo hxhi,second_clock k x hk hxlo hxhi,rep_clock k x hk hxlo hxhi]
  have hs:=alias_safe k x hk hxlo hxhi
  exact ⟨rfl,hs.1,hs.2.1,hs.2.2.2,hs.2.2.1⟩

#print axioms first_clock
#print axioms second_clock
#print axioms rep_clock
#print axioms alias_safe
#print axioms alias_widths
#print axioms safe_alias

end Fusion196.PalHighTailAlias
