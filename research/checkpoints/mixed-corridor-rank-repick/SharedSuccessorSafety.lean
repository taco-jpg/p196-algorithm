import CorridorRankRepick
namespace Fusion196.CorridorRankRepick
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 300000

/-- The shared successor is itself safe: leading digit 8, units 7.
This guards the entire finite common-future packet, not an additional clock. -/
theorem common_next_safe (r n : Nat) :
    ¬Palindrome (step (num (word r (s5 r) n))) := by
  let w:=(word r (s5 r) n)
  let a:=uniform r (vals (s5 r) n)
  let h:=width a
  let T:=10^h
  let y:=step (num w)
  have hT:0<T:=Nat.pow_pos (by decide)
  have ha : Bounded a := uniform_bound _ _ (vals_bound r n (s5 r) (cells_s5 r))
  have hnum:num w=num a+175*T := by
    change num (a++cap 3 175)=num a+175*T
    rw [num_append,cap_num _ _ (by decide),scale_eq]
    change num a+T*175=_
    rw [Nat.mul_comm T]
  have hlow:num a<T := num_lt _ ha
  let tail:=uniform r ((X r-176)::(reps (s5 r).mid n++(s5 r).hi))++cap 3 175
  have hw:w=(sz r,66)::tail := rfl
  have ht:Bounded tail := by
    have hh:=bound_s5 r n
    rw [←show w=word r (s5 r) n by rfl,hw] at hh
    exact hh.2
  have he:width tail+r=h := by
    have hf:width w=h+3 := by
      change width (a++cap 3 175)=h+3
      rw [width_append,cap_width]
    rw [hw] at hf
    change sz r+width tail=h+3 at hf
    unfold sz at hf
    omega
  have hb:backwards tail<10^(width tail) := by
    rw [←padded_num _ ht]
    exact paddedReverse_lt _ _
  have htel:10^(width tail)≤T := by
    change 10^(width tail)≤10^h
    rw [←he,Nat.pow_add]
    have hv:=v_pos r
    exact Nat.le_mul_of_pos_right _ hv
  have hback:backwards w=backwards tail+660*T := by
    rw [hw]
    change backwards tail+scale tail*paddedReverse (sz r) 66=_
    rw [rev_small _ _ (by decide),show paddedReverse 3 66=660 by decide +kernel,scale_eq]
    have heq:10^(width tail)*V r=T := by
      change 10^(width tail)*10^r=10^h
      rw [←Nat.pow_add,he]
    calc
      _=backwards tail+660*(10^(width tail)*V r) := by ac_rfl
      _=_ := by rw [heq]
  have hy:y=num a+175*T+(backwards tail+660*T) := by
    change step (num w)=_
    rw [step,actual_reverse _ (bound_s5 r n) (full_s5 r n),hnum,hback]
  have hylo:800*T≤y := by omega
  have hyhi:y<900*T := by omega
  let H:=100*T
  let l:=y-8*H
  have hyl:y=l+H*8 := by
    unfold l H
    omega
  have hl:l<H := by unfold l H; omega
  have hpH:H=10^(h+2) := by
    change 100*10^h=10^(h+2)
    rw [Nat.pow_add,show 10^2=100 by decide,Nat.mul_comm]
  have hnlo:10^((h+2+1)-1)≤y := by
    rw [show h+2+1-1=h+2 by omega,←hpH]
    unfold H
    omega
  have hnhi:y<10^(h+2+1) := by
    rw [Nat.pow_succ,←hpH]
    unfold H
    omega
  have hre:reverse10 y=paddedReverse (h+2+1) y :=
    reverse_canonical _ _ (by omega) hnlo hnhi
  rw [hyl, hpH, reverse_blocks (h+2) 1 l 8 (by simpa only [←hpH] using hl) (by decide)] at hre
  rw [show paddedReverse 1 8=8 by decide +kernel,show 10^1=10 by decide] at hre
  -- The last digit of the authentic common successor is seven.
  have hyu:y%10=7 := by
    change step (num w)%10=7
    rw [step,actual_reverse _ (bound_s5 r n) (full_s5 r n)]
    have hmod:num w%100=66 := mod_s5 r n
    have hmod10:num w%10=6 := by
      have heq:=congrArg (fun z:Nat=>z%10) hmod
      change num w%100%10=66%10 at heq
      rwa [Nat.mod_mod_of_dvd _ (by decide : 10∣100)] at heq
    have hrev10:backwards w%10=1 := by
      change backwards (word r (s5 r) n)%10=1
      rw [word_back _ _ _ (by change 175<10^3;decide)]
      change (paddedReverse 3 175+1000*ev (X r) (revs r (vals (s5 r) n)))%10=1
      rw [show paddedReverse 3 175=571 by decide +kernel,Nat.add_mod,Nat.mul_mod]
      simp
    rw [Nat.add_mod,hmod10,hrev10]
  rw [←hpH,←hyl] at hre
  intro hpal
  change reverse10 y=y at hpal
  rw [←hpal,hre,Nat.add_mod,Nat.mul_mod] at hyu
  simp at hyu

#print axioms common_next_safe

end Fusion196.CorridorRankRepick
