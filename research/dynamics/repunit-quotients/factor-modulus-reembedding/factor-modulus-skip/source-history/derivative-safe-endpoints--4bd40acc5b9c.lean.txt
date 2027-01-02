import DerivativePhysicalBounds

namespace Fusion196.DerivativeSafeEndpoints
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter
open Fusion196.GeneralizedQNumeric
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

theorem nonpal_head11_tail01 (k n : Nat) (hk:1≤k)
    (hl:11*10^k≤n) (hu:n<12*10^k) (hmod:n%100=1) : ¬Palindrome n := by
  let q:=n/100
  have hn:100*q+1=n:=by
    have h:=Nat.mod_add_div n 100
    rw [hmod] at h
    unfold q
    omega
  have hpow:10^k=10^(k-1)*10:=by
    calc
      _ = 10^(k-1+1) := by congr 1; omega
      _ = _ := by rw [Nat.pow_succ]
  rw [hpow] at hl
  have hqlo:10^(k-1)≤q:=by omega
  have hqhi:q<10^k:=by omega
  have hb:Bounded [(2,1),(k,q)]:=⟨by decide,hqhi,True.intro⟩
  have hf:Full [(2,1),(k,q)]:=full_cons 2 1 _ (by decide)
    (full_single k q (by omega) hqlo hqhi)
  have he:num [(2,1),(k,q)]=n:=by
    change 1+10^2*(q+10^k*0)=n
    simp only [Nat.mul_zero,Nat.add_zero]
    omega
  have hr:=actual_reverse _ hb hf
  rw [he] at hr
  simp only [backwards,scale,Nat.mul_one,Nat.zero_add] at hr
  rw [show paddedReverse 2 1=10 by decide +kernel] at hr
  have hR:=paddedReverse_lt k q
  intro hpal
  unfold Palindrome at hpal
  rw [hpal] at hr
  omega

/-- Exact final N3/Q successor: true leading 11, trailing 01,
hence nonpalindromic even in the odd actual width. -/
theorem N3_safe (a j l Z y : Nat)
    (ha:2≤a) (hj:2≤j) (hl:a+3≤l)
    (hZlo:10^(l-1)-10^(l-a-3)≤Z) (hZhi:Z<10^(l-1))
    (hZmod:100∣Z)
    (hy:y+99=11*(10^j-1)*10^(a+l-1)+11*(2*10^a-1)*Z) :
    ¬Palindrome y := by
  let D:=10^a
  let B:=10^(l-1)
  let E:=10^(l-a-3)
  let k:=a+l-1
  let H:=11*(10^j-1)*10^k
  have hD:100≤D:=Nat.pow_le_pow_right (by decide :0<10) ha
  have hJ:100≤10^j:=Nat.pow_le_pow_right (by decide :0<10) hj
  have hE:0<E:=pow_pos _
  have hB:B=100*D*E:=by
    unfold B D E
    rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,←Nat.pow_add]
    congr 1;omega
  have hK:10^k=D*B:=by unfold k D B;rw [←Nat.pow_add];congr 1;omega
  have hTb:10^(j+k)=10^j*(D*B):=by rw [Nat.pow_add,hK]
  have hT:100*(D*B)≤10^(j+k):=by rw [hTb];exact Nat.mul_le_mul_right (D*B) hJ
  have hH:H+11*(D*B)=11*10^(j+k):=by
    unfold H;rw [hK,hTb]
    have he : 11*(10^j-1)+11=11*10^j := by have hh:=pow_pos j; omega
    calc
      _ = (11*(10^j-1)+11)*(D*B) := by rw [Nat.add_mul]
      _ = _ := by rw [he]; ac_rfl

  have hZlo':B-E≤Z:=hZlo
  have hZhi':Z<B:=hZhi
  have hEB:E≤B:=by
    rw [hB,show 100*D*E=E*(100*D) by ac_rfl]
    exact Nat.le_mul_of_pos_right E (by omega)
  let C:=2*D-1
  have hc:0<C:=by unfold C;omega
  have h1:=Nat.mul_le_mul_left C hZlo'
  have h2:=congrArg (fun t=>C*t) (Nat.sub_add_cancel hEB)
  simp only [Nat.mul_add] at h2
  have h3:C*E≤B:=by rw [hB];exact Nat.mul_le_mul_right E (by unfold C;omega)
  have h4:C*B+B=2*(D*B):=by
    have he:=congrArg (fun t=>t*B) (Nat.sub_add_cancel (show 1≤2*D by omega))
    simp only [Nat.add_mul,Nat.one_mul] at he
    unfold C
    rw [←Nat.mul_assoc]
    exact he
  have hL:D*B+9≤C*Z:=by
    have hDB:100*B≤D*B:=Nat.mul_le_mul_right B hD
    have hBp:0<B:=pow_pos _
    omega
  have hU:C*Z<2*(D*B):=by
    have he:=Nat.mul_lt_mul_of_pos_left hZhi' hc
    omega
  change y+99=H+11*C*Z at hy
  rw [Nat.mul_assoc] at hy
  have hLo:11*10^(j+k)≤y:=by omega
  have hHi:y<12*10^(j+k):=by omega
  have hK100:100∣10^k:=by
    refine ⟨10^(k-2),?_⟩
    rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(k-2)=k by unfold k;omega]
  have hH100:100∣H:=by
    obtain ⟨v,hv⟩:=hK100
    refine ⟨11*(10^j-1)*v,?_⟩
    unfold H
    rw [hv]
    ac_rfl
  obtain ⟨hH',hh⟩:=hH100
  obtain ⟨z,hz⟩:=hZmod
  have hmod:y%100=1:=by
    rw [hh,hz,show 11*(C*(100*z))=100*(11*(C*z)) by ac_rfl] at hy
    omega
  exact nonpal_head11_tail01 (j+k) y (by unfold k;omega) hLo hHi hmod

#print axioms nonpal_head11_tail01
#print axioms N3_safe
end Fusion196.DerivativeSafeEndpoints
