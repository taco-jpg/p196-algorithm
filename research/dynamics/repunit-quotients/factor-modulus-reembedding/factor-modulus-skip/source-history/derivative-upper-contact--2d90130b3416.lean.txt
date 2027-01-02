import DerivativeNumericAdapter

namespace Fusion196.DerivativeUpperContact
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter (rank bits9 pal_mask_reflect)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

/-- Actual upper stock after the highest digit 2 of the inner run
overlaps its final 9, changing the two low upper digits 89 to 91. -/
def upperWord (j : Nat) : List Block := [(2,91),(j-2,10^(j-2)-1),(2,10)]
theorem upper_width (j : Nat) (hj:2≤j) : width (upperWord j)=j+2 := by
  simp [upperWord,width]
  omega
theorem upper_bound (j : Nat) : Bounded (upperWord j) := by
  have hp:=pow_pos (j-2)
  exact ⟨by decide,by omega,by decide,True.intro⟩
theorem upper_full (j : Nat) : Full (upperWord j) := by
  have hp:=pow_pos (j-2)
  exact full_cons 2 91 _ (by decide)
    (full_cons _ _ _ (by omega) (full_single 2 10 (by decide) (by decide) (by decide)))

private theorem p100 (j : Nat) (hj:2≤j) : 100*10^(j-2)=10^j:=by
  rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(j-2)=j by omega]

theorem upper_num (j : Nat) (hj:2≤j) : num (upperWord j)=11*10^j-9 := by
  have hp:=pow_pos (j-2)
  have he:=p100 j hj
  simp only [upperWord,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
  omega

private theorem r91 : paddedReverse 2 91=19 := by decide +kernel
private theorem r10 : paddedReverse 2 10=1 := by decide +kernel
theorem upper_back (j : Nat) (hj:2≤j) : backwards (upperWord j)=2*10^(j+1)-99 := by
  have hp:=pow_pos (j-2)
  have he:=p100 j hj
  have hpow:10^(j+1)=10^j*10:=by simp [Nat.pow_succ]
  simp only [upperWord,backwards,scale,reverse_nines,r91,r10,
    Nat.mul_one,Nat.add_zero,Nat.zero_add]
  rw [hpow]
  have h1:(10^(j-2)*10^2)*19=1900*10^(j-2):=by
    rw [show (1900:Nat)=19*10^2 by decide]; ac_rfl
  rw [h1]
  omega

/-- Numeric contact identity. All widths are exact and n is only
the separated inner portion, with highest digit 2 at exponent k. -/
theorem upper_contact (j k n : Nat) (hj:2≤j)
    (hl:2*10^k≤n) (hu:n<3*10^k) :
    reverse10 (11*(10^j-1)*10^k+n)+99=paddedReverse (k+j+2) n := by
  let p:=n-2*10^k
  let U:=num (upperWord j)
  have hp:p<10^k:=by unfold p; omega
  have hn:n=2*10^k+p:=by unfold p; omega
  have hU:U=11*10^j-9:=upper_num j hj
  have hback:backwards (upperWord j)=2*10^(j+1)-99:=upper_back j hj
  have hP:0<10^j:=pow_pos _
  have hmul:=congrArg (fun t=>11*t*10^k) (Nat.sub_add_cancel (show 1≤10^j from hP))
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at hmul
  have huMul:=congrArg (fun t=>t*10^k) (show U+9=11*10^j by
    have h10:100≤10^j:=Nat.pow_le_pow_right (by decide :0<10) hj
    omega)
  simp only [Nat.add_mul] at huMul
  have htop:11*(10^j-1)*10^k+n=num ((k,p)::upperWord j):=by
    change 11*(10^j-1)*10^k+n=p+10^k*U
    rw [show 10^k*U=U*10^k by ac_rfl]
    omega
  have hb:Bounded ((k,p)::upperWord j):=⟨hp,upper_bound j⟩
  have hf:Full ((k,p)::upperWord j):=full_cons k p _ hp (upper_full j)
  rw [htop,actual_reverse _ hb hf]
  have hwidth:scale (upperWord j)=10^(j+2):=by rw [scale_eq,upper_width j hj]
  have hR:backwards ((k,p)::upperWord j)=2*10^(j+1)-99+10^(j+2)*paddedReverse k p:=by
    simp only [backwards,hback,hwidth]
  rw [hR]
  have hr:=reverse_blocks k 1 p 2 hp (by decide)
  rw [show paddedReverse 1 2=2 by decide +kernel] at hr
  have hn':n=p+10^k*2:=by rw [hn]; ac_rfl
  rw [←hn'] at hr
  have hpad:=reverse_high_zeros (k+1) (j+1) n (by
    have hh:10^(k+1)=10^k*10:=by rw [Nat.pow_succ]
    rw [hh]; omega)
  rw [show k+1+(j+1)=k+j+2 by omega,hr] at hpad
  rw [hpad,Nat.mul_add,←Nat.mul_assoc]
  have hpow:10^(j+1)*10^1=10^(j+2):=by rw [←Nat.pow_add]
  rw [hpow,Nat.mul_comm (10^(j+1)) 2]
  have hpos:100≤10^(j+1):=by
    have he : (10:Nat)^2≤10^(j+1) := Nat.pow_le_pow_right (by decide :0<10) (by omega)
    exact he
  omega

/-- Palindromic mask reversal after padding: the whole positive
inner product is rendered as real nonnegative blocks. -/
theorem inner_padded_reversal (a C j h g : Nat) (hc:0<C) (hC:C<10^a)
    (rs : List Run) (hr:Good a ((h,g)::rs))
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    paddedReverse (rank j h g rs+a) (C*bits9 j h g rs)=10*Phi a C*bits9 j h g rs := by
  let L:=length ((h,g)::rs)
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let pp:=payload 0 0 C ((h,g)::rs)
  have hn:=payload_num 0 0 a C hc hC _ hr
  simp only [Nat.zero_mul,Nat.zero_add] at hn
  change num pp=C*mask ((h,g)::rs) at hn
  have hf:Bounded pp := by
    clear hn
    -- The padded high block is zero width/zero value, not an actual top.
    unfold pp
    generalize ((h,g)::rs)=runs at hr
    induction runs with
    | nil => exact ⟨by decide,True.intro⟩
    | cons z runs ih =>
      rcases z with ⟨h',g'⟩
      obtain ⟨hh,hg,ht⟩:=hr
      have hh':10^a≤10^h':=Nat.pow_le_pow_right (by decide :0<10) hh
      have hg':10^a≤10^g':=Nat.pow_le_pow_right (by decide :0<10) hg
      exact ⟨by omega,by omega,ih ht⟩
  have hw:width pp=L:=by unfold pp L; rw [payload_width]; omega
  have hrev:=padded_num pp hf
  rw [hw,hn] at hrev
  have hp:=payload_reverse 0 0 a C hc hC _ hr
  simp only [reverse_zero,Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at hp
  change 10^a*backwards pp=Phi a C*backwards (maskWord ((h,g)::rs)) at hp
  have hpnum:C*mask ((h,g)::rs)<10^L:=by
    rw [←hn,←hw]
    exact num_lt _ hf
  have hlow:=reverse_low_zeros j L (C*mask ((h,g)::rs)) hpnum
  rw [show j+L=M by rfl,show 10^j*(C*mask ((h,g)::rs))=C*Z by unfold Z bits9; ac_rfl,hrev] at hlow
  have hnum:C*Z<10^M:=by
    rw [show C*Z=10^j*(C*mask ((h,g)::rs)) by unfold Z bits9; ac_rfl,
      show 10^M=10^j*10^L by unfold M rank L; rw [Nat.pow_add]]
    exact Nat.mul_lt_mul_of_pos_left hpnum (pow_pos _)
  have hpad:=reverse_high_zeros M a (C*Z) hnum
  rw [hlow,hp] at hpad
  have hmasklt:mask ((h,g)::rs)<10^L:=by
    unfold L mask
    rw [←mask_width]
    exact num_lt _ (mask_bound _)
  have hmask:=reverse_low_zeros j L (mask ((h,g)::rs)) hmasklt
  rw [show j+L=M by rfl,show 10^j*mask ((h,g)::rs)=Z by rfl,
    show paddedReverse L (mask ((h,g)::rs))=backwards (maskWord ((h,g)::rs)) from mask_rev _] at hmask
  have ha : 0<a := by
    by_cases he : a=0
    · rw [he, Nat.pow_zero] at hC; omega
    · omega
  have hhh := hr.1
  have hM:0<M:=by simp [M,rank,length]; omega
  have hh:=pal_mask_reflect M Z hM hZ hpal
  rw [←hmask,hh,←Nat.mul_assoc,Nat.mul_comm (Phi a C) 10] at hpad
  simpa only [Nat.mul_assoc] using hpad

#print axioms upper_contact
#print axioms inner_padded_reversal
end Fusion196.DerivativeUpperContact
