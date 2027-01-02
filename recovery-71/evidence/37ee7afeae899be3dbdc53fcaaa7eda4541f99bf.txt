import P196.RenewalSourceObstructions.SourceRigidity.Padded

namespace Fusion196.MovingCutSafety
open DecimalDigits ExactLengthResidues Lychrel196 X07GuardBridge PaperX07Rigidity
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def num (k m a w z : Nat) : Nat := z + 10^k*(w+10^m*a)

theorem reverse_unit (k z : Nat) (hk:0<k) :
    R k z % 10 = paddedDigits z (k-1) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  unfold paddedReverse
  rw [value_shift]
  have hb:paddedDigits z j < 10:=by have h:=paddedDigits_bound z j;omega
  simp only [reflected,show j+1-1=j by omega,Nat.sub_zero]
  omega

theorem sum_low (n a b : Nat) (ha:a<10^n)
    (h:∀i,i<n → paddedDigits a i+reflected (paddedDigits b) n i≤9) :
    a+R n b<10^n := by
  have hv:=value_lt_ten_pow
    (fun i=>paddedDigits a i+reflected (paddedDigits b) n i) n h
  rw [value_add,paddedDigits_value a n ha] at hv
  exact hv

theorem top_value_lower (n a : Nat) (hn:0<n) (ha:a<10^n) :
    paddedDigits a (n-1)*10^(n-1)≤a := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h:=paddedDigits_value a (j+1) ha
  simp only [value] at h
  simp only [Nat.succ_sub_one]
  omega

theorem reverse_top_lower (n a : Nat) (hn:0<n) :
    paddedDigits a 0*10^(n-1)≤R n a := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  unfold paddedReverse
  simp only [value,reflected,Nat.succ_sub_one,Nat.sub_self,show j+1-1-j=0 by omega,show j+1-1=j by omega]
  omega

theorem next_nonpal (k m a w z a' z' u l g : Nat)
    (hk:0<k) (ha:a<10^k) (hal:10^(k-1)≤a)
    (hw:w<10^m) (hz:z<10^k) (ha':a'<10^k)
    (_hz':z'<10^k) (_hu:u<10^m)
    (hl:l≤1) (hg:g≤1)
    (hlo:z+R k a=z'+10^k*l)
    (hin:w+R m w+l=u+10^m*(1-l))
    (hhi:a+R k z+(1-l)=10^g*a'+9*l*g) :
    ¬Palindrome (step (num k m a w z)) := by
  let d:=joinDigits (paddedDigits z) k (joinDigits (paddedDigits w) m (paddedDigits a))
  let L:=k+(m+k)
  have hd:∀i,i<L→d i≤9:=join_bounded _ _ _ _
    (fun i _=>paddedDigits_bound z i)
    (join_bounded _ _ _ _ (fun i _=>paddedDigits_bound w i) (fun i _=>paddedDigits_bound a i))
  have hv:value d L=num k m a w z:=by
    unfold d L num
    rw [value_joinDigits,value_joinDigits,paddedDigits_value z k hz,
      paddedDigits_value w m hw,paddedDigits_value a k ha]
  have hlead:0<d (L-1):=by
    have hp:=padded_leading_positive k a hk hal ha
    simpa only [d,L,joinDigits,show ¬k+(m+k)-1<k by omega,if_false,
      show k+(m+k)-1-k=m+k-1 by omega,show ¬m+k-1<m by omega,
      show m+k-1-m=k-1 by omega] using hp
  have hqk:∀i,i<k→columnSum d L i =
      paddedDigits z i + reflected (paddedDigits a) k i := by
    intro i hi
    simp only [columnSum,reflected,d,L,joinDigits,if_pos hi,
      show ¬k+(m+k)-1-i<k by omega,if_false,
      show k+(m+k)-1-i-k=m+k-1-i by omega,
      show ¬m+k-1-i<m by omega,
      show m+k-1-i-m=k-1-i by omega]
  have hqm:∀i,i<m→columnSum d L (k+i) =
      paddedDigits w i+reflected (paddedDigits w) m i := by
    intro i hi
    simp only [columnSum,reflected,d,L,joinDigits,
      show ¬k+i<k by omega,if_false,show k+i-k=i by omega,if_pos hi,
      show ¬k+(m+k)-1-(k+i)<k by omega,
      show k+(m+k)-1-(k+i)-k=m-1-i by omega,
      show m-1-i<m by omega]
    simp
  intro hp
  rw [←hv] at hp
  rcases (step_palindrome_iff d L (by unfold L;omega) hd hlead).mp hp with hlow|hexc
  · have h1:z+R k a<10^k:=sum_low k z a hz (fun i hi=>by
      rw [←hqk i hi];exact hlow i (by unfold L;omega))
    have h2:w+R m w<10^m:=sum_low m w w hw (fun i hi=>by
      rw [←hqm i hi];exact hlow (k+i) (by unfold L;omega))
    have hzero:l=0:=by
      have hh:l=0∨l=1:=by omega
      rcases hh with h0|h1'
      · exact h0
      · rw [h1',Nat.mul_one] at hlo;omega
    rw [hzero] at hin
    simp only [Nat.sub_zero,Nat.mul_one,Nat.add_zero] at hin
    omega
  · have hfirst:paddedDigits z 0+paddedDigits a (k-1)=11:=by
      have q:=hqk 0 hk
      rw [hexc.1] at q
      simpa [reflected] using q.symm
    have htopa:=top_value_lower k a hk ha
    have htopz:=reverse_top_lower k z hk
    have hh:=congrArg (fun n=>n*10^(k-1)) hfirst
    simp only [Nat.add_mul] at hh
    have hP:10^k=10*10^(k-1):=by
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
      simp [Nat.pow_succ,Nat.mul_comm]
    have hg1:g=1:=by
      have hhg:g=0∨g=1:=by omega
      rcases hhg with h0|h1
      · rw [h0] at hhi
        simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at hhi
        rw [hP] at ha'
        omega
      · exact h1
    rw [hg1] at hhi
    simp only [Nat.pow_one,Nat.mul_one] at hhi
    have hmod:(a+R k z+(1-l))%10=9*l:=by
      rw [hhi]
      have hb:9*l<10:=by
        have h:l=0∨l=1:=by omega
        rcases h with rfl|rfl <;> decide
      omega
    have hlast:=hqk (k-1) (by omega)
    simp only [reflected,show k-1-(k-1)=0 by omega] at hlast
    have hr:=reverse_unit k z hk
    have hunit:paddedDigits a 0=a%10:=by simp [paddedDigits]
    rw [hunit,←hr,Nat.add_comm ((R k z)%10) (a%10)] at hlast
    have hq:columnSum d L (k-1)=9:=by
      have hhq:=columnSum_bounded d L hd (k-1) (by unfold L;omega)
      have hsplit:(a+R k z+(1-l))%10 =
          (a%10+(R k z)%10+(1-l))%10:=by
        simp only [Nat.add_mod,Nat.mod_mod]
      rw [hsplit,←hlast] at hmod
      have hh:l=0∨l=1:=by omega
      rcases hh with h0|h1 <;> omega
    have he:=hexc.2 (k-1) (by unfold L;omega)
    omega

#print axioms Fusion196.MovingCutSafety.next_nonpal
end Fusion196.MovingCutSafety
