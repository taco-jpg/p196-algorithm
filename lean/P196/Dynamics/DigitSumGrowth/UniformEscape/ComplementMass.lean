import P196.Dynamics.DigitSumGrowth.UniformEscape.SparseMass
import P196.Dynamics.RepunitQuotients.Rigidity.Padded

namespace Fusion196.UniformComplementMassEscape
open DecimalDigits DecimalMass Lychrel196 DecimalQuantitativeMass
open ExactLengthResidues X07GuardBridge PaperX07Rigidity
open Fusion196.UniformSparseMassEscape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def columnsNeeded (M K : Nat) : Nat :=
  (horizon K M+1)*M+horizon K M*K+1

theorem no_bounded_modular_interval (M K:Nat)(x y:Nat→Nat)
    (hstep:∀t,t<horizon K M→
      x (t+1)%10^(columnsNeeded M K)=(x t+y t)%10^(columnsNeeded M K))
    (hu:∀t,t<horizon K M→0<y t%10)
    (hx:∀t,t≤horizon K M→digitSum (x t)≤M)
    (hy:∀t,t<horizon K M→digitSum (y t)≤K):False:=by
  let L:=horizon K M
  let B:=columnsNeeded M K
  obtain ⟨k,hk,hxz,hyz⟩:=empty_column x y L M K hx hy
  have hkB:k<B:=hk
  let P:Nat:=10^(k+1)
  have hdiv : P∣10^B:=Nat.pow_dvd_pow 10 (by omega)
  have hdiv10:10∣P:=by
    dsimp [P]
    have hh:10^1∣(10:Nat)^(k+1):=Nat.pow_dvd_pow 10 (by omega)
    simpa using hh
  let X:=fun t:Nat=>x t%P
  let Y:=fun t:Nat=>y t%P
  apply no_bounded_additive_interval K M X Y
  · intro t ht
    have hs:=hstep t ht
    change x (t+1)%10^B=(x t+y t)%10^B at hs
    have hm:=congrArg (fun a:Nat=>a%P) hs
    simp only [Nat.mod_mod_of_dvd _ hdiv] at hm
    have ha:X t<10^k:=empty_column_residue (x t) k (hxz t (by omega))
    have hb:Y t<10^k:=empty_column_residue (y t) k (hyz t ht)
    have hsum:X t+Y t<P:=by
      dsimp [P]
      rw [Nat.pow_succ]
      omega
    change X (t+1)=(x t+y t)%P at hm
    rw [hm,Nat.add_mod]
    exact Nat.mod_eq_of_lt hsum
  · intro t ht
    dsimp [Y]
    rw [Nat.mod_mod_of_dvd _ hdiv10]
    exact hu t ht
  · intro t ht
    exact Nat.le_trans (digitSum_mod_le (x t) (k+1)) (hx t ht)
  · intro t ht
    exact Nat.le_trans (digitSum_mod_le (y t) (k+1)) (hy t ht)

def complement (n:Nat):Nat:=10^(decimalLength n)-1-n
def complementAdd (n:Nat):Nat:=paddedReverse (decimalLength n) (complement n)+1

theorem n_lt_width (n:Nat)(hn:0<n):n<10^(decimalLength n):=by
  obtain ⟨d,L,hc⟩:=canonical_exists n hn
  rw [decimalLength_of_canonical n d L hc,←hc.2.2.2]
  exact value_lt_ten_pow d L hc.2.1

theorem comp_lt_width (n:Nat)(hn:0<n):complement n<10^(decimalLength n):=by
  have hp:0<(10:Nat)^(decimalLength n):=Nat.pow_pos (by decide)
  unfold complement
  omega

theorem padded_reverse_actual (n:Nat)(hn:0<n):
    paddedReverse (decimalLength n) n=reverse10 n:=by
  obtain ⟨d,L,hc⟩:=canonical_exists n hn
  rw [decimalLength_of_canonical n d L hc,←hc.2.2.2,
    reverse_value d L hc.2.1,reverse10_value d L hc.2.1 (Or.inr hc.2.2.1)]

theorem comp_mass_reverse (n:Nat)(hn:0<n):
    digitSum (paddedReverse (decimalLength n) (complement n))=digitSum (complement n):=by
  let L:=decimalLength n
  let E:=complement n
  have h:E<10^L:=comp_lt_width n hn
  have hv:=paddedDigits_value E L h
  change digitSum (value (reflected (paddedDigits E) L) L)=digitSum E
  rw [digitSum_value (reflected (paddedDigits E) L) L (fun i _=>paddedDigits_bound E (L-1-i))]
  have he:digitSum E=wordSum (paddedDigits E) L:=
    (congrArg digitSum hv).symm.trans (digitSum_value _ _ (fun i _=>paddedDigits_bound E i))
  rw [he]
  exact wordSum_reflected _ _

theorem comp_reverse_units (n:Nat)(hn:0<n):
    paddedReverse (decimalLength n) (complement n)%10≤8:=by
  have hp:=reverse_complement (decimalLength n) n (n_lt_width n hn)
  change paddedReverse (decimalLength n) (complement n)+paddedReverse (decimalLength n) n+1=10^(decimalLength n) at hp
  rw [padded_reverse_actual n hn] at hp
  have hnmod:=reverse_unit_positive n hn
  obtain ⟨d,L,hL,hd,hlead,hv⟩:=canonical_exists n hn
  have hlen:decimalLength n=L:=decimalLength_of_canonical n d L ⟨hL,hd,hlead,hv⟩
  have hdvd:10∣(10:Nat)^(decimalLength n):=by
    have hh:10^1∣(10:Nat)^(decimalLength n):=Nat.pow_dvd_pow 10 (by omega)
    simpa using hh
  have hm:=congrArg (fun x:Nat=>x%10) hp
  change (paddedReverse (decimalLength n) (complement n)+reverse10 n+1)%10=10^(decimalLength n)%10 at hm
  rw [Nat.mod_eq_zero_of_dvd hdvd,Nat.add_mod,Nat.add_mod] at hm
  simp only [Nat.mod_mod] at hm
  omega

theorem comp_add_mass (n:Nat)(hn:0<n):
    digitSum (complementAdd n)=digitSum (complement n)+1:=by
  let z:=paddedReverse (decimalLength n) (complement n)
  have hz:z%10≤8:=comp_reverse_units n hn
  have h1:(z+1)%10=z%10+1:=by omega
  have h2:(z+1)/10=z/10:=by omega
  change digitSum (z+1)=digitSum (complement n)+1
  rw [digitSum_mod_div (z+1),h1,h2,←comp_mass_reverse n hn]
  change z%10+1+digitSum (z/10)=digitSum z+1
  rw [digitSum_mod_div z]
  omega

theorem comp_add_units (n:Nat)(hn:0<n):0<complementAdd n%10:=by
  have hz:=comp_reverse_units n hn
  unfold complementAdd
  omega

theorem comp_step_identity (n:Nat)(hn:0<n):
    complement (step n)+2*10^(decimalLength n)=
      complement n+complementAdd n+10^(decimalLength (step n)):=by
  have hp:=reverse_complement (decimalLength n) n (n_lt_width n hn)
  change paddedReverse (decimalLength n) (complement n)+paddedReverse (decimalLength n) n+1=10^(decimalLength n) at hp
  rw [padded_reverse_actual n hn] at hp
  have h1:=n_lt_width n hn
  have hs:0<step n:=by unfold step;omega
  have h2:=n_lt_width (step n) hs
  have ha:complement n+n+1=10^(decimalLength n):=by unfold complement;omega
  have hb:complement (step n)+step n+1=10^(decimalLength (step n)):=by unfold complement;omega
  have hc:complementAdd n+reverse10 n=10^(decimalLength n):=by unfold complementAdd;omega
  have hh:step n=n+reverse10 n:=rfl
  omega

theorem comp_step_mod (n B:Nat)(hn:0<n)
    (h0:B≤decimalLength n)(h1:B≤decimalLength (step n)):
    complement (step n)%10^B=(complement n+complementAdd n)%10^B:=by
  have h:=congrArg (fun a:Nat=>a%10^B) (comp_step_identity n hn)
  have hd0:10^B∣(10:Nat)^(decimalLength n):=Nat.pow_dvd_pow 10 h0
  have hd1:10^B∣(10:Nat)^(decimalLength (step n)):=Nat.pow_dvd_pow 10 h1
  have hd2:10^B∣2*(10:Nat)^(decimalLength n):=Nat.dvd_trans hd0 (Nat.dvd_mul_left _ _)
  change (complement (step n)+2*10^(decimalLength n))%10^B=
    (complement n+complementAdd n+10^(decimalLength (step n)))%10^B at h
  rw [Nat.add_mod,Nat.add_mod (complement n+complementAdd n),
    Nat.mod_eq_zero_of_dvd hd2,Nat.mod_eq_zero_of_dvd hd1,
    Nat.add_zero,Nat.add_zero,Nat.mod_mod,Nat.mod_mod] at h
  exact h

theorem mass_pair (d:Nat→Nat)(L:Nat)(hd:∀i,i<L→d i≤9):
    wordSum (nineComp d) L+wordSum d L=9*L:=by
  induction L with
  | zero => rfl
  | succ L ih =>
    have he:=ih (fun i hi=>hd i (by omega))
    have hdL:=hd L (by omega)
    simp only [wordSum,nineComp]
    omega

theorem complement_mass_identity (n:Nat)(hn:0<n):
    digitSum (complement n)+digitSum n=9*decimalLength n:=by
  obtain ⟨d,L,hc⟩:=canonical_exists n hn
  have hL:=decimalLength_of_canonical n d L hc
  obtain ⟨hp,hd,hlead,hv⟩:=hc
  have he:=value_nineComp_add d L hd
  rw [hv] at he
  have hf:complement n=value (nineComp d) L:=by unfold complement;rw [hL];omega
  rw [hf,hL,←hv,digitSum_value d L hd,
    digitSum_value (nineComp d) L (fun i _=>by unfold nineComp;omega)]
  exact mass_pair d L hd

theorem late_width_ge (n B t:Nat)(hn:0<n)(ht:4*B≤t):
    B≤decimalLength (orbit n t):=by
  obtain ⟨d,L,hc⟩:=canonical_exists n hn
  obtain ⟨e,W,hcan,hw,_⟩:=DecimalWidthGrowth.numeric_width_bounds n d L t hc
  rw [decimalLength_of_canonical _ _ _ hcan]
  have hp:=hc.1
  omega

theorem complement_escape_after (n M start:Nat)(hn:0<n):
    ∃t,start≤t ∧ t≤max start (4*columnsNeeded M (M+1))+horizon (M+1) M ∧
      M<digitSum (complement (orbit n t)):=by
  apply Classical.byContradiction
  intro h
  let B:=columnsNeeded M (M+1)
  let H:=horizon (M+1) M
  let s:=max start (4*B)
  let x:=fun i:Nat=>complement (orbit n (s+i))
  let y:=fun i:Nat=>complementAdd (orbit n (s+i))
  have hx:∀i,i≤H→digitSum (x i)≤M:=by
    intro i hi
    by_cases hg:M<digitSum (x i)
    · apply False.elim
      exact h ⟨s+i,by have hs:start≤s:=Nat.le_max_left _ _;omega,by omega,hg⟩
    · omega
  have hy:∀i,i<H→digitSum (y i)≤M+1:=by
    intro i hi
    change digitSum (complementAdd (orbit n (s+i)))≤_
    rw [comp_add_mass _ (orbit_positive n hn _)]
    have hh:=hx i (by omega)
    change digitSum (complement (orbit n (s+i)))≤M at hh
    omega
  have hu:∀i,i<H→0<y i%10:=by
    intro i hi
    exact comp_add_units _ (orbit_positive n hn _)
  have hs:4*B≤s:=Nat.le_max_right _ _
  have hstep:∀i,i<H→x (i+1)%10^B=(x i+y i)%10^B:=by
    intro i hi
    have h0:=late_width_ge n B (s+i) hn (by omega)
    have h1:=late_width_ge n B (s+i+1) hn (by omega)
    have he:orbit n (s+(i+1))=step (orbit n (s+i)):=by rw [show s+(i+1)=s+i+1 by omega];rfl
    change complement (orbit n (s+(i+1)))%10^B=
      (complement (orbit n (s+i))+complementAdd (orbit n (s+i)))%10^B
    rw [he]
    exact comp_step_mod _ B (orbit_positive n hn _) h0 h1
  exact no_bounded_modular_interval M (M+1) x y hstep hu hx hy

theorem deficit_unbounded_after (n M start:Nat)(hn:0<n):
    ∃t,start≤t ∧ M<9*decimalLength (orbit n t)-digitSum (orbit n t):=by
  obtain ⟨t,ht,_,hm⟩:=complement_escape_after n M start hn
  have he:=complement_mass_identity _ (orbit_positive n hn t)
  exact ⟨t,ht,by omega⟩

#print axioms no_bounded_modular_interval
#print axioms complement_mass_identity
#print axioms complement_escape_after
#print axioms deficit_unbounded_after

end Fusion196.UniformComplementMassEscape
