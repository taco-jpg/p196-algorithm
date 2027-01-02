import DerivativeSafeEndpoints
import DerivativeMaskGeometry

namespace Fusion196.DerivativeQClosure
open DecimalDigits Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter
open Fusion196.GeneralizedQNumeric
open Fusion196.DerivativePhysicalBounds
open Fusion196.DerivativeSafeEndpoints
open Fusion196.DerivativeMaskGeometry
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

private theorem good_mono (a b : Nat) (rs : List Run) (hab:a≤b) (hr:Good b rs) :
    Good a rs := by
  induction rs with
  | nil=>trivial
  | cons z rs ih=>
    rcases z with ⟨h,g⟩
    exact ⟨by have :=hr.1;omega,by have :=hr.2.1;omega,ih hr.2.2⟩

/-- A trailing zero on a positive actual decimal number is unsafe
for palindromicity. This invokes the original canonical digit theorem. -/
private theorem safe10 (n : Nat) (hn : 0<n) (hz : 10∣n) : ¬Palindrome n := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  have hr := AstraModular.reverse10_mod10 n d L hc
  intro hp
  unfold Palindrome at hp
  rw [hp,Nat.mod_eq_zero_of_dvd hz] at hr
  exact (Nat.ne_of_gt hc.2.2.1) hr.symm

private theorem ten_pow_dvd (t : Nat) (ht:1≤t) : 10∣10^t:=by
  refine ⟨10^(t-1),?_⟩
  calc
    10^t=10^(t-1+1):=by congr 1;omega
    _=10*10^(t-1):=by rw [Nat.pow_succ];ac_rfl

private theorem hundred_pow_dvd (t : Nat) (ht:2≤t) : 100∣10^t:=by
  refine ⟨10^(t-2),?_⟩
  rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(t-2)=t by omega]

/-- Full actual unequal-time edge. Only pal-mask/source grammar and
Q's exact coefficient equation remain explicit. The mask really is
a finite decimal run list; new Q geometry is obtained by changing
the top gap rather than postulating another numeral. -/
theorem actual_Q_edge (a A C j h g : Nat) (rs : List Run)
    (ha:2≤a) (hj:a+2≤j)
    (hAlo:10^(a-1)≤A) (hAhi:A<10^a) (hAU:A%10≠0)
    (hAp:paddedReverse a A=A)
    (hGood:Good (a+2) ((h,g)::rs))
    (hTop:highGap ((h,g)::rs)=j+1)
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs)
    (hCpos:0<C) (hC:C<10^(a+1)) (hCU:C%10≠0)
    (hCoef:10*C+Phi (a+1) C=11*(2*10^a-1)) :
    ∃ q : Nat,
      let n:=N a A A (10^a-1) j h g rs
      step (step n)=step q ∧
      ¬Palindrome n ∧ ¬Palindrome (step n) ∧ ¬Palindrome q ∧ ¬Palindrome (step q) ∧
      10^(rank j h g rs+a-1)≤n ∧ n<10^(rank j h g rs+a) ∧
      10^(rank j h g rs+a)≤q ∧ q<10^(rank j h g rs+a+1) ∧
      SafeComponent.Connected step Palindrome n q := by
  let L:=length ((h,g)::rs)
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let k:=a+L-1
  let D:=10^a
  let H:=11*(10^j-1)*10^k
  let n:=N a A A (D-1) j h g rs
  have hD:100≤D:=Nat.pow_le_pow_right (by decide :0<10) ha
  have hpos:0<h:=by have :=hGood.1;omega
  obtain ⟨hL,hZlo,hZhi⟩:=mask_interval a j h g rs ha hGood hTop
  change a+3≤L at hL
  change 10^(L-1)-10^(L-a-3)≤Z at hZlo
  change Z<10^(L-1) at hZhi
  have hZ:Z<10^(M-1):=Nat.lt_of_lt_of_le hZhi
    (Nat.pow_le_pow_right (by decide :0<10) (by unfold M rank L;omega))
  have hNstep:=generalized_N_step a A j h g ha hAlo hAhi (by omega)
    hAp (pal_cap_phi a A (by omega) hAhi hAU hAp) rs (good_mono a (a+2) _ (by omega) hGood)
    hpos hZ hpal (nine_run_phi a ha)
  change step n+11*10^k=11*10^(M+a-1)+(2*D+9)*Z at hNstep
  have hH:H+11*10^k=11*10^(M+a-1):=by
    unfold H
    have he:=congrArg (fun t=>11*t*10^k) (Nat.sub_add_cancel (show 1≤10^j from pow_pos _))
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at he
    rw [show 10^(M+a-1)=10^j*10^k by rw [←Nat.pow_add];congr 1;unfold M rank k L;omega]
    rw [←Nat.mul_assoc]
    omega
  have hN2:step n=H+(2*D+9)*Z:=by omega
  obtain ⟨hlo,hhi⟩:=inner_contact_interval a L Z ha hL hZlo hZhi
  have hN3:=second_contact a j h g rs ha (by omega) (good_mono (a+1) (a+2) _ (by omega) hGood)
    hZ hpal (F_phi a ha) hlo hhi
  change step (H+(2*D+9)*Z)+99=H+11*(2*D-1)*Z at hN3
  rw [←hN2] at hN3
  have hRanklen:1+length (changeTop a ((h,g)::rs))=L+(a-2):=
    changeTop_length a h g rs ha hGood
  have hFilled:changeTop a ((h,g)::rs)≠[]:=by
    intro hb
    rw [hb] at hRanklen
    simp [length] at hRanklen
    omega
  generalize hnew:changeTop a ((h,g)::rs)=new at hRanklen hFilled
  cases new with
  | nil=>exact False.elim (hFilled rfl)
  | cons z rs'=>
    rcases z with ⟨h',g'⟩
    let j':=j+1
    have hr':Good (a+1) ((h',g')::rs'):=by rw [←hnew];exact changeTop_good a h g rs ha hGood
    have hpos':0<h':=by have :=hr'.1;omega
    have hRank:rank j' h' g' rs'=M+(a-2):=by dsimp [rank,j',M,L] at hRanklen ⊢;omega
    have hMask:bits9 j' h' g' rs'=10*Z:=by
      unfold Z
      unfold bits9 j'
      rw [←hnew,changeTop_mask,Nat.pow_succ]
      ac_rfl
    let q:=N 3 100 100 C j' h' g' rs'
    have hq:=Q_step a C j h g j' h' g' rs rs' ha (by omega) hpos' rfl
      hCpos hC hCU hr' hRank hMask hZ hpal hCoef
    change step q+99=H+11*(2*D-1)*Z at hq
    have hEq:step (step n)=step q:=by omega
    have hn:=whole_num a A a A a (D-1) j h g (by omega)
      hAhi (by omega) (by omega) (by omega) rs (good_mono a (a+2) _ (by omega) hGood)
    change n+A=A*10^M+(D-1)*Z at hn
    have sn:¬Palindrome n:=derivative_source_safe n A a M L Z ha hL (by unfold M rank L;omega)
      hAhi hZhi hn hNstep
    have hZ100:100∣Z:=by
      obtain ⟨v,hv⟩:=hundred_pow_dvd j (by omega)
      refine ⟨v*mask ((h,g)::rs),?_⟩
      unfold Z bits9
      rw [hv,Nat.mul_assoc]
    have hH10:10∣H:=by
      obtain ⟨v,hv⟩:=ten_pow_dvd k (by unfold k;omega)
      refine ⟨11*(10^j-1)*v,?_⟩
      unfold H
      rw [hv]
      ac_rfl
    have hN2mod:10∣step n:=by
      obtain ⟨v,hv⟩:=hH10
      obtain ⟨z,hz⟩:=hZ100
      refine ⟨v+10*(2*D+9)*z,?_⟩
      rw [hN2,hv,hz,Nat.mul_add,show (2*D+9)*(100*z)=10*(10*(2*D+9)*z) by
        rw [show (100:Nat)=10*10 by decide];ac_rfl]
    have hN2pos:0<step n:=by
      rw [hN2]
      change 2*10^k≤(2*D+9)*Z at hlo
      have h:=pow_pos k
      omega
    have sh:=safe10 (step n) hN2pos hN2mod
    have hqnum:=whole_num 3 100 3 100 (a+1) C j' h' g'
      (by decide) (by decide) (by unfold j';omega) hCpos hC rs' hr'
    change q+100=100*10^(rank j' h' g' rs')+C*bits9 j' h' g' rs' at hqnum
    rw [hMask] at hqnum
    have hqmod:10∣q:=by
      refine ⟨q/10,?_⟩
      have hm:=Nat.mod_add_div q 10
      rw [show C*(10*Z)=10*(C*Z) by ac_rfl,show 100*10^(rank j' h' g' rs')=10*(10*10^(rank j' h' g' rs')) by omega] at hqnum
      omega
    have qgood:=whole_good 3 100 3 100 (a+1) C j' h' g'
      (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold j';omega)
      hCpos hC rs' hr'
    have qwidth:=qgood.2.2
    rw [whole_width] at qwidth
    change 10^(3+j'+length ((h',g')::rs')-1)≤q ∧ q<10^(3+j'+length ((h',g')::rs')) at qwidth
    have hqw:3+j'+length ((h',g')::rs')=M+a+1:=by unfold rank at hRank;omega
    rw [hqw,show M+a+1-1=M+a by omega] at qwidth
    have sq:=safe10 q (by have h:=pow_pos (M+a);omega) hqmod
    have sf:=N3_safe a j L Z (step q) ha (by omega) hL hZlo hZhi hZ100 hq
    have ngood:=whole_good a A a A a (D-1) j h g (by omega) hAlo hAhi
      (by have hp:=pow_pos (a-1);omega) hAhi (by omega)
      (by omega) (by omega) rs (good_mono a (a+2) _ (by omega) hGood)
    have nwidth:=ngood.2.2
    rw [whole_width] at nwidth
    change 10^(a+j+L-1)≤n ∧ n<10^(a+j+L) at nwidth
    rw [show a+j+L=M+a by unfold M rank L;omega] at nwidth
    refine ⟨q,hEq,sn,sh,sq,sf,nwidth.1,nwidth.2,qwidth.1,qwidth.2,?_⟩
    exact Q_component n q (step n) (step q) rfl rfl hEq sn sh sq

#print axioms actual_Q_edge
end Fusion196.DerivativeQClosure
