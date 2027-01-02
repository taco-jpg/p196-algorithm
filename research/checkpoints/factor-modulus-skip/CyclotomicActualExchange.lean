import CyclotomicMaskTransform
import CyclotomicMaskSafety
import DerivativePhysicalBounds
import QCoefficientGrammar

namespace Fusion196.CyclotomicActualExchange
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter
open Fusion196.DerivativePhysicalBounds
open Fusion196.DerivativeMaskGeometry
open Fusion196.CyclotomicMaskTransform
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

private theorem mask_lt (rs : List Run) : mask rs<10^(length rs) := by
  unfold mask
  rw [←mask_width]
  exact num_lt _ (mask_bound _)

/-- Exact first-step cyclotomic exchange with explicitly realized
transformed mask and both nonpalindromic original sources. The
free mask is a genuine finite list of separated decimal runs. -/
theorem actual_exchange (u A A' j h g : Nat) (rs : List Run) (hu:4≤u)
    (hj:3*u≤j)
    (hAlo:10^(3*u-1-1)≤A) (hAhi:A<10^(3*u-1)) (hAU:A%10≠0)
    (hAp:paddedReverse (3*u-1) A=A)
    (hA'lo:10^(u-1-1)≤A') (hA'hi:A'<10^(u-1)) (hA'U:A'%10≠0)
    (hAp':paddedReverse (u-1) A'=A')
    (hGood:Good (3*u) ((h,g)::rs))
    (hTop:highGap ((h,g)::rs)=j+1)
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    ∃ n n' : Nat,
      step n=step n' ∧ ¬Palindrome n ∧ ¬Palindrome n' ∧
      10^(rank j h g rs+3*u-2)≤n ∧ n<10^(rank j h g rs+3*u-1) ∧
      10^(rank j h g rs+3*u-2)≤n' ∧ n'<10^(rank j h g rs+3*u-1) ∧
      SafeComponent.Connected step Palindrome n n' := by
  let L:=length ((h,g)::rs)
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let a:=3*u-1
  let a':=u-1
  let C':=10^u-1
  obtain ⟨C,hc,hChi,hCU,hCoeff⟩:=Fusion196.QCoefficientGrammar.ngrammar_C u hu
  change C+Phi (3*u) C=11*10^(u-1)*rho u at hCoeff
  have hpos:0<h:=by have :=hGood.1;omega
  obtain ⟨hL,_,hZhi⟩:=mask_interval (3*u-2) j h g rs (by omega)
    (by simpa [show 3*u-2+2=3*u by omega] using hGood) hTop
  change Z<10^(L-1) at hZhi
  change 3*u-2+3≤L at hL
  have hZ:Z<10^(M-1):=Nat.lt_of_lt_of_le hZhi
    (Nat.pow_le_pow_right (by decide :0<10) (by unfold L M rank;omega))
  obtain ⟨hGo,hLen,hMask⟩:=transform_spec u h g rs (by omega) hGood
  have hBack:=transform_backwards u h g rs (by omega) hGood
  have hne:transform u ((h,g)::rs)≠[]:=by
    intro he;rw [he] at hLen;simp [length] at hLen;omega
  generalize hnew:transform u ((h,g)::rs)=new at hGo hLen hMask hBack hne
  cases new with
  | nil=>exact False.elim (hne rfl)
  | cons z rs'=>
    rcases z with ⟨h',g'⟩
    let L':=length ((h',g')::rs')
    let M':=rank j h' g' rs'
    let Z':=bits9 j h' g' rs'
    have hRank:M'=M+2*u:=by dsimp [M,M',rank,L] at hLen ⊢;omega
    have hMask':Z'=rho u*Z:=by unfold Z' Z bits9;rw [hMask];ac_rfl
    have hRlo:10^u≤10^(2*u):=Nat.pow_le_pow_right (by decide :0<10) (by omega)
    have h100:100≤10^u:=by
      change (10:Nat)^2≤10^u
      exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
    have hRhi:rho u<10^(2*u):=by unfold rho;omega
    have hL':L'=L+2*u:=hLen
    have hZhi':Z'<10^(L'-1):=by
      rw [hMask',hL',show L+2*u-1=(L-1)+2*u by omega,Nat.pow_add]
      rw [Nat.mul_comm (10^(L-1)) (10^(2*u))]
      exact Nat.mul_lt_mul_of_lt_of_le hRhi (Nat.le_of_lt hZhi) (pow_pos _)
    have hZ':Z'<10^(M'-1):=Nat.lt_of_lt_of_le hZhi'
      (Nat.pow_le_pow_right (by decide :0<10) (by unfold L' M' rank;omega))
    have hOldR:=reverse_low_zeros j L (mask ((h,g)::rs)) (mask_lt _)
    rw [mask_rev] at hOldR
    change paddedReverse M Z=backwards (maskWord ((h,g)::rs)) at hOldR
    have hNewR:=reverse_low_zeros j L' (mask ((h',g')::rs')) (mask_lt _)
    rw [mask_rev] at hNewR
    change paddedReverse M' Z'=backwards (maskWord ((h',g')::rs')) at hNewR
    rw [hBack,←hOldR,pal_mask_reflect M Z (by unfold M rank;omega) hZ hpal] at hNewR
    rw [show rho u*(10*Z)=10*Z' by rw [hMask'];ac_rfl] at hNewR
    have hPad:=reverse_high_zeros (M'-1) 1 Z' hZ'
    rw [show M'-1+1=M' by omega,hNewR,show (10:Nat)^1=10 by decide] at hPad
    have hpal':paddedReverse (M'-1) Z'=Z':=Nat.eq_of_mul_eq_mul_left (by decide :0<10) hPad.symm
    have hPhiA:=pal_cap_phi a A (by unfold a;omega) hAhi hAU hAp
    have hPhiA':=pal_cap_phi a' A' (by unfold a';omega) hA'hi hA'U hAp'
    have hC'p:0<C':=by unfold C';omega
    have hC'hi:C'<10^u:=by unfold C';have hp:=pow_pos u;omega
    have hC'U:C'%10≠0:=by
      unfold C'
      have hp:10^u=10^(u-1)*10:=by
        calc
          _=10^(u-1+1):=by congr 1;omega
          _=_:=by rw [Nat.pow_succ]
      rw [hp]
      omega
    have hCoeff':C'+Phi u C'=11*10^(u-1):=pal_cap_phi u C' (by omega) hC'hi hC'U (by unfold C';rw [reverse_nines])
    have hpos':0<h':=by have :=hGo.1;omega
    let n:=N a A A C j h g rs
    let n':=N a' A' A' C' j h' g' rs'
    have hEq:step n=step n':=cyclotomic_common_next u A A' C C' j h g h' g' (rho u) hu rs rs'
      hpos hpos' hAlo hAhi hA'lo hA'hi (by omega) hAp hAp' hPhiA hPhiA'
      hc hChi hCU hC'p hC'hi hC'U hGood hGo hZ hZ' hpal hpal' hRank hMask' hCoeff hCoeff'
    have hW:10^a*paddedReverse M Z=10^(3*u)*Z:=by
      rw [pal_mask_reflect M Z (by unfold M rank;omega) hZ hpal,
        show 3*u=a+1 by unfold a;omega,Nat.pow_succ]
      ac_rfl
    have hW':10^a'*paddedReverse M' Z'=10^u*Z':=by
      rw [pal_mask_reflect M' Z' (by unfold M' rank;omega) hZ' hpal',
        show u=a'+1 by unfold a';omega,Nat.pow_succ]
      ac_rfl
    have hs:=derivative_pal_cap a A (3*u) C j h g Z (by unfold a;omega)
      hAlo hAhi (by unfold a;omega) hAp hPhiA hc hChi hCU hpos rs hGood hW
    have hs':=derivative_pal_cap a' A' u C' j h' g' Z' (by unfold a';omega)
      hA'lo hA'hi (by unfold a';omega) hAp' hPhiA' hC'p hC'hi hC'U hpos' rs' hGo hW'
    rw [Nat.add_assoc,←Nat.add_mul] at hs hs'
    have hn:=whole_num a A a A (3*u) C j h g
      (by have hp:=pow_pos (a-1);omega) hAhi (by unfold a;omega) hc hChi rs hGood
    have hn':=whole_num a' A' a' A' u C' j h' g'
      (by have hp:=pow_pos (a'-1);omega) hA'hi (by unfold a';omega) hC'p hC'hi rs' hGo
    have hPhiLe:Phi (3*u) C≤10^(a+1):=by unfold Phi;rw [show a+1=3*u by unfold a;omega];omega
    have hPhiLe':Phi u C'≤10^(a'+1):=by unfold Phi;rw [show a'+1=u by unfold a';omega];omega
    have sn:=Fusion196.CyclotomicMaskSafety.source_safe n A a M L Z C (Phi (3*u) C)
      (by unfold a;omega) (by omega) (by unfold M rank L a;omega)
      hAhi hZhi (by simpa [a,show 3*u-1+1=3*u by omega] using hChi) hPhiLe hn hs
    have sn':=Fusion196.CyclotomicMaskSafety.source_safe n' A' a' M' L' Z' C' (Phi u C')
      (by unfold a';omega) (by omega) (by unfold M' rank L' a';omega)
      hA'hi hZhi' (by simpa [a',show u-1+1=u by omega] using hC'hi) hPhiLe' hn' hs'
    have nw:=(whole_good a A a A (3*u) C j h g (by unfold a;omega)
      hAlo hAhi (by have hp:=pow_pos (a-1);omega) hAhi (by unfold a;omega) hc hChi rs hGood).2.2
    have nw':=(whole_good a' A' a' A' u C' j h' g' (by unfold a';omega)
      hA'lo hA'hi (by have hp:=pow_pos (a'-1);omega) hA'hi (by unfold a';omega) hC'p hC'hi rs' hGo).2.2
    rw [whole_width] at nw nw'
    change 10^(a+j+L-1)≤n ∧ n<10^(a+j+L) at nw
    change 10^(a'+j+L'-1)≤n' ∧ n'<10^(a'+j+L') at nw'
    have hw:a+j+L=M+3*u-1:=by unfold a M rank L;omega
    have hw':a'+j+L'=M+3*u-1:=by unfold a' M' rank at *;unfold L' M rank L at *;omega
    rw [hw,show M+3*u-1-1=M+3*u-2 by omega] at nw
    rw [hw',show M+3*u-1-1=M+3*u-2 by omega] at nw'
    exact ⟨n,n',hEq,sn,sn',nw.1,nw.2,nw'.1,nw'.2,connected_of_same_next n n' hEq sn sn'⟩

#print axioms actual_exchange
end Fusion196.CyclotomicActualExchange
