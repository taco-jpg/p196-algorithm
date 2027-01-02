import BoundaryGGRelay

namespace Fusion196.NoPadContactRepick
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset (Shape shell shell_width shell_num shell_back shell_bound full_append)
open Fusion196.BoundaryContactArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Effective cap precision p = physical width minus the palindromic mask span.
Unlike BoundaryContactArithmetic.contact there is no extra padded cap digit. -/
def inner0 (base p C : Nat) (s : Shape) : List Block :=
  (firstLen base s-p,pow (firstLen base s-p)-1)::tailCore base p C s

def noPad (base p C D T : Nat) (s : Shape) : List Block :=
  shell p (low p D) T (inner0 base p C s)

theorem core_shell (base p C : Nat) (s : Shape) :
    core base p C s=shell p (low p C) (high C) (inner0 base p C s) := by
  rw [core_decompose]
  rfl

theorem inner0_width (base p C : Nat) (hb : p≤base) (s : Shape) :
    p+width (inner0 base p C s)=rspan base s := by
  have he:=core_width base p C hb s
  rw [core_shell,shell_width] at he
  omega

theorem inner0_bound (base p C : Nat) (hC : 0<C) (hc : C≤pow p) (s : Shape) :
    Bounded (inner0 base p C s) := by
  unfold inner0
  have hp:=pow_pos (firstLen base s-p)
  refine ⟨?_,core_tail_bound base p C hC hc s⟩
  change pow (firstLen base s-p)-1<pow (firstLen base s-p)
  omega

theorem noPad_width (base p C D T : Nat) (hb : p≤base) (s : Shape) :
    width (noPad base p C D T s)=rspan base s+p := by
  unfold noPad
  rw [shell_width,inner0_width base p C hb]

theorem noPad_bound (base p C D T : Nat) (hC : 0<C) (hc : C≤pow p)
    (hD : 0<D) (hd : D≤pow p) (ht : T<pow p) (s : Shape) :
    Bounded (noPad base p C D T s) :=
  shell_bound _ _ _ _ (low_bound _ _ hD hd) ht (inner0_bound base p C hC hc s)

theorem noPad_full (base p C D T : Nat) (hC : 0<C) (hc : C≤pow p)
    (hD : 0<D) (hd : D≤pow p) (ht : T<pow p) (hp : 0<p)
    (hT : 10^(p-1)≤T) (s : Shape) : Full (noPad base p C D T s) := by
  unfold noPad shell
  exact full_cons _ _ _ (low_bound _ _ hD hd)
    (full_append _ _ (inner0_bound base p C hC hc s) (full_single _ _ hp hT ht))

theorem noPad_num_balance (base p C D T : Nat)
    (_hC : 0<C) (hc : C≤pow p) (hb : p≤base)
    (_hD : 0<D) (hd : D≤pow p) (s : Shape) :
    num (noPad base p C D T s)+D+pow (rspan base s)*(C-1)=
      C*rmask base s+C+pow (rspan base s)*T := by
  have he:=core_num base p C (by omega) hc hb s
  rw [core_shell,shell_num,inner0_width base p C hb] at he
  unfold noPad
  rw [shell_num,inner0_width base p C hb]
  have hlow : low p C+C=pow p := by unfold low;omega
  have hlow' : low p D+D=pow p := by unfold low;omega
  change low p C+pow p*num (inner0 base p C s)+pow (rspan base s)*high C=C*rmask base s at he
  change low p D+pow p*num (inner0 base p C s)+pow (rspan base s)*T+D+pow (rspan base s)*(C-1)=_
  unfold high at he
  omega

theorem noPad_rev_balance (base p C D T : Nat)
    (hC : 0<C) (hc : C≤pow p) (hb : p≤base)
    (hD : 0<D) (hd : D≤pow p) (s : Shape) :
    backwards (noPad base p C D T s)+paddedReverse p (C-1)+
      pow (rspan base s)*paddedReverse p (D-1)=
    phi p C*rmask base s+paddedReverse p T+
      pow (rspan base s)*paddedReverse p (C-1) := by
  have he:=core_back base p C hC hc hb s
  rw [core_shell,shell_back,inner0_width base p C hb] at he
  unfold noPad
  rw [shell_back,inner0_width base p C hb]
  have hr:=reverse_complement p (C-1) (high_bound _ _ hC hc)
  have hr':=reverse_complement p (D-1) (high_bound _ _ hD hd)
  have hl : pow p-1-(C-1)=low p C := by unfold low;omega
  have hl' : pow p-1-(D-1)=low p D := by unfold low;omega
  change paddedReverse p (pow p-1-(C-1))+paddedReverse p (C-1)+1=pow p at hr
  change paddedReverse p (pow p-1-(D-1))+paddedReverse p (D-1)+1=pow p at hr'
  rw [hl] at hr
  rw [hl'] at hr'
  have h1:=congrArg (fun t:Nat=>pow (rspan base s)*t) hr
  have h2:=congrArg (fun t:Nat=>pow (rspan base s)*t) hr'
  simp only [Nat.mul_add,Nat.mul_one] at h1 h2
  change paddedReverse p (high C)+pow p*backwards (inner0 base p C s)+
      pow (rspan base s)*paddedReverse p (low p C)=phi p C*rmask base s at he
  change paddedReverse p T+pow p*backwards (inner0 base p C s)+
    pow (rspan base s)*paddedReverse p (low p D)+paddedReverse p (C-1)+
    pow (rspan base s)*paddedReverse p (D-1)=_
  unfold high at he
  omega

theorem same_response (base p C C' D T : Nat)
    (hC : 0<C) (hc : C≤pow p) (hC' : 0<C') (hc' : C'≤pow p) (hb : p≤base)
    (hD : 0<D) (hd : D≤pow p) (ht : T<pow p) (hp : 0<p) (hT : 10^(p-1)≤T)
    (hEq : C+phi p C=C'+phi p C') (s : Shape) :
    step (num (noPad base p C D T s))=step (num (noPad base p C' D T s)) := by
  rw [step,step,
    actual_reverse _ (noPad_bound _ _ _ _ _ hC hc hD hd ht s) (noPad_full _ _ _ _ _ hC hc hD hd ht hp hT s),
    actual_reverse _ (noPad_bound _ _ _ _ _ hC' hc' hD hd ht s) (noPad_full _ _ _ _ _ hC' hc' hD hd ht hp hT s)]
  have hn:=noPad_num_balance base p C D T hC hc hb hD hd s
  have hn':=noPad_num_balance base p C' D T hC' hc' hb hD hd s
  have hr:=noPad_rev_balance base p C D T hC hc hb hD hd s
  have hr':=noPad_rev_balance base p C' D T hC' hc' hb hD hd s
  have hphi : phi p C+paddedReverse p (C-1)=pow p := by
    have h:=X07GuardBridge.paddedReverse_lt p (C-1)
    unfold phi pow
    omega
  have hphi' : phi p C'+paddedReverse p (C'-1)=pow p := by
    have h:=X07GuardBridge.paddedReverse_lt p (C'-1)
    unfold phi pow
    omega
  have hx : C+paddedReverse p (C'-1)=C'+paddedReverse p (C-1) := by omega
  have hx' : (C-1)+paddedReverse p (C'-1)=(C'-1)+paddedReverse p (C-1) := by omega
  have hh:=congrArg (fun t:Nat=>pow (rspan base s)*t) hx'
  dsimp only at hh
  rw [Nat.mul_add,Nat.mul_add] at hh
  have hm:=congrArg (fun t:Nat=>t*rmask base s) hEq
  dsimp only at hm
  rw [Nat.add_mul,Nat.add_mul] at hm
  omega

theorem extra_pad_eq (base c C D T : Nat)
    (hC : 0<C) (hc : C≤pow c) (hb : c+1≤base)
    (hD : 0<D) (hd : D≤pow (c+1)) (s : Shape) :
    num (contact base c C D T s)=num (noPad base (c+1) C D T s) := by
  have hc' : C≤pow (c+1) := by rw [pow_succ];omega
  have he:=contact_num_balance base c C D T hC hc hb hD hd s
  have he':=noPad_num_balance base (c+1) C D T hC hc' hb hD hd s
  omega

theorem noPad_safe (base p C D T : Nat) (s : Shape)
    (hb : Bounded (noPad base p C D T s)) (hf : Full (noPad base p C D T s))
    (hl : low p D<pow p) (he : low p D≠paddedReverse p T) :
    ¬Palindrome (num (noPad base p C D T s)) := by
  intro h
  unfold Palindrome at h
  rw [actual_reverse _ hb hf] at h
  unfold noPad at h
  have hm:=congrArg (fun t:Nat=>t%10^p) h
  dsimp only at hm
  change low p D<10^p at hl
  rw [Fusion196.BoundaryGGRelay.shell_num_mod,Fusion196.BoundaryGGRelay.shell_back_mod,
    Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (X07GuardBridge.paddedReverse_lt _ _)] at hm
  exact he (by omega)

namespace FixedCaps
open Fusion196.BoundaryGGRelay (X Z C0 D0 T0 w0 Xpos Zbal rev_cap0C rev_cap0T bounds0 safe0)

def altC (r : Nat) := 100*BoundaryGGRelay.X r+10
def altWord (r : Nat) (s : Shape) := noPad (r+5) (r+3) (altC r) (D0 r) (T0 r) s

theorem C_alt_reverse (r : Nat) : paddedReverse (r+3) (altC r-1)=900*BoundaryGGRelay.X r+1 := by
  have hx:=Xpos r
  have he : altC r-1=9+10^(r+2)*1 := by
    rw [show (10^(r+2):Nat)=100*BoundaryGGRelay.X r by exact Fusion196.BoundaryGGRelay.powX r 2]
    unfold altC
    omega
  rw [he,show r+3=r+2+1 by omega,reverse_blocks (r+2) 1 _ _
    (by rw [show (10^(r+2):Nat)=100*BoundaryGGRelay.X r by exact Fusion196.BoundaryGGRelay.powX r 2];omega) (by decide),
    show paddedReverse 1 1=1 by decide +kernel]
  rw [show r+2=1+(r+1) by omega,reverse_high_zeros 1 (r+1) 9 (by decide),
    show paddedReverse 1 9=9 by decide +kernel,
    show (10^(r+1):Nat)=10*BoundaryGGRelay.X r by exact Fusion196.BoundaryGGRelay.powX r 1]
  omega

theorem alt_response (r : Nat) : C0 r+phi (r+3) (C0 r)=altC r+phi (r+3) (altC r) := by
  have hx:=Xpos r
  unfold phi
  rw [rev_cap0C,C_alt_reverse,Fusion196.BoundaryGGRelay.powX]
  unfold C0 altC
  omega

theorem altC_bound (r : Nat) : 0<altC r ∧ altC r≤pow (r+3) := by
  have hx:=Xpos r
  unfold altC
  rw [Fusion196.BoundaryGGRelay.powX]
  omega

theorem altC_ten (r : Nat) : altC r%10=0 := by
  unfold altC
  omega

theorem alt_equal (r : Nat) (s : Shape) :
    step (num (altWord r s))=step (num (w0 r s)) := by
  obtain ⟨hC,hc,hD,hd,ht,hT⟩:=bounds0 r
  have hc0 : C0 r≤pow (r+3) := by
    rw [show r+3=r+2+1 by omega,pow_succ]
    omega
  have hT' : 10^(r+3-1)≤T0 r := by
    simpa [pow,show r+3-1=r+2 by omega] using hT
  have he:=extra_pad_eq (r+5) (r+2) (C0 r) (D0 r) (T0 r) hC hc (by omega) hD hd s
  change num (w0 r s)=num (noPad (r+5) (r+3) (C0 r) (D0 r) (T0 r) s) at he
  rw [he]
  exact same_response _ _ _ _ _ _ (altC_bound r).1 (altC_bound r).2 hC hc0
    (by omega) hD hd ht (by omega) hT' (alt_response r).symm s

theorem alt_full (r : Nat) (s : Shape) : Full (altWord r s) := by
  obtain ⟨_,_,hD,hd,ht,hT⟩:=bounds0 r
  exact noPad_full _ _ _ _ _ (altC_bound r).1 (altC_bound r).2 hD hd ht (by omega)
    (by simpa [pow,show r+3-1=r+2 by omega] using hT) s

theorem alt_safe (r : Nat) (s : Shape) : ¬Palindrome (num (altWord r s)) := by
  obtain ⟨_,_,hD,hd,ht,_⟩:=bounds0 r
  apply noPad_safe _ _ _ _ _ _
    (noPad_bound _ _ _ _ _ (altC_bound r).1 (altC_bound r).2 hD hd ht s)
    (alt_full r s) (low_bound _ _ hD hd)
  rw [rev_cap0T]
  have hz:=Zbal r
  have hx:=Xpos r
  unfold low D0
  rw [Fusion196.BoundaryGGRelay.powX]
  omega

theorem boundary_amplitude_zero (r : Nat) (s : Shape) :
    Full (altWord r s) ∧ width (altWord r s)=width (w0 r s) ∧
    ¬Palindrome (num (altWord r s)) ∧ altC r%10=0 ∧
    step (num (altWord r s))=step (num (w0 r s)) := by
  refine ⟨alt_full r s,?_,alt_safe r s,altC_ten r,alt_equal r s⟩
  unfold altWord w0
  rw [noPad_width _ _ _ _ _ (by omega) s,contact_width _ _ _ _ _ (by omega) s]
  omega

#print axioms boundary_amplitude_zero
end FixedCaps

#print axioms same_response
#print axioms noPad_full
end Fusion196.NoPadContactRepick
