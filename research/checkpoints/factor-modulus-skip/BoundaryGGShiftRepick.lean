import NoPadContactRepick

namespace Fusion196.BoundaryGGShiftRepick
open Lychrel196 X07GuardBridge PaperX07Rigidity
open Fusion196.DerivativeAmplitudeReset (Shape)
open Fusion196.BoundaryContactArithmetic
open Fusion196.BoundaryGGRelay
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def L (r:Nat) := 16*pow (r+1)+rd 4 (r+1)+1
def Cs (r:Nat) := 10*L r
def Ts (r:Nat) := TP r+1
def Ds (r:Nat) := DP r+1000*X r
def Es (r:Nat) := 800*X r-2
def Ds0 (r:Nat) := 630*X r+113

theorem Lbal (r:Nat) : 9*L r=1480*X r+5 := by
  have h:=rd_balance 4 (r+1)
  rw [powX r 1] at h
  change 9*rd 4 (r+1)+4=4*(10^1*X r) at h
  have he : pow (r+1)=10*X r := powX r 1
  unfold L
  rw [he]
  omega

theorem Lpositive (r:Nat) : 0<L r ∧ L r<pow (r+3) := by
  have hx:=Xpos r
  have h:=Lbal r
  rw [powX r 3]
  omega

theorem R_L (r:Nat) : 9*paddedReverse (r+3) (L r-1)=4000*X r+149 := by
  have hL : L r-1=rd 4 (r+1)+10^(r+1)*16 := by unfold L pow;omega
  rw [hL,show r+3=(r+1)+2 by omega,
    reverse_blocks (r+1) 2 _ _ (rd_bound 4 (r+1) (by decide)) (by decide),
    rd_reverse _ _ (by decide),show paddedReverse 2 16=61 by decide +kernel]
  have h:=rd_balance 4 (r+1)
  rw [powX r 1] at h
  omega

theorem R_Cs (r:Nat) :
    paddedReverse (r+4) (Cs r-1)=9000*X r+paddedReverse (r+3) (L r-1) := by
  have hL:=Lpositive r
  have hb : L r-1<10^(r+3) := by unfold pow at hL;omega
  have he : Cs r-1=9+10*(L r-1) := by unfold Cs;omega
  rw [he,show r+4=1+(r+3) by omega,
    show 9+10*(L r-1)=9+10^1*(L r-1) by rfl,
    reverse_blocks 1 (r+3) _ _ (by decide) hb,
    show paddedReverse 1 9=9 by decide +kernel,
    show (10^(r+3):Nat)=1000*X r by exact powX r 3]
  omega

theorem Cresponse (r:Nat) :
    Cs r+phi (r+4) (Cs r)=CP r+10*phi (r+3) (CP r) := by
  have hL:=Lbal r
  have hR:=R_L r
  have hR' := R_Cs r
  have hbound := X07GuardBridge.paddedReverse_lt (r+3) (L r-1)
  have hbound' := X07GuardBridge.paddedReverse_lt (r+4) (Cs r-1)
  change paddedReverse (r+3) (L r-1)<pow (r+3) at hbound
  change paddedReverse (r+4) (Cs r-1)<pow (r+4) at hbound'
  rw [powX r 3] at hbound
  rw [powX r 4] at hbound'
  have hv:=Vbal r
  rw [phip]
  unfold phi
  rw [powX r 4,hR']
  unfold Cs CP
  omega

theorem R_Ts (r:Nat) :
    paddedReverse (r+4) (Ts r)=paddedReverse (r+4) (TP r)+1000*X r := by
  have hx:=Xpos r
  have hb : 800*X r-3<10^(r+3) := by rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];omega
  have he : TP r=8+10^1*(800*X r-3) := by unfold TP;omega
  have he' : Ts r=9+10^1*(800*X r-3) := by unfold Ts;omega
  rw [he,he',show r+4=1+(r+3) by omega,
    reverse_blocks 1 (r+3) 8 _ (by decide) hb,
    reverse_blocks 1 (r+3) 9 _ (by decide) hb,
    show paddedReverse 1 8=8 by decide +kernel,show paddedReverse 1 9=9 by decide +kernel,
    show (10^(r+3):Nat)=1000*X r by exact powX r 3]
  omega

theorem R_Ds (r:Nat) :
    paddedReverse (r+4) (Ds r-1)=paddedReverse (r+4) (DP r-1)+1 := by
  have hx:=Xpos r
  have hb : 110*X r+117<10^(r+3) := by rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];omega
  have he : DP r-1=110*X r+117+10^(r+3)*1 := by
    rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];unfold DP;omega
  have he' : Ds r-1=110*X r+117+10^(r+3)*2 := by
    rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];unfold Ds DP;omega
  rw [he,he',show r+4=(r+3)+1 by omega,
    reverse_blocks (r+3) 1 _ _ hb (by decide),
    reverse_blocks (r+3) 1 _ _ hb (by decide),
    show paddedReverse 1 1=1 by decide +kernel,show paddedReverse 1 2=2 by decide +kernel]
  omega

theorem capResponse (r:Nat) :
    Ts r+1+phi (r+4) (Ds r)=TP r+1+phi (r+4) (DP r) ∧
    Ds r+phi (r+4) (Ts r+1)=DP r+phi (r+4) (TP r+1) := by
  have hD:=R_Ds r
  have hT:=R_Ts r
  have hD1 := X07GuardBridge.paddedReverse_lt (r+4) (Ds r-1)
  have hD2 := X07GuardBridge.paddedReverse_lt (r+4) (DP r-1)
  have hT1 := X07GuardBridge.paddedReverse_lt (r+4) (Ts r)
  have hT2 := X07GuardBridge.paddedReverse_lt (r+4) (TP r)
  unfold phi
  rw [show Ts r+1-1=Ts r by omega,show TP r+1-1=TP r by omega,hD,hT]
  unfold Ts Ds
  unfold pow
  omega

theorem bounds (r:Nat) :
    0<Cs r ∧ Cs r≤pow (r+4) ∧ 0<Ds r ∧ Ds r≤pow (r+4) ∧
    pow (r+3)≤Ts r ∧ Ts r<pow (r+4) := by
  have hx:=Xpos r
  have hl:=Lbal r
  unfold Cs Ds Ts DP TP
  rw [powX r 4,powX r 3]
  omega

theorem shiftAlgebra (r:Nat) :
    Ts r+1=10*Es r ∧ Ds r+L r=10*L r+Ds0 r := by
  have hx:=Xpos r
  have hl:=Lbal r
  unfold Ts TP Es Ds DP Ds0
  omega

#print axioms Cresponse
#print axioms capResponse
#print axioms bounds
#print axioms shiftAlgebra
end Fusion196.BoundaryGGShiftRepick

namespace Fusion196.BoundaryGGShiftRepick
open Lychrel196 X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge (num width backwards Full Bounded actual_reverse)
open Fusion196.DerivativeAmplitudeReset (Shape)
open Fusion196.BoundaryContactArithmetic
open Fusion196.BoundaryGGRelay
open Fusion196.NoPadContactRepick

def ws (r:Nat) (s:Shape) := noPad (r+5) (r+4) (Cs r) (Ds r) (Ts r) s

theorem fulls (r:Nat) (s:Shape) : Full (ws r s) := by
  obtain ⟨hC,hc,hD,hd,hT,ht⟩:=bounds r
  refine noPad_full _ _ _ _ _ hC hc hD hd ht (by omega) ?_ s
  simpa [pow,show r+4-1=r+3 by omega] using hT
theorem bounds_s (r:Nat) (s:Shape) : Bounded (ws r s) := by
  obtain ⟨hC,hc,hD,hd,_,ht⟩:=bounds r
  exact noPad_bound _ _ _ _ _ hC hc hD hd ht s

theorem width_s (r:Nat) (s:Shape) :
    width (ws r s)=width (w0 r s)+1 := by
  have h:=noPad_width (r+5) (r+4) (Cs r) (Ds r) (Ts r) (by omega) s
  have h0:=contact_width (r+5) (r+2) (C0 r) (D0 r) (T0 r) (by omega) s
  change width (ws r s)=_ at h
  change width (w0 r s)=_ at h0
  omega

theorem safe_s (r:Nat) (s:Shape) : ¬Palindrome (num (ws r s)) := by
  obtain ⟨_,_,hD,hd,_,_⟩:=bounds r
  apply noPad_safe _ _ _ _ _ _ (bounds_s r s) (fulls r s) (low_bound _ _ hD hd)
  rw [R_Ts,rev_capPT]
  have hx:=Xpos r
  unfold low Ds DP
  rw [powX]
  omega

theorem Cresponse_p (r:Nat) :
    Cs r+phi (r+4) (Cs r)=CP r+phi (r+4) (CP r) := by
  have hr:=Cresponse r
  have h : phi (r+4) (CP r)=10*phi (r+3) (CP r) := by
    rw [phip]
    unfold phi
    rw [powX,rev_capPC]
    have hv:=Vbound r
    have hx:=Xpos r
    omega
  simpa only [h] using hr

theorem capGauge (r:Nat) (s:Shape) :
    step (num (noPad (r+5) (r+4) (Cs r) (DP r) (TP r) s))=step (num (ws r s)) := by
  obtain ⟨hC,hc,hD,hd,hT,ht⟩:=bounds r
  obtain ⟨_,_,hD0,hd0,ht0,hT0⟩:=boundsp r
  have hb0 : DP r≤pow (r+4):=by simpa using hd0
  have hbT0 : TP r<pow (r+4):=by simpa using ht0
  have htop0 : 10^(r+4-1)≤TP r:=by simpa [pow,show r+4-1=r+3 by omega] using hT0
  rw [step,step,actual_reverse _ (noPad_bound _ _ _ _ _ hC hc hD0 hb0 hbT0 s)
    (noPad_full _ _ _ _ _ hC hc hD0 hb0 hbT0 (by omega) htop0 s),
    actual_reverse _ (bounds_s r s) (fulls r s)]
  have hn:=noPad_num_balance (r+5) (r+4) (Cs r) (DP r) (TP r) hC hc (by omega) hD0 hb0 s
  have hn' := noPad_num_balance (r+5) (r+4) (Cs r) (Ds r) (Ts r) hC hc (by omega) hD hd s
  have hr:=noPad_rev_balance (r+5) (r+4) (Cs r) (DP r) (TP r) hC hc (by omega) hD0 hb0 s
  have hr':=noPad_rev_balance (r+5) (r+4) (Cs r) (Ds r) (Ts r) hC hc (by omega) hD hd s
  change num (ws r s)+_+_=_ at hn'
  change backwards (ws r s)+_+_=_ at hr'
  rw [R_Ts,R_Ds,Nat.mul_add,Nat.mul_one] at hr'
  unfold Ds Ts at hn'
  rw [Nat.mul_add,Nat.mul_one] at hn'
  omega

theorem same_next (r:Nat) (s:Shape) : step (num (ws r s))=num (w2 r s) := by
  obtain ⟨hC,hc,_,_,_,_⟩:=bounds r
  obtain ⟨hCP,hcp,hD,hd,ht,hT⟩:=boundsp r
  have hc0 : CP r≤pow (r+4) := by
    rw [show r+4=r+3+1 by omega,pow_succ];omega
  have hd0 : DP r≤pow (r+4):=by simpa using hd
  have ht0 : TP r<pow (r+4):=by simpa using ht
  have htop : 10^(r+4-1)≤TP r:=by simpa [pow,show r+4-1=r+3 by omega] using hT
  have ha:=same_response (r+5) (r+4) (CP r) (Cs r) (DP r) (TP r)
    hCP hc0 hC hc (by omega) hD hd0 ht0 (by omega) htop (Cresponse_p r).symm s
  have he:=extra_pad_eq (r+5) (r+3) (CP r) (DP r) (TP r) hCP hcp (by omega) hD hd s
  change num (wp r s)=num (noPad (r+5) (r+4) (CP r) (DP r) (TP r) s) at he
  rw [←capGauge r s,←ha,←he]
  exact companion r s

theorem shifted_numeric (r:Nat) (s:Shape) :
    num (ws r s)+Ds0 r+(10*room r s)*L r =
      L r*(10*stockMask r s)+L r+(10*room r s)*Es r := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=bounds r
  have h:=noPad_num_balance (r+5) (r+4) (Cs r) (Ds r) (Ts r) hC hc (by omega) hD hd s
  change num (ws r s)+Ds r+room r s*(Cs r-1)=Cs r*stockMask r s+Cs r+room r s*Ts r at h
  have he:=shiftAlgebra r
  have hpos : 0<Cs r := hC
  have h1:=congrArg (fun t:Nat=>room r s*t) (show Ts r+1=10*Es r from he.1)
  have h2:=congrArg (fun t:Nat=>room r s*t) (show Cs r-1+1=Cs r by omega)
  simp only [Nat.mul_add,Nat.mul_one] at h1 h2
  unfold Cs at h h2
  have hr1:room r s*(10*Es r)=(10*room r s)*Es r:=by ac_rfl
  have hr2:room r s*(10*L r)=(10*room r s)*L r:=by ac_rfl
  have hr3:10*L r*stockMask r s=L r*(10*stockMask r s):=by ac_rfl
  rw [hr1] at h1
  rw [hr2] at h2
  rw [hr3] at h
  omega

theorem shiftedGG (r:Nat) (s:Shape) :
    Full (ws r s) ∧ ¬Palindrome (num (ws r s)) ∧
    width (ws r s)=width (w0 r s)+1 ∧
    step (num (ws r s))=step (step (num (w0 r s))) ∧
    num (ws r s)+Ds0 r+(10*room r s)*L r =
      L r*(10*stockMask r s)+L r+(10*room r s)*Es r := by
  refine ⟨fulls r s,safe_s r s,width_s r s,?_,shifted_numeric r s⟩
  rw [first,second,same_next]

#print axioms shiftedGG
#print axioms same_next
#print axioms shifted_numeric
end Fusion196.BoundaryGGShiftRepick
