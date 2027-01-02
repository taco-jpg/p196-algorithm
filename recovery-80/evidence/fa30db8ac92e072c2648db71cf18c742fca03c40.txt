import BoundaryContactArithmetic

namespace Fusion196.BoundaryGGRelay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset (Shape shell shell_num shell_back)
open Fusion196.BoundaryContactArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rd (d : Nat) : Nat→Nat
  | 0 => 0
  | r+1 => d+10*rd d r

theorem rd_balance (d r : Nat) : 9*rd d r+d=d*pow r := by
  induction r with
  | zero => simp [rd,pow]
  | succ r ih =>
    simp only [rd,pow_succ]
    have h : d*(10*pow r)=10*(d*pow r) := by ac_rfl
    rw [h]
    omega

theorem rd_bound (d r : Nat) (hd : d≤9) : rd d r<pow r := by
  induction r with
  | zero => simp [rd,pow]
  | succ r ih => rw [rd,pow_succ];omega

theorem rd_reverse (d r : Nat) (hd : d≤9) : paddedReverse r (rd d r)=rd d r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change paddedReverse (r+1) (d+10*rd d r)=d+10*rd d r
    rw [show r+1=1+r by omega]
    change paddedReverse (1+r) (d+10^1*rd d r)=d+10*rd d r
    rw [reverse_blocks 1 r d (rd d r) (by omega) (rd_bound d r hd),ih,reverse_one,Nat.mod_eq_of_lt (by omega : d<10)]
    have h:=rd_balance d r
    unfold pow at h
    rw [Nat.mul_comm (10^r) d]
    omega

def X (r : Nat) := pow r
def Z (r : Nat) := rd 8 r
def V (r : Nat) := rd 2 r

def C0 (r : Nat) := 100*X r-1
def D0 (r : Nat) := 100*X r+100*Z r+91
def T0 (r : Nat) := 900*X r+100*Z r+78
def C1 (r : Nat) := 200*X r+9
def D1 (r : Nat) := 310*X r+2
def T1 (r : Nat) := 1890*X r-3
def CP (r : Nat) := 200*X r+100*V r+9
def DP (r : Nat) := 1110*X r+118
def TP (r : Nat) := 8000*X r-22
def C2 (r : Nat) := 2200*X r-11
def D2 (r : Nat) := 2310*X r+121
def T2 (r : Nat) := 10890*X r-133

def w0 (r : Nat) (s : Shape) := contact (r+5) (r+2) (C0 r) (D0 r) (T0 r) s
def w1 (r : Nat) (s : Shape) := contact (r+5) (r+3) (C1 r) (D1 r) (T1 r) s
def wp (r : Nat) (s : Shape) := contact (r+5) (r+3) (CP r) (DP r) (TP r) s
def w2 (r : Nat) (s : Shape) := contact (r+5) (r+4) (C2 r) (D2 r) (T2 r) s

theorem Xpos (r : Nat) : 0<X r := pow_pos _
theorem Zbound (r : Nat) : Z r<X r := rd_bound 8 r (by decide)
theorem Vbound (r : Nat) : V r<X r := rd_bound 2 r (by decide)
theorem Zbal (r : Nat) : 9*Z r+8=8*X r := rd_balance 8 r
theorem Vbal (r : Nat) : 9*V r+2=2*X r := rd_balance 2 r
theorem Zrev (r : Nat) : paddedReverse r (Z r)=Z r := rd_reverse 8 r (by decide)
theorem Vrev (r : Nat) : paddedReverse r (V r)=V r := rd_reverse 2 r (by decide)
theorem powX (r d : Nat) : pow (r+d)=10^d*X r := by simp [pow,X,Nat.pow_add,Nat.mul_comm]

theorem bounds0 (r : Nat) :
    0<C0 r ∧ C0 r≤pow (r+2) ∧ 0<D0 r ∧ D0 r≤pow (r+2+1) ∧
    T0 r<pow (r+2+1) ∧ pow (r+2)≤T0 r := by
  have hx:=Xpos r
  have hz:=Zbound r
  simp only [C0,D0,T0,show r+2+1=r+3 by omega,powX,show (10^2:Nat)=100 by decide,show (10^3:Nat)=1000 by decide]
  omega
theorem bounds1 (r : Nat) :
    0<C1 r ∧ C1 r≤pow (r+3) ∧ 0<D1 r ∧ D1 r≤pow (r+3+1) ∧
    T1 r<pow (r+3+1) ∧ pow (r+3)≤T1 r := by
  have hx:=Xpos r
  simp only [C1,D1,T1,show r+3+1=r+4 by omega,powX,show (10^3:Nat)=1000 by decide,show (10^4:Nat)=10000 by decide]
  omega
theorem boundsp (r : Nat) :
    0<CP r ∧ CP r≤pow (r+3) ∧ 0<DP r ∧ DP r≤pow (r+3+1) ∧
    TP r<pow (r+3+1) ∧ pow (r+3)≤TP r := by
  have hx:=Xpos r
  have hv:=Vbound r
  simp only [CP,DP,TP,show r+3+1=r+4 by omega,powX,show (10^3:Nat)=1000 by decide,show (10^4:Nat)=10000 by decide]
  omega
theorem bounds2 (r : Nat) :
    0<C2 r ∧ C2 r≤pow (r+4) ∧ 0<D2 r ∧ D2 r≤pow (r+4+1) ∧
    T2 r<pow (r+4+1) ∧ pow (r+4)≤T2 r := by
  have hx:=Xpos r
  simp only [C2,D2,T2,show r+4+1=r+5 by omega,powX,show (10^4:Nat)=10000 by decide,show (10^5:Nat)=100000 by decide]
  omega

theorem full0 (r : Nat) (s : Shape) : Full (w0 r s) := by
  obtain ⟨hC,hc,hD,hd,ht,hT⟩:=bounds0 r
  exact contact_full _ _ _ _ _ hC hc hD hd ht hT s
theorem full1 (r : Nat) (s : Shape) : Full (w1 r s) := by
  obtain ⟨hC,hc,hD,hd,ht,hT⟩:=bounds1 r
  exact contact_full _ _ _ _ _ hC hc hD hd ht hT s
theorem fullp (r : Nat) (s : Shape) : Full (wp r s) := by
  obtain ⟨hC,hc,hD,hd,ht,hT⟩:=boundsp r
  exact contact_full _ _ _ _ _ hC hc hD hd ht hT s
theorem full2 (r : Nat) (s : Shape) : Full (w2 r s) := by
  obtain ⟨hC,hc,hD,hd,ht,hT⟩:=bounds2 r
  exact contact_full _ _ _ _ _ hC hc hD hd ht hT s
theorem bound0 (r : Nat) (s : Shape) : Bounded (w0 r s) := by
  obtain ⟨hC,hc,hD,hd,ht,_⟩:=bounds0 r
  exact contact_bound _ _ _ _ _ hC hc hD hd ht s
theorem bound1 (r : Nat) (s : Shape) : Bounded (w1 r s) := by
  obtain ⟨hC,hc,hD,hd,ht,_⟩:=bounds1 r
  exact contact_bound _ _ _ _ _ hC hc hD hd ht s
theorem boundp (r : Nat) (s : Shape) : Bounded (wp r s) := by
  obtain ⟨hC,hc,hD,hd,ht,_⟩:=boundsp r
  exact contact_bound _ _ _ _ _ hC hc hD hd ht s
theorem bound2 (r : Nat) (s : Shape) : Bounded (w2 r s) := by
  obtain ⟨hC,hc,hD,hd,ht,_⟩:=bounds2 r
  exact contact_bound _ _ _ _ _ hC hc hD hd ht s

/-- Padded reversal of a two-digit cap placed above a repeated digit run. -/
theorem rev_top_rd (r d u : Nat) (hd : d≤9) (hu : u<100) :
    paddedReverse (r+2) (rd d r+pow r*u)=paddedReverse 2 u+100*rd d r := by
  change paddedReverse (r+2) (rd d r+10^r*u)=_
  rw [reverse_blocks r 2 _ _ (rd_bound d r hd) hu,rd_reverse d r hd]

theorem rev_cap0Csmall (r : Nat) :
    paddedReverse (r+2) (C0 r-1)=90*X r-1 := by
  have hx:=Xpos r
  have hC : C0 r-1=10^(r+2)-1-1 := by
    rw [show (10^(r+2):Nat)=100*X r by exact powX r 2]
    unfold C0
    omega
  have h1 := reverse_high_zeros 1 (r+1) 1 (by decide)
  have h1' : paddedReverse (r+2) 1=10*X r := by
    rw [show r+2=1+(r+1) by omega,h1,show paddedReverse 1 1=1 by decide +kernel,
      show (10^(r+1):Nat)=10*X r by exact powX r 1]
    simp
  have ht:=reverse_complement (r+2) 1 (by rw [show (10^(r+2):Nat)=100*X r by exact powX r 2];omega)
  change paddedReverse (r+2) (10^(r+2)-1-1)+paddedReverse (r+2) 1+1=10^(r+2) at ht
  have ht' : paddedReverse (r+2) (10^(r+2)-1-1)+10*X r+1=100*X r := by
    calc
      _ = paddedReverse (r+2) (10^(r+2)-1-1)+paddedReverse (r+2) 1+1 := by rw [h1']
      _ = 10^(r+2) := ht
      _ = _ := powX r 2
  rw [hC]
  omega

theorem rev_cap0C (r : Nat) : paddedReverse (r+3) (C0 r-1)=900*X r-10 := by
  have hc : C0 r-1<10^(r+2) := by
    have hx:=Xpos r
    unfold C0
    rw [show (10^(r+2):Nat)=100*X r by exact powX r 2]
    omega
  rw [show r+3=r+2+1 by omega,reverse_high_zeros _ _ _ hc,rev_cap0Csmall]
  have hx:=Xpos r
  omega

theorem rev_cap0D (r : Nat) : paddedReverse (r+3) (D0 r-1)=90*X r+10*Z r+1 := by
  have hx:=Xpos r
  have hz:=Zbound r
  have h : D0 r-1=90+10^2*(X r+Z r) := by unfold D0;omega
  have hb : X r+Z r<10^(r+1) := by rw [show (10^(r+1):Nat)=10*X r by exact powX r 1];omega
  rw [h,show r+3=2+(r+1) by omega,reverse_blocks 2 (r+1) _ _ (by decide) hb,
    show paddedReverse 2 90=9 by decide +kernel]
  have hh : paddedReverse (r+1) (X r+Z r)=1+10*Z r := by
    rw [show X r+Z r=Z r+10^r*1 by unfold X pow;omega,
      reverse_blocks r 1 _ _ hz (by decide),show paddedReverse 1 1=1 by decide +kernel,Zrev]
  rw [hh,show (10^(r+1):Nat)=10*X r by exact powX r 1]
  omega

theorem rev_cap0T (r : Nat) : paddedReverse (r+3) (T0 r)=870*X r+10*Z r+9 := by
  have hx:=Xpos r
  have hz:=Zbound r
  have h : T0 r=78+10^2*(9*X r+Z r) := by unfold T0;omega
  have hb : 9*X r+Z r<10^(r+1) := by rw [show (10^(r+1):Nat)=10*X r by exact powX r 1];omega
  rw [h,show r+3=2+(r+1) by omega,reverse_blocks 2 (r+1) _ _ (by decide) hb,
    show paddedReverse 2 78=87 by decide +kernel]
  have hh : paddedReverse (r+1) (9*X r+Z r)=9+10*Z r := by
    rw [show 9*X r+Z r=Z r+10^r*9 by unfold X pow;omega,
      reverse_blocks r 1 _ _ hz (by decide),show paddedReverse 1 9=9 by decide +kernel,Zrev]
  rw [hh,show (10^(r+1):Nat)=10*X r by exact powX r 1]
  omega

theorem rev_cap1Csmall (r : Nat) : paddedReverse (r+3) (C1 r-1)=800*X r+2 := by
  have hx:=Xpos r
  have he : C1 r-1=8+10^(r+2)*2 := by
    rw [show (10^(r+2):Nat)=100*X r by exact powX r 2]
    unfold C1
    omega
  rw [he,show r+3=r+2+1 by omega,reverse_blocks (r+2) 1 _ _
    (by rw [show (10^(r+2):Nat)=100*X r by exact powX r 2];omega) (by decide),
    show paddedReverse 1 2=2 by decide +kernel]
  have he' := reverse_high_zeros 1 (r+1) 8 (by decide)
  rw [show r+2=1+(r+1) by omega,he',show paddedReverse 1 8=8 by decide +kernel,
    show (10^(r+1):Nat)=10*X r by exact powX r 1]
  omega
theorem rev_cap1C (r : Nat) : paddedReverse (r+4) (C1 r-1)=8000*X r+20 := by
  have hx:=Xpos r
  have hc : C1 r-1<10^(r+3) := by
    unfold C1;rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];omega
  rw [show r+4=r+3+1 by omega,reverse_high_zeros _ _ _ hc,rev_cap1Csmall]
  omega
theorem rev_cap1D (r : Nat) : paddedReverse (r+4) (D1 r-1)=1000*X r+130 := by
  have hx:=Xpos r
  have he : D1 r-1=1+10^(r+1)*31 := by
    rw [show (10^(r+1):Nat)=10*X r by exact powX r 1]
    unfold D1
    omega
  rw [he,show r+4=r+1+3 by omega,reverse_blocks (r+1) 3 _ _
    (by rw [show (10^(r+1):Nat)=10*X r by exact powX r 1];omega) (by decide),
    show paddedReverse 3 31=130 by decide +kernel]
  have hh:=reverse_high_zeros 1 r 1 (by decide)
  rw [show r+1=1+r by omega,hh,show paddedReverse 1 1=1 by decide +kernel]
  change 130+1000*(pow r*1)=_
  unfold X
  omega
theorem rev_cap1T (r : Nat) : paddedReverse (r+4) (T1 r)=8000*X r-119 := by
  have hx:=Xpos r
  have he : T1 r=(10^(r+1)-3)+10^(r+1)*188 := by
    rw [show (10^(r+1):Nat)=10*X r by exact powX r 1]
    unfold T1
    omega
  rw [he,show r+4=r+1+3 by omega,reverse_blocks (r+1) 3 _ _
    (by rw [show (10^(r+1):Nat)=10*X r by exact powX r 1];omega) (by decide),
    show paddedReverse 3 188=881 by decide +kernel]
  have hq:=reverse_complement (r+1) 2 (by rw [show (10^(r+1):Nat)=10*X r by exact powX r 1];omega)
  rw [show 10^(r+1)-3=10^(r+1)-1-2 by omega]
  -- exact low complement reversal
  have hl : paddedReverse (r+1) (10^(r+1)-1-2)=8*X r-1 := by
    have h2' : paddedReverse (r+1) 2=2*X r := by
      rw [show r+1=1+r by omega,reverse_high_zeros 1 r 2 (by decide),
        show paddedReverse 1 2=2 by decide +kernel]
      unfold X pow
      omega
    change paddedReverse (r+1) (10^(r+1)-1-2)+paddedReverse (r+1) 2+1=10^(r+1) at hq
    have hq' : paddedReverse (r+1) (10^(r+1)-1-2)+2*X r+1=10*X r := by
      calc
        _ = paddedReverse (r+1) (10^(r+1)-1-2)+paddedReverse (r+1) 2+1 := by rw [h2']
        _ = 10^(r+1) := hq
        _ = _ := powX r 1
    omega
  rw [hl]
  omega

theorem rev_capPCsmall (r : Nat) : paddedReverse (r+3) (CP r-1)=800*X r+10*V r+2 := by
  have hx:=Xpos r
  have hv:=Vbound r
  have he : CP r-1=8+100*(2*X r+V r) := by unfold CP;omega
  have hh : 2*X r+V r<10^(r+1) := by rw [show (10^(r+1):Nat)=10*X r by exact powX r 1];omega
  rw [he,show r+3=2+(r+1) by omega,reverse_blocks 2 (r+1) _ _ (by decide) hh,
    show paddedReverse 2 8=80 by decide +kernel]
  rw [show 2*X r+V r=V r+10^r*2 by unfold X pow;omega,
    reverse_blocks r 1 _ _ hv (by decide),show paddedReverse 1 2=2 by decide +kernel,Vrev,
    show (10^(r+1):Nat)=10*X r by exact powX r 1]
  omega
theorem rev_capPC (r : Nat) : paddedReverse (r+4) (CP r-1)=8000*X r+100*V r+20 := by
  have hx:=Xpos r
  have hv:=Vbound r
  have hc : CP r-1<10^(r+3) := by
    unfold CP;rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];omega
  rw [show r+4=r+3+1 by omega,reverse_high_zeros _ _ _ hc,rev_capPCsmall]
  omega
theorem rev_capPD (r : Nat) : paddedReverse (r+4) (DP r-1)=7110*X r+111 := by
  by_cases hsmall : r<3
  · have hs:r=0∨r=1∨r=2:=by omega
    rcases hs with rfl|rfl|rfl <;> decide +kernel
  · let k:=r-3
    have hk:r=k+3:=by unfold k;omega
    have hp:117<10^r:=by
      rw [hk,Nat.pow_add]
      have hpos : 0<10^k := Nat.pow_pos (by decide)
      omega
    have he : DP r-1=117+10^r*1110 := by unfold DP X pow;omega
    rw [he,reverse_blocks r 4 _ _ hp (by decide),show paddedReverse 4 1110=111 by decide +kernel]
    have hr : paddedReverse r 117=711*10^k := by
      rw [hk,show k+3=3+k by omega,reverse_high_zeros 3 k 117 (by decide),
        show paddedReverse 3 117=711 by decide +kernel]
      ac_rfl
    rw [hr,show X r=1000*10^k by unfold X pow;rw [hk,Nat.pow_add];simp [Nat.mul_comm]]
    omega
theorem rev_capPT (r : Nat) : paddedReverse (r+4) (TP r)=8800*X r-3 := by
  have hx:=Xpos r
  have he : TP r=(10^(r+3)-22)+10^(r+3)*7 := by
    rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3]
    unfold TP
    omega
  rw [he,show r+4=r+3+1 by omega,reverse_blocks (r+3) 1 _ _
    (by rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];omega) (by decide),
    show paddedReverse 1 7=7 by decide +kernel]
  have hq:=reverse_complement (r+3) 21 (by rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3];omega)
  have hr : paddedReverse (r+3) 21=120*X r := by
    rw [show r+3=2+(r+1) by omega,reverse_high_zeros 2 (r+1) 21 (by decide),
      show paddedReverse 2 21=12 by decide +kernel,show (10^(r+1):Nat)=10*X r by exact powX r 1]
    omega
  rw [hr,show (10^(r+3):Nat)=1000*X r by exact powX r 3] at hq
  have hl : paddedReverse (r+3) (10^(r+3)-22)=880*X r-1 := by
    rw [show 10^(r+3)-22=10^(r+3)-1-21 by omega]
    rw [show (10^(r+3):Nat)=1000*X r by exact powX r 3] at *
    omega
  rw [hl]
  omega
theorem rev_cap2T (r : Nat) : paddedReverse (r+5) (T2 r)=76900*X r-1199 := by
  by_cases hsmall : r<3
  · have hs:r=0∨r=1∨r=2:=by omega
    rcases hs with rfl|rfl|rfl <;> decide +kernel
  · let k:=r-3
    have hk:r=k+3:=by unfold k;omega
    have hx:=Xpos r
    have hp : 133<10^r:=by
      rw [hk,Nat.pow_add]
      have hpos : 0<10^k := Nat.pow_pos (by decide)
      omega
    have he : T2 r=(10^r-133)+10^r*10889 := by
      unfold T2 X pow
      omega
    rw [he,reverse_blocks r 5 _ _ (by omega) (by decide),
      show paddedReverse 5 10889=98801 by decide +kernel]
    have hq:=reverse_complement r 132 (by omega)
    have hr : paddedReverse r 132=231*10^k := by
      rw [hk,show k+3=3+k by omega,reverse_high_zeros 3 k 132 (by decide),
        show paddedReverse 3 132=231 by decide +kernel]
      ac_rfl
    have hX : X r=1000*10^k := by unfold X pow;rw [hk,Nat.pow_add];simp [Nat.mul_comm]
    have hl : paddedReverse r (10^r-133)=769*10^k-1 := by
      rw [show 10^r-133=10^r-1-132 by omega]
      rw [hr] at hq
      change paddedReverse r (10^r-1-132)+231*10^k+1=X r at hq
      rw [hX] at hq
      omega
    rw [hl,hX]
    have hpos :0<10^k := Nat.pow_pos (by decide)
    omega

theorem phi0 (r : Nat) : phi (r+2) (C0 r)=10*X r+1 := by
  unfold phi
  rw [rev_cap0Csmall,powX]
  have hx:=Xpos r
  omega
theorem phi1 (r : Nat) : phi (r+3) (C1 r)=200*X r-2 := by
  unfold phi
  rw [rev_cap1Csmall,powX]
  have hx:=Xpos r
  omega
theorem phip (r : Nat) : phi (r+3) (CP r)=200*X r-10*V r-2 := by
  unfold phi
  rw [rev_capPCsmall,powX]
  have hx:=Xpos r
  have hv:=Vbound r
  omega

def stockMask (r : Nat) (s : Shape) := rmask (r+5) s
def room (r : Nat) (s : Shape) := pow (rspan (r+5) s)

/-- Exact source/target numeric balances, in the shared mask scale. -/
theorem numeric0 (r : Nat) (s : Shape) :
    num (w0 r s)+100*Z r+92=(100*X r-1)*stockMask r s+
      (800*X r+100*Z r+80)*room r s := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=bounds0 r
  have he:=contact_num_balance (r+5) (r+2) (C0 r) (D0 r) (T0 r) hC hc (by omega) hD hd s
  change num (w0 r s)+D0 r+room r s*(C0 r-1)=C0 r*stockMask r s+C0 r+room r s*T0 r at he
  have hx:=Xpos r
  unfold C0 D0 T0 at he
  -- Use a single shared room multiplier on the polynomial coefficients.
  have h : (800*X r+100*Z r+80)+(100*X r-1-1)=900*X r+100*Z r+78 := by omega
  rw [←h,Nat.mul_add] at he
  rw [Nat.mul_comm (800*X r+100*Z r+80)]
  omega
theorem numeric1 (r : Nat) (s : Shape) :
    num (w1 r s)+110*X r = (200*X r+9)*stockMask r s+
      (1690*X r-11)*room r s+7 := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=bounds1 r
  have he:=contact_num_balance (r+5) (r+3) (C1 r) (D1 r) (T1 r) hC hc (by omega) hD hd s
  change num (w1 r s)+D1 r+room r s*(C1 r-1)=C1 r*stockMask r s+C1 r+room r s*T1 r at he
  have hx:=Xpos r
  unfold C1 D1 T1 at he
  have h : (1690*X r-11)+(200*X r+9-1)=1890*X r-3 := by omega
  rw [←h,Nat.mul_add] at he
  rw [Nat.mul_comm (1690*X r-11)]
  omega
theorem numericp (r : Nat) (s : Shape) :
    num (wp r s)+910*X r+109 =
      (200*X r+100*V r+9)*stockMask r s+(7800*X r-100*V r-30)*room r s+100*V r := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=boundsp r
  have he:=contact_num_balance (r+5) (r+3) (CP r) (DP r) (TP r) hC hc (by omega) hD hd s
  change num (wp r s)+DP r+room r s*(CP r-1)=CP r*stockMask r s+CP r+room r s*TP r at he
  have hx:=Xpos r
  have hv:=Vbound r
  unfold CP DP TP at he
  have h : (7800*X r-100*V r-30)+(200*X r+100*V r+9-1)=8000*X r-22 := by omega
  rw [←h,Nat.mul_add] at he
  rw [Nat.mul_comm (7800*X r-100*V r-30)]
  omega
theorem numeric2 (r : Nat) (s : Shape) :
    num (w2 r s)+110*X r+132 =
      (2200*X r-11)*stockMask r s+(8690*X r-121)*room r s := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=bounds2 r
  have he:=contact_num_balance (r+5) (r+4) (C2 r) (D2 r) (T2 r) hC hc (by omega) hD hd s
  change num (w2 r s)+D2 r+room r s*(C2 r-1)=C2 r*stockMask r s+C2 r+room r s*T2 r at he
  have hx:=Xpos r
  unfold C2 D2 T2 at he
  have h : (8690*X r-121)+(2200*X r-11-1)=10890*X r-133 := by omega
  rw [←h,Nat.mul_add] at he
  rw [Nat.mul_comm (8690*X r-121)]
  omega

theorem reverse0 (r : Nat) (s : Shape) :
    backwards (w0 r s)+30*X r =
      (100*X r+10)*stockMask r s+(810*X r-10*Z r-11)*room r s+10*Z r+19 := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=bounds0 r
  have he:=contact_rev_balance (r+5) (r+2) (C0 r) (D0 r) (T0 r) hC hc (by omega) hD hd s
  change backwards (w0 r s)+paddedReverse (r+2+1) (C0 r-1)+room r s*paddedReverse (r+2+1) (D0 r-1)=
    10*(phi (r+2) (C0 r)*stockMask r s)+paddedReverse (r+2+1) (T0 r)+room r s*paddedReverse (r+2+1) (C0 r-1) at he
  rw [show r+2+1=r+3 by omega,rev_cap0C,rev_cap0D,rev_cap0T,phi0] at he
  have hx:=Xpos r
  have hz:=Zbound r
  have h : (810*X r-10*Z r-11)+(90*X r+10*Z r+1)=900*X r-10 := by omega
  have hroom : room r s*(900*X r-10)=(810*X r-10*Z r-11)*room r s+room r s*(90*X r+10*Z r+1) := by
    rw [←h,Nat.mul_add,Nat.mul_comm (room r s) (810*X r-10*Z r-11)]
  have h10 : 10*(10*X r+1)=100*X r+10 := by omega
  have hstock : 10*((10*X r+1)*stockMask r s)=(100*X r+10)*stockMask r s := by
    rw [←Nat.mul_assoc,h10]
  rw [hroom,hstock] at he
  omega

theorem reverse1 (r : Nat) (s : Shape) :
    backwards (w1 r s)+139 =
      (2000*X r-20)*stockMask r s+(7000*X r-110)*room r s := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=bounds1 r
  have he:=contact_rev_balance (r+5) (r+3) (C1 r) (D1 r) (T1 r) hC hc (by omega) hD hd s
  change backwards (w1 r s)+paddedReverse (r+3+1) (C1 r-1)+room r s*paddedReverse (r+3+1) (D1 r-1)=
    10*(phi (r+3) (C1 r)*stockMask r s)+paddedReverse (r+3+1) (T1 r)+room r s*paddedReverse (r+3+1) (C1 r-1) at he
  rw [show r+3+1=r+4 by omega,rev_cap1C,rev_cap1D,rev_cap1T,phi1] at he
  have hx:=Xpos r
  have h : (7000*X r-110)+(1000*X r+130)=8000*X r+20 := by omega
  have hroom : room r s*(8000*X r+20)=(7000*X r-110)*room r s+room r s*(1000*X r+130) := by
    rw [←h,Nat.mul_add,Nat.mul_comm (room r s) (7000*X r-110)]
  have h10 : 10*(200*X r-2)=2000*X r-20 := by omega
  have hstock : 10*((200*X r-2)*stockMask r s)=(2000*X r-20)*stockMask r s := by
    rw [←Nat.mul_assoc,h10]
  rw [hroom,hstock] at he
  omega

theorem reversep (r : Nat) (s : Shape) :
    backwards (wp r s)+100*V r+23 =
      (2000*X r-100*V r-20)*stockMask r s+(890*X r+100*V r-91)*room r s+800*X r := by
  obtain ⟨hC,hc,hD,hd,_,_⟩:=boundsp r
  have he:=contact_rev_balance (r+5) (r+3) (CP r) (DP r) (TP r) hC hc (by omega) hD hd s
  change backwards (wp r s)+paddedReverse (r+3+1) (CP r-1)+room r s*paddedReverse (r+3+1) (DP r-1)=
    10*(phi (r+3) (CP r)*stockMask r s)+paddedReverse (r+3+1) (TP r)+room r s*paddedReverse (r+3+1) (CP r-1) at he
  rw [show r+3+1=r+4 by omega,rev_capPC,rev_capPD,rev_capPT,phip] at he
  have hx:=Xpos r
  have hv:=Vbound r
  have h : (890*X r+100*V r-91)+(7110*X r+111)=8000*X r+100*V r+20 := by omega
  have hroom : room r s*(8000*X r+100*V r+20)=(890*X r+100*V r-91)*room r s+room r s*(7110*X r+111) := by
    rw [←h,Nat.mul_add,Nat.mul_comm (room r s) (890*X r+100*V r-91)]
  have h10 : 10*(200*X r-10*V r-2)=2000*X r-100*V r-20 := by omega
  have hstock : 10*((200*X r-10*V r-2)*stockMask r s)=(2000*X r-100*V r-20)*stockMask r s := by
    rw [←Nat.mul_assoc,h10]
  rw [hroom,hstock] at he
  omega

theorem first (r : Nat) (s : Shape) : step (num (w0 r s))=num (w1 r s) := by
  rw [step,actual_reverse _ (bound0 r s) (full0 r s)]
  have h0:=numeric0 r s
  have hr:=reverse0 r s
  have h1:=numeric1 r s
  have hx:=Xpos r
  have hz:=Zbal r
  have hC : (100*X r-1)+(100*X r+10)=200*X r+9 := by omega
  have hA : (800*X r+100*Z r+80)+(810*X r-10*Z r-11)=1690*X r-11 := by omega
  have hC' := congrArg (fun t:Nat=>t*stockMask r s) hC
  have hA' := congrArg (fun t:Nat=>t*room r s) hA
  dsimp only at hC' hA'
  rw [Nat.add_mul] at hC' hA'
  omega

theorem second (r : Nat) (s : Shape) : step (num (w1 r s))=num (w2 r s) := by
  rw [step,actual_reverse _ (bound1 r s) (full1 r s)]
  have h1:=numeric1 r s
  have hr:=reverse1 r s
  have h2:=numeric2 r s
  have hx:=Xpos r
  have hC : (200*X r+9)+(2000*X r-20)=2200*X r-11 := by omega
  have hA : (1690*X r-11)+(7000*X r-110)=8690*X r-121 := by omega
  have hC' := congrArg (fun t:Nat=>t*stockMask r s) hC
  have hA' := congrArg (fun t:Nat=>t*room r s) hA
  dsimp only at hC' hA'
  rw [Nat.add_mul] at hC' hA'
  omega

theorem companion (r : Nat) (s : Shape) : step (num (wp r s))=num (w2 r s) := by
  rw [step,actual_reverse _ (boundp r s) (fullp r s)]
  have hp:=numericp r s
  have hr:=reversep r s
  have h2:=numeric2 r s
  have hx:=Xpos r
  have hv:=Vbound r
  have hC : (200*X r+100*V r+9)+(2000*X r-100*V r-20)=2200*X r-11 := by omega
  have hA : (7800*X r-100*V r-30)+(890*X r+100*V r-91)=8690*X r-121 := by omega
  have hC' := congrArg (fun t:Nat=>t*stockMask r s) hC
  have hA' := congrArg (fun t:Nat=>t*room r s) hA
  dsimp only at hC' hA'
  rw [Nat.add_mul] at hC' hA'
  omega

theorem shell_num_mod (d l t : Nat) (xs : List Block) :
    num (shell d l t xs)%10^d=l%10^d := by
  rw [shell_num,Nat.pow_add]
  have he : l+10^d*num xs+10^d*10^(width xs)*t =
      l+10^d*(num xs+10^(width xs)*t) := by
    simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he,Nat.add_mul_mod_self_left]
theorem shell_back_mod (d l t : Nat) (xs : List Block) :
    backwards (shell d l t xs)%10^d=paddedReverse d t%10^d := by
  rw [shell_back,Nat.pow_add]
  have he : paddedReverse d t+10^d*backwards xs+10^d*10^(width xs)*paddedReverse d l =
      paddedReverse d t+10^d*(backwards xs+10^(width xs)*paddedReverse d l) := by
    simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he,Nat.add_mul_mod_self_left]

theorem contact_nonpal (base c C D T : Nat) (s : Shape)
    (hb : Bounded (contact base c C D T s)) (hf : Full (contact base c C D T s))
    (hd1 : low (c+1) D<pow (c+1))
    (hne : low (c+1) D≠paddedReverse (c+1) T) :
    ¬Palindrome (num (contact base c C D T s)) := by
  intro he
  unfold Palindrome at he
  rw [actual_reverse _ hb hf] at he
  unfold contact at he
  have he' := congrArg (fun t:Nat=>t%10^(c+1)) he
  dsimp only at he'
  change low (c+1) D < 10^(c+1) at hd1
  rw [shell_num_mod,shell_back_mod,Nat.mod_eq_of_lt hd1,
    Nat.mod_eq_of_lt (X07GuardBridge.paddedReverse_lt _ _)] at he'
  exact hne (by omega)

theorem safe0 (r : Nat) (s : Shape) : ¬Palindrome (num (w0 r s)) := by
  obtain ⟨_,_,hD,hd,_,_⟩:=bounds0 r
  apply contact_nonpal _ _ _ _ _ _ (bound0 r s) (full0 r s) (low_bound _ _ hD hd)
  rw [show r+2+1=r+3 by omega,rev_cap0T]
  have hz:=Zbal r
  have hx:=Xpos r
  unfold low D0
  rw [powX]
  omega
theorem safe1 (r : Nat) (s : Shape) : ¬Palindrome (num (w1 r s)) := by
  obtain ⟨_,_,hD,hd,_,_⟩:=bounds1 r
  apply contact_nonpal _ _ _ _ _ _ (bound1 r s) (full1 r s) (low_bound _ _ hD hd)
  rw [show r+3+1=r+4 by omega,rev_cap1T]
  have hx:=Xpos r
  unfold low D1
  rw [powX]
  omega
theorem safep (r : Nat) (s : Shape) : ¬Palindrome (num (wp r s)) := by
  obtain ⟨_,_,hD,hd,_,_⟩:=boundsp r
  apply contact_nonpal _ _ _ _ _ _ (boundp r s) (fullp r s) (low_bound _ _ hD hd)
  rw [show r+3+1=r+4 by omega,rev_capPT]
  have hx:=Xpos r
  unfold low DP
  rw [powX]
  omega
theorem safe2 (r : Nat) (s : Shape) : ¬Palindrome (num (w2 r s)) := by
  obtain ⟨_,_,hD,hd,_,_⟩:=bounds2 r
  apply contact_nonpal _ _ _ _ _ _ (bound2 r s) (full2 r s) (low_bound _ _ hD hd)
  rw [show r+4+1=r+5 by omega,rev_cap2T]
  have hx:=Xpos r
  unfold low D2
  rw [powX]
  omega

theorem actual_widths (r : Nat) (s : Shape) :
    width (w1 r s)=width (w0 r s)+1 ∧
    width (wp r s)=width (w0 r s)+1 ∧
    width (w2 r s)=width (w0 r s)+2 := by
  have h0:=contact_width (r+5) (r+2) (C0 r) (D0 r) (T0 r) (by omega) s
  have h1:=contact_width (r+5) (r+3) (C1 r) (D1 r) (T1 r) (by omega) s
  have hp:=contact_width (r+5) (r+3) (CP r) (DP r) (TP r) (by omega) s
  have h2:=contact_width (r+5) (r+4) (C2 r) (D2 r) (T2 r) (by omega) s
  change width (w0 r s)=_ at h0
  change width (w1 r s)=_ at h1
  change width (wp r s)=_ at hp
  change width (w2 r s)=_ at h2
  omega

theorem boundary_width_relay (r : Nat) (s : Shape) :
    Full (w0 r s) ∧ Full (w1 r s) ∧ Full (wp r s) ∧ Full (w2 r s) ∧
    ¬Palindrome (num (w0 r s)) ∧ ¬Palindrome (num (w1 r s)) ∧
    ¬Palindrome (num (wp r s)) ∧ ¬Palindrome (num (w2 r s)) ∧
    step (num (w0 r s))=num (w1 r s) ∧ step (num (w1 r s))=num (w2 r s) ∧
    step (num (wp r s))=num (w2 r s) ∧
    width (w1 r s)=width (w0 r s)+1 ∧
    width (wp r s)=width (w0 r s)+1 ∧
    width (w2 r s)=width (w0 r s)+2 :=
  ⟨full0 r s,full1 r s,fullp r s,full2 r s,safe0 r s,safe1 r s,safep r s,safe2 r s,
    first r s,second r s,companion r s,(actual_widths r s).1,(actual_widths r s).2.1,(actual_widths r s).2.2⟩

#print axioms boundary_width_relay
#print axioms actual_widths
#print axioms companion
end Fusion196.BoundaryGGRelay
