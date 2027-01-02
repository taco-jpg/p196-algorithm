import SignedBlockOracle
import P196.Drafts.ModularDynamics.Autonomy.LeadingWitness

namespace AntiMaskRankGain
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.SignedBlockOracle
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def pre (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i

def xp (f : Nat → Nat) (i : Nat) := 11*(pre f i-f i)
def yp (f : Nat → Nat) (i : Nat) := 11*(f i-pre f i)

theorem jump_balance (f : Nat → Nat) (i : Nat) :
    xp f i+11*f i=yp f i+11*pre f i := by
  unfold xp yp
  omega

theorem v_add (S : Nat) (f g : Nat → Nat) (d : Nat) :
    v S (fun i=>f i+g i) d=v S f d+v S g d := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    change f 0+g 0+S*v S (fun i=>f (i+1)+g (i+1)) d =
      f 0+S*v S (fun i=>f (i+1)) d+(g 0+S*v S (fun i=>g (i+1)) d)
    rw [ih _ _,Nat.mul_add]
    ac_rfl

theorem v_mul (S c : Nat) (f : Nat → Nat) (d : Nat) :
    v S (fun i=>c*f i) d=c*v S f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    change c*f 0+S*v S (fun i=>c*f (i+1)) d =
      c*(f 0+S*v S (fun i=>f (i+1)) d)
    rw [ih _,Nat.mul_add]
    ac_rfl

theorem vr_snoc (S : Nat) (f : Nat → Nat) (d : Nat) :
    vr S f (d+1)=S*vr S f d+f (d+1) := by
  induction d generalizing f with
  | zero => simp [vr,tail,Nat.mul_comm]
  | succ d ih =>
    change f 0*S^(d+1+1)+vr S (Fusion196.SignedBlockOracle.tail f) (d+1)=
      S*(f 0*S^(d+1)+vr S (Fusion196.SignedBlockOracle.tail f) d)+f (d+1+1)
    rw [ih (Fusion196.SignedBlockOracle.tail f)]
    simp only [Nat.mul_add,Nat.pow_succ,Fusion196.SignedBlockOracle.tail]
    ac_rfl

theorem vr_add (S : Nat) (f g : Nat → Nat) (d : Nat) :
    vr S (fun i=>f i+g i) d=vr S f d+vr S g d := by
  simp only [vr_reflected]
  exact v_add S (fun i=>f (d-i)) (fun i=>g (d-i)) d

theorem vr_mul (S c : Nat) (f : Nat → Nat) (d : Nat) :
    vr S (fun i=>c*f i) d=c*vr S f d := by
  simp only [vr_reflected]
  exact v_mul S c (fun i=>f (d-i)) d

theorem forward_balance (S : Nat) (f : Nat → Nat) (d : Nat)
    (hz:f (d+1)=0) :
    v S (xp f) (d+1)+11*v S f d=v S (yp f) (d+1)+11*S*v S f d := by
  have h:=v_congr S (fun i=>xp f i+11*f i) (fun i=>yp f i+11*pre f i)
    (d+1) (fun i _=>jump_balance f i)
  rw [v_add,v_add,v_mul,v_mul,v_snoc S f d,hz] at h
  simp only [Nat.zero_mul,Nat.add_zero] at h
  have hp:v S (pre f) (d+1)=S*v S f d := by
    change 0+S*v S f d = S*v S f d
    exact Nat.zero_add _
  rw [hp] at h
  simpa only [Nat.mul_assoc] using h

theorem backward_balance (S : Nat) (f : Nat → Nat) (d : Nat)
    (hz:f (d+1)=0) :
    vr S (yp f) (d+1)+11*vr S f d=vr S (xp f) (d+1)+11*S*vr S f d := by
  have h:vr S (fun i=>xp f i+11*f i) (d+1)=
      vr S (fun i=>yp f i+11*pre f i) (d+1):=by
    simp only [vr_reflected]
    exact v_congr _ _ _ _ (fun i _=>jump_balance f _)
  rw [vr_add,vr_add,vr_mul,vr_mul,vr_snoc S f d,hz] at h
  simp only [Nat.add_zero] at h
  have hp:vr S (pre f) (d+1)=vr S f d := by
    change 0*S^(d+1)+vr S f d=vr S f d
    simp
  rw [hp] at h
  rw [Nat.mul_assoc 11 S]
  omega

/-- All true normalized block borrows, from lowest through highest ordinary block. -/
theorem debt_known (S : Nat) (x y b : Nat → Nat) (u d : Nat)
    (h0:out (x 0) (y 0) u=b 0)
    (hh:∀ i,i<d → out (x (i+1)) (y (i+1)) (b i)=b (i+1)) :
    debt S x y u (d+1)=vr S b d := by
  induction d generalizing x y b u with
  | zero => simp [debt,vr,h0]
  | succ d ih =>
    have htail0:out (Fusion196.SignedBlockOracle.tail x 0)
        (Fusion196.SignedBlockOracle.tail y 0) (b 0)=Fusion196.SignedBlockOracle.tail b 0 :=
      hh 0 (by omega)
    have htail:∀ i,i<d → out (Fusion196.SignedBlockOracle.tail x (i+1))
        (Fusion196.SignedBlockOracle.tail y (i+1)) (Fusion196.SignedBlockOracle.tail b i)=
        Fusion196.SignedBlockOracle.tail b (i+1) := by
      intro i hi
      exact hh (i+1) (by omega)
    rw [debt,vr,h0,ih _ _ _ _ htail0 htail]

def numA (s : Nat) (f : Nat → Nat) (d : Nat) := 11*(10^s-1)*v (10^s) f d

theorem exact_guarded_step (s d : Nat) (f g b : Nat → Nat)
    (hs:2≤s) (hz:f (d+1)=0)
    (hvalid:Valid 1 (xp f) (yp f) (d+1))
    (ht:0<xp f (d+1))
    (hb0:out (xp f 0) (yp f 0) 0=b 0)
    (hb:∀ i,i<d → out (xp f (i+1)) (yp f (i+1)) (b i)=b (i+1))
    (hupdate:∀ i,i≤d → g i+f (d-i)=f i+10*b (d-i)) :
    step (numA s f d)=numA s g d := by
  let S:=10^s
  have hS:0<S := Nat.pow_pos (by decide)
  have hrad:rad 1 (s-2)=S:=by unfold rad S; congr 1;omega
  have hf:=forward_balance S f d hz
  have hr:=backward_balance S f d hz
  have hn: N 1 (s-2) (xp f) (yp f) (d+1)=numA s f d := by
    unfold N numA
    rw [hrad]
    change v S (xp f) (d+1)-v S (yp f) (d+1)=11*(S-1)*v S f d
    have he:11*(S-1)*v S f d+11*v S f d=11*S*v S f d:=by
      have hh:=congrArg (fun n:Nat=>11*n*v S f d) (Nat.sub_add_cancel (show 1≤S by omega))
      simpa only [Nat.mul_add,Nat.add_mul,Nat.mul_one] using hh
    omega
  have hrev:=numeric_oracle 1 (s-2) (xp f) (yp f) (d+1) hvalid ht
  rw [hn,hrad,debt_known S (xp f) (yp f) b 0 d hb0 hb] at hrev
  change reverse10 (numA s f d)+vr S (yp f) (d+1)=
    vr S (xp f) (d+1)+110*(S-1)*vr S b d at hrev
  have hu:=v_congr S (fun i=>g i+f (d-i)) (fun i=>f i+10*b (d-i)) d hupdate
  rw [v_add,v_add,v_mul,←vr_reflected,←vr_reflected] at hu
  change v S g d+vr S f d=v S f d+10*vr S b d at hu
  let M:=11*(S-1)
  have hrm:M*vr S f d+11*vr S f d=11*S*vr S f d :=by
    have hh:=congrArg (fun n:Nat=>11*n*vr S f d) (Nat.sub_add_cancel (show 1≤S by omega))
    simpa [M,Nat.mul_add,Nat.add_mul] using hh
  have hrev':reverse10 (numA s f d)+M*vr S f d=10*M*vr S b d :=by
    have he:110*(S-1)*vr S b d=10*M*vr S b d :=by unfold M; rw [show 110=10*11 by decide]; ac_rfl
    rw [he] at hrev
    omega
  have hm:=congrArg (fun n:Nat=>M*n) hu
  simp only [Nat.mul_add] at hm
  have hmm:M*(10*vr S b d)=10*M*vr S b d :=by ac_rfl
  rw [hmm] at hm
  unfold numA step
  change M*v S f d+reverse10 (numA s f d)=M*v S g d
  omega


def a0 (i : Nat) : Nat := ([0,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1] : List Nat)[i]?.getD 0
def a1 (i : Nat) : Nat := ([9,1,1,9,1,9,1,9,1,9,1,9,1,9,1,9,9,1] : List Nat)[i]?.getD 0
def a2 (i : Nat) : Nat := ([8,2,2,8,2,8,2,8,2,8,2,8,2,8,2,8,8,2] : List Nat)[i]?.getD 0
def a3 (i : Nat) : Nat := ([6,4,4,6,4,6,4,6,4,6,4,6,4,6,4,6,6,4] : List Nat)[i]?.getD 0
def a4 (i : Nat) : Nat := ([2,8,8,2,8,2,8,2,8,2,8,2,8,2,8,2,2,8] : List Nat)[i]?.getD 0
def a5 (i : Nat) : Nat := ([4,6,6,4,6,4,6,4,6,4,6,4,6,4,6,4,4,16] : List Nat)[i]?.getD 0
def b0 (i : Nat) : Nat := ([0,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1] : List Nat)[i]?.getD 0
def b1 (i : Nat) : Nat := ([1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,0] : List Nat)[i]?.getD 0
def b2 (i : Nat) : Nat := ([1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,0] : List Nat)[i]?.getD 0
def b3 (i : Nat) : Nat := ([1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,0] : List Nat)[i]?.getD 0
def b4 (i : Nat) : Nat := ([1,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1] : List Nat)[i]?.getD 0

/-- The finite table is a local guard, not a finite-horizon literal orbit.
The arithmetic radix parameter is completely unrestricted by the table. -/
def Guard (f g b : Nat → Nat) : Prop :=
  f 18=0 ∧ (∀ i : Fin 19, Amp 1 (xp f i) ∧ Amp 1 (yp f i) ∧ (xp f i=0∨yp f i=0)) ∧
  0<xp f 18 ∧ out (xp f 0) (yp f 0) 0=b 0 ∧
  (∀ i : Fin 17, out (xp f (i.val+1)) (yp f (i.val+1)) (b i)=b (i.val+1)) ∧
  (∀ i : Fin 18, g i+f (17-i.val)=f i+10*b (17-i.val))

theorem step_guard (s : Nat) (f g b : Nat→Nat) (hs:2≤s) (h:Guard f g b) :
    step (numA s f 17)=numA s g 17 := by
  obtain ⟨hz,hv,ht,hb0,hb,hu⟩:=h
  refine exact_guarded_step s 17 f g b hs hz ?_ ht hb0 ?_ ?_
  · intro i hi
    exact hv ⟨i,by omega⟩
  · intro i hi
    exact hb ⟨i,by omega⟩
  · intro i hi
    exact hu ⟨i,by omega⟩

theorem guard0 : Guard a0 a1 b0 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals unfold Amp
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
theorem step0 (s : Nat) (hs:2≤s) : step (numA s a0 17)=numA s a1 17 := step_guard s a0 a1 b0 hs guard0
theorem guard1 : Guard a1 a2 b1 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals unfold Amp
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
theorem step1 (s : Nat) (hs:2≤s) : step (numA s a1 17)=numA s a2 17 := step_guard s a1 a2 b1 hs guard1
theorem guard2 : Guard a2 a3 b2 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals unfold Amp
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
theorem step2 (s : Nat) (hs:2≤s) : step (numA s a2 17)=numA s a3 17 := step_guard s a2 a3 b2 hs guard2
theorem guard3 : Guard a3 a4 b3 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals unfold Amp
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
theorem step3 (s : Nat) (hs:2≤s) : step (numA s a3 17)=numA s a4 17 := step_guard s a3 a4 b3 hs guard3
theorem guard4 : Guard a4 a5 b4 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals unfold Amp
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
  · intro i
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals simp only [hh]
    all_goals decide +kernel
theorem step4 (s : Nat) (hs:2≤s) : step (numA s a4 17)=numA s a5 17 := step_guard s a4 a5 b4 hs guard4



#print axioms step0
#print axioms step4

def qp (i : Nat) : Nat := ([4,2,4,0,6,0,8,0,10,0,12,0,14,0,16,0,16] : List Nat)[i]?.getD 0
def qm (i : Nat) : Nat := ([0,0,0,0,0,2,0,4,0,6,0,8,0,10,0,12,0] : List Nat)[i]?.getD 0

theorem linear_factor_balance (S : Nat) (f p m : Nat→Nat) (d c rp rn : Nat)
    (hp:p (d+1)=0) (hm:m (d+1)=0)
    (h:∀ i,i≤d+1 → c*f i+m i+pre m i+(if i=0 then rn else 0)=
      p i+pre p i+(if i=0 then rp else 0)) :
    c*v S f (d+1)+(S+1)*v S m d+rn =
      (S+1)*v S p d+rp := by
  have he:=v_congr S
    (fun i=>c*f i+m i+pre m i+(if i=0 then rn else 0))
    (fun i=>p i+pre p i+(if i=0 then rp else 0)) (d+1) h
  rw [v_add S (fun i=>c*f i+m i+pre m i) (fun i=>if i=0 then rn else 0) (d+1),
    v_add S (fun i=>c*f i+m i) (pre m) (d+1),
    v_add S (fun i=>c*f i) m (d+1),
    v_add S (fun i=>p i+pre p i) (fun i=>if i=0 then rp else 0) (d+1),
    v_add S p (pre p) (d+1)] at he
  rw [v_mul S c f (d+1), v_snoc S m d, v_snoc S p d,hp,hm] at he
  have hmp:v S (pre m) (d+1)=S*v S m d := by
    change 0+S*v S m d=S*v S m d
    exact Nat.zero_add _
  have hpp:v S (pre p) (d+1)=S*v S p d := by
    change 0+S*v S p d=S*v S p d
    exact Nat.zero_add _
  have htail0 (a : Nat) (e : Nat) : v S (fun i=>if i=0 then a else 0) (e+1)=a := by
    have hz : v S (fun _=>0) e=0 := by
      induction e with
      | zero => rfl
      | succ e ih =>
        change 0+S*v S (fun _=>0) e=0
        rw [ih];simp
    change a+S*v S (fun _=>0) e=a
    rw [hz];simp
  rw [hmp,hpp,htail0 rn d,htail0 rp d] at he
  simp only [Nat.zero_mul,Nat.add_zero,Nat.add_mul,Nat.one_mul]
  omega

#print axioms linear_factor_balance
theorem factor_guard : ∀ i, i≤17 →
    a5 i+qm i+pre qm i+(if i=0 then 0 else 0)=qp i+pre qp i+(if i=0 then 0 else 0) := by
  intro i hi
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals subst i
  all_goals decide +kernel

theorem factor_balance (S : Nat) :
    v S a5 17+(S+1)*v S qm 16=(S+1)*v S qp 16 := by
  simpa using linear_factor_balance S a5 qp qm 16 1 0 0 (by decide) (by decide)
    (fun i hi=>by simpa only [Nat.one_mul] using factor_guard i hi)

#print axioms factor_balance
theorem acquired (s : Nat) : 10^(2*s)-1 ∣ numA s a5 17 := by
  let S:=10^s
  have hS:0<S:=Nat.pow_pos (by decide)
  have h:=factor_balance S
  have hle:v S qm 16≤v S qp 16:=by
    apply Nat.le_of_mul_le_mul_left (c:=S+1)
    · omega
    · omega
  have hv:v S a5 17=(S+1)*(v S qp 16-v S qm 16):=by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hfac:(S-1)*(S+1)=10^(2*s)-1:=by
    rw [←show s+s=2*s by omega,Nat.pow_add]
    change (S-1)*(S+1)=S*S-1
    rw [Nat.mul_sub_right_distrib,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  refine ⟨11*(v S qp 16-v S qm 16),?_⟩
  unfold numA
  change 11*(S-1)*v S a5 17=(10^(2*s)-1)*(11*(v S qp 16-v S qm 16))
  rw [hv,←hfac]
  have ha (u v w : Nat) : 11*u*(v*w)=u*v*(11*w) := by ac_rfl
  exact ha _ _ _

#print axioms acquired
theorem not_div_of_balance (S A p m rp rn : Nat)
    (_hS:0<S) (hp:rp<S+1) (hm:rn<S+1) (hne:rp≠rn)
    (h:A+(S+1)*m+rn=(S+1)*p+rp) : ¬ S+1 ∣ A := by
  intro hd
  obtain ⟨k,hk⟩:=hd
  rw [hk] at h
  have he:=congrArg (fun n:Nat=>n%(S+1)) h
  have he' : ((S+1)*(k+m)+rn)%(S+1)=((S+1)*p+rp)%(S+1) := by
    simpa only [Nat.mul_add] using he
  rw [Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hp] at he'
  exact hne he'.symm

theorem cancel_old_factor (s : Nat) (f : Nat→Nat)
    (hs:0<s) (h:¬10^s+1 ∣ 11*v (10^s) f 17) :
    ¬10^(2*s)-1 ∣ numA s f 17 := by
  intro hd
  let S:=10^s
  have hS:1<S:=by
    change 1<10^s
    have he:=Nat.pow_le_pow_right (by decide : 0<10) (show 1≤s by omega)
    omega
  have hfac:(S-1)*(S+1)=10^(2*s)-1:=by
    rw [show 2*s=s+s by omega,Nat.pow_add]
    change (S-1)*(S+1)=S*S-1
    rw [Nat.mul_sub_right_distrib,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  rw [←hfac] at hd
  have ha (u v : Nat):11*u*v=u*(11*v):=by ac_rfl
  have he:numA s f 17=(S-1)*(11*v S f 17):=ha _ _
  rw [he] at hd
  exact h (Nat.dvd_of_mul_dvd_mul_left (show 0<S-1 by omega) hd)

def oldp0 (i : Nat) : Nat := ([0,66,0,55,0,44,0,33,0,22,0,11,0,0,11,0,11] : List Nat)[i]?.getD 0
def oldm0 (i : Nat) : Nat := ([55,0,55,0,44,0,33,0,22,0,11,0,0,0,0,11,0] : List Nat)[i]?.getD 0
theorem old_guard0 : ∀ i,i≤17 → 11*a0 i+oldm0 i+pre oldm0 i+(if i=0 then 0 else 0)=oldp0 i+pre oldp0 i+(if i=0 then 55 else 0) := by
  intro i hi
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals subst i
  all_goals decide +kernel
theorem old_not_acquired0 (s : Nat) (hs:3≤s) : ¬10^(2*s)-1 ∣ numA s a0 17 := by
  have hS:1000≤10^s:=Nat.pow_le_pow_right (by decide : 0<10) hs
  apply cancel_old_factor s a0 (by omega)
  exact not_div_of_balance (10^s) (11*v (10^s) a0 17) (v (10^s) oldp0 16) (v (10^s) oldm0 16) 55 0
    (by omega) (by omega) (by omega) (by decide)
    (linear_factor_balance (10^s) a0 oldp0 oldm0 16 11 55 0 (by decide) (by decide) old_guard0)
def oldp1 (i : Nat) : Nat := ([539,0,539,0,451,0,363,0,275,0,187,0,99,0,11,88,11] : List Nat)[i]?.getD 0
def oldm1 (i : Nat) : Nat := ([0,528,0,440,0,352,0,264,0,176,0,88,0,0,0,0,0] : List Nat)[i]?.getD 0
theorem old_guard1 : ∀ i,i≤17 → 11*a1 i+oldm1 i+pre oldm1 i+(if i=0 then 440 else 0)=oldp1 i+pre oldp1 i+(if i=0 then 0 else 0) := by
  intro i hi
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals subst i
  all_goals decide +kernel
theorem old_not_acquired1 (s : Nat) (hs:3≤s) : ¬10^(2*s)-1 ∣ numA s a1 17 := by
  have hS:1000≤10^s:=Nat.pow_le_pow_right (by decide : 0<10) hs
  apply cancel_old_factor s a1 (by omega)
  exact not_div_of_balance (10^s) (11*v (10^s) a1 17) (v (10^s) oldp1 16) (v (10^s) oldm1 16) 0 440
    (by omega) (by omega) (by omega) (by decide)
    (linear_factor_balance (10^s) a1 oldp1 oldm1 16 11 0 440 (by decide) (by decide) old_guard1)
def oldp2 (i : Nat) : Nat := ([418,0,418,0,352,0,286,0,220,0,154,0,88,0,22,66,22] : List Nat)[i]?.getD 0
def oldm2 (i : Nat) : Nat := ([0,396,0,330,0,264,0,198,0,132,0,66,0,0,0,0,0] : List Nat)[i]?.getD 0
theorem old_guard2 : ∀ i,i≤17 → 11*a2 i+oldm2 i+pre oldm2 i+(if i=0 then 330 else 0)=oldp2 i+pre oldp2 i+(if i=0 then 0 else 0) := by
  intro i hi
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals subst i
  all_goals decide +kernel
theorem old_not_acquired2 (s : Nat) (hs:3≤s) : ¬10^(2*s)-1 ∣ numA s a2 17 := by
  have hS:1000≤10^s:=Nat.pow_le_pow_right (by decide : 0<10) hs
  apply cancel_old_factor s a2 (by omega)
  exact not_div_of_balance (10^s) (11*v (10^s) a2 17) (v (10^s) oldp2 16) (v (10^s) oldm2 16) 0 330
    (by omega) (by omega) (by omega) (by decide)
    (linear_factor_balance (10^s) a2 oldp2 oldm2 16 11 0 330 (by decide) (by decide) old_guard2)
def oldp3 (i : Nat) : Nat := ([176,0,176,0,154,0,132,0,110,0,88,0,66,0,44,22,44] : List Nat)[i]?.getD 0
def oldm3 (i : Nat) : Nat := ([0,132,0,110,0,88,0,66,0,44,0,22,0,0,0,0,0] : List Nat)[i]?.getD 0
theorem old_guard3 : ∀ i,i≤17 → 11*a3 i+oldm3 i+pre oldm3 i+(if i=0 then 110 else 0)=oldp3 i+pre oldp3 i+(if i=0 then 0 else 0) := by
  intro i hi
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals subst i
  all_goals decide +kernel
theorem old_not_acquired3 (s : Nat) (hs:3≤s) : ¬10^(2*s)-1 ∣ numA s a3 17 := by
  have hS:1000≤10^s:=Nat.pow_le_pow_right (by decide : 0<10) hs
  apply cancel_old_factor s a3 (by omega)
  exact not_div_of_balance (10^s) (11*v (10^s) a3 17) (v (10^s) oldp3 16) (v (10^s) oldm3 16) 0 110
    (by omega) (by omega) (by omega) (by decide)
    (linear_factor_balance (10^s) a3 oldp3 oldm3 16 11 0 110 (by decide) (by decide) old_guard3)
def oldp4 (i : Nat) : Nat := ([0,396,0,330,0,264,0,198,0,132,0,66,22,0,88,0,88] : List Nat)[i]?.getD 0
def oldm4 (i : Nat) : Nat := ([308,0,308,0,242,0,176,0,110,0,44,0,0,0,0,66,0] : List Nat)[i]?.getD 0
theorem old_guard4 : ∀ i,i≤17 → 11*a4 i+oldm4 i+pre oldm4 i+(if i=0 then 0 else 0)=oldp4 i+pre oldp4 i+(if i=0 then 330 else 0) := by
  intro i hi
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals subst i
  all_goals decide +kernel
theorem old_not_acquired4 (s : Nat) (hs:3≤s) : ¬10^(2*s)-1 ∣ numA s a4 17 := by
  have hS:1000≤10^s:=Nat.pow_le_pow_right (by decide : 0<10) hs
  apply cancel_old_factor s a4 (by omega)
  exact not_div_of_balance (10^s) (11*v (10^s) a4 17) (v (10^s) oldp4 16) (v (10^s) oldm4 16) 330 0
    (by omega) (by omega) (by omega) (by decide)
    (linear_factor_balance (10^s) a4 oldp4 oldm4 16 11 330 0 (by decide) (by decide) old_guard4)

#print axioms acquired
#print axioms old_not_acquired4

open DecimalDigits ModularAutonomy
theorem val_lt (S : Nat) (f : Nat→Nat) (d : Nat)
    (hS:0<S) (h:∀ i,i≤d → f i<S) : v S f d<S^(d+1) := by
  induction d generalizing f with
  | zero =>
    simpa [v] using h 0 (by omega)
  | succ d ih =>
    have ht:=ih (Fusion196.SignedBlockOracle.tail f) (fun i hi=>h (i+1) (by omega))
    have hm:=Nat.mul_le_mul_left S (show v S (Fusion196.SignedBlockOracle.tail f) d+1≤S^(d+1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    have hP:0<S^(d+1):=Nat.pow_pos hS
    have hsmall:=h 0 (by omega)
    change f 0+S*v S (Fusion196.SignedBlockOracle.tail f) d<S^(d+1+1)
    rw [Nat.pow_succ,Nat.mul_comm (S^(d+1)) S]
    omega

theorem top_bounds (S : Nat) (f : Nat→Nat) (hS:0<S)
    (hb:∀ i,i≤16 → f i<S) :
    f 17*S^17≤v S f 17 ∧ v S f 17<(f 17+1)*S^17 := by
  have h:=val_lt S f 16 hS hb
  change v S f 16<S^17 at h
  rw [v_snoc S f 16,Nat.add_mul,Nat.one_mul]
  change f 17*S^17≤v S f 16+f 17*S^17 ∧
    v S f 16+f 17*S^17<f 17*S^17+S^17
  omega

def Small (f : Nat→Nat) : Prop :=
  (∀ i:Fin 17, f i≤9) ∧ 1≤f 17 ∧ f 17≤8

theorem small_bounds (s : Nat) (f : Nat→Nat) (hs:3≤s) (h:Small f) :
    10^(18*s+1)≤numA s f 17 ∧ numA s f 17<10^(18*s+2) := by
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  obtain ⟨hb,hlo,hhi⟩:=h
  obtain ⟨ht0,ht1⟩:=top_bounds S f (by omega) (fun i hi=>by
    have he:=hb ⟨i,by omega⟩
    change f i≤9 at he
    omega)
  have hl:=Nat.mul_le_mul_right (S^17) hlo
  rw [Nat.one_mul] at hl
  have hu:=Nat.mul_le_mul_right (S^17) (show f 17+1≤9 by omega)
  have hnlo:S^17≤v S f 17:=by omega
  have hnhi:v S f 17<9*S^17:=by omega
  have hc1:10*S≤11*(S-1):=by omega
  have hc2:11*(S-1)≤11*S:=by omega
  have l:=Nat.mul_le_mul hc1 hnlo
  have u:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (v S f 17) hc2)
      (Nat.mul_lt_mul_of_pos_left hnhi (show 0<11*S by omega))
  have ha (x y : Nat):10*x*y=10*(x*y):=by ac_rfl
  have hb' (x y : Nat):11*x*(9*y)=99*(x*y):=by
    rw [show 99=11*9 by decide]; ac_rfl
  rw [ha,Nat.mul_comm S (S^17),←Nat.pow_succ] at l
  rw [hb',Nat.mul_comm S (S^17),←Nat.pow_succ] at u
  have hbase:S^18=10^(18*s):=by unfold S; rw [←Nat.pow_mul,Nat.mul_comm]
  have he1:10^(18*s+1)=10*S^18:=by rw [Nat.pow_succ,←hbase,Nat.mul_comm]
  have he2:10^(18*s+2)=100*S^18:=by rw [Nat.pow_add,←hbase]; exact Nat.mul_comm _ _
  change 10^(18*s+1)≤11*(S-1)*v S f 17 ∧ 11*(S-1)*v S f 17<10^(18*s+2)
  rw [he1,he2]
  change 10*S^18≤11*(S-1)*v S f 17 ∧ 11*(S-1)*v S f 17<100*S^18
  exact ⟨l,Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right _ (by decide : 99≤100))⟩

theorem wide_bounds (s : Nat) (hs:3≤s) :
    10^(18*s+2)≤numA s a5 17 ∧ numA s a5 17<2*10^(18*s+2) := by
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hsmall:∀ i,i≤16 → a5 i<S:=by
    intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
    all_goals subst i
    all_goals simp [a5] 
    all_goals omega
  obtain ⟨hl,hu⟩:=top_bounds S a5 (by omega) hsmall
  have htop:a5 17=16:=by decide
  rw [htop] at hl hu
  have hc:100*S≤11*(S-1)*16:=by omega
  have hcl:11*(S-1)* (16*S^17) ≤ 11*(S-1)*v S a5 17:=
    Nat.mul_le_mul_left _ hl
  have lc:=Nat.mul_le_mul_right (S^17) hc
  have he (a b:Nat):11*a*(16*b)=11*a*16*b:=by ac_rfl
  rw [he] at hcl
  have hc2:11*(S-1)≤11*S:=by omega
  have u:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (v S a5 17) hc2)
    (Nat.mul_lt_mul_of_pos_left hu (show 0<11*S by omega))
  have hnorm (x y : Nat):11*x*(17*y)=187*(x*y):=by
    rw [show 187=11*17 by decide]; ac_rfl
  rw [hnorm,Nat.mul_comm S (S^17),←Nat.pow_succ] at u
  have lnorm (x y : Nat):100*x*y=100*(x*y):=by ac_rfl
  rw [lnorm,Nat.mul_comm S (S^17),←Nat.pow_succ] at lc
  have hbase:S^18=10^(18*s):=by unfold S; rw [←Nat.pow_mul,Nat.mul_comm]
  have he2:10^(18*s+2)=100*S^18:=by rw [Nat.pow_add,←hbase]; exact Nat.mul_comm _ _
  change 10^(18*s+2)≤11*(S-1)*v S a5 17 ∧ 11*(S-1)*v S a5 17<2*10^(18*s+2)
  rw [he2]
  change 100*S^18≤11*(S-1)*v S a5 17 ∧ 11*(S-1)*v S a5 17<2*(100*S^18)
  rw [←Nat.mul_assoc]
  exact ⟨Nat.le_trans lc hcl,Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right _ (by decide : 187≤2*100))⟩



#print axioms small_bounds
#print axioms wide_bounds

theorem small0 : Small a0 := by
  refine ⟨?_,by decide,by decide⟩
  intro i
  have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals simp only [hh]
  all_goals decide +kernel

theorem width0 (s : Nat) (hs:3≤s) :
    10^(18*s+1)≤numA s a0 17 ∧ numA s a0 17<10^(18*s+2) :=
  small_bounds s a0 hs small0

theorem small1 : Small a1 := by
  refine ⟨?_,by decide,by decide⟩
  intro i
  have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals simp only [hh]
  all_goals decide +kernel

theorem width1 (s : Nat) (hs:3≤s) :
    10^(18*s+1)≤numA s a1 17 ∧ numA s a1 17<10^(18*s+2) :=
  small_bounds s a1 hs small1

theorem small2 : Small a2 := by
  refine ⟨?_,by decide,by decide⟩
  intro i
  have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals simp only [hh]
  all_goals decide +kernel

theorem width2 (s : Nat) (hs:3≤s) :
    10^(18*s+1)≤numA s a2 17 ∧ numA s a2 17<10^(18*s+2) :=
  small_bounds s a2 hs small2

theorem small3 : Small a3 := by
  refine ⟨?_,by decide,by decide⟩
  intro i
  have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals simp only [hh]
  all_goals decide +kernel

theorem width3 (s : Nat) (hs:3≤s) :
    10^(18*s+1)≤numA s a3 17 ∧ numA s a3 17<10^(18*s+2) :=
  small_bounds s a3 hs small3

theorem small4 : Small a4 := by
  refine ⟨?_,by decide,by decide⟩
  intro i
  have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals simp only [hh]
  all_goals decide +kernel

theorem width4 (s : Nat) (hs:3≤s) :
    10^(18*s+1)≤numA s a4 17 ∧ numA s a4 17<10^(18*s+2) :=
  small_bounds s a4 hs small4


theorem val_eq_of_pal (s : Nat) (f g : Nat→Nat) (hs:3≤s)
    (hstep:step (numA s f 17)=numA s g 17)
    (hp:Palindrome (numA s f 17)) :
    v (10^s) g 17=2*v (10^s) f 17 := by
  have hS:1000≤10^s:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have he:numA s g 17=2*numA s f 17:=by
    rw [←hstep]
    unfold step Palindrome at *
    omega
  unfold numA at he
  have hmul (u v : Nat):2*(u*v)=u*(2*v):=by ac_rfl
  rw [hmul] at he
  exact Nat.mul_left_cancel (show 0<11*(10^s-1) by omega) he

theorem val_mod_base (S : Nat) (f : Nat→Nat) (d : Nat) :
    v S f d%S=f 0%S := by
  cases d with
  | zero => rfl
  | succ d =>
    exact Nat.add_mul_mod_self_left _ _ _

theorem safe_low (s : Nat) (f g : Nat→Nat) (hs:3≤s)
    (hstep:step (numA s f 17)=numA s g 17)
    (hf:f 0≤9) (hg:g 0≤16) (hne:g 0≠2*f 0) :
    ¬Palindrome (numA s f 17) := by
  intro hp
  have he:=val_eq_of_pal s f g hs hstep hp
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hmod:=congrArg (fun n:Nat=>n%S) he
  change v S g 17%S=(2*v S f 17)%S at hmod
  rw [val_mod_base,Nat.mul_mod,val_mod_base,
    Nat.mod_eq_of_lt (show g 0<S by omega),
    Nat.mod_eq_of_lt (show f 0<S by omega),
    Nat.mod_eq_of_lt (show 2<S by omega),
    Nat.mod_eq_of_lt (show 2*f 0<S by omega)] at hmod
  exact hne hmod

theorem safe0 (s : Nat) (hs:3≤s) : ¬Palindrome (numA s a0 17) :=
  safe_low s a0 a1 hs (step0 s (by omega)) (by decide) (by decide) (by decide)

theorem safe1 (s : Nat) (hs:3≤s) : ¬Palindrome (numA s a1 17) :=
  safe_low s a1 a2 hs (step1 s (by omega)) (by decide) (by decide) (by decide)

theorem safe2 (s : Nat) (hs:3≤s) : ¬Palindrome (numA s a2 17) :=
  safe_low s a2 a3 hs (step2 s (by omega)) (by decide) (by decide) (by decide)

theorem safe3 (s : Nat) (hs:3≤s) : ¬Palindrome (numA s a3 17) :=
  safe_low s a3 a4 hs (step3 s (by omega)) (by decide) (by decide) (by decide)


theorem val_mod_two (S : Nat) (f : Nat→Nat) (d : Nat) :
    v S f (d+2)%(S*S)=(f 0+S*f 1)%(S*S) := by
  change (f 0+S*(f 1+S*v S (fun i=>f (i+2)) d))%(S*S)=_
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem safe4 (s : Nat) (hs:3≤s) : ¬Palindrome (numA s a4 17) := by
  intro hp
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hSS:=Nat.mul_le_mul_right S hS
  have he:=val_eq_of_pal s a4 a5 hs (step4 s (by omega)) hp
  have hmod:=congrArg (fun n:Nat=>n%(S*S)) he
  change v S a5 (15+2)%(S*S)=(2*v S a4 (15+2))%(S*S) at hmod
  rw [val_mod_two,Nat.mul_mod,val_mod_two] at hmod
  have h0:a4 0=2:=by decide
  have h1:a4 1=8:=by decide
  have h2:a5 0=4:=by decide
  have h3:a5 1=6:=by decide
  rw [h0,h1,h2,h3,Nat.mod_eq_of_lt (show 4+S*6<S*S by omega),
    Nat.mod_eq_of_lt (show 2<S*S by omega),
    Nat.mod_eq_of_lt (show 2+S*8<S*S by omega),
    Nat.mod_eq_of_lt (show 2*(2+S*8)<S*S by omega)] at hmod
  omega

theorem val5_units (s : Nat) (hs:3≤s) :
    numA s a5 17%10=6 := by
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hs10:S=10*10^(s-1):=by
    change 10^s=10*10^(s-1)
    rw [Nat.mul_comm,←Nat.pow_succ,show (s-1).succ=s by omega]
  have hdvd:10∣S:=⟨10^(s-1),hs10⟩
  have hv:v S a5 17%10=4 := by
    rw [←Nat.mod_mod_of_dvd _ hdvd,val_mod_base]
    have he:a5 0=4:=by decide
    rw [he,Nat.mod_eq_of_lt (show 4<S by omega)]
  have hM:S-1=10*(10^(s-1)-1)+9:=by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,←hs10]
    omega
  have hm:(S-1)%10=9:=by
    rw [hM,Nat.mul_add_mod_self_left]
  change (11*(S-1)*v S a5 17)%10=6
  rw [Nat.mul_mod,Nat.mul_mod 11 (S-1),hm,hv]

theorem safe5 (s : Nat) (hs:3≤s) : ¬Palindrome (numA s a5 17) := by
  intro hp
  let k:=18*s+2
  let n:=numA s a5 17
  obtain ⟨hl,hh⟩:=wide_bounds s hs
  change 10^k≤n at hl
  change n<2*10^k at hh
  have hhi:n<10^(k+1):=by
    rw [Nat.pow_succ]
    change n<10^k*10
    omega
  have hlow:10^(k+1-1)≤n:=by rw [show k+1-1=k by omega];exact hl
  obtain ⟨d,hd⟩:=canonical_of_pow_bounds n (k+1) (by omega) hlow hhi
  have hlead:=canonical_lead_of_interval n k 1 d hd (by simpa only [Nat.one_mul] using hl) hh
  have hr:=AstraModular.reverse10_mod10 n d (k+1) hd
  rw [show k+1-1=k by omega,hlead] at hr
  have he:=congrArg (fun x:Nat=>x%10) hp
  change reverse10 n%10=n%10 at he
  have hnmod:n%10=6:=val5_units s hs
  omega

theorem full_actual_rank_doubling (s : Nat) (hs:3≤s) :
    (step (numA s a0 17)=numA s a1 17 ∧ step (numA s a1 17)=numA s a2 17 ∧
     step (numA s a2 17)=numA s a3 17 ∧ step (numA s a3 17)=numA s a4 17 ∧
     step (numA s a4 17)=numA s a5 17) ∧
    (¬Palindrome (numA s a0 17)) ∧ (¬Palindrome (numA s a1 17)) ∧
    (¬Palindrome (numA s a2 17)) ∧ (¬Palindrome (numA s a3 17)) ∧
    (¬Palindrome (numA s a4 17)) ∧ (¬Palindrome (numA s a5 17)) ∧
    (¬10^(2*s)-1 ∣ numA s a0 17) ∧ (¬10^(2*s)-1 ∣ numA s a1 17) ∧
    (¬10^(2*s)-1 ∣ numA s a2 17) ∧ (¬10^(2*s)-1 ∣ numA s a3 17) ∧
    (¬10^(2*s)-1 ∣ numA s a4 17) ∧ (10^(2*s)-1 ∣ numA s a5 17) := by
  exact ⟨⟨step0 s (by omega),step1 s (by omega),step2 s (by omega),step3 s (by omega),step4 s (by omega)⟩,
    safe0 s hs,safe1 s hs,safe2 s hs,safe3 s hs,safe4 s hs,safe5 s hs,
    old_not_acquired0 s hs,old_not_acquired1 s hs,old_not_acquired2 s hs,
    old_not_acquired3 s hs,old_not_acquired4 s hs,acquired s⟩

#print axioms width0
#print axioms wide_bounds
#print axioms safe5
#print axioms full_actual_rank_doubling


end AntiMaskRankGain
