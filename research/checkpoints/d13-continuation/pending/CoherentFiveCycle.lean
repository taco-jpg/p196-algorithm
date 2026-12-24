import P196.UniformSixRelaxationProbe.CoherentFourthStream
import P196.UniformSixRelaxationProbe.SharedPredecessorSix

/-! A literal twelve-row abstract continuation of the surviving six-window
candidate. The fourth and fifth coefficients, and their inward carries,
are shared across every closing edge. Only the sixth source and its inlet
remain edge data. Finite checks evaluate supplied witnesses; no existential
search, physical cap, First228 realization, or integer orbit is asserted.

Observed rows come from result blob 642a5de5fa93045b2b7ec841391702f179562c58
(SHA256 ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42).
The additional streams are the separately supplied k0=1 literal proposal. -/
namespace UniformSixRelaxationProbe.CoherentFiveCycle
open N76UniformCapGluing N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

structure Row where
  w : Nat
  z : Nat
  x : Nat
  b : Nat
  v : Nat
  k : Nat
  n : Nat
  j : Nat
  p : Nat
  ell : Nat

/-- w,z,x are the retained observed columns. v,k and n,j are shared
predecessor streams. p,ell supply only the current sixth source. -/
def rows : List Row :=
  [⟨11,11,11,0,0,1,10,0,3,0⟩,
   ⟨2,4,4,0,1,0,4,1,9,1⟩,
   ⟨4,8,8,0,2,1,9,1,12,0⟩,
   ⟨6,12,16,1,12,0,2,0,0,0⟩,
   ⟨14,5,14,0,4,0,5,0,6,0⟩,
   ⟨9,10,10,1,9,1,11,0,0,0⟩,
   ⟨0,2,2,0,0,0,3,0,8,0⟩,
   ⟨0,2,4,0,3,1,11,0,0,0⟩,
   ⟨0,4,8,0,7,0,2,0,8,0⟩,
   ⟨7,4,12,1,9,1,10,0,0,0⟩,
   ⟨15,9,5,0,9,0,0,0,4,0⟩,
   ⟨5,5,15,1,10,0,4,1,9,1⟩]

def row (t : Nat) : Row :=
  rows.getD (t%12) ⟨0,0,0,0,0,0,0,0,0,0⟩

def W (t : Nat) : Nat := (row t).w
def Z (t : Nat) : Nat := (row t).z
def X (t : Nat) : Nat := (row t).x
def B (t : Nat) : Nat := (row t).b
def V (t : Nat) : Nat := (row t).v
def K (t : Nat) : Nat := (row t).k
def N (t : Nat) : Nat := (row t).n
def J (t : Nat) : Nat := (row t).j

def lowZ (t : Nat) : Nat := (W t+B t)/10
def lowX (t : Nat) : Nat := (Z t+lowZ t)/10
def highX (t : Nat) : Nat := (X t+sixValue 0 t/10)/10
def highZ (t : Nat) : Nat := (Z t+highX t)/10
def highW (t : Nat) : Nat := (W t+highZ t)/10
def highV (t : Nat) : Nat := (V t+highW t)/10
def highN (t : Nat) : Nat := (N t+highV t)/10

def OddGuard (a b c : Nat) : Prop :=
  (10≤a → a≤14 → b=2*(a-10) → 2*(a-10)+1≤c) ∧
  (4≤a → a≤8 → b=2*a+2 → c≤2*a+1)

/-- The fifth update uses its own shared source and target. The sixth
source has no claimed update equation. -/
def FifthStepAt (t : Nat) : Prop :=
  N (t+1)=(N t+J t)%10+
    (if t%2=0 then ((row t).p+highN t)%10
     else (N t+highV t)%10)

def StepAt (t : Nat) : Prop :=
  V t≤18 ∧ K t≤1 ∧ N t≤18 ∧ J t≤1 ∧
  (row t).p≤18 ∧ (row t).ell≤1 ∧
  B t=(V t+K t)/10 ∧ K t=(N t+J t)/10 ∧
  J t=((row t).p+(row t).ell)/10 ∧
  FourTailStep (decide (t%2=0)) false (sixValue 0 t)
    (N t) (V t) (W t) (Z t) (X t) (J t)
    (V (t+1)) (W (t+1)) (Z (t+1)) (X (t+1)) ∧
  FifthStepAt t

def OddAt (t : Nat) : Prop :=
  t%2=1 →
    OddGuard (V t) (V (t+1)) (V (t+2)) ∧
    OddGuard (N t) (N (t+1)) (N (t+2))

/-- The nonexistential body of the already accepted six-row predicate,
with its five hidden pairs explicitly supplied. This is used to avoid
enumerating bounded existential witnesses during the finite check. -/
def WitnessAt (a l h v k : Nat → Nat) (t : Nat) : Prop :=
  v t<19 ∧ k t<2 ∧ v (t+1)<19 ∧ k (t+1)<2 ∧
  v (t+2)<19 ∧ k (t+2)<2 ∧ v (t+3)<19 ∧ k (t+3)<2 ∧
  v (t+4)<19 ∧ k (t+4)<2 ∧
  l t=(v t+k t)/10 ∧ l (t+1)=(v (t+1)+k (t+1))/10 ∧
  l (t+2)=(v (t+2)+k (t+2))/10 ∧
  l (t+3)=(v (t+3)+k (t+3))/10 ∧
  l (t+4)=(v (t+4)+k (t+4))/10 ∧
  a (t+1)=(a t+l t)%10+(v t+h t)%10 ∧
  a (t+3)=(a (t+2)+l (t+2))%10+(v (t+2)+h (t+2))%10 ∧
  a (t+5)=(a (t+4)+l (t+4))%10+(v (t+4)+h (t+4))%10 ∧
  (v t+k t)%10≤v (t+1) ∧ v (t+1)≤(v t+k t)%10+9 ∧
  v (t+2)=(v (t+1)+k (t+1))%10+(v (t+1)+h (t+1))%10 ∧
  (v (t+2)+k (t+2))%10≤v (t+3) ∧
  v (t+3)≤(v (t+2)+k (t+2))%10+9 ∧
  v (t+4)=(v (t+3)+k (t+3))%10+(v (t+3)+h (t+3))%10 ∧
  (10≤v (t+1) → v (t+1)≤14 →
    v (t+2)=2*(v (t+1)-10) → 2*(v (t+1)-10)+1≤v (t+3)) ∧
  (4≤v (t+1) → v (t+1)≤8 →
    v (t+2)=2*v (t+1)+2 → v (t+3)≤2*v (t+1)+1)

def SixSupportedAt (a l h : Nat → Nat) (t : Nat) : Prop :=
  SharedPredecessorSix.Supported
    (a t) (a (t+1)) (a (t+2)) (a (t+3)) (a (t+4)) (a (t+5))
    (l t) (l (t+1)) (l (t+2)) (l (t+3)) (l (t+4))
    (h t) (h (t+1)) (h (t+2)) (h (t+3)) (h (t+4))

def CheckedSixAt (t : Nat) : Prop :=
  t%2=0 →
    WitnessAt W B highW V K t ∧
    WitnessAt Z lowZ highZ W B t ∧
    WitnessAt X lowX highX Z lowZ t

def CertificateAt (t : Nat) : Prop :=
  StepAt t ∧ OddAt t ∧ CheckedSixAt t

/-- Only twelve supplied rows are evaluated. Row11 targets row0, and every
two- and six-row check wraps through the same literal table. No existential
Supported decider is called. -/
theorem twelve_rows_checked : ∀ i : Fin 12, CertificateAt i.val := by
  unfold CertificateAt StepAt FifthStepAt OddAt CheckedSixAt WitnessAt OddGuard
  unfold FourTailStep ThreeTailStep TwoTailStep
  decide +kernel

private theorem row_mod (t : Nat) : row (t%12)=row t := by
  simp only [row,Nat.mod_mod]

private theorem row_add (t s : Nat) : row (t%12+s)=row (t+s) := by
  simp only [row,Nat.add_mod,Nat.mod_mod]

private theorem clock_mod (t : Nat) : sixValue 0 (t%12)=sixValue 0 t := by
  simp only [sixValue,Nat.add_zero]
  rw [Nat.mod_mod_of_dvd _ (by decide : 6∣12)]

private theorem clock_add (t s : Nat) :
    sixValue 0 (t%12+s)=sixValue 0 (t+s) := by
  have hm : (t%12)%6=t%6 :=
    Nat.mod_mod_of_dvd _ (by decide : 6∣12)
  simp only [sixValue,Nat.add_zero,Nat.add_mod,hm]

private theorem parity_mod (t : Nat) : (t%12)%2=t%2 :=
  Nat.mod_mod_of_dvd _ (by decide : 2∣12)

private theorem all_certificate (t : Nat) : CertificateAt t := by
  have hc := twelve_rows_checked ⟨t%12,Nat.mod_lt _ (by decide)⟩
  simpa only [CertificateAt,StepAt,FifthStepAt,OddAt,CheckedSixAt,WitnessAt,
    OddGuard,W,Z,X,B,V,K,N,J,lowZ,lowX,highX,highZ,highW,highV,highN,
    row_mod,row_add,clock_mod,clock_add,parity_mod] using hc

theorem all_steps (t : Nat) : StepAt t :=
  (all_certificate t).1

theorem all_odd_guards (t : Nat) : OddAt t :=
  (all_certificate t).2.1

/-- Every finite horizon admits the same literal shared fourth stream in
the existing abstract interface. This does not supply physical laws. -/
theorem coherent_fourth_up_to (T : Nat) :
    CoherentFourthStream.CoherentFourthUpTo T (sixValue 0) W Z X B := by
  refine ⟨V,K,?_,?_,?_⟩
  · intro t _
    rcases all_steps t with ⟨hv,hk,_,_,_,_,hb,_,_,_,_⟩
    exact ⟨hv,hk,hb⟩
  · intro t _
    rcases all_steps t with ⟨_,_,hn,hj,_,_,_,hkn,_,he,_⟩
    exact ⟨N t,J t,hn,hj,hkn,he⟩
  · intro t _ ht
    exact (all_odd_guards t ht).1

/-- The next predecessor is also one shared coefficient/inlet stream,
including the closing edge. Only its sixth source remains edge-local. -/
theorem fifth_evolves (t : Nat) :
    N t≤18 ∧ J t≤1 ∧ (row t).p≤18 ∧ (row t).ell≤1 ∧
    K t=(N t+J t)/10 ∧ J t=((row t).p+(row t).ell)/10 ∧
    FifthStepAt t := by
  rcases all_steps t with ⟨_,_,hn,hj,hp,hi,_,hk,hjp,_,he⟩
  exact ⟨hn,hj,hp,hi,hk,hjp,he⟩

private theorem support_of_literal (a l h v k : Nat → Nat) (t : Nat)
    (hw : WitnessAt a l h v k t) : SixSupportedAt a l h t := by
  unfold WitnessAt at hw
  rcases hw with
    ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4,rest⟩
  unfold SixSupportedAt SharedPredecessorSix.Supported
  exact ⟨v t,hv0,k t,hk0,v (t+1),hv1,k (t+1),hk1,
    v (t+2),hv2,k (t+2),hk2,v (t+3),hv3,k (t+3),hk3,
    v (t+4),hv4,k (t+4),hk4,rest⟩

/-- All sixteen ports are passed to the existing predicate. Hidden
witnesses are respectively the actual literal v/k, w/b, and z/lowZ streams,
not separately selected existential solutions. -/
theorem all_six_windows (t : Nat) (heven : t%2=0) :
    SixSupportedAt W B highW t ∧
    SixSupportedAt Z lowZ highZ t ∧
    SixSupportedAt X lowX highX t := by
  rcases (all_certificate t).2.2 heven with ⟨hw,hz,hx⟩
  exact ⟨support_of_literal W B highW V K t hw,
    support_of_literal Z lowZ highZ W B t hz,
    support_of_literal X lowX highX Z lowZ t hx⟩

theorem rows_periodic (t : Nat) : row (t+12)=row t := by
  simp only [row,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

theorem nonuniform : X 0≠sixValue 0 0 := by
  decide +kernel

#print axioms twelve_rows_checked
#print axioms all_steps
#print axioms all_odd_guards
#print axioms coherent_fourth_up_to
#print axioms fifth_evolves
#print axioms all_six_windows
#print axioms rows_periodic
#print axioms nonuniform
end UniformSixRelaxationProbe.CoherentFiveCycle
