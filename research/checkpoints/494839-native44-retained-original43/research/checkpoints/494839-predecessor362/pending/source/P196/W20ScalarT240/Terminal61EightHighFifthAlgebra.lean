import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal65ThirteenFourthPortsActual

namespace W20ScalarT240.Terminal61EightHighFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (w x : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,6,8,w.val,x.val] a.val).take 5
def row63 (w x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 w x a) b.val).take 5
def row64 (w x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 w x a b) c.val).take 5
def row65 (w x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 w x a b c) d.val).take 4

def CutTwo (q : List Nat) (c : Nat) : Nat :=
  (q.getD 2 0+(q.getD 3 0+(q.getD 4 0+c)/10)/10)/10

def NoDual (s : Nat) (q : List Nat) (b c : Nat) : Prop :=
  (norm q (leftLow s (cut s))).2=1 →
  b=0 → c=0 → (q.getD 4 0+b)%10=9 → False

def Selection (w H r : Nat) : Prop :=
  (w,H,r)∈[(13,1,6),(14,0,7),(14,0,8),(16,0,6),(16,0,7),(16,1,8)]

def ArithmeticGate (w x a b c d k : Nat)
    (q62 q63 q64 q65 : List Nat) : Prop :=
  q62.getD 0 0=15 → q63.getD 0 0=7 →
  q64.getD 0 0=15 → q65.getD 0 0=5 →
  CutTwo q63 c=1 → CutTwo q64 d=0 → q65.getD 1 0=13 →
  Terminal65ThirteenFourthPorts.Port (q65.getD 2 0) (q65.getD 3 0) k →
  NoDual 62 q62 b c → NoDual 64 q64 d k →
  Selection w ((x+a)/10) (q65.getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w x a b c d k : Nat)
    (q62 q63 q64 q65 : List Nat) :
    Decidable (ArithmeticGate w x a b c d k q62 q63 q64 q65) := by
  unfold ArithmeticGate CutTwo NoDual Selection Terminal65ThirteenFourthPorts.Port
  infer_instance

def Gate (w x : Fin 19) (a b c d k : Fin 2) : Prop :=
  ArithmeticGate w.val x.val a.val b.val c.val d.val k.val
    (row62 w x a) (row63 w x a b) (row64 w x a b c) (row65 w x a b c d)

private noncomputable instance (w x : Fin 19) (a b c d k : Fin 2) :
    Decidable (Gate w x a b c d k) := by
  unfold Gate
  infer_instance

/-- Only the new fifth61 column is checked. Accepted65 classifiers
are consumed through their exact shared actual port relation. -/
private theorem cell13_0 : ∀ a b c d k : Fin 2,
    Gate 13 0 a b c d k := by decide +kernel
private theorem cell13_1 : ∀ a b c d k : Fin 2,
    Gate 13 1 a b c d k := by decide +kernel
private theorem cell13_2 : ∀ a b c d k : Fin 2,
    Gate 13 2 a b c d k := by decide +kernel
private theorem cell13_3 : ∀ a b c d k : Fin 2,
    Gate 13 3 a b c d k := by decide +kernel
private theorem cell13_4 : ∀ a b c d k : Fin 2,
    Gate 13 4 a b c d k := by decide +kernel
private theorem cell13_5 : ∀ a b c d k : Fin 2,
    Gate 13 5 a b c d k := by decide +kernel
private theorem cell13_6 : ∀ a b c d k : Fin 2,
    Gate 13 6 a b c d k := by decide +kernel
private theorem cell13_7 : ∀ a b c d k : Fin 2,
    Gate 13 7 a b c d k := by decide +kernel
private theorem cell13_8 : ∀ a b c d k : Fin 2,
    Gate 13 8 a b c d k := by decide +kernel
private theorem cell13_9 : ∀ a b c d k : Fin 2,
    Gate 13 9 a b c d k := by decide +kernel
private theorem cell13_10 : ∀ a b c d k : Fin 2,
    Gate 13 10 a b c d k := by decide +kernel
private theorem cell13_11 : ∀ a b c d k : Fin 2,
    Gate 13 11 a b c d k := by decide +kernel
private theorem cell13_12 : ∀ a b c d k : Fin 2,
    Gate 13 12 a b c d k := by decide +kernel
private theorem cell13_13 : ∀ a b c d k : Fin 2,
    Gate 13 13 a b c d k := by decide +kernel
private theorem cell13_14 : ∀ a b c d k : Fin 2,
    Gate 13 14 a b c d k := by decide +kernel
private theorem cell13_15 : ∀ a b c d k : Fin 2,
    Gate 13 15 a b c d k := by decide +kernel
private theorem cell13_16 : ∀ a b c d k : Fin 2,
    Gate 13 16 a b c d k := by decide +kernel
private theorem cell13_17 : ∀ a b c d k : Fin 2,
    Gate 13 17 a b c d k := by decide +kernel
private theorem cell13_18 : ∀ a b c d k : Fin 2,
    Gate 13 18 a b c d k := by decide +kernel

private theorem block13 (x : Fin 19) (a b c d k : Fin 2) :
    Gate 13 x a b c d k := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have ex : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_0 a b c d k
  · have ex : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_1 a b c d k
  · have ex : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_2 a b c d k
  · have ex : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_3 a b c d k
  · have ex : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_4 a b c d k
  · have ex : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_5 a b c d k
  · have ex : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_6 a b c d k
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_7 a b c d k
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_8 a b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_9 a b c d k
  · have ex : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_10 a b c d k
  · have ex : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_11 a b c d k
  · have ex : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_12 a b c d k
  · have ex : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_13 a b c d k
  · have ex : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_14 a b c d k
  · have ex : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_15 a b c d k
  · have ex : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_16 a b c d k
  · have ex : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_17 a b c d k
  · have ex : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact cell13_18 a b c d k

private theorem cell14_0 : ∀ a b c d k : Fin 2,
    Gate 14 0 a b c d k := by decide +kernel
private theorem cell14_1 : ∀ a b c d k : Fin 2,
    Gate 14 1 a b c d k := by decide +kernel
private theorem cell14_2 : ∀ a b c d k : Fin 2,
    Gate 14 2 a b c d k := by decide +kernel
private theorem cell14_3 : ∀ a b c d k : Fin 2,
    Gate 14 3 a b c d k := by decide +kernel
private theorem cell14_4 : ∀ a b c d k : Fin 2,
    Gate 14 4 a b c d k := by decide +kernel
private theorem cell14_5 : ∀ a b c d k : Fin 2,
    Gate 14 5 a b c d k := by decide +kernel
private theorem cell14_6 : ∀ a b c d k : Fin 2,
    Gate 14 6 a b c d k := by decide +kernel
private theorem cell14_7 : ∀ a b c d k : Fin 2,
    Gate 14 7 a b c d k := by decide +kernel
private theorem cell14_8 : ∀ a b c d k : Fin 2,
    Gate 14 8 a b c d k := by decide +kernel
private theorem cell14_9 : ∀ a b c d k : Fin 2,
    Gate 14 9 a b c d k := by decide +kernel
private theorem cell14_10 : ∀ a b c d k : Fin 2,
    Gate 14 10 a b c d k := by decide +kernel
private theorem cell14_11 : ∀ a b c d k : Fin 2,
    Gate 14 11 a b c d k := by decide +kernel
private theorem cell14_12 : ∀ a b c d k : Fin 2,
    Gate 14 12 a b c d k := by decide +kernel
private theorem cell14_13 : ∀ a b c d k : Fin 2,
    Gate 14 13 a b c d k := by decide +kernel
private theorem cell14_14 : ∀ a b c d k : Fin 2,
    Gate 14 14 a b c d k := by decide +kernel
private theorem cell14_15 : ∀ a b c d k : Fin 2,
    Gate 14 15 a b c d k := by decide +kernel
private theorem cell14_16 : ∀ a b c d k : Fin 2,
    Gate 14 16 a b c d k := by decide +kernel
private theorem cell14_17 : ∀ a b c d k : Fin 2,
    Gate 14 17 a b c d k := by decide +kernel
private theorem cell14_18 : ∀ a b c d k : Fin 2,
    Gate 14 18 a b c d k := by decide +kernel

private theorem block14 (x : Fin 19) (a b c d k : Fin 2) :
    Gate 14 x a b c d k := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have ex : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_0 a b c d k
  · have ex : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_1 a b c d k
  · have ex : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_2 a b c d k
  · have ex : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_3 a b c d k
  · have ex : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_4 a b c d k
  · have ex : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_5 a b c d k
  · have ex : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_6 a b c d k
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_7 a b c d k
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_8 a b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_9 a b c d k
  · have ex : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_10 a b c d k
  · have ex : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_11 a b c d k
  · have ex : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_12 a b c d k
  · have ex : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_13 a b c d k
  · have ex : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_14 a b c d k
  · have ex : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_15 a b c d k
  · have ex : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_16 a b c d k
  · have ex : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_17 a b c d k
  · have ex : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact cell14_18 a b c d k

private theorem cell15_0 : ∀ a b c d k : Fin 2,
    Gate 15 0 a b c d k := by decide +kernel
private theorem cell15_1 : ∀ a b c d k : Fin 2,
    Gate 15 1 a b c d k := by decide +kernel
private theorem cell15_2 : ∀ a b c d k : Fin 2,
    Gate 15 2 a b c d k := by decide +kernel
private theorem cell15_3 : ∀ a b c d k : Fin 2,
    Gate 15 3 a b c d k := by decide +kernel
private theorem cell15_4 : ∀ a b c d k : Fin 2,
    Gate 15 4 a b c d k := by decide +kernel
private theorem cell15_5 : ∀ a b c d k : Fin 2,
    Gate 15 5 a b c d k := by decide +kernel
private theorem cell15_6 : ∀ a b c d k : Fin 2,
    Gate 15 6 a b c d k := by decide +kernel
private theorem cell15_7 : ∀ a b c d k : Fin 2,
    Gate 15 7 a b c d k := by decide +kernel
private theorem cell15_8 : ∀ a b c d k : Fin 2,
    Gate 15 8 a b c d k := by decide +kernel
private theorem cell15_9 : ∀ a b c d k : Fin 2,
    Gate 15 9 a b c d k := by decide +kernel
private theorem cell15_10 : ∀ a b c d k : Fin 2,
    Gate 15 10 a b c d k := by decide +kernel
private theorem cell15_11 : ∀ a b c d k : Fin 2,
    Gate 15 11 a b c d k := by decide +kernel
private theorem cell15_12 : ∀ a b c d k : Fin 2,
    Gate 15 12 a b c d k := by decide +kernel
private theorem cell15_13 : ∀ a b c d k : Fin 2,
    Gate 15 13 a b c d k := by decide +kernel
private theorem cell15_14 : ∀ a b c d k : Fin 2,
    Gate 15 14 a b c d k := by decide +kernel
private theorem cell15_15 : ∀ a b c d k : Fin 2,
    Gate 15 15 a b c d k := by decide +kernel
private theorem cell15_16 : ∀ a b c d k : Fin 2,
    Gate 15 16 a b c d k := by decide +kernel
private theorem cell15_17 : ∀ a b c d k : Fin 2,
    Gate 15 17 a b c d k := by decide +kernel
private theorem cell15_18 : ∀ a b c d k : Fin 2,
    Gate 15 18 a b c d k := by decide +kernel

private theorem block15 (x : Fin 19) (a b c d k : Fin 2) :
    Gate 15 x a b c d k := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have ex : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_0 a b c d k
  · have ex : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_1 a b c d k
  · have ex : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_2 a b c d k
  · have ex : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_3 a b c d k
  · have ex : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_4 a b c d k
  · have ex : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_5 a b c d k
  · have ex : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_6 a b c d k
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_7 a b c d k
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_8 a b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_9 a b c d k
  · have ex : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_10 a b c d k
  · have ex : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_11 a b c d k
  · have ex : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_12 a b c d k
  · have ex : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_13 a b c d k
  · have ex : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_14 a b c d k
  · have ex : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_15 a b c d k
  · have ex : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_16 a b c d k
  · have ex : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_17 a b c d k
  · have ex : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact cell15_18 a b c d k

private theorem cell16_0 : ∀ a b c d k : Fin 2,
    Gate 16 0 a b c d k := by decide +kernel
private theorem cell16_1 : ∀ a b c d k : Fin 2,
    Gate 16 1 a b c d k := by decide +kernel
private theorem cell16_2 : ∀ a b c d k : Fin 2,
    Gate 16 2 a b c d k := by decide +kernel
private theorem cell16_3 : ∀ a b c d k : Fin 2,
    Gate 16 3 a b c d k := by decide +kernel
private theorem cell16_4 : ∀ a b c d k : Fin 2,
    Gate 16 4 a b c d k := by decide +kernel
private theorem cell16_5 : ∀ a b c d k : Fin 2,
    Gate 16 5 a b c d k := by decide +kernel
private theorem cell16_6 : ∀ a b c d k : Fin 2,
    Gate 16 6 a b c d k := by decide +kernel
private theorem cell16_7 : ∀ a b c d k : Fin 2,
    Gate 16 7 a b c d k := by decide +kernel
private theorem cell16_8 : ∀ a b c d k : Fin 2,
    Gate 16 8 a b c d k := by decide +kernel
private theorem cell16_9 : ∀ a b c d k : Fin 2,
    Gate 16 9 a b c d k := by decide +kernel
private theorem cell16_10 : ∀ a b c d k : Fin 2,
    Gate 16 10 a b c d k := by decide +kernel
private theorem cell16_11 : ∀ a b c d k : Fin 2,
    Gate 16 11 a b c d k := by decide +kernel
private theorem cell16_12 : ∀ a b c d k : Fin 2,
    Gate 16 12 a b c d k := by decide +kernel
private theorem cell16_13 : ∀ a b c d k : Fin 2,
    Gate 16 13 a b c d k := by decide +kernel
private theorem cell16_14 : ∀ a b c d k : Fin 2,
    Gate 16 14 a b c d k := by decide +kernel
private theorem cell16_15 : ∀ a b c d k : Fin 2,
    Gate 16 15 a b c d k := by decide +kernel
private theorem cell16_16 : ∀ a b c d k : Fin 2,
    Gate 16 16 a b c d k := by decide +kernel
private theorem cell16_17 : ∀ a b c d k : Fin 2,
    Gate 16 17 a b c d k := by decide +kernel
private theorem cell16_18 : ∀ a b c d k : Fin 2,
    Gate 16 18 a b c d k := by decide +kernel

private theorem block16 (x : Fin 19) (a b c d k : Fin 2) :
    Gate 16 x a b c d k := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have ex : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_0 a b c d k
  · have ex : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_1 a b c d k
  · have ex : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_2 a b c d k
  · have ex : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_3 a b c d k
  · have ex : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_4 a b c d k
  · have ex : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_5 a b c d k
  · have ex : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_6 a b c d k
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_7 a b c d k
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_8 a b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_9 a b c d k
  · have ex : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_10 a b c d k
  · have ex : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_11 a b c d k
  · have ex : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_12 a b c d k
  · have ex : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_13 a b c d k
  · have ex : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_14 a b c d k
  · have ex : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_15 a b c d k
  · have ex : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_16 a b c d k
  · have ex : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_17 a b c d k
  · have ex : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact cell16_18 a b c d k

private theorem cell17_0 : ∀ a b c d k : Fin 2,
    Gate 17 0 a b c d k := by decide +kernel
private theorem cell17_1 : ∀ a b c d k : Fin 2,
    Gate 17 1 a b c d k := by decide +kernel
private theorem cell17_2 : ∀ a b c d k : Fin 2,
    Gate 17 2 a b c d k := by decide +kernel
private theorem cell17_3 : ∀ a b c d k : Fin 2,
    Gate 17 3 a b c d k := by decide +kernel
private theorem cell17_4 : ∀ a b c d k : Fin 2,
    Gate 17 4 a b c d k := by decide +kernel
private theorem cell17_5 : ∀ a b c d k : Fin 2,
    Gate 17 5 a b c d k := by decide +kernel
private theorem cell17_6 : ∀ a b c d k : Fin 2,
    Gate 17 6 a b c d k := by decide +kernel
private theorem cell17_7 : ∀ a b c d k : Fin 2,
    Gate 17 7 a b c d k := by decide +kernel
private theorem cell17_8 : ∀ a b c d k : Fin 2,
    Gate 17 8 a b c d k := by decide +kernel
private theorem cell17_9 : ∀ a b c d k : Fin 2,
    Gate 17 9 a b c d k := by decide +kernel
private theorem cell17_10 : ∀ a b c d k : Fin 2,
    Gate 17 10 a b c d k := by decide +kernel
private theorem cell17_11 : ∀ a b c d k : Fin 2,
    Gate 17 11 a b c d k := by decide +kernel
private theorem cell17_12 : ∀ a b c d k : Fin 2,
    Gate 17 12 a b c d k := by decide +kernel
private theorem cell17_13 : ∀ a b c d k : Fin 2,
    Gate 17 13 a b c d k := by decide +kernel
private theorem cell17_14 : ∀ a b c d k : Fin 2,
    Gate 17 14 a b c d k := by decide +kernel
private theorem cell17_15 : ∀ a b c d k : Fin 2,
    Gate 17 15 a b c d k := by decide +kernel
private theorem cell17_16 : ∀ a b c d k : Fin 2,
    Gate 17 16 a b c d k := by decide +kernel
private theorem cell17_17 : ∀ a b c d k : Fin 2,
    Gate 17 17 a b c d k := by decide +kernel
private theorem cell17_18 : ∀ a b c d k : Fin 2,
    Gate 17 18 a b c d k := by decide +kernel

private theorem block17 (x : Fin 19) (a b c d k : Fin 2) :
    Gate 17 x a b c d k := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have ex : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_0 a b c d k
  · have ex : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_1 a b c d k
  · have ex : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_2 a b c d k
  · have ex : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_3 a b c d k
  · have ex : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_4 a b c d k
  · have ex : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_5 a b c d k
  · have ex : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_6 a b c d k
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_7 a b c d k
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_8 a b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_9 a b c d k
  · have ex : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_10 a b c d k
  · have ex : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_11 a b c d k
  · have ex : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_12 a b c d k
  · have ex : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_13 a b c d k
  · have ex : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_14 a b c d k
  · have ex : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_15 a b c d k
  · have ex : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_16 a b c d k
  · have ex : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_17 a b c d k
  · have ex : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact cell17_18 a b c d k

theorem certificate (w x : Fin 19) (a b c d k : Fin 2)
    (hw : w.val∈[13,14,15,16,17]) : Gate w x a b c d k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw | hw | hw | hw | hw
  · have ew : w=(13 : Fin 19) := Fin.ext hw
    subst w
    exact block13 x a b c d k
  · have ew : w=(14 : Fin 19) := Fin.ext hw
    subst w
    exact block14 x a b c d k
  · have ew : w=(15 : Fin 19) := Fin.ext hw
    subst w
    exact block15 x a b c d k
  · have ew : w=(16 : Fin 19) := Fin.ext hw
    subst w
    exact block16 x a b c d k
  · have ew : w=(17 : Fin 19) := Fin.ext hw
    subst w
    exact block17 x a b c d k

theorem selected_values (w H r : Nat) (h : Selection w H r) :
    w∈[13,14,16] ∧ r∈[6,7,8] := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals decide

#print axioms certificate
#print axioms selected_values
end W20ScalarT240.Terminal61EightHighFifth
