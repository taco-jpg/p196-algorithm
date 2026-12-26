import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! Exact arithmetic proof transcribed from one saved finite contradiction.
Every domain narrowing and exhaustive branch is proved in Lean.
No solver answer, terminal inlet, or hidden period is trusted. -/
namespace UniformSixRelaxationProbe.Query20W12ObservedInlets
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
open EvenSeventeenTwelveLowOneTurn (Rules fields_rules normalized_rules)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def Values (A : Nat → Nat → Nat) : Prop :=
  A 0 1=17 ∧ A 1 1=8 ∧ A 2 1=17 ∧ A 3 1=8 ∧ A 4 1=17 ∧ A 5 1=12 ∧ A 6 1=5 ∧ A 7 1=9 ∧ A 8 1=0 ∧ A 9 1=0 ∧ A 10 1=0 ∧ A 11 1=8

def Inlets (L : Nat → Nat → Nat) : Prop :=
  L 0 1=0 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=0 ∧ L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=1 ∧ L 7 1=1 ∧ L 8 1=0 ∧ L 9 1=0 ∧ L 10 1=0

private theorem narrow000 (x0 x1 x2 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0≤9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow001 (x0 x1 x2 : Nat)
    (_h0 : x0=17)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow002 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : x4=8)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 := by
  omega

private theorem narrow003 (x0 x1 x2 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow004 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤10 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow005 (x0 x1 x2 : Nat)
    (_h0 : x0≤10)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤10) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow006 (x0 x1 x2 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow007 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_h3 : x3=17)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=0 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow008 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤1 ∨ x3=9 ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow009 (x0 x1 x2 : Nat)
    (_h0 : x0≤1 ∨ x0=9 ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0≤1 ∨ x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow010 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤1 ∨ x2=9)
    (_h3 : x3=1)
    (_h4 : x4=8)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 := by
  omega

private theorem narrow011 (x0 x1 x2 : Nat)
    (_h0 : x0≤10)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0≤9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow012 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_h3 : x3=17)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=1 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow013 (x0 x1 x2 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow014 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : x4=12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=4 := by
  omega

private theorem narrow015 (x0 x1 x2 : Nat)
    (_h0 : x0=4)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow016 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow017 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (4≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow018 (x0 x1 x2 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow019 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=12)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_h3 : x3=5)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=1 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow020 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=0 ∨ (9≤x3 ∧ x3≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow021 (x0 x1 x2 : Nat)
    (_h0 : x0=0 ∨ (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow022 (x0 x1 x2 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow023 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=13 := by
  omega

private theorem narrow024 (x0 x1 x2 : Nat)
    (_h0 : x0=13)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow025 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=13)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x4 ∧ x4≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow026 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow027 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=1 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow028 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤9 ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split2 with h2 | h2 <;> omega

private theorem narrow029 (x0 x1 x2 : Nat)
    (_h0 : x0≤9 ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0≤9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow030 (x0 x1 x2 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow031 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4=0)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 := by
  omega

private theorem narrow032 (x0 x1 x2 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow033 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=0 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow034 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4=8)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 := by
  omega

private theorem narrow035 (x0 x1 x2 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow036 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow037 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤10))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x2 ∧ x2≤9) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow038 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=10 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow039 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow040 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=2 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow041 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow042 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (4≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤5 ∨ (10≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow043 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=13)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=6 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow044 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=13)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow045 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=13)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : (9≤x4 ∧ x4≤13))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤8) ∨ (14≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow046 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow047 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow048 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow049 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=4 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow050 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow051 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤9) ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4=10)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow052 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤9) ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4=10)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow053 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow054 (x0 x1 x2 : Nat)
    (_h0 : x0=10)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow055 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=2)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x2 ∧ x2≤2) ∨ (11≤x2 ∧ x2≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow056 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤5 ∨ (10≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤2 ∨ (5≤x0 ∧ x0≤7) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow057 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤5 ∨ (10≤x2 ∧ x2≤15))
    (_h3 : x3=0)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x2 ∧ x2≤2) ∨ (11≤x2 ∧ x2≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow058 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow059 (x0 x1 x2 : Nat)
    (_h0 : x0=6)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow060 (x0 x1 x2 : Nat)
    (_h0 : (1≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (1≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow061 (x0 x1 x2 x3 : Nat)
    (_h0 : (1≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (4≤x3 ∧ x3≤8) ∨ (14≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow062 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=13)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤8) ∨ (14≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤5) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow063 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow064 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow065 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=4)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤4) ∨ (13≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow066 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow067 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=0 ∨ x0=5 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow068 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=0 ∨ x4=5)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ x2=5 ∨ x2=10 ∨ x2=15 := by
  omega

private theorem narrow069 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤2 ∨ (5≤x4 ∧ x4≤7))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤6 ∨ (9≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow070 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤2 ∨ (5≤x4 ∧ x4≤7))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤2) ∨ (5≤x4 ∧ x4≤7) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow071 (x0 x1 x2 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (5≤x0 ∧ x0≤7))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow072 (x0 x1 x2 x3 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (5≤x0 ∧ x0≤7))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=1 ∨ (5≤x0 ∧ x0≤6) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow073 (x0 x1 x2 x3 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (5≤x0 ∧ x0≤7))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=2 ∨ (11≤x3 ∧ x3≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow074 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow075 (x0 x1 x2 x3 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=2 ∨ x0=7 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow076 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (9≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow077 (x0 x1 x2 : Nat)
    (_h0 : (9≤x0 ∧ x0≤15))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow078 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤4) ∨ (13≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=11 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow079 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤4) ∨ (13≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (3≤x3 ∧ x3≤4) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow080 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow081 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (3≤x2 ∧ x2≤4))
    (_h3 : x3=0)
    (_h4 : x4=4)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=4 := by
  omega

private theorem narrow082 (x0 x1 x2 : Nat)
    (_h0 : x0=4)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow083 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤5 ∨ (10≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow084 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow085 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow086 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (8≤x3 ∧ x3≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow087 (x0 x1 x2 : Nat)
    (_h0 : x0=0 ∨ x0=5 ∨ x0=10 ∨ x0=15)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=10 ∨ x0=15 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow088 (x0 x1 x2 : Nat)
    (_h0 : x0=0 ∨ x0=5)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow089 (x0 x1 x2 : Nat)
    (_h0 : x0=10 ∨ x0=15)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow090 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=10 ∨ x0=15)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤15 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow091 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤6 ∨ (9≤x2 ∧ x2≤16))
    (_h3 : x3≤1)
    (_h4 : x4=1 ∨ (5≤x4 ∧ x4≤6))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤5 ∨ (9≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow092 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤9) ∨ (12≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x0 ∧ x0≤4) ∨ (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14) ∨ (16≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow093 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=2 ∨ x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤1 ∨ (3≤x2 ∧ x2≤6) ∨ (9≤x2 ∧ x2≤11) ∨ (13≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow094 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤7) ∨ (14≤x2 ∧ x2≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow095 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤7) ∨ (14≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow096 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤5 ∨ (10≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (4≤x0 ∧ x0≤7) ∨ (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow097 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow098 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤5 ∨ (10≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤15 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow099 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤15)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤5 ∨ (9≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤2 ∨ (4≤x0 ∧ x0≤7) ∨ (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow100 (x0 x1 x2 x3 : Nat)
    (_h0 : (1≤x0 ∧ x0≤4) ∨ (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14) ∨ (16≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (4≤x3 ∧ x3≤7) ∨ (14≤x3 ∧ x3≤17))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x0 ∧ x0≤3) ∨ (7≤x0 ∧ x0≤8) ∨ (12≤x0 ∧ x0≤13) ∨ (17≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow101 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤7) ∨ (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow102 (x0 x1 x2 : Nat)
    (_h0 : (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤17))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow103 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=10 ∨ x2=15)
    (_h3 : x3=0)
    (_h4 : x4=0)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=10 := by
  omega

private theorem narrow104 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=10)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4≤2 ∨ (4≤x4 ∧ x4≤7) ∨ (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤2 ∨ (4≤x4 ∧ x4≤7) ∨ (9≤x4 ∧ x4≤10) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow105 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x3 ∧ x3≤2) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow106 (x0 x1 x2 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow107 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (1≤x2 ∧ x2≤2))
    (_h3 : x3=0)
    (_h4 : x4=2)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=2 := by
  omega

private theorem narrow108 (x0 x1 x2 : Nat)
    (_h0 : x0=2)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow109 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2)
    (_h1 : x1≤1)
    (_h2 : x2≤5 ∨ (9≤x2 ∧ x2≤15))
    (_h3 : x3=0)
    (_h4 : x4=1 ∨ (5≤x4 ∧ x4≤6))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤4) ∨ (12≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow110 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2)
    (_h1 : x1≤1)
    (_h2 : x2≤5 ∨ (9≤x2 ∧ x2≤15))
    (_h3 : x3=0)
    (_h4 : x4=1 ∨ (5≤x4 ∧ x4≤6))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x4 ∧ x4≤6) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow111 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (12≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow112 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=2 ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (11≤x3 ∧ x3≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow113 (x0 x1 x2 : Nat)
    (_h0 : (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow114 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1=1)
    (_h2 : (11≤x2 ∧ x2≤12))
    (_h3 : x3=0)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=11 := by
  omega

private theorem narrow115 (x0 x1 x2 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow116 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2≤1 ∨ (3≤x2 ∧ x2≤6) ∨ (9≤x2 ∧ x2≤11) ∨ (13≤x2 ∧ x2≤16))
    (_h3 : x3=1)
    (_h4 : x4=2 ∨ x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (4≤x2 ∧ x2≤5) ∨ (9≤x2 ∧ x2≤10) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow117 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=2)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow118 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤2 ∨ (4≤x0 ∧ x0≤7) ∨ (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤4) ∨ (12≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x0 ∧ x0≤2) ∨ (6≤x0 ∧ x0≤7) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow119 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=11)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=5 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow120 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=11)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow121 (x0 x1 x2 x3 : Nat)
    (_h0 : (2≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=0 ∨ (4≤x3 ∧ x3≤5) ∨ (9≤x3 ∧ x3≤10) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=2 ∨ (4≤x0 ∧ x0≤5) ∨ x0=7 ∨ (9≤x0 ∧ x0≤10) ∨ x0=12 ∨ x0=14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow122 (x0 x1 x2 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (6≤x0 ∧ x0≤7))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : False := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow123 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=10 ∨ x2=15)
    (_h3 : x3=0)
    (_h4 : x4=5)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=15 := by
  omega

private theorem narrow124 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4≤2 ∨ (4≤x4 ∧ x4≤7) ∨ (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x4 ∧ x4≤7) ∨ (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow125 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (11≤x3 ∧ x3≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow126 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=1)
    (_h2 : (11≤x2 ∧ x2≤12))
    (_h3 : x3=0)
    (_h4 : x4=2)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=11 := by
  omega

private theorem narrow127 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2≤5 ∨ (9≤x2 ∧ x2≤15))
    (_h3 : x3=1)
    (_h4 : x4=1 ∨ (5≤x4 ∧ x4≤6))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤4) ∨ x2=9 ∨ (12≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow128 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=11)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow129 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤7) ∨ (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤4) ∨ x3=9 ∨ (12≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (6≤x0 ∧ x0≤7) ∨ x0=9 ∨ (11≤x0 ∧ x0≤12) ∨ x0=14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow130 (x0 x1 x2 : Nat)
    (_h0 : (6≤x0 ∧ x0≤7) ∨ x0=9 ∨ (11≤x0 ∧ x0≤12) ∨ x0=14)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (6≤x0 ∧ x0≤7) ∨ x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow131 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : (6≤x4 ∧ x4≤7) ∨ x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (9≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow132 (x0 x1 x2 : Nat)
    (_h0 : (6≤x0 ∧ x0≤7) ∨ x0=9)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow133 (x0 x1 x2 x3 : Nat)
    (_h0 : (6≤x0 ∧ x0≤7) ∨ x0=9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤4) ∨ x3=9 ∨ (12≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=9 ∨ (12≤x3 ∧ x3≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow134 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ (12≤x0 ∧ x0≤14))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow135 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤1 ∨ (3≤x2 ∧ x2≤6) ∨ (9≤x2 ∧ x2≤11) ∨ (13≤x2 ∧ x2≤16))
    (_h3 : x3≤1)
    (_h4 : x4=2)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤1 ∨ (9≤x2 ∧ x2≤11) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow136 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=2)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (4≤x3 ∧ x3≤5) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow137 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow138 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=13)
    (_h1 : x1=0)
    (_h2 : (4≤x2 ∧ x2≤5))
    (_h3 : x3=1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=5 := by
  omega

private theorem narrow139 (x0 x1 x2 : Nat)
    (_h0 : x0=5)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow140 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤7) ∨ (14≤x2 ∧ x2≤17))
    (_h3 : x3=0)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤6) ∨ (15≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow141 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6) ∨ (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x2 ∧ x2≤9) ∨ (11≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow142 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6) ∨ (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow143 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤5 ∨ (10≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤5 ∨ (10≤x3 ∧ x3≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow144 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤1 ∨ (9≤x3 ∧ x3≤11))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=0 ∨ (4≤x0 ∧ x0≤5) ∨ (9≤x0 ∧ x0≤10) ∨ (14≤x0 ∧ x0≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow145 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=2)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=5)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow146 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤3) ∨ (7≤x0 ∧ x0≤8) ∨ (12≤x0 ∧ x0≤13) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (12≤x0 ∧ x0≤13) ∨ (17≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow147 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤1 ∨ (9≤x0 ∧ x0≤11))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (12≤x4 ∧ x4≤13) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow148 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤1 ∨ (9≤x0 ∧ x0≤11))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (12≤x4 ∧ x4≤13) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow149 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤1 ∨ (9≤x0 ∧ x0≤11))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (12≤x4 ∧ x4≤13) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow150 (x0 x1 x2 : Nat)
    (_h0 : (12≤x0 ∧ x0≤13) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow151 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0 ∨ (4≤x0 ∧ x0≤5) ∨ (9≤x0 ∧ x0≤10) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=4 ∨ x0=9 ∨ x0=14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow152 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0 ∨ (4≤x0 ∧ x0≤5) ∨ (9≤x0 ∧ x0≤10) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow153 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow154 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1=0)
    (_h2 : x2=9)
    (_h3 : x3≤1)
    (_h4 : x4=2)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x0=2 ∨ x0=12 := by
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split3 with h3 | h3 <;> omega

private theorem narrow155 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1=0)
    (_h2 : x2=9)
    (_h3 : x3≤1)
    (_h4 : x4=2)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x3=1 := by
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split3 with h3 | h3 <;> omega

private theorem narrow156 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=0)
    (_h2 : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (12≤x4 ∧ x4≤13) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤3) ∨ (7≤x2 ∧ x2≤8) ∨ (12≤x2 ∧ x2≤13) ∨ (17≤x2 ∧ x2≤18) := by
  omega

private theorem narrow157 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤3) ∨ (7≤x0 ∧ x0≤8) ∨ (12≤x0 ∧ x0≤13) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (2≤x0 ∧ x0≤3) ∨ (7≤x0 ∧ x0≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow158 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_h3 : (2≤x3 ∧ x3≤3) ∨ (7≤x3 ∧ x3≤8))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤1 ∨ (3≤x0 ∧ x0≤4) ∨ (10≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split2 with h2 | h2 <;> omega

private theorem narrow159 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤3) ∨ (7≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow160 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (2≤x0 ∧ x0≤3) ∨ (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow161 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9 ∨ (12≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=4 ∨ x4=9 ∨ x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤1 ∨ (3≤x2 ∧ x2≤6) ∨ (8≤x2 ∧ x2≤11) ∨ (13≤x2 ∧ x2≤16) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow162 (x0 x1 x2 : Nat)
    (_h0 : x0≤1 ∨ (3≤x0 ∧ x0≤4) ∨ (10≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (10≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow163 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=1 ∨ (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=2 ∨ x3=12)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=1 ∨ x0=6 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow164 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=1 ∨ (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=2 ∨ x3=12)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow165 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2=2 ∨ x2=12)
    (_h3 : x3=0)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow166 (x0 x1 x2 : Nat)
    (_h0 : x0=2 ∨ x0=12)
    (_h1 : x1=0)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=12 := by
  omega

private theorem narrow167 (x0 x1 x2 : Nat)
    (_h0 : (10≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow168 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=9 ∨ (12≤x2 ∧ x2≤14))
    (_h3 : x3=1)
    (_h4 : x4=1 ∨ x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 ∨ (13≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow169 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=1 ∨ x0=6)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : x3=12)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=6 := by
  omega

private theorem narrow170 (x0 x1 x2 : Nat)
    (_h0 : x0=4 ∨ x0=9 ∨ x0=14)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0=4 := by
  omega

private theorem narrow171 (x0 x1 x2 : Nat)
    (_h0 : x0=12)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : False := by
  omega

private theorem narrow172 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤1 ∨ (3≤x2 ∧ x2≤6) ∨ (9≤x2 ∧ x2≤11) ∨ (13≤x2 ∧ x2≤16))
    (_h3 : x3≤1)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤6) ∨ (13≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow173 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (3≤x0 ∧ x0≤6) ∨ (13≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8) ∨ (12≤x4 ∧ x4≤13) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=3 ∨ (7≤x4 ∧ x4≤8) ∨ (12≤x4 ∧ x4≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow174 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=7)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (14≤x3 ∧ x3≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow175 (x0 x1 x2 : Nat)
    (_h0 : (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow176 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=13)
    (_h1 : x1=1)
    (_h2 : (14≤x2 ∧ x2≤15))
    (_h3 : x3=1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=14 := by
  omega

private theorem narrow177 (x0 x1 x2 : Nat)
    (_h0 : x0=14)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow178 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=14)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤7) ∨ (14≤x2 ∧ x2≤17))
    (_h3 : x3=1)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤6) ∨ (15≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow179 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (3≤x3 ∧ x3≤6) ∨ (13≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x0 ∧ x0≤3) ∨ (6≤x0 ∧ x0≤8) ∨ (11≤x0 ∧ x0≤13) ∨ (16≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow180 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=7)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=14)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow181 (x0 x1 x2 : Nat)
    (_h0 : x0=3 ∨ (7≤x0 ∧ x0≤8) ∨ (12≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0=3 ∨ (7≤x0 ∧ x0≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow182 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (3≤x0 ∧ x0≤6) ∨ (13≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=3 ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤5 ∨ (9≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow183 (x0 x1 x2 : Nat)
    (_h0 : x0=3 ∨ (7≤x0 ∧ x0≤8))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow184 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=3 ∨ (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (5≤x3 ∧ x3≤6) ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=6 ∨ (15≤x3 ∧ x3≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow185 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_h3 : x3≤5 ∨ (9≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤2 ∨ (4≤x0 ∧ x0≤7) ∨ (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split2 with h2 | h2 <;> omega

private theorem narrow186 (x0 x1 x2 : Nat)
    (_h0 : x0=2 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0=2 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow187 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2)
    (_h1 : x1≤1)
    (_h2 : (3≤x2 ∧ x2≤6) ∨ (13≤x2 ∧ x2≤16))
    (_h3 : x3=0)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤5) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow188 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤5 ∨ (9≤x2 ∧ x2≤15))
    (_h3 : x3≤1)
    (_h4 : x4=3 ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤4 ∨ (10≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow189 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤5 ∨ (9≤x2 ∧ x2≤15))
    (_h3 : x3≤1)
    (_h4 : x4=3 ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x4 ∧ x4≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow190 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤4 ∨ (10≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow191 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=6 ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (15≤x3 ∧ x3≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow192 (x0 x1 x2 : Nat)
    (_h0 : (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow193 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=14)
    (_h1 : x1=1)
    (_h2 : (15≤x2 ∧ x2≤16))
    (_h3 : x3=1)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=15 := by
  omega

private theorem narrow194 (x0 x1 x2 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow195 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : (1≤x2 ∧ x2≤9) ∨ (11≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤8) ∨ (12≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow196 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : (1≤x2 ∧ x2≤9) ∨ (11≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow197 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (2≤x0 ∧ x0≤8) ∨ (12≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow198 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤5 ∨ (10≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤5 ∨ (10≤x3 ∧ x3≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow199 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=1 ∨ (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=2)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow200 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=1 ∨ (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=2)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow201 (x0 x1 x2 x3 : Nat)
    (_h0 : (1≤x0 ∧ x0≤3) ∨ (6≤x0 ∧ x0≤8) ∨ (11≤x0 ∧ x0≤13) ∨ (16≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=2 ∨ x0=7 ∨ x0=12 ∨ x0=17 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow202 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=15)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=7 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow203 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=15)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow204 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤14)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤8) ∨ (12≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x0 ∧ x0≤4) ∨ (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow205 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=9 ∨ (12≤x2 ∧ x2≤14))
    (_h3 : x3=1)
    (_h4 : x4=1)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow206 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=9 ∨ (12≤x2 ∧ x2≤14))
    (_h3 : x3=1)
    (_h4 : x4=1)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow207 (x0 x1 x2 : Nat)
    (_h0 : x0=2 ∨ x0=7 ∨ x0=12 ∨ x0=17)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0=2 ∨ x0=7 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow208 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=2 ∨ x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow209 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=2 ∨ x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=1 ∨ x2=6 ∨ x2=11 ∨ x2=16 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow210 (x0 x1 x2 : Nat)
    (_h0 : x0=2 ∨ x0=7)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow211 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤4 ∨ (10≤x2 ∧ x2≤14))
    (_h3 : x3≤1)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (10≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow212 (x0 x1 x2 : Nat)
    (_h0 : (1≤x0 ∧ x0≤4) ∨ (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 ∨ (11≤x0 ∧ x0≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow213 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤3 ∨ (10≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow214 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤3 ∨ (10≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ (11≤x4 ∧ x4≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow215 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤8) ∨ (12≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x3 ∧ x3≤7) ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow216 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : False := by
  omega

private theorem narrow217 (x0 x1 x2 : Nat)
    (_h0 : x0=2 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (11≤x0 ∧ x0≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow218 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : (3≤x2 ∧ x2≤6) ∨ (13≤x2 ∧ x2≤16))
    (_h3 : x3=1)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤5) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow219 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=1 ∨ (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=11)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=5 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow220 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=1 ∨ (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=11)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow221 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=9 ∨ (12≤x2 ∧ x2≤14))
    (_h3 : x3=1)
    (_h4 : x4=5)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (12≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow222 (x0 x1 x2 : Nat)
    (_h0 : x0=2 ∨ x0=7 ∨ x0=12 ∨ x0=17)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=12 ∨ x0=17 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow223 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (12≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=12 ∨ x4=17)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x2 ∧ x2≤8) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow224 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (12≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=12 ∨ x4=17)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=12 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow225 (x0 x1 x2 : Nat)
    (_h0 : x0=12)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow226 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (4≤x3 ∧ x3≤5) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow227 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5))
    (_h1 : x1≤1)
    (_h2 : x2≤4 ∨ (10≤x2 ∧ x2≤14))
    (_h3 : x3≤1)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (10≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow228 (x0 x1 x2 x3 : Nat)
    (_h0 : (6≤x0 ∧ x0≤7) ∨ x0=9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (12≤x3 ∧ x3≤13))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=6 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow229 (x0 x1 x2 : Nat)
    (_h0 : (12≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow230 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=1)
    (_h2 : (12≤x2 ∧ x2≤13))
    (_h3 : x3=1)
    (_h4 : x4=5)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=12 := by
  omega

private theorem narrow231 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (7≤x3 ∧ x3≤8) ∨ (17≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (3≤x0 ∧ x0≤4) ∨ (8≤x0 ∧ x0≤9) ∨ (13≤x0 ∧ x0≤14) ∨ x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow232 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : (7≤x2 ∧ x2≤8) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow233 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : (7≤x2 ∧ x2≤8) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow234 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8 ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤2 ∨ (4≤x4 ∧ x4≤7) ∨ (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow235 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤3 ∨ (10≤x3 ∧ x3≤13))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x0 ∧ x0≤11) ∨ (14≤x0 ∧ x0≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow236 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=0)
    (_h2 : (4≤x2 ∧ x2≤5))
    (_h3 : x3=1)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=5 := by
  omega

private theorem narrow237 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (10≤x2 ∧ x2≤13))
    (_h3 : x3=0)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x2 ∧ x2≤2) ∨ (11≤x2 ∧ x2≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow238 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤9) ∨ (14≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x0 ∧ x0≤4) ∨ (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14) ∨ (16≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow239 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤13))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow240 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (1≤x0 ∧ x0≤2) ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤13))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ (11≤x4 ∧ x4≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow241 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤7) ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x3 ∧ x3≤5) ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow242 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (9≤x2 ∧ x2≤13))
    (_h3 : x3=1)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (9≤x2 ∧ x2≤10) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow243 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=6)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=12)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow244 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4) ∨ (8≤x0 ∧ x0≤9) ∨ (13≤x0 ∧ x0≤14) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (3≤x0 ∧ x0≤4) ∨ (8≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow245 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4) ∨ (8≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow246 (x0 x1 x2 x3 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4) ∨ (8≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=8 ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=4 ∨ x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow247 (x0 x1 x2 x3 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4) ∨ (8≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=8 ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow248 (x0 x1 x2 : Nat)
    (_h0 : x0=8 ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow249 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤11) ∨ (14≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=10 ∨ x0=15 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow250 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=5)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow251 (x0 x1 x2 x3 : Nat)
    (_h0 : (1≤x0 ∧ x0≤4) ∨ (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14) ∨ (16≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤9) ∨ (15≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9) ∨ (12≤x0 ∧ x0≤14) ∨ (17≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow252 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0 ∨ (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=4 ∨ x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow253 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=4 ∨ x0=9)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 := by
  omega

private theorem narrow254 (x0 x1 x2 : Nat)
    (_h0 : x0=18)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow255 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=10 ∨ x4=15)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤1 ∨ (5≤x2 ∧ x2≤6) ∨ (10≤x2 ∧ x2≤11) ∨ (15≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow256 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤1 ∨ (5≤x0 ∧ x0≤6) ∨ (10≤x0 ∧ x0≤11) ∨ (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤4) ∨ (7≤x4 ∧ x4≤9) ∨ (12≤x4 ∧ x4≤14) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤4) ∨ (7≤x4 ∧ x4≤9) ∨ (12≤x4 ∧ x4≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow257 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0 ∨ (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (7≤x2 ∧ x2≤10) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow258 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤1 ∨ (5≤x3 ∧ x3≤6) ∨ (10≤x3 ∧ x3≤11) ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=0 ∨ (2≤x0 ∧ x0≤3) ∨ x0=5 ∨ (7≤x0 ∧ x0≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow259 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤1 ∨ (5≤x2 ∧ x2≤6) ∨ (10≤x2 ∧ x2≤11) ∨ (15≤x2 ∧ x2≤16))
    (_h3 : x3=1)
    (_h4 : x4=10)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤1 ∨ (10≤x2 ∧ x2≤11) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow260 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤1 ∨ (10≤x0 ∧ x0≤11))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤4) ∨ (7≤x4 ∧ x4≤9) ∨ (12≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤4) ∨ (7≤x4 ∧ x4≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow261 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=10)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x3 ∧ x3≤2) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow262 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1=0)
    (_h2 : (1≤x2 ∧ x2≤2))
    (_h3 : x3=0)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=2 := by
  omega

private theorem narrow263 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=2)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤12))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x2 ∧ x2≤9) ∨ (16≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow264 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0 ∨ (2≤x0 ∧ x0≤3) ∨ x0=5 ∨ (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤1 ∨ (10≤x3 ∧ x3≤11))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=0 ∨ x0=5 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow265 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=10)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=2)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow266 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0 ∨ (7≤x0 ∧ x0≤10) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=0 ∨ x4=5)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x0=0 ∨ (9≤x0 ∧ x0≤10) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow267 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0 ∨ (7≤x0 ∧ x0≤10) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=0 ∨ x4=5)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (3≤x2 ∧ x2≤5) ∨ (9≤x2 ∧ x2≤10) ∨ (13≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow268 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow269 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow270 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤1 ∨ (10≤x0 ∧ x0≤11))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x2 ∧ x2≤9) ∨ (16≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow271 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=1)
    (_h3 : (6≤x3 ∧ x3≤9) ∨ (16≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : False := by
  omega

private theorem narrow272 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤1 ∨ (5≤x2 ∧ x2≤6) ∨ (10≤x2 ∧ x2≤11) ∨ (15≤x2 ∧ x2≤16))
    (_h3 : x3=1)
    (_h4 : x4=15)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤6) ∨ (15≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow273 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6) ∨ (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤4) ∨ (7≤x4 ∧ x4≤9) ∨ (12≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x4 ∧ x4≤9) ∨ (12≤x4 ∧ x4≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow274 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (1≤x3 ∧ x3≤2) ∨ (11≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (11≤x3 ∧ x3≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow275 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1=1)
    (_h2 : (11≤x2 ∧ x2≤12))
    (_h3 : x3=0)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=11 := by
  omega

private theorem narrow276 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤12))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x2 ∧ x2≤8) ∨ (16≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow277 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤12))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ x4=11 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow278 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (6≤x0 ∧ x0≤8) ∨ (16≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow279 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤5) ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x3 ∧ x3≤3) ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow280 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤3) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : (9≤x4 ∧ x4≤12) ∨ (14≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (9≤x4 ∧ x4≤10) ∨ (14≤x4 ∧ x4≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow281 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤10) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤5 ∨ (10≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤2 ∨ (10≤x3 ∧ x3≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow282 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤2 ∨ (10≤x2 ∧ x2≤12))
    (_h3 : x3=0)
    (_h4 : (4≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤7) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow283 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤2 ∨ (10≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤15)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤12 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow284 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤7))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (8≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (8≤x3 ∧ x3≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow285 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤15))
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤14) ∨ (16≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow286 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0 ∨ (2≤x0 ∧ x0≤3) ∨ x0=5 ∨ (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (5≤x3 ∧ x3≤6) ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x0 ∧ x0≤3) ∨ (7≤x0 ∧ x0≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow287 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=15)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=11)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow288 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤9) ∨ (12≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (6≤x3 ∧ x3≤8) ∨ (16≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (7≤x0 ∧ x0≤8) ∨ (12≤x0 ∧ x0≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow289 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0 ∨ (7≤x0 ∧ x0≤10) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (5≤x2 ∧ x2≤13) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow290 (x0 x1 x2 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8) ∨ (12≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (7≤x0 ∧ x0≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow291 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6) ∨ (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (9≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow292 (x0 x1 x2 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow293 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (6≤x3 ∧ x3≤8) ∨ (16≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (16≤x3 ∧ x3≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow294 (x0 x1 x2 : Nat)
    (_h0 : (16≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow295 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=1)
    (_h2 : (16≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=16 ∨ x2=18 := by
  omega

private theorem narrow296 (x0 x1 x2 : Nat)
    (_h0 : x0=16 ∨ x0=18)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow297 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=16 ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow298 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=1)
    (_h3 : x3=16)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=7 := by
  omega

private theorem narrow299 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=1)
    (_h2 : x2=16)
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 := by
  omega

private theorem narrow300 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=16)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : (6≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x4 ∧ x4≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow301 (x0 x1 x2 : Nat)
    (_h0 : (6≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow302 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤3) ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : False := by
  omega

private theorem narrow303 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=1)
    (_h3 : x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=8 := by
  omega

private theorem narrow304 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=1)
    (_h2 : x2=18)
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=11 := by
  omega

private theorem narrow305 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : (6≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow306 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤3) ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x3 ∧ x3≤3) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow307 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤3))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow308 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=0)
    (_h2 : (2≤x2 ∧ x2≤3))
    (_h3 : x3=1)
    (_h4 : (9≤x4 ∧ x4≤10) ∨ (14≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=3 := by
  omega

private theorem narrow309 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=0)
    (_h2 : (2≤x2 ∧ x2≤3))
    (_h3 : x3=1)
    (_h4 : (9≤x4 ∧ x4≤10) ∨ (14≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 := by
  omega

private theorem narrow310 (x0 x1 x2 : Nat)
    (_h0 : x0=3)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow311 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (2≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x4 ∧ x4≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow312 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=1)
    (_h3 : x3≤2 ∨ (10≤x3 ∧ x3≤12))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=0 := by
  omega

private theorem narrow313 (x0 x1 x2 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow314 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow315 (x0 x1 x2 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow316 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : x3=0)
    (_h4 : (4≤x4 ∧ x4≤7))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=4 := by
  omega

private theorem narrow317 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4≤12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤10 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow318 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (8≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (8≤x3 ∧ x3≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow319 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤9))
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤14) ∨ (16≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (16≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow320 (x0 x1 x2 : Nat)
    (_h0 : (8≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow321 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6) ∨ (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (9≤x2 ∧ x2≤13))
    (_h3 : x3≤1)
    (_h4 : x4=8)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (10≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow322 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=3)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow323 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤13))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow324 (x0 x1 x2 : Nat)
    (_h0 : (8≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow325 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤9) ∨ (15≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (12≤x0 ∧ x0≤14) ∨ (17≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow326 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ (12≤x4 ∧ x4≤14) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (2≤x2 ∧ x2≤5) ∨ (7≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤15) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow327 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ (12≤x0 ∧ x0≤14) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow328 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow329 (x0 x1 x2 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow330 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2=8)
    (_h3 : x3=0)
    (_h4 : (16≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=16 := by
  omega

private theorem narrow331 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤17) := by
  omega

private theorem narrow332 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤4 ∨ x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow333 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4≤4 ∨ x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤4 ∨ (8≤x2 ∧ x2≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow334 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤4 ∨ (8≤x3 ∧ x3≤9))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x0 ∧ x0≤11) ∨ x0=13 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow335 (x0 x1 x2 : Nat)
    (_h0 : x0=0 ∨ (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0=0 ∨ x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow336 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=0)
    (_h2 : x2=0 ∨ x2=9)
    (_h3 : x3=1)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 := by
  omega

private theorem narrow337 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (7≤x2 ∧ x2≤10) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x2 ∧ x2≤9) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow338 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (8≤x0 ∧ x0≤9) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (5≤x2 ∧ x2≤13) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow339 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤4 ∨ (8≤x2 ∧ x2≤9))
    (_h3 : x3=0)
    (_h4 : x4≤4 ∨ x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤4 ∨ x2=9 := by
  omega

private theorem narrow340 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤11) ∨ x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤4 ∨ x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x0 ∧ x0≤11) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow341 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤11))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤8) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow342 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (12≤x0 ∧ x0≤14) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤8) ∨ (15≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (12≤x0 ∧ x0≤13) ∨ (17≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow343 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤8) ∨ (15≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow344 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (2≤x2 ∧ x2≤5) ∨ (7≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤15) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (12≤x4 ∧ x4≤13) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤8) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow345 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤4 ∨ x0=9)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : x3≤9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤4 := by
  omega

private theorem narrow346 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤4 ∨ x0=9)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : x3≤9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=0 ∨ x3=2 ∨ x3=4 ∨ x3=6 ∨ x3=8 := by
  omega

private theorem narrow347 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2=0 ∨ x2=2 ∨ x2=4 ∨ x2=6 ∨ x2=8)
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=8 ∨ x4=10 ∨ x4=12 ∨ x4=14 ∨ x4=16 := by
  omega

private theorem narrow348 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤4 ∨ x2=9)
    (_h3 : x3=0)
    (_h4 : x4≤4)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤4 := by
  omega

private theorem narrow349 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0 ∨ x0=2 ∨ x0=4 ∨ x0=6 ∨ x0=8)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤17 := by
  omega

private theorem narrow350 (x0 x1 x2 : Nat)
    (_h0 : (8≤x0 ∧ x0≤9) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (8≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow351 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (8≤x2 ∧ x2≤9))
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  omega

private theorem narrow352 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow353 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤3) ∨ (7≤x2 ∧ x2≤8) ∨ (12≤x2 ∧ x2≤13) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow354 (x0 x1 x2 : Nat)
    (_h0 : (8≤x0 ∧ x0≤9) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 ∨ x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow355 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=1)
    (_h2 : x2=9 ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=18 := by
  omega

private theorem narrow356 (x0 x1 x2 : Nat)
    (_h0 : x0=18)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow357 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow358 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow359 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=8 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow360 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (5≤x3 ∧ x3≤6) ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow361 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (5≤x3 ∧ x3≤6) ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=16 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow362 (x0 x1 x2 : Nat)
    (_h0 : x0=16)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow363 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1=1)
    (_h2 : x2=16)
    (_h3 : x3=1)
    (_h4 : x4=15)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : False := by
  omega

private theorem narrow364 (x0 x1 x2 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow365 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0 ∨ x0=2 ∨ x0=4 ∨ x0=6 ∨ x0=8)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤18) := by
  omega

private theorem narrow366 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (4≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow367 (x0 x1 x2 : Nat)
    (_h0 : x0≤4 ∨ x0=9)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0≤4 := by
  omega

private theorem narrow368 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤4)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3≤9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=1 ∨ x3=3 ∨ x3=5 ∨ x3=7 ∨ x3=9 := by
  omega

private theorem narrow369 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2=1 ∨ x2=3 ∨ x2=5 ∨ x2=7 ∨ x2=9)
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ x4=11 ∨ x4=13 ∨ x4=15 ∨ x4=17 := by
  omega

private theorem narrow370 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow371 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (9≤x4 ∧ x4≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow372 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤9) ∨ (14≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14) ∨ (16≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow373 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤9 ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow374 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=1 ∨ x0=3 ∨ x0=5 ∨ x0=7 ∨ x0=9)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤18) := by
  omega

private theorem narrow375 (x0 x1 x2 : Nat)
    (_h0 : x0=1 ∨ x0=3 ∨ x0=5 ∨ x0=7 ∨ x0=9)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0=1 ∨ x0=3 ∨ x0=5 ∨ x0=7 := by
  omega

private theorem narrow376 (x0 x1 x2 : Nat)
    (_h0 : x0≤9 ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 ∨ x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow377 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2=1 ∨ x2=3 ∨ x2=5 ∨ x2=7)
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ x4=11 ∨ x4=13 ∨ x4=15 ∨ x4=17)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ x4=11 ∨ x4=13 ∨ x4=15 := by
  omega

private theorem narrow378 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=1 ∨ x0=3 ∨ x0=5 ∨ x0=7)
    (_h1 : x1=1)
    (_h2 : x2=9 ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (10≤x4 ∧ x4≤17) := by
  omega

private theorem narrow379 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤4)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=1 ∨ x3=3 ∨ x3=5 ∨ x3=7)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤3 := by
  omega

private theorem narrow380 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=9 ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ x0=14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow381 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤4)
    (_h3 : x3=0)
    (_h4 : x4≤3)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 := by
  omega

private theorem narrow382 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤3)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow383 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤3)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow384 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=9 ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=9 := by
  omega

private theorem narrow385 (x0 x1 x2 x3 : Nat)
    (_h0 : (6≤x0 ∧ x0≤9) ∨ (11≤x0 ∧ x0≤14) ∨ (16≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤9) ∨ (15≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (7≤x0 ∧ x0≤9) ∨ (12≤x0 ∧ x0≤14) ∨ (17≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow386 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=1 ∨ x0=3 ∨ x0=5 ∨ x0=7)
    (_h1 : x1=1)
    (_h2 : x2=9)
    (_h3 : x3=0)
    (_h4 : (10≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=11 ∨ x4=13 ∨ x4=15 ∨ x4=17 := by
  omega

private theorem narrow387 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤9 := by
  omega

private theorem narrow388 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (14≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow389 (x0 x1 x2 : Nat)
    (_h0 : x0≤4 ∨ (8≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow390 (x0 x1 x2 : Nat)
    (_h0 : x0≤4 ∨ (8≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow391 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=1)
    (_h2 : x2=9)
    (_h3 : x3=0)
    (_h4 : x4≤4 ∨ x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : False := by
  omega

private theorem narrow392 (x0 x1 x2 : Nat)
    (_h0 : x0=0 ∨ (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤10) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow393 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤10))
    (_h3 : x3=1)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  omega

private theorem narrow394 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (7≤x2 ∧ x2≤10) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x2 ∧ x2≤9) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow395 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=9 ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=18 := by
  omega

private theorem narrow396 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow397 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (9≤x2 ∧ x2≤10) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow398 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤3 ∨ (6≤x2 ∧ x2≤13) ∨ (16≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : (2≤x4 ∧ x4≤3) ∨ (7≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=8 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow399 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1=0)
    (_h2 : x2=0 ∨ (9≤x2 ∧ x2≤10))
    (_h3 : x3=1)
    (_h4 : x4=8)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  omega

private theorem narrow400 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (9≤x4 ∧ x4≤18) := by
  omega

private theorem narrow401 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : (4≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow402 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤9))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (11≤x0 ∧ x0≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow403 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (3≤x2 ∧ x2≤9))
    (_h3 : x3=0)
    (_h4 : (4≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤9) := by
  omega

private theorem narrow404 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (5≤x0 ∧ x0≤9) := by
  omega

private theorem narrow405 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=10 ∨ x3=12 ∨ x3=14 ∨ x3=16 ∨ x3=18 := by
  omega

private theorem narrow406 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=10 ∨ x2=12 ∨ x2=14 ∨ x2=16 ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ x4=11 ∨ x4=13 ∨ x4=15 ∨ x4=17 := by
  omega

private theorem narrow407 (x0 x1 x2 : Nat)
    (_h0 : x0=10 ∨ x0=12 ∨ x0=14 ∨ x0=16 ∨ x0=18)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow408 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (4≤x2 ∧ x2≤9))
    (_h3 : x3=0)
    (_h4 : (5≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤9) := by
  omega

private theorem narrow409 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤9))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (12≤x0 ∧ x0≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow410 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (12≤x4 ∧ x4≤13))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤6) ∨ (8≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤16) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow411 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=10 ∨ x0=12 ∨ x0=14 ∨ x0=16 ∨ x0=18)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤17 := by
  omega

private theorem narrow412 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤4 ∨ x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤4 ∨ (9≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow413 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤4 ∨ (9≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤1 ∨ (4≤x0 ∧ x0≤6) ∨ (9≤x0 ∧ x0≤11) ∨ (14≤x0 ∧ x0≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow414 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=10 ∨ x0=12 ∨ x0=14 ∨ x0=16 ∨ x0=18)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤18) := by
  omega

private theorem narrow415 (x0 x1 x2 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow416 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (4≤x0 ∧ x0≤8) := by
  omega

private theorem narrow417 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=9 ∨ x3=11 ∨ x3=13 ∨ x3=15 ∨ x3=17 := by
  omega

private theorem narrow418 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=9 ∨ x2=11 ∨ x2=13 ∨ x2=15 ∨ x2=17)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=10 ∨ x4=12 ∨ x4=14 ∨ x4=16 ∨ x4=18 := by
  omega

private theorem narrow419 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (4≤x2 ∧ x2≤9))
    (_h3 : x3=0)
    (_h4 : (4≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤8) := by
  omega

private theorem narrow420 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤8))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (11≤x0 ∧ x0≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow421 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (11≤x4 ∧ x4≤13))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x2 ∧ x2≤9) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow422 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (12≤x0 ∧ x0≤14) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (7≤x3 ∧ x3≤9) ∨ (17≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (13≤x0 ∧ x0≤14) ∨ x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow423 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (2≤x2 ∧ x2≤5) ∨ (7≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤15) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ (13≤x4 ∧ x4≤14) ∨ x4=18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (3≤x2 ∧ x2≤5) ∨ (8≤x2 ∧ x2≤10) ∨ (13≤x2 ∧ x2≤15) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow424 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17)
    (_h1 : x1=0)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17 := by
  omega

private theorem narrow425 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=11 ∨ x2=13 ∨ x2=15 ∨ x2=17)
    (_h3 : x3=0)
    (_h4 : x4=10 ∨ x4=12 ∨ x4=14 ∨ x4=16 ∨ x4=18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=10 ∨ x4=12 ∨ x4=14 ∨ x4=16 := by
  omega

private theorem narrow426 (x0 x1 x2 : Nat)
    (_h0 : x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow427 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤16) := by
  omega

private theorem narrow428 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=11 ∨ x3=13 ∨ x3=15 ∨ x3=17)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (5≤x0 ∧ x0≤8) := by
  omega

private theorem narrow429 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x0 ∧ x0≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow430 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (4≤x2 ∧ x2≤8))
    (_h3 : x3=0)
    (_h4 : (5≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤8) := by
  omega

private theorem narrow431 (x0 x1 x2 x3 : Nat)
    (_h0 : (11≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤8))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (12≤x0 ∧ x0≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow432 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (7≤x2 ∧ x2≤9) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (12≤x4 ∧ x4≤13))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x2 ∧ x2≤9) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow433 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤8))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (5≤x3 ∧ x3≤6) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow434 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (5≤x2 ∧ x2≤6))
    (_h3 : x3=0)
    (_h4 : (5≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x4 ∧ x4≤6) := by
  omega

private theorem narrow435 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow436 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=11 ∨ x3=13 ∨ x3=15 ∨ x3=17)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=11 ∨ x3=13 := by
  omega

private theorem narrow437 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=11 ∨ x2=13)
    (_h3 : x3=0)
    (_h4 : x4=10 ∨ x4=12 ∨ x4=14 ∨ x4=16)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=10 ∨ x4=12 := by
  omega

private theorem narrow438 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11 ∨ x0=13)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : (1≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤12) := by
  omega

private theorem narrow439 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=11)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=5 := by
  omega

private theorem narrow440 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=11)
    (_h3 : x3=0)
    (_h4 : x4=10 ∨ x4=12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=10 := by
  omega

private theorem narrow441 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : (1≤x4 ∧ x4≤12))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤10) := by
  omega

private theorem narrow442 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (5≤x2 ∧ x2≤6))
    (_h3 : x3=0)
    (_h4 : x4=5)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=5 := by
  omega

private theorem narrow443 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=5)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow444 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤9) ∨ (13≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow445 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤9) ∨ (13≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (1≤x0 ∧ x0≤4) ∨ (6≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow446 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=13)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=6 := by
  omega

private theorem narrow447 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=13)
    (_h3 : x3=0)
    (_h4 : x4=10 ∨ x4=12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=12 := by
  omega

private theorem narrow448 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=13)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : (1≤x4 ∧ x4≤12))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x4 ∧ x4≤12) := by
  omega

private theorem narrow449 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (5≤x2 ∧ x2≤6))
    (_h3 : x3=0)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=6 := by
  omega

private theorem narrow450 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=6)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow451 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=6)
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤8) ∨ (12≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow452 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (2≤x3 ∧ x3≤8) ∨ (12≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (10≤x0 ∧ x0≤13) ∨ (15≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow453 (x0 x1 x2 : Nat)
    (_h0 : (10≤x0 ∧ x0≤13) ∨ (15≤x0 ∧ x0≤18))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow454 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤9) ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4=13)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow455 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤9) ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4=13)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow456 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤8))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (7≤x3 ∧ x3≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow457 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (7≤x2 ∧ x2≤8))
    (_h3 : x3=0)
    (_h4 : (5≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x4 ∧ x4≤8) := by
  omega

private theorem narrow458 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤7 ∨ (10≤x2 ∧ x2≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow459 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤7 ∨ (10≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤17 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow460 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=11 ∨ x3=13 ∨ x3=15 ∨ x3=17)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=15 ∨ x3=17 := by
  omega

private theorem narrow461 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=15 ∨ x2=17)
    (_h3 : x3=0)
    (_h4 : x4=10 ∨ x4=12 ∨ x4=14 ∨ x4=16)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=14 ∨ x4=16 := by
  omega

private theorem narrow462 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15 ∨ x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : (1≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x4 ∧ x4≤16) := by
  omega

private theorem narrow463 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (13≤x0 ∧ x0≤14) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ x0=14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow464 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (13≤x0 ∧ x0≤14) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow465 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (3≤x2 ∧ x2≤5) ∨ (8≤x2 ∧ x2≤10) ∨ (13≤x2 ∧ x2≤15) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (4≤x2 ∧ x2≤5) ∨ (9≤x2 ∧ x2≤10) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow466 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ x0=14)
    (_h1 : x1=0)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=14 := by
  omega

private theorem narrow467 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (4≤x2 ∧ x2≤5) ∨ (9≤x2 ∧ x2≤10) ∨ (14≤x2 ∧ x2≤15))
    (_h3 : x3=1)
    (_h4 : x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤5) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow468 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=15)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=7 := by
  omega

private theorem narrow469 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=15)
    (_h3 : x3=0)
    (_h4 : x4=14 ∨ x4=16)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=14 := by
  omega

private theorem narrow470 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : (5≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x4 ∧ x4≤14) := by
  omega

private theorem narrow471 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (7≤x2 ∧ x2≤8))
    (_h3 : x3=0)
    (_h4 : x4=7)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=7 := by
  omega

private theorem narrow472 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=7)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow473 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=7)
    (_h1 : x1≤1)
    (_h2 : x2≤7 ∨ (10≤x2 ∧ x2≤17))
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x2 ∧ x2≤7) ∨ (11≤x2 ∧ x2≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow474 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (1≤x3 ∧ x3≤7) ∨ (11≤x3 ∧ x3≤17))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤3 ∨ (5≤x0 ∧ x0≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow475 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (1≤x0 ∧ x0≤7) ∨ (11≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤17)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow476 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤3 ∨ (5≤x4 ∧ x4≤8))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (5≤x2 ∧ x2≤8) ∨ (10≤x2 ∧ x2≤13) ∨ (15≤x2 ∧ x2≤18) := by
  omega

private theorem narrow477 (x0 x1 x2 : Nat)
    (_h0 : x0≤3 ∨ (5≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow478 (x0 x1 x2 x3 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=17)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=8 := by
  omega

private theorem narrow479 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=17)
    (_h3 : x3=0)
    (_h4 : x4=14 ∨ x4=16)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=16 := by
  omega

private theorem narrow480 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : (5≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x4 ∧ x4≤16) := by
  omega

private theorem narrow481 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (7≤x2 ∧ x2≤8))
    (_h3 : x3=0)
    (_h4 : x4=8)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 := by
  omega

private theorem narrow482 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow483 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2≤7 ∨ (10≤x2 ∧ x2≤17))
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤6 ∨ (10≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow484 (x0 x1 x2 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow485 (x0 x1 x2 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow486 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=1)
    (_h3 : x3≤6 ∨ (10≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=0 := by
  omega

private theorem narrow487 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : False := by
  omega

private theorem narrow488 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9 ∨ x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤17 := by
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split3 with h3 | h3 <;> omega

private theorem narrow489 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0=9 := by
  omega

private theorem narrow490 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4≤17)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤9 := by
  omega

private theorem narrow491 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤8))
    (_h1 : x1=1)
    (_h2 : x2=0)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=4 := by
  omega

private theorem narrow492 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2=9)
    (_h3 : x3=0)
    (_h4 : x4=10 ∨ x4=12 ∨ x4=14 ∨ x4=16 ∨ x4=18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=18 := by
  omega

private theorem narrow493 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (4≤x2 ∧ x2≤8))
    (_h3 : x3=0)
    (_h4 : x4=4)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=4 := by
  omega

private theorem narrow494 (x0 x1 x2 x3 : Nat)
    (_h0 : (11≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=11 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow495 (x0 x1 x2 x3 : Nat)
    (_h0 : (11≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow496 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤5) ∨ x2=9 ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow497 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ x4=14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow498 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (7≤x2 ∧ x2≤9) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x2 ∧ x2≤8) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow499 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ x3=9 ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (11≤x0 ∧ x0≤12) ∨ x0=14 ∨ (16≤x0 ∧ x0≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow500 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=14)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=9 ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow501 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (13≤x0 ∧ x0≤14) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (7≤x3 ∧ x3≤8) ∨ (17≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=13 ∨ x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow502 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12) ∨ x0=14 ∨ (16≤x0 ∧ x0≤17))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow503 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=9 ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤9) := by
  omega

private theorem narrow504 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (3≤x2 ∧ x2≤5) ∨ (8≤x2 ∧ x2≤10) ∨ (13≤x2 ∧ x2≤15) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : x4=13 ∨ x4=18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤4) ∨ x2=8 ∨ (13≤x2 ∧ x2≤14) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow505 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=14)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow506 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=9)
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 := by
  omega

private theorem narrow507 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤9 := by
  omega

private theorem narrow508 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (14≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split2 with h2 | h2 <;> omega

private theorem narrow509 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ x0=9 ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (2≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow510 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤5) ∨ x2=9 ∨ (14≤x2 ∧ x2≤15))
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤5) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow511 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (2≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤5) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤15) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow512 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (2≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤18))
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ (14≤x4 ∧ x4≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow513 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x3 ∧ x3≤11) ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow514 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤11) ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤1 ∨ (8≤x4 ∧ x4≤9) := by
  omega

private theorem narrow515 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12) ∨ x0=14 ∨ (16≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (11≤x0 ∧ x0≤12) ∨ (16≤x0 ∧ x0≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow516 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (11≤x4 ∧ x4≤12) ∨ (16≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x2 ∧ x2≤9) ∨ (11≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow517 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : (3≤x2 ∧ x2≤4) ∨ x2=8 ∨ (13≤x2 ∧ x2≤14) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : x4=13)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤4) ∨ (13≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow518 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (7≤x3 ∧ x3≤8) ∨ (17≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (7≤x3 ∧ x3≤8) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow519 (x0 x1 x2 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow520 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1=0)
    (_h2 : (7≤x2 ∧ x2≤8))
    (_h3 : x3=0)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 := by
  omega

private theorem narrow521 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : (1≤x2 ∧ x2≤9) ∨ (11≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : (11≤x4 ∧ x4≤12) ∨ (16≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow522 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : (3≤x2 ∧ x2≤4) ∨ x2=8 ∨ (13≤x2 ∧ x2≤14) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : x4=18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow523 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : (3≤x2 ∧ x2≤4) ∨ x2=8 ∨ (13≤x2 ∧ x2≤14) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : x4=18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow524 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (7≤x3 ∧ x3≤8) ∨ (17≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (17≤x3 ∧ x3≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow525 (x0 x1 x2 : Nat)
    (_h0 : (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow526 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1=1)
    (_h2 : (17≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=17 := by
  omega

private theorem narrow527 (x0 x1 x2 : Nat)
    (_h0 : x0=17)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow528 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=17)
    (_h1 : x1≤1)
    (_h2 : (1≤x2 ∧ x2≤9) ∨ (11≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (11≤x4 ∧ x4≤12) ∨ (16≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤8) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow529 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=17)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow530 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤5) ∨ x2=9 ∨ (14≤x2 ∧ x2≤15))
    (_h3 : x3=0)
    (_h4 : x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow531 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤5) ∨ x2=9 ∨ (14≤x2 ∧ x2≤15))
    (_h3 : x3=0)
    (_h4 : x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow532 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2=0 ∨ (2≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (5≤x2 ∧ x2≤10) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow533 (x0 x1 x2 : Nat)
    (_h0 : x0=14)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow534 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ (14≤x0 ∧ x0≤18))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow535 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12) ∨ x0=14 ∨ (16≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ x0=14 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow536 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12) ∨ x0=14 ∨ (16≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow537 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=0 ∨ (5≤x2 ∧ x2≤10) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  omega

private theorem narrow538 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=0 ∨ (5≤x2 ∧ x2≤10) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 := by
  omega

private theorem narrow539 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4=9 ∨ x4=14)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤2 ∨ (4≤x2 ∧ x2≤7) ∨ (9≤x2 ∧ x2≤12) ∨ (14≤x2 ∧ x2≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow540 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=1)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : False := by
  omega

private theorem narrow541 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=14)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow542 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=14)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow543 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=18)
    (_h3 : x3=0)
    (_h4 : (8≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=8 := by
  omega

private theorem narrow544 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow545 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=0)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : False := by
  omega

private theorem narrow546 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17)
    (_h1 : x1=0)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17 := by
  omega

private theorem narrow547 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11 ∨ x0=13 ∨ x0=15 ∨ x0=17)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4≤17)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤17) := by
  omega

private theorem narrow548 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow549 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ (14≤x4 ∧ x4≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow550 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (14≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x3 ∧ x3≤13) ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow551 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11 ∨ x0=13)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤13) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤8) ∨ x4=11 ∨ x4=13 := by
  omega

private theorem narrow552 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (2≤x3 ∧ x3≤4) ∨ (7≤x3 ∧ x3≤9) ∨ (12≤x3 ∧ x3≤14) ∨ (17≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0≤1 ∨ (3≤x0 ∧ x0≤6) ∨ (8≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤16) ∨ x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow553 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤13) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤8) ∨ x4=11 ∨ x4=13)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤6) ∨ x4=11 := by
  omega

private theorem narrow554 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤4) ∨ (8≤x2 ∧ x2≤9) ∨ (13≤x2 ∧ x2≤14) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow555 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ (14≤x4 ∧ x4≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow556 (x0 x1 x2 : Nat)
    (_h0 : x0≤1 ∨ (3≤x0 ∧ x0≤6) ∨ (8≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤16) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0≤1 ∨ (3≤x0 ∧ x0≤6) ∨ (8≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow557 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤1 ∨ (3≤x0 ∧ x0≤6) ∨ (8≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤4) ∨ (8≤x3 ∧ x3≤9) ∨ (13≤x3 ∧ x3≤14) ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=1 ∨ (3≤x0 ∧ x0≤4) ∨ x0=6 ∨ (8≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow558 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤13) ∨ x3=18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x3 ∧ x3≤11) ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow559 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤11) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤6) ∨ x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x4 ∧ x4≤4) ∨ x4=11 := by
  omega

private theorem narrow560 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=13)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤13) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤8) ∨ x4=11 ∨ x4=13)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤8) ∨ x4=13 := by
  omega

private theorem narrow561 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=6)
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤4) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤14) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤16))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤3) ∨ (7≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤13) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow562 (x0 x1 x2 : Nat)
    (_h0 : x0≤1 ∨ (3≤x0 ∧ x0≤6) ∨ (8≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤16) ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤16) ∨ x0=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow563 (x0 x1 x2 : Nat)
    (_h0 : (9≤x0 ∧ x0≤11) ∨ (13≤x0 ∧ x0≤16) ∨ x0=18)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow564 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤2 ∨ (5≤x2 ∧ x2≤12) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow565 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15 ∨ x0=17)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (2≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x4 ∧ x4≤17) := by
  omega

private theorem narrow566 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤2 ∨ (5≤x3 ∧ x3≤12) ∨ (15≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=0 ∨ (2≤x0 ∧ x0≤5) ∨ (7≤x0 ∧ x0≤10) ∨ (12≤x0 ∧ x0≤15) ∨ (17≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow567 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=0 ∨ (2≤x4 ∧ x4≤5) ∨ (7≤x4 ∧ x4≤10) ∨ (12≤x4 ∧ x4≤15) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 ∨ (2≤x2 ∧ x2≤5) ∨ (7≤x2 ∧ x2≤10) ∨ (12≤x2 ∧ x2≤15) ∨ (17≤x2 ∧ x2≤18) := by
  omega

private theorem narrow568 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=0 ∨ (2≤x4 ∧ x4≤5) ∨ (7≤x4 ∧ x4≤10) ∨ (12≤x4 ∧ x4≤15) ∨ (17≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=0 ∨ (2≤x4 ∧ x4≤5) ∨ (7≤x4 ∧ x4≤9) := by
  omega

private theorem narrow569 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (6≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x4 ∧ x4≤15) := by
  omega

private theorem narrow570 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=7)
    (_h1 : x1≤1)
    (_h2 : x2≤2 ∨ (5≤x2 ∧ x2≤12) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x2 ∧ x2≤2) ∨ (6≤x2 ∧ x2≤9) ∨ (11≤x2 ∧ x2≤12) ∨ (16≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow571 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=7)
    (_h1 : x1≤1)
    (_h2 : x2≤2 ∨ (5≤x2 ∧ x2≤12) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ (14≤x4 ∧ x4≤17) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow572 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (14≤x0 ∧ x0≤17))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (9≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (9≤x3 ∧ x3≤15) ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow573 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=15)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤15) ∨ x2=18)
    (_h3 : x3=1)
    (_h4 : (6≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (6≤x4 ∧ x4≤12) ∨ x4=15 := by
  omega

private theorem narrow574 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=17)
    (_h1 : x1=1)
    (_h2 : (9≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (6≤x4 ∧ x4≤17))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤17) := by
  omega

private theorem narrow575 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2≤2 ∨ (5≤x2 ∧ x2≤12) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤1 ∨ (5≤x2 ∧ x2≤11) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow576 (x0 x1 x2 : Nat)
    (_h0 : x0=0 ∨ (2≤x0 ∧ x0≤5) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow577 (x0 x1 x2 : Nat)
    (_h0 : x0=0 ∨ (2≤x0 ∧ x0≤5) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow578 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2=1)
    (_h3 : x3≤1 ∨ (5≤x3 ∧ x3≤11) ∨ (15≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3=0 := by
  omega

private theorem narrow579 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2=0)
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ (14≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : False := by
  omega

private theorem narrow580 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow581 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow582 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=1)
    (_h2 : x2=9)
    (_h3 : x3=0)
    (_h4 : (4≤x4 ∧ x4≤9))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : False := by
  omega

private theorem narrow583 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow584 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2=9)
    (_h3 : x3=0)
    (_h4 : (16≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (17≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow585 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤10))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x2 ∧ x2≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow586 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (8≤x3 ∧ x3≤9))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ x0=13 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow587 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2≤1 ∨ x2=9 ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤1 ∨ (8≤x4 ∧ x4≤10) ∨ (17≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow588 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤9) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9 ∨ x4=13)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤6) ∨ x2=9 ∨ (15≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow589 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (12≤x0 ∧ x0≤14) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤6) ∨ x3=9 ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ x0=12 ∨ x0=14 ∨ x0=17 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow590 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=13 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow591 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow592 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2=8)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤10))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : False := by
  omega

private theorem narrow593 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow594 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ x0=13)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=9)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow595 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=3)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤6) ∨ x2=9 ∨ (15≤x2 ∧ x2≤16))
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤6) ∨ (15≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

theorem stencil_excluded (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (observed : Values A) (inlets : Inlets L) : False := by
  rcases observed with ⟨_v0,_v1,_v2,_v3,_v4,_v5,_v6,_v7,_v8,_v9,_v10,_v11⟩
  rcases inlets with ⟨_l0,_l1,_l2,_l3,_l4,_l5,_l6,_l7,_l8,_l9,_l10⟩
  have terminal2 : A 11 2≤18 := by
    have he : A 11 2=(A 10 2+L 10 2)%10+(A 10 3+H 10 2)%10 := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hm := Nat.mod_lt (A 10 2+L 10 2) (show 0<10 by decide)
    have hn := Nat.mod_lt (A 10 3+H 10 2) (show 0<10 by decide)
    omega
  have terminal3 : A 11 3≤18 := by
    have he : A 11 3=(A 10 3+L 10 3)%10+(A 10 4+H 10 3)%10 := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hm := Nat.mod_lt (A 10 3+L 10 3) (show 0<10 by decide)
    have hn := Nat.mod_lt (A 10 4+H 10 3) (show 0<10 by decide)
    omega
  have terminal4 : A 11 4≤18 := by
    have he : A 11 4=(A 10 4+L 10 4)%10+(A 10 5+H 10 4)%10 := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hm := Nat.mod_lt (A 10 4+L 10 4) (show 0<10 by decide)
    have hn := Nat.mod_lt (A 10 5+H 10 4) (show 0<10 by decide)
    omega
  have terminal5 : A 11 5≤18 := by
    have he : A 11 5=(A 10 5+L 10 5)%10+(A 10 6+H 10 5)%10 := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hm := Nat.mod_lt (A 10 5+L 10 5) (show 0<10 by decide)
    have hn := Nat.mod_lt (A 10 6+H 10 5) (show 0<10 by decide)
    omega
  have terminal6 : A 11 6≤18 := by
    have he : A 11 6=(A 10 6+L 10 6)%10+(A 10 7+H 10 6)%10 := r.even 10 (by decide) (by decide) 6 (by decide) (by decide)
    have hm := Nat.mod_lt (A 10 6+L 10 6) (show 0<10 by decide)
    have hn := Nat.mod_lt (A 10 7+H 10 6) (show 0<10 by decide)
    omega
  have n0r0 : A 0 2≤9 :=
    narrow000 (A 0 2) (L 0 2) (L 0 1) ((r.bounds 0 (by decide) 2).1) ((r.bounds 0 (by decide) 2).2.1) (_l0) (r.low 0 (by decide) 1 (by decide) (by decide))
  have n0r1 : H 0 1=1 :=
    narrow001 (A 0 1) (H 0 0) (H 0 1) (_v0) ((r.bounds 0 (by decide) 0).2.2) ((r.bounds 0 (by decide) 1).2.2) (r.high 0 (by decide) 1 (by decide) (by decide))
  have n0r2 : A 0 2=0 :=
    narrow002 (A 0 1) (L 0 1) (A 0 2) (H 0 1) (A 1 1) (_v0) (_l0) (n0r0) (n0r1) (_v1) (r.even 0 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r3 : H 0 2=0 :=
    narrow003 (A 0 2) (H 0 1) (H 0 2) (n0r2) (n0r1) ((r.bounds 0 (by decide) 2).2.2) (r.high 0 (by decide) 2 (by decide) (by decide))
  have n0r4 : A 1 2≤10 :=
    narrow004 (A 0 2) (L 0 2) (A 0 3) (H 0 2) (A 1 2) (n0r2) ((r.bounds 0 (by decide) 2).2.1) ((r.bounds 0 (by decide) 3).1) (n0r3) ((r.bounds 1 (by decide) 2).1) (r.even 0 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r5 : (9≤A 1 2 ∧ A 1 2≤10) :=
    narrow005 (A 1 2) (L 1 2) (L 1 1) (n0r4) ((r.bounds 1 (by decide) 2).2.1) (_l1) (r.low 1 (by decide) 1 (by decide) (by decide))
  have n0r6 : H 1 1=0 :=
    narrow006 (A 1 1) (H 1 0) (H 1 1) (_v1) ((r.bounds 1 (by decide) 0).2.2) ((r.bounds 1 (by decide) 1).2.2) (r.high 1 (by decide) 1 (by decide) (by decide))
  have n0r7 : H 1 0=0 :=
    narrow007 (A 1 1) (L 1 1) (H 1 0) (A 2 1) (_v1) (_l1) ((r.bounds 1 (by decide) 0).2.2) (_v2) (r.odd 1 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r8 : A 2 2≤1 ∨ A 2 2=9 ∨ A 2 2=18 :=
    narrow008 (A 1 2) (L 1 2) (H 1 1) (A 2 2) (n0r5) ((r.bounds 1 (by decide) 2).2.1) (n0r6) ((r.bounds 2 (by decide) 2).1) (r.odd 1 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r9 : A 2 2≤1 ∨ A 2 2=9 :=
    narrow009 (A 2 2) (L 2 2) (L 2 1) (n0r8) ((r.bounds 2 (by decide) 2).2.1) (_l2) (r.low 2 (by decide) 1 (by decide) (by decide))
  have n0r10 : H 2 1=1 :=
    narrow001 (A 2 1) (H 2 0) (H 2 1) (_v2) ((r.bounds 2 (by decide) 0).2.2) ((r.bounds 2 (by decide) 1).2.2) (r.high 2 (by decide) 1 (by decide) (by decide))
  have n0r11 : A 2 2=0 :=
    narrow010 (A 2 1) (L 2 1) (A 2 2) (H 2 1) (A 3 1) (_v2) (_l2) (n0r9) (n0r10) (_v3) (r.even 2 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r12 : H 2 2=0 :=
    narrow003 (A 2 2) (H 2 1) (H 2 2) (n0r11) (n0r10) ((r.bounds 2 (by decide) 2).2.2) (r.high 2 (by decide) 2 (by decide) (by decide))
  have n0r13 : A 3 2≤10 :=
    narrow004 (A 2 2) (L 2 2) (A 2 3) (H 2 2) (A 3 2) (n0r11) ((r.bounds 2 (by decide) 2).2.1) ((r.bounds 2 (by decide) 3).1) (n0r12) ((r.bounds 3 (by decide) 2).1) (r.even 2 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r14 : A 3 2≤9 :=
    narrow011 (A 3 2) (L 3 2) (L 3 1) (n0r13) ((r.bounds 3 (by decide) 2).2.1) (_l3) (r.low 3 (by decide) 1 (by decide) (by decide))
  have n0r15 : H 3 1=0 :=
    narrow006 (A 3 1) (H 3 0) (H 3 1) (_v3) ((r.bounds 3 (by decide) 0).2.2) ((r.bounds 3 (by decide) 1).2.2) (r.high 3 (by decide) 1 (by decide) (by decide))
  have n0r16 : H 3 0=1 :=
    narrow012 (A 3 1) (L 3 1) (H 3 0) (A 4 1) (_v3) (_l3) ((r.bounds 3 (by decide) 0).2.2) (_v4) (r.odd 3 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r17 : H 3 2=0 :=
    narrow013 (A 3 2) (H 3 1) (H 3 2) (n0r14) (n0r15) ((r.bounds 3 (by decide) 2).2.2) (r.high 3 (by decide) 2 (by decide) (by decide))
  have n0r18 : A 4 2≤9 :=
    narrow000 (A 4 2) (L 4 2) (L 4 1) ((r.bounds 4 (by decide) 2).1) ((r.bounds 4 (by decide) 2).2.1) (_l4) (r.low 4 (by decide) 1 (by decide) (by decide))
  have n0r19 : H 4 1=1 :=
    narrow001 (A 4 1) (H 4 0) (H 4 1) (_v4) ((r.bounds 4 (by decide) 0).2.2) ((r.bounds 4 (by decide) 1).2.2) (r.high 4 (by decide) 1 (by decide) (by decide))
  have n0r20 : A 4 2=4 :=
    narrow014 (A 4 1) (L 4 1) (A 4 2) (H 4 1) (A 5 1) (_v4) (_l4) (n0r18) (n0r19) (_v5) (r.even 4 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r21 : H 4 2=0 :=
    narrow015 (A 4 2) (H 4 1) (H 4 2) (n0r20) (n0r19) ((r.bounds 4 (by decide) 2).2.2) (r.high 4 (by decide) 2 (by decide) (by decide))
  have n0r22 : (4≤A 5 2 ∧ A 5 2≤14) :=
    narrow016 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) ((r.bounds 4 (by decide) 2).2.1) ((r.bounds 4 (by decide) 3).1) (n0r21) ((r.bounds 5 (by decide) 2).1) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r23 : (4≤A 5 2 ∧ A 5 2≤9) :=
    narrow017 (A 5 2) (L 5 2) (L 5 1) (n0r22) ((r.bounds 5 (by decide) 2).2.1) (_l5) (r.low 5 (by decide) 1 (by decide) (by decide))
  have n0r24 : H 5 1=1 :=
    narrow018 (A 5 1) (H 5 0) (H 5 1) (_v5) ((r.bounds 5 (by decide) 0).2.2) ((r.bounds 5 (by decide) 1).2.2) (r.high 5 (by decide) 1 (by decide) (by decide))
  have n0r25 : H 5 0=1 :=
    narrow019 (A 5 1) (L 5 1) (H 5 0) (A 6 1) (_v5) (_l5) ((r.bounds 5 (by decide) 0).2.2) (_v6) (r.odd 5 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r26 : A 6 2=0 ∨ (9≤A 6 2 ∧ A 6 2≤18) :=
    narrow020 (A 5 2) (L 5 2) (H 5 1) (A 6 2) (n0r23) ((r.bounds 5 (by decide) 2).2.1) (n0r24) ((r.bounds 6 (by decide) 2).1) (r.odd 5 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r27 : (9≤A 6 2 ∧ A 6 2≤18) :=
    narrow021 (A 6 2) (L 6 2) (L 6 1) (n0r26) ((r.bounds 6 (by decide) 2).2.1) (_l6) (r.low 6 (by decide) 1 (by decide) (by decide))
  have n0r28 : H 6 1=0 :=
    narrow022 (A 6 1) (H 6 0) (H 6 1) (_v6) ((r.bounds 6 (by decide) 0).2.2) ((r.bounds 6 (by decide) 1).2.2) (r.high 6 (by decide) 1 (by decide) (by decide))
  have n0r29 : A 6 2=13 :=
    narrow023 (A 6 1) (L 6 1) (A 6 2) (H 6 1) (A 7 1) (_v6) (_l6) (n0r27) (n0r28) (_v7) (r.even 6 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r30 : H 6 2=1 :=
    narrow024 (A 6 2) (H 6 1) (H 6 2) (n0r29) (n0r28) ((r.bounds 6 (by decide) 2).2.2) (r.high 6 (by decide) 2 (by decide) (by decide))
  have n0r31 : (3≤A 7 2 ∧ A 7 2≤13) :=
    narrow025 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) ((r.bounds 6 (by decide) 2).2.1) ((r.bounds 6 (by decide) 3).1) (n0r30) ((r.bounds 7 (by decide) 2).1) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r32 : (9≤A 7 2 ∧ A 7 2≤13) :=
    narrow026 (A 7 2) (L 7 2) (L 7 1) (n0r31) ((r.bounds 7 (by decide) 2).2.1) (_l7) (r.low 7 (by decide) 1 (by decide) (by decide))
  have n0r33 : H 7 0=1 :=
    narrow027 (A 7 1) (L 7 1) (H 7 0) (A 8 1) (_v7) (_l7) ((r.bounds 7 (by decide) 0).2.2) (_v8) (r.odd 7 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r34 : A 8 2≤9 ∨ A 8 2=18 :=
    narrow028 (A 7 2) (L 7 2) (H 7 1) (A 8 2) (n0r32) ((r.bounds 7 (by decide) 2).2.1) ((r.bounds 7 (by decide) 1).2.2) ((r.bounds 8 (by decide) 2).1) (r.odd 7 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r35 : A 8 2≤9 :=
    narrow029 (A 8 2) (L 8 2) (L 8 1) (n0r34) ((r.bounds 8 (by decide) 2).2.1) (_l8) (r.low 8 (by decide) 1 (by decide) (by decide))
  have n0r36 : H 8 1=0 :=
    narrow030 (A 8 1) (H 8 0) (H 8 1) (_v8) ((r.bounds 8 (by decide) 0).2.2) ((r.bounds 8 (by decide) 1).2.2) (r.high 8 (by decide) 1 (by decide) (by decide))
  have n0r37 : A 8 2=0 :=
    narrow031 (A 8 1) (L 8 1) (A 8 2) (H 8 1) (A 9 1) (_v8) (_l8) (n0r35) (n0r36) (_v9) (r.even 8 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r38 : H 8 2=0 :=
    narrow032 (A 8 2) (H 8 1) (H 8 2) (n0r37) (n0r36) ((r.bounds 8 (by decide) 2).2.2) (r.high 8 (by decide) 2 (by decide) (by decide))
  have n0r39 : A 9 2≤10 :=
    narrow004 (A 8 2) (L 8 2) (A 8 3) (H 8 2) (A 9 2) (n0r37) ((r.bounds 8 (by decide) 2).2.1) ((r.bounds 8 (by decide) 3).1) (n0r38) ((r.bounds 9 (by decide) 2).1) (r.even 8 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r40 : A 9 2≤9 :=
    narrow011 (A 9 2) (L 9 2) (L 9 1) (n0r39) ((r.bounds 9 (by decide) 2).2.1) (_l9) (r.low 9 (by decide) 1 (by decide) (by decide))
  have n0r41 : H 9 1=0 :=
    narrow030 (A 9 1) (H 9 0) (H 9 1) (_v9) ((r.bounds 9 (by decide) 0).2.2) ((r.bounds 9 (by decide) 1).2.2) (r.high 9 (by decide) 1 (by decide) (by decide))
  have n0r42 : H 9 0=0 :=
    narrow033 (A 9 1) (L 9 1) (H 9 0) (A 10 1) (_v9) (_l9) ((r.bounds 9 (by decide) 0).2.2) (_v10) (r.odd 9 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r43 : H 9 2=0 :=
    narrow013 (A 9 2) (H 9 1) (H 9 2) (n0r40) (n0r41) ((r.bounds 9 (by decide) 2).2.2) (r.high 9 (by decide) 2 (by decide) (by decide))
  have n0r44 : A 10 2≤9 :=
    narrow000 (A 10 2) (L 10 2) (L 10 1) ((r.bounds 10 (by decide) 2).1) ((r.bounds 10 (by decide) 2).2.1) (_l10) (r.low 10 (by decide) 1 (by decide) (by decide))
  have n0r45 : H 10 1=0 :=
    narrow030 (A 10 1) (H 10 0) (H 10 1) (_v10) ((r.bounds 10 (by decide) 0).2.2) ((r.bounds 10 (by decide) 1).2.2) (r.high 10 (by decide) 1 (by decide) (by decide))
  have n0r46 : A 10 2=8 :=
    narrow034 (A 10 1) (L 10 1) (A 10 2) (H 10 1) (A 11 1) (_v10) (_l10) (n0r44) (n0r45) (_v11) (r.even 10 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r47 : H 10 2=0 :=
    narrow035 (A 10 2) (H 10 1) (H 10 2) (n0r46) (n0r45) ((r.bounds 10 (by decide) 2).2.2) (r.high 10 (by decide) 2 (by decide) (by decide))
  have n0r48 : (8≤A 11 2 ∧ A 11 2≤18) :=
    narrow036 (A 10 2) (L 10 2) (A 10 3) (H 10 2) (A 11 2) (n0r46) ((r.bounds 10 (by decide) 2).2.1) ((r.bounds 10 (by decide) 3).1) (n0r47) (terminal2) (r.even 10 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r49 : (8≤A 0 3 ∧ A 0 3≤9) ∨ A 0 3=18 :=
    narrow037 (A 0 2) (L 0 2) (A 0 3) (H 0 2) (A 1 2) (n0r2) ((r.bounds 0 (by decide) 2).2.1) ((r.bounds 0 (by decide) 3).1) (n0r3) (n0r5) (r.even 0 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r50 : A 1 2=10 :=
    narrow038 (A 1 2) (L 1 2) (H 1 1) (A 2 2) (n0r5) ((r.bounds 1 (by decide) 2).2.1) (n0r6) (n0r11) (r.odd 1 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r51 : L 1 2=0 :=
    narrow039 (A 1 2) (L 1 2) (H 1 1) (A 2 2) (n0r5) ((r.bounds 1 (by decide) 2).2.1) (n0r6) (n0r11) (r.odd 1 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r52 : A 3 2=2 :=
    narrow040 (A 3 2) (L 3 2) (H 3 1) (A 4 2) (n0r14) ((r.bounds 3 (by decide) 2).2.1) (n0r15) (n0r20) (r.odd 3 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r53 : L 3 2=0 :=
    narrow041 (A 3 2) (L 3 2) (H 3 1) (A 4 2) (n0r14) ((r.bounds 3 (by decide) 2).2.1) (n0r15) (n0r20) (r.odd 3 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r54 : A 4 3≤5 ∨ (10≤A 4 3 ∧ A 4 3≤15) :=
    narrow042 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) ((r.bounds 4 (by decide) 2).2.1) ((r.bounds 4 (by decide) 3).1) (n0r21) (n0r23) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r55 : A 5 2=6 :=
    narrow043 (A 5 2) (L 5 2) (H 5 1) (A 6 2) (n0r23) ((r.bounds 5 (by decide) 2).2.1) (n0r24) (n0r29) (r.odd 5 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r56 : L 5 2=0 :=
    narrow044 (A 5 2) (L 5 2) (H 5 1) (A 6 2) (n0r23) ((r.bounds 5 (by decide) 2).2.1) (n0r24) (n0r29) (r.odd 5 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r57 : (4≤A 6 3 ∧ A 6 3≤8) ∨ (14≤A 6 3 ∧ A 6 3≤18) :=
    narrow045 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) ((r.bounds 6 (by decide) 2).2.1) ((r.bounds 6 (by decide) 3).1) (n0r30) (n0r32) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r58 : H 7 1=1 :=
    narrow046 (A 7 1) (H 7 0) (H 7 1) (_v7) (n0r33) ((r.bounds 7 (by decide) 1).2.2) (r.high 7 (by decide) 1 (by decide) (by decide))
  have n0r59 : A 7 2=9 :=
    narrow047 (A 7 2) (L 7 2) (H 7 1) (A 8 2) (n0r32) ((r.bounds 7 (by decide) 2).2.1) (n0r58) (n0r37) (r.odd 7 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r60 : L 7 2=1 :=
    narrow048 (A 7 2) (L 7 2) (H 7 1) (A 8 2) (n0r32) ((r.bounds 7 (by decide) 2).2.1) (n0r58) (n0r37) (r.odd 7 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r61 : A 9 2=4 :=
    narrow049 (A 9 2) (L 9 2) (H 9 1) (A 10 2) (n0r40) ((r.bounds 9 (by decide) 2).2.1) (n0r41) (n0r46) (r.odd 9 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r62 : L 9 2=0 :=
    narrow050 (A 9 2) (L 9 2) (H 9 1) (A 10 2) (n0r40) ((r.bounds 9 (by decide) 2).2.1) (n0r41) (n0r46) (r.odd 9 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r63 : L 0 2=1 :=
    narrow051 (A 0 2) (L 0 2) (A 0 3) (H 0 2) (A 1 2) (n0r2) ((r.bounds 0 (by decide) 2).2.1) (n0r49) (n0r3) (n0r50) (r.even 0 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r64 : A 0 3=9 :=
    narrow052 (A 0 2) (L 0 2) (A 0 3) (H 0 2) (A 1 2) (n0r2) ((r.bounds 0 (by decide) 2).2.1) (n0r49) (n0r3) (n0r50) (r.even 0 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r65 : H 0 3=0 :=
    narrow053 (A 0 3) (H 0 2) (H 0 3) (n0r64) (n0r3) ((r.bounds 0 (by decide) 3).2.2) (r.high 0 (by decide) 3 (by decide) (by decide))
  have n0r66 : H 1 2=1 :=
    narrow054 (A 1 2) (H 1 1) (H 1 2) (n0r50) (n0r6) ((r.bounds 1 (by decide) 2).2.2) (r.high 1 (by decide) 2 (by decide) (by decide))
  have n0r67 : A 1 3≤9 :=
    narrow000 (A 1 3) (L 1 3) (L 1 2) ((r.bounds 1 (by decide) 3).1) ((r.bounds 1 (by decide) 3).2.1) (n0r51) (r.low 1 (by decide) 2 (by decide) (by decide))
  have n0r68 : (1≤A 2 3 ∧ A 2 3≤2) ∨ (11≤A 2 3 ∧ A 2 3≤12) :=
    narrow055 (A 2 2) (L 2 2) (A 2 3) (H 2 2) (A 3 2) (n0r11) ((r.bounds 2 (by decide) 2).2.1) ((r.bounds 2 (by decide) 3).1) (n0r12) (n0r52) (r.even 2 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r69 : A 3 3≤9 :=
    narrow000 (A 3 3) (L 3 3) (L 3 2) ((r.bounds 3 (by decide) 3).1) ((r.bounds 3 (by decide) 3).2.1) (n0r53) (r.low 3 (by decide) 2 (by decide) (by decide))
  have n0r70 : A 3 3≤2 ∨ (5≤A 3 3 ∧ A 3 3≤7) :=
    narrow056 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r69) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n0r54) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r71 : (1≤A 4 3 ∧ A 4 3≤2) ∨ (11≤A 4 3 ∧ A 4 3≤12) :=
    narrow057 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) ((r.bounds 4 (by decide) 2).2.1) (n0r54) (n0r21) (n0r55) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r72 : (1≤A 5 3 ∧ A 5 3≤12) :=
    narrow058 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r71) ((r.bounds 4 (by decide) 3).2.1) ((r.bounds 4 (by decide) 4).1) ((r.bounds 4 (by decide) 3).2.2) ((r.bounds 5 (by decide) 3).1) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r73 : H 5 2=0 :=
    narrow059 (A 5 2) (H 5 1) (H 5 2) (n0r55) (n0r24) ((r.bounds 5 (by decide) 2).2.2) (r.high 5 (by decide) 2 (by decide) (by decide))
  have n0r74 : (1≤A 5 3 ∧ A 5 3≤9) :=
    narrow060 (A 5 3) (L 5 3) (L 5 2) (n0r72) ((r.bounds 5 (by decide) 3).2.1) (n0r56) (r.low 5 (by decide) 2 (by decide) (by decide))
  have n0r75 : (2≤A 5 3 ∧ A 5 3≤4) ∨ (7≤A 5 3 ∧ A 5 3≤9) :=
    narrow061 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (n0r74) ((r.bounds 5 (by decide) 3).2.1) (n0r73) (n0r57) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r76 : (4≤A 6 3 ∧ A 6 3≤5) ∨ (14≤A 6 3 ∧ A 6 3≤15) :=
    narrow062 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) ((r.bounds 6 (by decide) 2).2.1) (n0r57) (n0r30) (n0r59) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r77 : (4≤A 7 3 ∧ A 7 3≤15) :=
    narrow063 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n0r76) ((r.bounds 6 (by decide) 3).2.1) ((r.bounds 6 (by decide) 4).1) ((r.bounds 6 (by decide) 3).2.2) ((r.bounds 7 (by decide) 3).1) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r78 : H 7 2=1 :=
    narrow046 (A 7 2) (H 7 1) (H 7 2) (n0r59) (n0r58) ((r.bounds 7 (by decide) 2).2.2) (r.high 7 (by decide) 2 (by decide) (by decide))
  have n0r79 : (9≤A 7 3 ∧ A 7 3≤15) :=
    narrow064 (A 7 3) (L 7 3) (L 7 2) (n0r77) ((r.bounds 7 (by decide) 3).2.1) (n0r60) (r.low 7 (by decide) 2 (by decide) (by decide))
  have n0r80 : (3≤A 8 3 ∧ A 8 3≤4) ∨ (13≤A 8 3 ∧ A 8 3≤14) :=
    narrow065 (A 8 2) (L 8 2) (A 8 3) (H 8 2) (A 9 2) (n0r37) ((r.bounds 8 (by decide) 2).2.1) ((r.bounds 8 (by decide) 3).1) (n0r38) (n0r61) (r.even 8 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r81 : A 9 3≤9 :=
    narrow000 (A 9 3) (L 9 3) (L 9 2) ((r.bounds 9 (by decide) 3).1) ((r.bounds 9 (by decide) 3).2.1) (n0r62) (r.low 9 (by decide) 2 (by decide) (by decide))
  have n0r82 : L 0 3=1 :=
    narrow066 (A 0 3) (L 0 3) (L 0 2) (n0r64) ((r.bounds 0 (by decide) 3).2.1) (n0r63) (r.low 0 (by decide) 2 (by decide) (by decide))
  have n0r83 : A 1 3=0 ∨ A 1 3=5 :=
    narrow067 (A 1 3) (L 1 3) (H 1 2) (A 2 3) (n0r67) ((r.bounds 1 (by decide) 3).2.1) (n0r66) (n0r68) (r.odd 1 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r84 : A 0 4=0 ∨ A 0 4=5 ∨ A 0 4=10 ∨ A 0 4=15 :=
    narrow068 (A 0 3) (L 0 3) (A 0 4) (H 0 3) (A 1 3) (n0r64) (n0r82) ((r.bounds 0 (by decide) 4).1) (n0r65) (n0r83) (r.even 0 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r85 : A 2 4≤6 ∨ (9≤A 2 4 ∧ A 2 4≤16) :=
    narrow069 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n0r68) ((r.bounds 2 (by decide) 3).2.1) ((r.bounds 2 (by decide) 4).1) ((r.bounds 2 (by decide) 3).2.2) (n0r70) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r86 : (1≤A 3 3 ∧ A 3 3≤2) ∨ (5≤A 3 3 ∧ A 3 3≤7) :=
    narrow070 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n0r68) ((r.bounds 2 (by decide) 3).2.1) ((r.bounds 2 (by decide) 4).1) ((r.bounds 2 (by decide) 3).2.2) (n0r70) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r87 : H 3 3=0 :=
    narrow071 (A 3 3) (H 3 2) (H 3 3) (n0r86) (n0r17) ((r.bounds 3 (by decide) 3).2.2) (r.high 3 (by decide) 3 (by decide) (by decide))
  have n0r88 : A 3 3=1 ∨ (5≤A 3 3 ∧ A 3 3≤6) :=
    narrow072 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r86) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n0r71) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r89 : A 4 3=2 ∨ (11≤A 4 3 ∧ A 4 3≤12) :=
    narrow073 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r86) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n0r71) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r90 : H 5 3=0 :=
    narrow074 (A 5 3) (H 5 2) (H 5 3) (n0r75) (n0r73) ((r.bounds 5 (by decide) 3).2.2) (r.high 5 (by decide) 3 (by decide) (by decide))
  have n0r91 : A 5 3=2 ∨ A 5 3=7 :=
    narrow075 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (n0r75) ((r.bounds 5 (by decide) 3).2.1) (n0r73) (n0r76) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r92 : (2≤A 6 4 ∧ A 6 4≤9) ∨ (12≤A 6 4 ∧ A 6 4≤18) :=
    narrow076 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n0r76) ((r.bounds 6 (by decide) 3).2.1) ((r.bounds 6 (by decide) 4).1) ((r.bounds 6 (by decide) 3).2.2) (n0r79) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r93 : H 7 3=1 :=
    narrow077 (A 7 3) (H 7 2) (H 7 3) (n0r79) (n0r78) ((r.bounds 7 (by decide) 3).2.2) (r.high 7 (by decide) 3 (by decide) (by decide))
  have n0r94 : A 7 3=11 :=
    narrow078 (A 7 3) (L 7 3) (H 7 2) (A 8 3) (n0r79) ((r.bounds 7 (by decide) 3).2.1) (n0r78) (n0r80) (r.odd 7 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r95 : (3≤A 8 3 ∧ A 8 3≤4) :=
    narrow079 (A 7 3) (L 7 3) (H 7 2) (A 8 3) (n0r79) ((r.bounds 7 (by decide) 3).2.1) (n0r78) (n0r80) (r.odd 7 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r96 : L 8 2=0 :=
    narrow080 (A 8 3) (L 8 3) (L 8 2) (n0r95) ((r.bounds 8 (by decide) 3).2.1) ((r.bounds 8 (by decide) 2).2.1) (r.low 8 (by decide) 2 (by decide) (by decide))
  have n0r97 : A 8 3=4 :=
    narrow081 (A 8 2) (L 8 2) (A 8 3) (H 8 2) (A 9 2) (n0r37) (n0r96) (n0r95) (n0r38) (n0r61) (r.even 8 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r98 : H 8 3=0 :=
    narrow082 (A 8 3) (H 8 2) (H 8 3) (n0r97) (n0r38) ((r.bounds 8 (by decide) 3).2.2) (r.high 8 (by decide) 3 (by decide) (by decide))
  have n0r99 : A 8 4≤5 ∨ (10≤A 8 4 ∧ A 8 4≤15) :=
    narrow083 (A 8 3) (L 8 3) (A 8 4) (H 8 3) (A 9 3) (n0r97) ((r.bounds 8 (by decide) 3).2.1) ((r.bounds 8 (by decide) 4).1) (n0r98) (n0r81) (r.even 8 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r100 : (4≤A 9 3 ∧ A 9 3≤9) :=
    narrow084 (A 8 3) (L 8 3) (A 8 4) (H 8 3) (A 9 3) (n0r97) ((r.bounds 8 (by decide) 3).2.1) ((r.bounds 8 (by decide) 4).1) (n0r98) (n0r81) (r.even 8 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r101 : H 9 3=0 :=
    narrow085 (A 9 3) (H 9 2) (H 9 3) (n0r100) (n0r43) ((r.bounds 9 (by decide) 3).2.2) (r.high 9 (by decide) 3 (by decide) (by decide))
  have n0r102 : (8≤A 10 3 ∧ A 10 3≤18) :=
    narrow086 (A 9 3) (L 9 3) (H 9 2) (A 10 3) (n0r100) ((r.bounds 9 (by decide) 3).2.1) (n0r43) ((r.bounds 10 (by decide) 3).1) (r.odd 9 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r103 : A 0 4=10 ∨ A 0 4=15 :=
    narrow087 (A 0 4) (L 0 4) (L 0 3) (n0r84) ((r.bounds 0 (by decide) 4).2.1) (n0r82) (r.low 0 (by decide) 3 (by decide) (by decide))
  have n0r104 : H 1 3=0 :=
    narrow088 (A 1 3) (H 1 2) (H 1 3) (n0r83) (n0r66) ((r.bounds 1 (by decide) 3).2.2) (r.high 1 (by decide) 3 (by decide) (by decide))
  have n0r105 : H 0 4=1 :=
    narrow089 (A 0 4) (H 0 3) (H 0 4) (n0r103) (n0r65) ((r.bounds 0 (by decide) 4).2.2) (r.high 0 (by decide) 4 (by decide) (by decide))
  have n0r106 : A 1 4≤15 :=
    narrow090 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n0r103) ((r.bounds 0 (by decide) 4).2.1) ((r.bounds 0 (by decide) 5).1) (n0r105) ((r.bounds 1 (by decide) 4).1) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r107 : A 2 4≤5 ∨ (9≤A 2 4 ∧ A 2 4≤15) :=
    narrow091 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n0r68) ((r.bounds 2 (by decide) 3).2.1) (n0r85) ((r.bounds 2 (by decide) 3).2.2) (n0r88) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r108 : (1≤A 5 4 ∧ A 5 4≤4) ∨ (6≤A 5 4 ∧ A 5 4≤9) ∨ (11≤A 5 4 ∧ A 5 4≤14) ∨ (16≤A 5 4 ∧ A 5 4≤18) :=
    narrow092 (A 5 4) (L 5 4) (H 5 3) (A 6 4) ((r.bounds 5 (by decide) 4).1) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n0r92) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r109 : A 4 4≤1 ∨ (3≤A 4 4 ∧ A 4 4≤6) ∨ (9≤A 4 4 ∧ A 4 4≤11) ∨ (13≤A 4 4 ∧ A 4 4≤16) :=
    narrow093 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r89) ((r.bounds 4 (by decide) 3).2.1) ((r.bounds 4 (by decide) 4).1) ((r.bounds 4 (by decide) 3).2.2) (n0r91) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r110 : (4≤A 6 4 ∧ A 6 4≤7) ∨ (14≤A 6 4 ∧ A 6 4≤17) :=
    narrow094 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n0r76) ((r.bounds 6 (by decide) 3).2.1) (n0r92) ((r.bounds 6 (by decide) 3).2.2) (n0r94) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r111 : (4≤A 7 4 ∧ A 7 4≤17) :=
    narrow095 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n0r110) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 5).1) ((r.bounds 6 (by decide) 4).2.2) ((r.bounds 7 (by decide) 4).1) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r112 : (4≤A 7 4 ∧ A 7 4≤7) ∨ (9≤A 7 4 ∧ A 7 4≤12) ∨ (14≤A 7 4 ∧ A 7 4≤17) :=
    narrow096 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n0r111) ((r.bounds 7 (by decide) 4).2.1) (n0r93) (n0r99) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r113 : L 7 3=1 :=
    narrow097 (A 7 3) (L 7 3) (H 7 2) (A 8 3) (n0r94) ((r.bounds 7 (by decide) 3).2.1) (n0r78) (n0r97) (r.odd 7 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r114 : A 9 4≤15 :=
    narrow098 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n0r99) ((r.bounds 8 (by decide) 4).2.1) ((r.bounds 8 (by decide) 5).1) ((r.bounds 8 (by decide) 4).2.2) ((r.bounds 9 (by decide) 4).1) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r115 : A 1 4≤2 ∨ (4≤A 1 4 ∧ A 1 4≤7) ∨ (9≤A 1 4 ∧ A 1 4≤12) ∨ (14≤A 1 4 ∧ A 1 4≤15) :=
    narrow099 (A 1 4) (L 1 4) (H 1 3) (A 2 4) (n0r106) ((r.bounds 1 (by decide) 4).2.1) (n0r104) (n0r107) (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r116 : (2≤A 5 4 ∧ A 5 4≤3) ∨ (7≤A 5 4 ∧ A 5 4≤8) ∨ (12≤A 5 4 ∧ A 5 4≤13) ∨ (17≤A 5 4 ∧ A 5 4≤18) :=
    narrow100 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n0r108) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n0r110) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r117 : (9≤A 7 4 ∧ A 7 4≤12) ∨ (14≤A 7 4 ∧ A 7 4≤17) :=
    narrow101 (A 7 4) (L 7 4) (L 7 3) (n0r112) ((r.bounds 7 (by decide) 4).2.1) (n0r113) (r.low 7 (by decide) 3 (by decide) (by decide))
  have n0r118 : H 7 4=1 :=
    narrow102 (A 7 4) (H 7 3) (H 7 4) (n0r117) (n0r93) ((r.bounds 7 (by decide) 4).2.2) (r.high 7 (by decide) 4 (by decide) (by decide))
  have branch0 : A 1 3=0 ∨ A 1 3=5 := by
    have hdomain := n0r83
    omega
  rcases branch0 with choice0a | choice0b
  ·
    have n1r0 : A 0 4=10 :=
      narrow103 (A 0 3) (L 0 3) (A 0 4) (H 0 3) (A 1 3) (n0r64) (n0r82) (n0r103) (n0r65) (choice0a) (r.even 0 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r1 : A 1 4≤2 ∨ (4≤A 1 4 ∧ A 1 4≤7) ∨ (9≤A 1 4 ∧ A 1 4≤10) :=
      narrow104 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n1r0) ((r.bounds 0 (by decide) 4).2.1) ((r.bounds 0 (by decide) 5).1) (n0r105) (n0r115) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
    have n1r2 : (1≤A 2 3 ∧ A 2 3≤2) :=
      narrow105 (A 1 3) (L 1 3) (H 1 2) (A 2 3) (choice0a) ((r.bounds 1 (by decide) 3).2.1) (n0r66) (n0r68) (r.odd 1 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r3 : L 2 2=0 :=
      narrow106 (A 2 3) (L 2 3) (L 2 2) (n1r2) ((r.bounds 2 (by decide) 3).2.1) ((r.bounds 2 (by decide) 2).2.1) (r.low 2 (by decide) 2 (by decide) (by decide))
    have n1r4 : A 2 3=2 :=
      narrow107 (A 2 2) (L 2 2) (A 2 3) (H 2 2) (A 3 2) (n0r11) (n1r3) (n1r2) (n0r12) (n0r52) (r.even 2 (by decide) (by decide) 2 (by decide) (by decide))
    have n1r5 : H 2 3=0 :=
      narrow108 (A 2 3) (H 2 2) (H 2 3) (n1r4) (n0r12) ((r.bounds 2 (by decide) 3).2.2) (r.high 2 (by decide) 3 (by decide) (by decide))
    have n1r6 : (2≤A 2 4 ∧ A 2 4≤4) ∨ (12≤A 2 4 ∧ A 2 4≤14) :=
      narrow109 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n1r4) ((r.bounds 2 (by decide) 3).2.1) (n0r107) (n1r5) (n0r88) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r7 : (5≤A 3 3 ∧ A 3 3≤6) :=
      narrow110 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n1r4) ((r.bounds 2 (by decide) 3).2.1) (n0r107) (n1r5) (n0r88) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r8 : (2≤A 3 4 ∧ A 3 4≤14) :=
      narrow111 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n1r6) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 5).1) ((r.bounds 2 (by decide) 4).2.2) ((r.bounds 3 (by decide) 4).1) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
    have n1r9 : (11≤A 4 3 ∧ A 4 3≤12) :=
      narrow112 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n1r7) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n0r89) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r10 : L 4 2=1 :=
      narrow113 (A 4 3) (L 4 3) (L 4 2) (n1r9) ((r.bounds 4 (by decide) 3).2.1) ((r.bounds 4 (by decide) 2).2.1) (r.low 4 (by decide) 2 (by decide) (by decide))
    have n1r11 : A 4 3=11 :=
      narrow114 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) (n1r10) (n1r9) (n0r21) (n0r55) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
    have n1r12 : H 4 3=1 :=
      narrow115 (A 4 3) (H 4 2) (H 4 3) (n1r11) (n0r21) ((r.bounds 4 (by decide) 3).2.2) (r.high 4 (by decide) 3 (by decide) (by decide))
    have n1r13 : A 4 4=0 ∨ (4≤A 4 4 ∧ A 4 4≤5) ∨ (9≤A 4 4 ∧ A 4 4≤10) ∨ (14≤A 4 4 ∧ A 4 4≤15) :=
      narrow116 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n1r11) ((r.bounds 4 (by decide) 3).2.1) (n0r109) (n1r12) (n0r91) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r14 : L 1 3=1 :=
      narrow117 (A 1 3) (L 1 3) (H 1 2) (A 2 3) (choice0a) ((r.bounds 1 (by decide) 3).2.1) (n0r66) (n1r4) (r.odd 1 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r15 : (1≤A 1 4 ∧ A 1 4≤2) ∨ (6≤A 1 4 ∧ A 1 4≤7) :=
      narrow118 (A 1 4) (L 1 4) (H 1 3) (A 2 4) (n1r1) ((r.bounds 1 (by decide) 4).2.1) (n0r104) (n1r6) (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide))
    have n1r16 : A 3 3=5 :=
      narrow119 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n1r7) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n1r11) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r17 : L 3 3=1 :=
      narrow120 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n1r7) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n1r11) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
    have n1r18 : A 3 4=2 ∨ (4≤A 3 4 ∧ A 3 4≤5) ∨ A 3 4=7 ∨ (9≤A 3 4 ∧ A 3 4≤10) ∨ A 3 4=12 ∨ A 3 4=14 :=
      narrow121 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n1r8) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n1r13) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
    have n1r19 : False :=
      narrow122 (A 1 4) (L 1 4) (L 1 3) (n1r15) ((r.bounds 1 (by decide) 4).2.1) (n1r14) (r.low 1 (by decide) 3 (by decide) (by decide))
    exact n1r19
  ·
    have n2r0 : A 0 4=15 :=
      narrow123 (A 0 3) (L 0 3) (A 0 4) (H 0 3) (A 1 3) (n0r64) (n0r82) (n0r103) (n0r65) (choice0b) (r.even 0 (by decide) (by decide) 3 (by decide) (by decide))
    have n2r1 : (5≤A 1 4 ∧ A 1 4≤7) ∨ (9≤A 1 4 ∧ A 1 4≤12) ∨ (14≤A 1 4 ∧ A 1 4≤15) :=
      narrow124 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n2r0) ((r.bounds 0 (by decide) 4).2.1) ((r.bounds 0 (by decide) 5).1) (n0r105) (n0r115) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
    have n2r2 : (11≤A 2 3 ∧ A 2 3≤12) :=
      narrow125 (A 1 3) (L 1 3) (H 1 2) (A 2 3) (choice0b) ((r.bounds 1 (by decide) 3).2.1) (n0r66) (n0r68) (r.odd 1 (by decide) (by decide) 3 (by decide) (by decide))
    have n2r3 : L 2 2=1 :=
      narrow113 (A 2 3) (L 2 3) (L 2 2) (n2r2) ((r.bounds 2 (by decide) 3).2.1) ((r.bounds 2 (by decide) 2).2.1) (r.low 2 (by decide) 2 (by decide) (by decide))
    have n2r4 : A 2 3=11 :=
      narrow126 (A 2 2) (L 2 2) (A 2 3) (H 2 2) (A 3 2) (n0r11) (n2r3) (n2r2) (n0r12) (n0r52) (r.even 2 (by decide) (by decide) 2 (by decide) (by decide))
    have n2r5 : H 2 3=1 :=
      narrow115 (A 2 3) (H 2 2) (H 2 3) (n2r4) (n0r12) ((r.bounds 2 (by decide) 3).2.2) (r.high 2 (by decide) 3 (by decide) (by decide))
    have n2r6 : (2≤A 2 4 ∧ A 2 4≤4) ∨ A 2 4=9 ∨ (12≤A 2 4 ∧ A 2 4≤14) :=
      narrow127 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n2r4) ((r.bounds 2 (by decide) 3).2.1) (n0r107) (n2r5) (n0r88) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
    have n2r7 : L 1 3=0 :=
      narrow128 (A 1 3) (L 1 3) (H 1 2) (A 2 3) (choice0b) ((r.bounds 1 (by decide) 3).2.1) (n0r66) (n2r4) (r.odd 1 (by decide) (by decide) 3 (by decide) (by decide))
    have n2r8 : (6≤A 1 4 ∧ A 1 4≤7) ∨ A 1 4=9 ∨ (11≤A 1 4 ∧ A 1 4≤12) ∨ A 1 4=14 :=
      narrow129 (A 1 4) (L 1 4) (H 1 3) (A 2 4) (n2r1) ((r.bounds 1 (by decide) 4).2.1) (n0r104) (n2r6) (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide))
    have n2r9 : (6≤A 1 4 ∧ A 1 4≤7) ∨ A 1 4=9 :=
      narrow130 (A 1 4) (L 1 4) (L 1 3) (n2r8) ((r.bounds 1 (by decide) 4).2.1) (n2r7) (r.low 1 (by decide) 3 (by decide) (by decide))
    have n2r10 : A 0 5≤3 ∨ (9≤A 0 5 ∧ A 0 5≤13) :=
      narrow131 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n2r0) ((r.bounds 0 (by decide) 4).2.1) ((r.bounds 0 (by decide) 5).1) (n0r105) (n2r9) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
    have n2r11 : H 1 4=0 :=
      narrow132 (A 1 4) (H 1 3) (H 1 4) (n2r9) (n0r104) ((r.bounds 1 (by decide) 4).2.2) (r.high 1 (by decide) 4 (by decide) (by decide))
    have n2r12 : A 2 4=9 ∨ (12≤A 2 4 ∧ A 2 4≤14) :=
      narrow133 (A 1 4) (L 1 4) (H 1 3) (A 2 4) (n2r9) ((r.bounds 1 (by decide) 4).2.1) (n0r104) (n2r6) (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide))
    have n2r13 : H 2 4=1 :=
      narrow134 (A 2 4) (H 2 3) (H 2 4) (n2r12) (n2r5) ((r.bounds 2 (by decide) 4).2.2) (r.high 2 (by decide) 4 (by decide) (by decide))
    have branch2 : A 5 3=2 ∨ A 5 3=7 := by
      have hdomain := n0r91
      omega
    rcases branch2 with choice2a | choice2b
    ·
      have n3r0 : A 4 4≤1 ∨ (9≤A 4 4 ∧ A 4 4≤11) :=
        narrow135 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r89) ((r.bounds 4 (by decide) 3).2.1) (n0r109) ((r.bounds 4 (by decide) 3).2.2) (choice2a) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r1 : (4≤A 6 3 ∧ A 6 3≤5) :=
        narrow136 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (choice2a) ((r.bounds 5 (by decide) 3).2.1) (n0r73) (n0r76) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r2 : L 6 2=0 :=
        narrow137 (A 6 3) (L 6 3) (L 6 2) (n3r1) ((r.bounds 6 (by decide) 3).2.1) ((r.bounds 6 (by decide) 2).2.1) (r.low 6 (by decide) 2 (by decide) (by decide))
      have n3r3 : A 6 3=5 :=
        narrow138 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) (n3r2) (n3r1) (n0r30) (n0r59) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
      have n3r4 : H 6 3=0 :=
        narrow139 (A 6 3) (H 6 2) (H 6 3) (n3r3) (n0r30) ((r.bounds 6 (by decide) 3).2.2) (r.high 6 (by decide) 3 (by decide) (by decide))
      have n3r5 : (5≤A 6 4 ∧ A 6 4≤6) ∨ (15≤A 6 4 ∧ A 6 4≤16) :=
        narrow140 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n3r3) ((r.bounds 6 (by decide) 3).2.1) (n0r110) (n3r4) (n0r94) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r6 : (1≤A 6 5 ∧ A 6 5≤9) ∨ (11≤A 6 5 ∧ A 6 5≤18) :=
        narrow141 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n3r5) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 5).1) ((r.bounds 6 (by decide) 4).2.2) (n0r117) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r7 : (9≤A 7 4 ∧ A 7 4≤12) ∨ (14≤A 7 4 ∧ A 7 4≤16) :=
        narrow142 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n3r5) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 5).1) ((r.bounds 6 (by decide) 4).2.2) (n0r117) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r8 : A 8 4≤5 ∨ (10≤A 8 4 ∧ A 8 4≤14) :=
        narrow143 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n3r7) ((r.bounds 7 (by decide) 4).2.1) (n0r93) (n0r99) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r9 : A 3 4=0 ∨ (4≤A 3 4 ∧ A 3 4≤5) ∨ (9≤A 3 4 ∧ A 3 4≤10) ∨ (14≤A 3 4 ∧ A 3 4≤15) :=
        narrow144 (A 3 4) (L 3 4) (H 3 3) (A 4 4) ((r.bounds 3 (by decide) 4).1) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n3r0) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r10 : L 5 3=1 :=
        narrow145 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (choice2a) ((r.bounds 5 (by decide) 3).2.1) (n0r73) (n3r3) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r11 : (12≤A 5 4 ∧ A 5 4≤13) ∨ (17≤A 5 4 ∧ A 5 4≤18) :=
        narrow146 (A 5 4) (L 5 4) (L 5 3) (n0r116) ((r.bounds 5 (by decide) 4).2.1) (n3r10) (r.low 5 (by decide) 3 (by decide) (by decide))
      have n3r12 : A 4 4=9 :=
        narrow147 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n3r0) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 5).1) ((r.bounds 4 (by decide) 4).2.2) (n3r11) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r13 : L 4 4=0 :=
        narrow148 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n3r0) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 5).1) ((r.bounds 4 (by decide) 4).2.2) (n3r11) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r14 : (2≤A 4 5 ∧ A 4 5≤4) ∨ (7≤A 4 5 ∧ A 4 5≤9) ∨ (12≤A 4 5 ∧ A 4 5≤14) ∨ (17≤A 4 5 ∧ A 4 5≤18) :=
        narrow149 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n3r0) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 5).1) ((r.bounds 4 (by decide) 4).2.2) (n3r11) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r15 : H 5 4=1 :=
        narrow150 (A 5 4) (H 5 3) (H 5 4) (n3r11) (n0r90) ((r.bounds 5 (by decide) 4).2.2) (r.high 5 (by decide) 4 (by decide) (by decide))
      have n3r16 : A 3 4=4 ∨ A 3 4=9 ∨ A 3 4=14 :=
        narrow151 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n3r9) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n3r12) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r17 : L 3 4=1 :=
        narrow152 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n3r9) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n3r12) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r18 : L 4 3=0 :=
        narrow153 (A 4 4) (L 4 4) (L 4 3) (n3r12) (n3r13) ((r.bounds 4 (by decide) 3).2.1) (r.low 4 (by decide) 3 (by decide) (by decide))
      have n3r19 : A 4 3=2 ∨ A 4 3=12 :=
        narrow154 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r89) (n3r18) (n3r12) ((r.bounds 4 (by decide) 3).2.2) (choice2a) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r20 : H 4 3=1 :=
        narrow155 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r89) (n3r18) (n3r12) ((r.bounds 4 (by decide) 3).2.2) (choice2a) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r21 : H 4 4=1 :=
        narrow046 (A 4 4) (H 4 3) (H 4 4) (n3r12) (n3r20) ((r.bounds 4 (by decide) 4).2.2) (r.high 4 (by decide) 4 (by decide) (by decide))
      have n3r22 : (2≤A 4 5 ∧ A 4 5≤3) ∨ (7≤A 4 5 ∧ A 4 5≤8) ∨ (12≤A 4 5 ∧ A 4 5≤13) ∨ (17≤A 4 5 ∧ A 4 5≤18) :=
        narrow156 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n3r12) (n3r13) (n3r14) (n3r21) (n3r11) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r23 : (2≤A 4 5 ∧ A 4 5≤3) ∨ (7≤A 4 5 ∧ A 4 5≤8) :=
        narrow157 (A 4 5) (L 4 5) (L 4 4) (n3r22) ((r.bounds 4 (by decide) 5).2.1) (n3r13) (r.low 4 (by decide) 4 (by decide) (by decide))
      have n3r24 : A 3 5≤1 ∨ (3≤A 3 5 ∧ A 3 5≤4) ∨ (10≤A 3 5 ∧ A 3 5≤11) ∨ (13≤A 3 5 ∧ A 3 5≤14) :=
        narrow158 (A 3 5) (L 3 5) (H 3 4) (A 4 5) ((r.bounds 3 (by decide) 5).1) ((r.bounds 3 (by decide) 5).2.1) ((r.bounds 3 (by decide) 4).2.2) (n3r23) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
      have n3r25 : H 4 5=0 :=
        narrow159 (A 4 5) (H 4 4) (H 4 5) (n3r23) (n3r21) ((r.bounds 4 (by decide) 5).2.2) (r.high 4 (by decide) 5 (by decide) (by decide))
      have n3r26 : (2≤A 5 5 ∧ A 5 5≤18) :=
        narrow160 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n3r23) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 6).1) (n3r25) ((r.bounds 5 (by decide) 5).1) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
      have n3r27 : A 2 5≤1 ∨ (3≤A 2 5 ∧ A 2 5≤6) ∨ (8≤A 2 5 ∧ A 2 5≤11) ∨ (13≤A 2 5 ∧ A 2 5≤16) ∨ A 2 5=18 :=
        narrow161 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n2r12) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 5).1) (n2r13) (n3r16) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
      have n3r28 : (10≤A 3 5 ∧ A 3 5≤11) ∨ (13≤A 3 5 ∧ A 3 5≤14) :=
        narrow162 (A 3 5) (L 3 5) (L 3 4) (n3r24) ((r.bounds 3 (by decide) 5).2.1) (n3r17) (r.low 3 (by decide) 4 (by decide) (by decide))
      have n3r29 : A 3 3=1 ∨ A 3 3=6 :=
        narrow163 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r88) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n3r19) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r30 : L 3 3=0 :=
        narrow164 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r88) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n3r19) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r31 : L 4 2=0 :=
        narrow165 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) ((r.bounds 4 (by decide) 2).2.1) (n3r19) (n0r21) (n0r55) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
      have n3r32 : A 4 3=12 :=
        narrow166 (A 4 3) (H 4 2) (H 4 3) (n3r19) (n0r21) (n3r20) (r.high 4 (by decide) 3 (by decide) (by decide))
      have n3r33 : H 3 5=1 :=
        narrow167 (A 3 5) (H 3 4) (H 3 5) (n3r28) ((r.bounds 3 (by decide) 4).2.2) ((r.bounds 3 (by decide) 5).2.2) (r.high 3 (by decide) 5 (by decide) (by decide))
      have n3r34 : A 2 4=9 ∨ (13≤A 2 4 ∧ A 2 4≤14) :=
        narrow168 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n2r4) ((r.bounds 2 (by decide) 3).2.1) (n2r12) (n2r5) (n3r29) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r35 : A 3 3=6 :=
        narrow169 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n3r29) (n3r30) (n0r17) (n3r32) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
      have n3r36 : A 3 4=4 :=
        narrow170 (A 3 4) (L 3 4) (L 3 3) (n3r16) (n3r17) (n3r30) (r.low 3 (by decide) 3 (by decide) (by decide))
      have n3r37 : False :=
        narrow171 (A 4 3) (L 4 3) (L 4 2) (n3r32) (n3r18) (n3r31) (r.low 4 (by decide) 2 (by decide) (by decide))
      exact n3r37
    ·
      have n4r0 : (3≤A 4 4 ∧ A 4 4≤6) ∨ (13≤A 4 4 ∧ A 4 4≤16) :=
        narrow172 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r89) ((r.bounds 4 (by decide) 3).2.1) (n0r109) ((r.bounds 4 (by decide) 3).2.2) (choice2b) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
      have n4r1 : A 5 4=3 ∨ (7≤A 5 4 ∧ A 5 4≤8) ∨ (12≤A 5 4 ∧ A 5 4≤13) :=
        narrow173 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n4r0) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 5).1) ((r.bounds 4 (by decide) 4).2.2) (n0r116) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
      have n4r2 : (14≤A 6 3 ∧ A 6 3≤15) :=
        narrow174 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (choice2b) ((r.bounds 5 (by decide) 3).2.1) (n0r73) (n0r76) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
      have n4r3 : L 6 2=1 :=
        narrow175 (A 6 3) (L 6 3) (L 6 2) (n4r2) ((r.bounds 6 (by decide) 3).2.1) ((r.bounds 6 (by decide) 2).2.1) (r.low 6 (by decide) 2 (by decide) (by decide))
      have n4r4 : A 6 3=14 :=
        narrow176 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) (n4r3) (n4r2) (n0r30) (n0r59) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
      have n4r5 : H 6 3=1 :=
        narrow177 (A 6 3) (H 6 2) (H 6 3) (n4r4) (n0r30) ((r.bounds 6 (by decide) 3).2.2) (r.high 6 (by decide) 3 (by decide) (by decide))
      have n4r6 : (5≤A 6 4 ∧ A 6 4≤6) ∨ (15≤A 6 4 ∧ A 6 4≤16) :=
        narrow178 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n4r4) ((r.bounds 6 (by decide) 3).2.1) (n0r110) (n4r5) (n0r94) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
      have n4r7 : (1≤A 6 5 ∧ A 6 5≤9) ∨ (11≤A 6 5 ∧ A 6 5≤18) :=
        narrow141 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n4r6) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 5).1) ((r.bounds 6 (by decide) 4).2.2) (n0r117) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
      have n4r8 : (9≤A 7 4 ∧ A 7 4≤12) ∨ (14≤A 7 4 ∧ A 7 4≤16) :=
        narrow142 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n4r6) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 5).1) ((r.bounds 6 (by decide) 4).2.2) (n0r117) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
      have n4r9 : A 8 4≤5 ∨ (10≤A 8 4 ∧ A 8 4≤14) :=
        narrow143 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n4r8) ((r.bounds 7 (by decide) 4).2.1) (n0r93) (n0r99) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
      have n4r10 : (1≤A 3 4 ∧ A 3 4≤3) ∨ (6≤A 3 4 ∧ A 3 4≤8) ∨ (11≤A 3 4 ∧ A 3 4≤13) ∨ (16≤A 3 4 ∧ A 3 4≤18) :=
        narrow179 (A 3 4) (L 3 4) (H 3 3) (A 4 4) ((r.bounds 3 (by decide) 4).1) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n4r0) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
      have n4r11 : L 5 3=0 :=
        narrow180 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (choice2b) ((r.bounds 5 (by decide) 3).2.1) (n0r73) (n4r4) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
      have n4r12 : A 5 4=3 ∨ (7≤A 5 4 ∧ A 5 4≤8) :=
        narrow181 (A 5 4) (L 5 4) (L 5 3) (n4r1) ((r.bounds 5 (by decide) 4).2.1) (n4r11) (r.low 5 (by decide) 3 (by decide) (by decide))
      have n4r13 : A 4 5≤5 ∨ (9≤A 4 5 ∧ A 4 5≤15) :=
        narrow182 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n4r0) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 5).1) ((r.bounds 4 (by decide) 4).2.2) (n4r12) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
      have n4r14 : H 5 4=0 :=
        narrow183 (A 5 4) (H 5 3) (H 5 4) (n4r12) (n0r90) ((r.bounds 5 (by decide) 4).2.2) (r.high 5 (by decide) 4 (by decide) (by decide))
      have n4r15 : A 6 4=6 ∨ (15≤A 6 4 ∧ A 6 4≤16) :=
        narrow184 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n4r12) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n4r6) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
      have n4r16 : A 3 5≤2 ∨ (4≤A 3 5 ∧ A 3 5≤7) ∨ (9≤A 3 5 ∧ A 3 5≤12) ∨ (14≤A 3 5 ∧ A 3 5≤17) :=
        narrow185 (A 3 5) (L 3 5) (H 3 4) (A 4 5) ((r.bounds 3 (by decide) 5).1) ((r.bounds 3 (by decide) 5).2.1) ((r.bounds 3 (by decide) 4).2.2) (n4r13) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
      have branch4 : L 4 2=0 ∨ L 4 2=1 := by
        have hdomain := (r.bounds 4 (by decide) 2).2.1
        omega
      rcases branch4 with choice4a | choice4b
      ·
        have n5r0 : A 4 3=2 :=
          narrow186 (A 4 3) (L 4 3) (L 4 2) (n0r89) ((r.bounds 4 (by decide) 3).2.1) (choice4a) (r.low 4 (by decide) 2 (by decide) (by decide))
        have n5r1 : H 4 3=0 :=
          narrow108 (A 4 3) (H 4 2) (H 4 3) (n5r0) (n0r21) ((r.bounds 4 (by decide) 3).2.2) (r.high 4 (by decide) 3 (by decide) (by decide))
        have n5r2 : (4≤A 4 4 ∧ A 4 4≤5) ∨ (14≤A 4 4 ∧ A 4 4≤15) :=
          narrow187 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n5r0) ((r.bounds 4 (by decide) 3).2.1) (n4r0) (n5r1) (choice2b) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
        have n5r3 : A 4 5≤4 ∨ (10≤A 4 5 ∧ A 4 5≤14) :=
          narrow188 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n5r2) ((r.bounds 4 (by decide) 4).2.1) (n4r13) ((r.bounds 4 (by decide) 4).2.2) (n4r12) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r4 : (7≤A 5 4 ∧ A 5 4≤8) :=
          narrow189 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n5r2) ((r.bounds 4 (by decide) 4).2.1) (n4r13) ((r.bounds 4 (by decide) 4).2.2) (n4r12) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r5 : A 5 5≤14 :=
          narrow190 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n5r3) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 6).1) ((r.bounds 4 (by decide) 5).2.2) ((r.bounds 5 (by decide) 5).1) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n5r6 : (15≤A 6 4 ∧ A 6 4≤16) :=
          narrow191 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n5r4) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n4r15) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r7 : L 6 3=1 :=
          narrow192 (A 6 4) (L 6 4) (L 6 3) (n5r6) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 3).2.1) (r.low 6 (by decide) 3 (by decide) (by decide))
        have n5r8 : A 6 4=15 :=
          narrow193 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n4r4) (n5r7) (n5r6) (n4r5) (n0r94) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
        have n5r9 : H 6 4=1 :=
          narrow194 (A 6 4) (H 6 3) (H 6 4) (n5r8) (n4r5) ((r.bounds 6 (by decide) 4).2.2) (r.high 6 (by decide) 4 (by decide) (by decide))
        have n5r10 : (2≤A 6 5 ∧ A 6 5≤8) ∨ (12≤A 6 5 ∧ A 6 5≤18) :=
          narrow195 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n5r8) ((r.bounds 6 (by decide) 4).2.1) (n4r7) (n5r9) (n4r8) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r11 : (9≤A 7 4 ∧ A 7 4≤12) ∨ (14≤A 7 4 ∧ A 7 4≤15) :=
          narrow196 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n5r8) ((r.bounds 6 (by decide) 4).2.1) (n4r7) (n5r9) (n4r8) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r12 : (2≤A 7 5 ∧ A 7 5≤18) :=
          narrow197 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n5r10) ((r.bounds 6 (by decide) 5).2.1) ((r.bounds 6 (by decide) 6).1) ((r.bounds 6 (by decide) 5).2.2) ((r.bounds 7 (by decide) 5).1) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
        have n5r13 : A 8 4≤5 ∨ (10≤A 8 4 ∧ A 8 4≤12) :=
          narrow198 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n5r11) ((r.bounds 7 (by decide) 4).2.1) (n0r93) (n4r9) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r14 : A 3 3=1 :=
          narrow199 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r88) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n5r0) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
        have n5r15 : L 3 3=0 :=
          narrow200 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r88) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n5r0) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
        have n5r16 : A 3 4=2 ∨ A 3 4=7 ∨ A 3 4=12 ∨ A 3 4=17 :=
          narrow201 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n4r10) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n5r2) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r17 : A 5 4=7 :=
          narrow202 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n5r4) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n5r8) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r18 : L 5 4=1 :=
          narrow203 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n5r4) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n5r8) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r19 : (1≤A 5 5 ∧ A 5 5≤4) ∨ (6≤A 5 5 ∧ A 5 5≤9) ∨ (11≤A 5 5 ∧ A 5 5≤14) :=
          narrow204 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n5r5) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n5r10) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
        have n5r20 : L 2 3=0 :=
          narrow205 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n2r4) ((r.bounds 2 (by decide) 3).2.1) (n2r12) (n2r5) (n5r14) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
        have n5r21 : A 2 4=9 :=
          narrow206 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n2r4) ((r.bounds 2 (by decide) 3).2.1) (n2r12) (n2r5) (n5r14) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
        have n5r22 : A 3 4=2 ∨ A 3 4=7 :=
          narrow207 (A 3 4) (L 3 4) (L 3 3) (n5r16) ((r.bounds 3 (by decide) 4).2.1) (n5r15) (r.low 3 (by decide) 3 (by decide) (by decide))
        have n5r23 : L 2 4=1 :=
          narrow208 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n5r21) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 5).1) (n2r13) (n5r22) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r24 : A 2 5=1 ∨ A 2 5=6 ∨ A 2 5=11 ∨ A 2 5=16 :=
          narrow209 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n5r21) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 5).1) (n2r13) (n5r22) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r25 : H 3 4=0 :=
          narrow210 (A 3 4) (H 3 3) (H 3 4) (n5r22) (n0r87) ((r.bounds 3 (by decide) 4).2.2) (r.high 3 (by decide) 4 (by decide) (by decide))
        have n5r26 : A 4 5≤3 ∨ (10≤A 4 5 ∧ A 4 5≤13) :=
          narrow211 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n5r2) ((r.bounds 4 (by decide) 4).2.1) (n5r3) ((r.bounds 4 (by decide) 4).2.2) (n5r17) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
        have n5r27 : A 5 5=9 ∨ (11≤A 5 5 ∧ A 5 5≤14) :=
          narrow212 (A 5 5) (L 5 5) (L 5 4) (n5r19) ((r.bounds 5 (by decide) 5).2.1) (n5r18) (r.low 5 (by decide) 4 (by decide) (by decide))
        have n5r28 : (4≤A 4 6 ∧ A 4 6≤9) ∨ (14≤A 4 6 ∧ A 4 6≤18) :=
          narrow213 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n5r26) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 6).1) ((r.bounds 4 (by decide) 5).2.2) (n5r27) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n5r29 : A 5 5=9 ∨ (11≤A 5 5 ∧ A 5 5≤13) :=
          narrow214 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n5r26) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 6).1) ((r.bounds 4 (by decide) 5).2.2) (n5r27) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n5r30 : (2≤A 6 5 ∧ A 6 5≤7) ∨ A 6 5=18 :=
          narrow215 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n5r29) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n5r10) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
        have n5r31 : False :=
          narrow216 (A 2 4) (L 2 4) (L 2 3) (n5r21) (n5r23) (n5r20) (r.low 2 (by decide) 3 (by decide) (by decide))
        exact n5r31
      ·
        have n6r0 : (11≤A 4 3 ∧ A 4 3≤12) :=
          narrow217 (A 4 3) (L 4 3) (L 4 2) (n0r89) ((r.bounds 4 (by decide) 3).2.1) (choice4b) (r.low 4 (by decide) 2 (by decide) (by decide))
        have n6r1 : A 4 3=11 :=
          narrow114 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) (choice4b) (n6r0) (n0r21) (n0r55) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
        have n6r2 : H 4 3=1 :=
          narrow115 (A 4 3) (H 4 2) (H 4 3) (n6r1) (n0r21) ((r.bounds 4 (by decide) 3).2.2) (r.high 4 (by decide) 3 (by decide) (by decide))
        have n6r3 : (4≤A 4 4 ∧ A 4 4≤5) ∨ (14≤A 4 4 ∧ A 4 4≤15) :=
          narrow218 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n6r1) ((r.bounds 4 (by decide) 3).2.1) (n4r0) (n6r2) (choice2b) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
        have n6r4 : A 4 5≤4 ∨ (10≤A 4 5 ∧ A 4 5≤14) :=
          narrow188 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n6r3) ((r.bounds 4 (by decide) 4).2.1) (n4r13) ((r.bounds 4 (by decide) 4).2.2) (n4r12) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r5 : (7≤A 5 4 ∧ A 5 4≤8) :=
          narrow189 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n6r3) ((r.bounds 4 (by decide) 4).2.1) (n4r13) ((r.bounds 4 (by decide) 4).2.2) (n4r12) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r6 : A 5 5≤14 :=
          narrow190 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n6r4) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 6).1) ((r.bounds 4 (by decide) 5).2.2) ((r.bounds 5 (by decide) 5).1) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r7 : (15≤A 6 4 ∧ A 6 4≤16) :=
          narrow191 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n6r5) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n4r15) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r8 : L 6 3=1 :=
          narrow192 (A 6 4) (L 6 4) (L 6 3) (n6r7) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 3).2.1) (r.low 6 (by decide) 3 (by decide) (by decide))
        have n6r9 : A 6 4=15 :=
          narrow193 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n4r4) (n6r8) (n6r7) (n4r5) (n0r94) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
        have n6r10 : H 6 4=1 :=
          narrow194 (A 6 4) (H 6 3) (H 6 4) (n6r9) (n4r5) ((r.bounds 6 (by decide) 4).2.2) (r.high 6 (by decide) 4 (by decide) (by decide))
        have n6r11 : (2≤A 6 5 ∧ A 6 5≤8) ∨ (12≤A 6 5 ∧ A 6 5≤18) :=
          narrow195 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n6r9) ((r.bounds 6 (by decide) 4).2.1) (n4r7) (n6r10) (n4r8) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r12 : (9≤A 7 4 ∧ A 7 4≤12) ∨ (14≤A 7 4 ∧ A 7 4≤15) :=
          narrow196 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n6r9) ((r.bounds 6 (by decide) 4).2.1) (n4r7) (n6r10) (n4r8) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r13 : (2≤A 7 5 ∧ A 7 5≤18) :=
          narrow197 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n6r11) ((r.bounds 6 (by decide) 5).2.1) ((r.bounds 6 (by decide) 6).1) ((r.bounds 6 (by decide) 5).2.2) ((r.bounds 7 (by decide) 5).1) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r14 : A 8 4≤5 ∨ (10≤A 8 4 ∧ A 8 4≤12) :=
          narrow198 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n6r12) ((r.bounds 7 (by decide) 4).2.1) (n0r93) (n4r9) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r15 : A 3 3=5 :=
          narrow219 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r88) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n6r1) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
        have n6r16 : L 3 3=1 :=
          narrow220 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r88) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n6r1) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
        have n6r17 : A 3 4=2 ∨ A 3 4=7 ∨ A 3 4=12 ∨ A 3 4=17 :=
          narrow201 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n4r10) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n6r3) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r18 : A 5 4=7 :=
          narrow202 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n6r5) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n6r9) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r19 : L 5 4=1 :=
          narrow203 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n6r5) ((r.bounds 5 (by decide) 4).2.1) (n0r90) (n6r9) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r20 : (1≤A 5 5 ∧ A 5 5≤4) ∨ (6≤A 5 5 ∧ A 5 5≤9) ∨ (11≤A 5 5 ∧ A 5 5≤14) :=
          narrow204 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n6r6) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n6r11) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r21 : (12≤A 2 4 ∧ A 2 4≤13) :=
          narrow221 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n2r4) ((r.bounds 2 (by decide) 3).2.1) (n2r12) (n2r5) (n6r15) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
        have n6r22 : A 3 4=12 ∨ A 3 4=17 :=
          narrow222 (A 3 4) (L 3 4) (L 3 3) (n6r17) ((r.bounds 3 (by decide) 4).2.1) (n6r16) (r.low 3 (by decide) 3 (by decide) (by decide))
        have n6r23 : (7≤A 2 5 ∧ A 2 5≤8) ∨ (17≤A 2 5 ∧ A 2 5≤18) :=
          narrow223 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n6r21) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 5).1) (n2r13) (n6r22) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r24 : A 3 4=12 :=
          narrow224 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n6r21) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 5).1) (n2r13) (n6r22) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r25 : H 3 4=1 :=
          narrow225 (A 3 4) (H 3 3) (H 3 4) (n6r24) (n0r87) ((r.bounds 3 (by decide) 4).2.2) (r.high 3 (by decide) 4 (by decide) (by decide))
        have n6r26 : (4≤A 4 4 ∧ A 4 4≤5) :=
          narrow226 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n6r24) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n6r3) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r27 : A 4 5≤3 ∨ (10≤A 4 5 ∧ A 4 5≤13) :=
          narrow227 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n6r26) ((r.bounds 4 (by decide) 4).2.1) (n6r4) ((r.bounds 4 (by decide) 4).2.2) (n6r18) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r28 : A 5 5=9 ∨ (11≤A 5 5 ∧ A 5 5≤14) :=
          narrow212 (A 5 5) (L 5 5) (L 5 4) (n6r20) ((r.bounds 5 (by decide) 5).2.1) (n6r19) (r.low 5 (by decide) 4 (by decide) (by decide))
        have n6r29 : (4≤A 4 6 ∧ A 4 6≤9) ∨ (14≤A 4 6 ∧ A 4 6≤18) :=
          narrow213 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n6r27) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 6).1) ((r.bounds 4 (by decide) 5).2.2) (n6r28) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r30 : A 5 5=9 ∨ (11≤A 5 5 ∧ A 5 5≤13) :=
          narrow214 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n6r27) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 6).1) ((r.bounds 4 (by decide) 5).2.2) (n6r28) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r31 : (2≤A 6 5 ∧ A 6 5≤7) ∨ A 6 5=18 :=
          narrow215 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n6r30) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n6r11) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r32 : A 1 4=6 :=
          narrow228 (A 1 4) (L 1 4) (H 1 3) (A 2 4) (n2r9) ((r.bounds 1 (by decide) 4).2.1) (n0r104) (n6r21) (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r33 : L 2 3=1 :=
          narrow229 (A 2 4) (L 2 4) (L 2 3) (n6r21) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 3).2.1) (r.low 2 (by decide) 3 (by decide) (by decide))
        have n6r34 : A 2 4=12 :=
          narrow230 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n2r4) (n6r33) (n6r21) (n2r5) (n6r15) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
        have n6r35 : (3≤A 1 5 ∧ A 1 5≤4) ∨ (8≤A 1 5 ∧ A 1 5≤9) ∨ (13≤A 1 5 ∧ A 1 5≤14) ∨ A 1 5=18 :=
          narrow231 (A 1 5) (L 1 5) (H 1 4) (A 2 5) ((r.bounds 1 (by decide) 5).1) ((r.bounds 1 (by decide) 5).2.1) (n2r11) (n6r23) (r.odd 1 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r36 : L 2 4=1 :=
          narrow232 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n6r34) ((r.bounds 2 (by decide) 4).2.1) (n6r23) (n2r13) (n6r24) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r37 : A 2 5=8 ∨ A 2 5=18 :=
          narrow233 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n6r34) ((r.bounds 2 (by decide) 4).2.1) (n6r23) (n2r13) (n6r24) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r38 : (9≤A 3 5 ∧ A 3 5≤12) ∨ (14≤A 3 5 ∧ A 3 5≤17) :=
          narrow234 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r37) ((r.bounds 2 (by decide) 5).2.1) ((r.bounds 2 (by decide) 6).1) ((r.bounds 2 (by decide) 5).2.2) (n4r16) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r39 : H 3 5=1 :=
          narrow102 (A 3 5) (H 3 4) (H 3 5) (n6r38) (n6r25) ((r.bounds 3 (by decide) 5).2.2) (r.high 3 (by decide) 5 (by decide) (by decide))
        have n6r40 : (9≤A 3 5 ∧ A 3 5≤11) ∨ (14≤A 3 5 ∧ A 3 5≤16) :=
          narrow235 (A 3 5) (L 3 5) (H 3 4) (A 4 5) (n6r38) ((r.bounds 3 (by decide) 5).2.1) (n6r25) (n6r27) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r41 : L 4 3=0 :=
          narrow137 (A 4 4) (L 4 4) (L 4 3) (n6r26) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 3).2.1) (r.low 4 (by decide) 3 (by decide) (by decide))
        have n6r42 : A 4 4=5 :=
          narrow236 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n6r1) (n6r41) (n6r26) (n6r2) (choice2b) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
        have n6r43 : H 4 4=0 :=
          narrow139 (A 4 4) (H 4 3) (H 4 4) (n6r42) (n6r2) ((r.bounds 4 (by decide) 4).2.2) (r.high 4 (by decide) 4 (by decide) (by decide))
        have n6r44 : (1≤A 4 5 ∧ A 4 5≤2) ∨ (11≤A 4 5 ∧ A 4 5≤12) :=
          narrow237 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n6r42) ((r.bounds 4 (by decide) 4).2.1) (n6r27) (n6r43) (n6r18) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r45 : (1≤A 3 6 ∧ A 3 6≤4) ∨ (6≤A 3 6 ∧ A 3 6≤9) ∨ (11≤A 3 6 ∧ A 3 6≤14) ∨ (16≤A 3 6 ∧ A 3 6≤18) :=
          narrow238 (A 3 6) (L 3 6) (H 3 5) (A 4 6) ((r.bounds 3 (by decide) 6).1) ((r.bounds 3 (by decide) 6).2.1) (n6r39) (n6r29) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
        have n6r46 : (5≤A 4 6 ∧ A 4 6≤9) ∨ (15≤A 4 6 ∧ A 4 6≤18) :=
          narrow239 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n6r44) ((r.bounds 4 (by decide) 5).2.1) (n6r29) ((r.bounds 4 (by decide) 5).2.2) (n6r30) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r47 : A 5 5=9 ∨ (11≤A 5 5 ∧ A 5 5≤12) :=
          narrow240 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n6r44) ((r.bounds 4 (by decide) 5).2.1) (n6r29) ((r.bounds 4 (by decide) 5).2.2) (n6r30) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r48 : (2≤A 6 5 ∧ A 6 5≤5) ∨ A 6 5=18 :=
          narrow241 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n6r47) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n6r31) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r49 : A 0 5=0 ∨ (9≤A 0 5 ∧ A 0 5≤10) :=
          narrow242 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n2r0) ((r.bounds 0 (by decide) 4).2.1) (n2r10) (n0r105) (n6r32) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r50 : L 1 4=0 :=
          narrow243 (A 1 4) (L 1 4) (H 1 3) (A 2 4) (n6r32) ((r.bounds 1 (by decide) 4).2.1) (n0r104) (n6r34) (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r51 : (3≤A 1 5 ∧ A 1 5≤4) ∨ (8≤A 1 5 ∧ A 1 5≤9) :=
          narrow244 (A 1 5) (L 1 5) (L 1 4) (n6r35) ((r.bounds 1 (by decide) 5).2.1) (n6r50) (r.low 1 (by decide) 4 (by decide) (by decide))
        have n6r52 : H 1 5=0 :=
          narrow245 (A 1 5) (H 1 4) (H 1 5) (n6r51) (n2r11) ((r.bounds 1 (by decide) 5).2.2) (r.high 1 (by decide) 5 (by decide) (by decide))
        have n6r53 : A 1 5=4 ∨ A 1 5=9 :=
          narrow246 (A 1 5) (L 1 5) (H 1 4) (A 2 5) (n6r51) ((r.bounds 1 (by decide) 5).2.1) (n2r11) (n6r37) (r.odd 1 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r54 : L 1 5=0 :=
          narrow247 (A 1 5) (L 1 5) (H 1 4) (A 2 5) (n6r51) ((r.bounds 1 (by decide) 5).2.1) (n2r11) (n6r37) (r.odd 1 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r55 : A 2 5=18 :=
          narrow248 (A 2 5) (L 2 5) (L 2 4) (n6r37) ((r.bounds 2 (by decide) 5).2.1) (n6r36) (r.low 2 (by decide) 4 (by decide) (by decide))
        have n6r56 : A 3 5=10 ∨ A 3 5=15 :=
          narrow249 (A 3 5) (L 3 5) (H 3 4) (A 4 5) (n6r40) ((r.bounds 3 (by decide) 5).2.1) (n6r25) (n6r44) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r57 : L 3 4=1 :=
          narrow250 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n6r24) ((r.bounds 3 (by decide) 4).2.1) (n0r87) (n6r42) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
        have n6r58 : (2≤A 3 6 ∧ A 3 6≤4) ∨ (7≤A 3 6 ∧ A 3 6≤9) ∨ (12≤A 3 6 ∧ A 3 6≤14) ∨ (17≤A 3 6 ∧ A 3 6≤18) :=
          narrow251 (A 3 6) (L 3 6) (H 3 5) (A 4 6) (n6r45) ((r.bounds 3 (by decide) 6).2.1) (n6r39) (n6r46) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
        have n6r59 : A 0 6=0 ∨ (2≤A 0 6 ∧ A 0 6≤4) ∨ (7≤A 0 6 ∧ A 0 6≤10) ∨ (12≤A 0 6 ∧ A 0 6≤14) ∨ (17≤A 0 6 ∧ A 0 6≤18) :=
          narrow252 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n6r49) ((r.bounds 0 (by decide) 5).2.1) ((r.bounds 0 (by decide) 6).1) ((r.bounds 0 (by decide) 5).2.2) (n6r53) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r60 : A 1 5=9 :=
          narrow253 (A 1 5) (L 1 5) (H 1 4) (A 2 5) (n6r53) (n6r54) (n2r11) (n6r55) (r.odd 1 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r61 : A 1 6≤9 :=
          narrow000 (A 1 6) (L 1 6) (L 1 5) ((r.bounds 1 (by decide) 6).1) ((r.bounds 1 (by decide) 6).2.1) (n6r54) (r.low 1 (by decide) 5 (by decide) (by decide))
        have n6r62 : H 2 5=1 :=
          narrow254 (A 2 5) (H 2 4) (H 2 5) (n6r55) (n2r13) ((r.bounds 2 (by decide) 5).2.2) (r.high 2 (by decide) 5 (by decide) (by decide))
        have n6r63 : A 2 6≤1 ∨ (5≤A 2 6 ∧ A 2 6≤6) ∨ (10≤A 2 6 ∧ A 2 6≤11) ∨ (15≤A 2 6 ∧ A 2 6≤16) :=
          narrow255 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) ((r.bounds 2 (by decide) 5).2.1) ((r.bounds 2 (by decide) 6).1) (n6r62) (n6r56) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r64 : (2≤A 3 6 ∧ A 3 6≤4) ∨ (7≤A 3 6 ∧ A 3 6≤9) ∨ (12≤A 3 6 ∧ A 3 6≤14) :=
          narrow256 (A 2 6) (L 2 6) (A 2 7) (H 2 6) (A 3 6) (n6r63) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 7).1) ((r.bounds 2 (by decide) 6).2.2) (n6r58) (r.even 2 (by decide) (by decide) 6 (by decide) (by decide))
        have n6r65 : A 0 6=0 ∨ (7≤A 0 6 ∧ A 0 6≤10) ∨ (17≤A 0 6 ∧ A 0 6≤18) :=
          narrow257 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n6r49) ((r.bounds 0 (by decide) 5).2.1) (n6r59) ((r.bounds 0 (by decide) 5).2.2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
        have n6r66 : H 1 6=0 :=
          narrow013 (A 1 6) (H 1 5) (H 1 6) (n6r61) (n6r52) ((r.bounds 1 (by decide) 6).2.2) (r.high 1 (by decide) 6 (by decide) (by decide))
        have n6r67 : A 1 6=0 ∨ (2≤A 1 6 ∧ A 1 6≤3) ∨ A 1 6=5 ∨ (7≤A 1 6 ∧ A 1 6≤8) :=
          narrow258 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n6r61) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n6r63) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
        have branch6 : A 3 5=10 ∨ A 3 5=15 := by
          have hdomain := n6r56
          omega
        rcases branch6 with choice6a | choice6b
        ·
          have n7r0 : A 2 6≤1 ∨ (10≤A 2 6 ∧ A 2 6≤11) :=
            narrow259 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) ((r.bounds 2 (by decide) 5).2.1) (n6r63) (n6r62) (choice6a) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
          have n7r1 : (2≤A 3 6 ∧ A 3 6≤4) ∨ (7≤A 3 6 ∧ A 3 6≤9) :=
            narrow260 (A 2 6) (L 2 6) (A 2 7) (H 2 6) (A 3 6) (n7r0) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 7).1) ((r.bounds 2 (by decide) 6).2.2) (n6r64) (r.even 2 (by decide) (by decide) 6 (by decide) (by decide))
          have n7r2 : (1≤A 4 5 ∧ A 4 5≤2) :=
            narrow261 (A 3 5) (L 3 5) (H 3 4) (A 4 5) (choice6a) ((r.bounds 3 (by decide) 5).2.1) (n6r25) (n6r44) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
          have n7r3 : L 4 4=0 :=
            narrow106 (A 4 5) (L 4 5) (L 4 4) (n7r2) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 4).2.1) (r.low 4 (by decide) 4 (by decide) (by decide))
          have n7r4 : A 4 5=2 :=
            narrow262 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n6r42) (n7r3) (n7r2) (n6r43) (n6r18) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
          have n7r5 : H 4 5=0 :=
            narrow108 (A 4 5) (H 4 4) (H 4 5) (n7r4) (n6r43) ((r.bounds 4 (by decide) 5).2.2) (r.high 4 (by decide) 5 (by decide) (by decide))
          have n7r6 : (6≤A 4 6 ∧ A 4 6≤9) ∨ (16≤A 4 6 ∧ A 4 6≤18) :=
            narrow263 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n7r4) ((r.bounds 4 (by decide) 5).2.1) (n6r46) (n7r5) (n6r47) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
          have n7r7 : A 1 6=0 ∨ A 1 6=5 :=
            narrow264 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n6r67) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n7r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
          have n7r8 : L 3 5=1 :=
            narrow265 (A 3 5) (L 3 5) (H 3 4) (A 4 5) (choice6a) ((r.bounds 3 (by decide) 5).2.1) (n6r25) (n7r4) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
          have n7r9 : A 0 6=0 ∨ (9≤A 0 6 ∧ A 0 6≤10) :=
            narrow266 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n6r65) ((r.bounds 0 (by decide) 6).2.1) ((r.bounds 0 (by decide) 7).1) ((r.bounds 0 (by decide) 6).2.2) (n7r7) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
          have n7r10 : A 0 7=0 ∨ (3≤A 0 7 ∧ A 0 7≤5) ∨ (9≤A 0 7 ∧ A 0 7≤10) ∨ (13≤A 0 7 ∧ A 0 7≤15) :=
            narrow267 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n6r65) ((r.bounds 0 (by decide) 6).2.1) ((r.bounds 0 (by decide) 7).1) ((r.bounds 0 (by decide) 6).2.2) (n7r7) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
          have n7r11 : A 3 6=9 :=
            narrow268 (A 3 6) (L 3 6) (L 3 5) (n7r1) ((r.bounds 3 (by decide) 6).2.1) (n7r8) (r.low 3 (by decide) 5 (by decide) (by decide))
          have n7r12 : L 3 6=1 :=
            narrow269 (A 3 6) (L 3 6) (L 3 5) (n7r1) ((r.bounds 3 (by decide) 6).2.1) (n7r8) (r.low 3 (by decide) 5 (by decide) (by decide))
          have n7r13 : (6≤A 2 7 ∧ A 2 7≤9) ∨ (16≤A 2 7 ∧ A 2 7≤18) :=
            narrow270 (A 2 6) (L 2 6) (A 2 7) (H 2 6) (A 3 6) (n7r0) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 7).1) ((r.bounds 2 (by decide) 6).2.2) (n7r11) (r.even 2 (by decide) (by decide) 6 (by decide) (by decide))
          have n7r14 : H 3 6=1 :=
            narrow046 (A 3 6) (H 3 5) (H 3 6) (n7r11) (n6r39) ((r.bounds 3 (by decide) 6).2.2) (r.high 3 (by decide) 6 (by decide) (by decide))
          have n7r15 : False :=
            narrow271 (A 3 6) (L 3 6) (H 3 5) (A 4 6) (n7r11) (n7r12) (n6r39) (n7r6) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
          exact n7r15
        ·
          have n8r0 : (5≤A 2 6 ∧ A 2 6≤6) ∨ (15≤A 2 6 ∧ A 2 6≤16) :=
            narrow272 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) ((r.bounds 2 (by decide) 5).2.1) (n6r63) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
          have n8r1 : (7≤A 3 6 ∧ A 3 6≤9) ∨ (12≤A 3 6 ∧ A 3 6≤14) :=
            narrow273 (A 2 6) (L 2 6) (A 2 7) (H 2 6) (A 3 6) (n8r0) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 7).1) ((r.bounds 2 (by decide) 6).2.2) (n6r64) (r.even 2 (by decide) (by decide) 6 (by decide) (by decide))
          have n8r2 : (11≤A 4 5 ∧ A 4 5≤12) :=
            narrow274 (A 3 5) (L 3 5) (H 3 4) (A 4 5) (choice6b) ((r.bounds 3 (by decide) 5).2.1) (n6r25) (n6r44) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
          have n8r3 : L 4 4=1 :=
            narrow113 (A 4 5) (L 4 5) (L 4 4) (n8r2) ((r.bounds 4 (by decide) 5).2.1) ((r.bounds 4 (by decide) 4).2.1) (r.low 4 (by decide) 4 (by decide) (by decide))
          have n8r4 : A 4 5=11 :=
            narrow275 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n6r42) (n8r3) (n8r2) (n6r43) (n6r18) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
          have n8r5 : H 4 5=1 :=
            narrow115 (A 4 5) (H 4 4) (H 4 5) (n8r4) (n6r43) ((r.bounds 4 (by decide) 5).2.2) (r.high 4 (by decide) 5 (by decide) (by decide))
          have n8r6 : (6≤A 4 6 ∧ A 4 6≤8) ∨ (16≤A 4 6 ∧ A 4 6≤18) :=
            narrow276 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n8r4) ((r.bounds 4 (by decide) 5).2.1) (n6r46) (n8r5) (n6r47) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
          have n8r7 : A 5 5=9 ∨ A 5 5=11 :=
            narrow277 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n8r4) ((r.bounds 4 (by decide) 5).2.1) (n6r46) (n8r5) (n6r47) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
          have n8r8 : (6≤A 5 6 ∧ A 5 6≤18) :=
            narrow278 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (n8r6) ((r.bounds 4 (by decide) 6).2.1) ((r.bounds 4 (by decide) 7).1) ((r.bounds 4 (by decide) 6).2.2) ((r.bounds 5 (by decide) 6).1) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
          have n8r9 : (2≤A 6 5 ∧ A 6 5≤3) ∨ A 6 5=18 :=
            narrow279 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n8r7) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n6r48) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
          have n8r10 : (9≤A 7 4 ∧ A 7 4≤10) ∨ (14≤A 7 4 ∧ A 7 4≤15) :=
            narrow280 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n6r9) ((r.bounds 6 (by decide) 4).2.1) (n8r9) (n6r10) (n6r12) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
          have n8r11 : A 8 4≤2 ∨ (10≤A 8 4 ∧ A 8 4≤12) :=
            narrow281 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n8r10) ((r.bounds 7 (by decide) 4).2.1) (n0r93) (n6r14) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
          have n8r12 : (4≤A 9 3 ∧ A 9 3≤7) :=
            narrow282 (A 8 3) (L 8 3) (A 8 4) (H 8 3) (A 9 3) (n0r97) ((r.bounds 8 (by decide) 3).2.1) (n8r11) (n0r98) (n0r100) (r.even 8 (by decide) (by decide) 3 (by decide) (by decide))
          have n8r13 : A 9 4≤12 :=
            narrow283 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n8r11) ((r.bounds 8 (by decide) 4).2.1) ((r.bounds 8 (by decide) 5).1) ((r.bounds 8 (by decide) 4).2.2) (n0r114) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
          have n8r14 : (8≤A 10 3 ∧ A 10 3≤15) :=
            narrow284 (A 9 3) (L 9 3) (H 9 2) (A 10 3) (n8r12) ((r.bounds 9 (by decide) 3).2.1) (n0r43) (n0r102) (r.odd 9 (by decide) (by decide) 3 (by decide) (by decide))
          have n8r15 : (8≤A 11 2 ∧ A 11 2≤14) ∨ (16≤A 11 2 ∧ A 11 2≤18) :=
            narrow285 (A 10 2) (L 10 2) (A 10 3) (H 10 2) (A 11 2) (n0r46) ((r.bounds 10 (by decide) 2).2.1) (n8r14) (n0r47) (n0r48) (r.even 10 (by decide) (by decide) 2 (by decide) (by decide))
          have n8r16 : (2≤A 1 6 ∧ A 1 6≤3) ∨ (7≤A 1 6 ∧ A 1 6≤8) :=
            narrow286 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n6r67) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
          have n8r17 : L 3 5=0 :=
            narrow287 (A 3 5) (L 3 5) (H 3 4) (A 4 5) (choice6b) ((r.bounds 3 (by decide) 5).2.1) (n6r25) (n8r4) (r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))
          have n8r18 : (7≤A 3 6 ∧ A 3 6≤8) ∨ (12≤A 3 6 ∧ A 3 6≤13) :=
            narrow288 (A 3 6) (L 3 6) (H 3 5) (A 4 6) (n8r1) ((r.bounds 3 (by decide) 6).2.1) (n6r39) (n8r6) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
          have n8r19 : A 0 7≤3 ∨ (5≤A 0 7 ∧ A 0 7≤13) ∨ (15≤A 0 7 ∧ A 0 7≤18) :=
            narrow289 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n6r65) ((r.bounds 0 (by decide) 6).2.1) ((r.bounds 0 (by decide) 7).1) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
          have n8r20 : (7≤A 3 6 ∧ A 3 6≤8) :=
            narrow290 (A 3 6) (L 3 6) (L 3 5) (n8r18) ((r.bounds 3 (by decide) 6).2.1) (n8r17) (r.low 3 (by decide) 5 (by decide) (by decide))
          have n8r21 : A 2 7≤3 ∨ (9≤A 2 7 ∧ A 2 7≤13) :=
            narrow291 (A 2 6) (L 2 6) (A 2 7) (H 2 6) (A 3 6) (n8r0) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 7).1) ((r.bounds 2 (by decide) 6).2.2) (n8r20) (r.even 2 (by decide) (by decide) 6 (by decide) (by decide))
          have n8r22 : H 3 6=0 :=
            narrow292 (A 3 6) (H 3 5) (H 3 6) (n8r20) (n6r39) ((r.bounds 3 (by decide) 6).2.2) (r.high 3 (by decide) 6 (by decide) (by decide))
          have n8r23 : (16≤A 4 6 ∧ A 4 6≤18) :=
            narrow293 (A 3 6) (L 3 6) (H 3 5) (A 4 6) (n8r20) ((r.bounds 3 (by decide) 6).2.1) (n6r39) (n8r6) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
          have n8r24 : L 4 5=1 :=
            narrow294 (A 4 6) (L 4 6) (L 4 5) (n8r23) ((r.bounds 4 (by decide) 6).2.1) ((r.bounds 4 (by decide) 5).2.1) (r.low 4 (by decide) 5 (by decide) (by decide))
          have n8r25 : A 4 6=16 ∨ A 4 6=18 :=
            narrow295 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n8r4) (n8r24) (n8r23) (n8r5) (n8r7) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
          have n8r26 : H 4 6=1 :=
            narrow296 (A 4 6) (H 4 5) (H 4 6) (n8r25) (n8r5) ((r.bounds 4 (by decide) 6).2.2) (r.high 4 (by decide) 6 (by decide) (by decide))
          have n8r27 : L 3 6=1 :=
            narrow297 (A 3 6) (L 3 6) (H 3 5) (A 4 6) (n8r20) ((r.bounds 3 (by decide) 6).2.1) (n6r39) (n8r25) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
          have branch8 : A 4 6=16 ∨ A 4 6=18 := by
            have hdomain := n8r25
            omega
          rcases branch8 with choice8a | choice8b
          ·
            have n9r0 : A 3 6=7 :=
              narrow298 (A 3 6) (L 3 6) (H 3 5) (A 4 6) (n8r20) (n8r27) (n6r39) (choice8a) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
            have n9r1 : A 5 5=9 :=
              narrow299 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n8r4) (n8r24) (choice8a) (n8r5) (n8r7) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
            have n9r2 : (6≤A 5 6 ∧ A 5 6≤16) :=
              narrow300 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8a) ((r.bounds 4 (by decide) 6).2.1) ((r.bounds 4 (by decide) 7).1) (n8r26) (n8r8) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
            have n9r3 : L 5 5=1 :=
              narrow066 (A 5 5) (L 5 5) (L 5 4) (n9r1) ((r.bounds 5 (by decide) 5).2.1) (n6r19) (r.low 5 (by decide) 4 (by decide) (by decide))
            have n9r4 : (9≤A 5 6 ∧ A 5 6≤16) :=
              narrow301 (A 5 6) (L 5 6) (L 5 5) (n9r2) ((r.bounds 5 (by decide) 6).2.1) (n9r3) (r.low 5 (by decide) 5 (by decide) (by decide))
            have n9r5 : H 5 5=0 :=
              narrow053 (A 5 5) (H 5 4) (H 5 5) (n9r1) (n4r14) ((r.bounds 5 (by decide) 5).2.2) (r.high 5 (by decide) 5 (by decide) (by decide))
            have n9r6 : False :=
              narrow302 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n9r1) (n9r3) (n4r14) (n8r9) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
            exact n9r6
          ·
            have n10r0 : A 3 6=8 :=
              narrow303 (A 3 6) (L 3 6) (H 3 5) (A 4 6) (n8r20) (n8r27) (n6r39) (choice8b) (r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))
            have n10r1 : A 5 5=11 :=
              narrow304 (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5) (n8r4) (n8r24) (choice8b) (n8r5) (n8r7) (r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
            have n10r2 : (8≤A 5 6 ∧ A 5 6≤18) :=
              narrow305 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) ((r.bounds 4 (by decide) 7).1) (n8r26) (n8r8) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
            have n10r3 : H 5 5=1 :=
              narrow115 (A 5 5) (H 5 4) (H 5 5) (n10r1) (n4r14) ((r.bounds 5 (by decide) 5).2.2) (r.high 5 (by decide) 5 (by decide) (by decide))
            have n10r4 : (2≤A 6 5 ∧ A 6 5≤3) :=
              narrow306 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n10r1) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n8r9) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
            have n10r5 : L 6 4=0 :=
              narrow307 (A 6 5) (L 6 5) (L 6 4) (n10r4) ((r.bounds 6 (by decide) 5).2.1) ((r.bounds 6 (by decide) 4).2.1) (r.low 6 (by decide) 4 (by decide) (by decide))
            have n10r6 : A 6 5=3 :=
              narrow308 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n6r9) (n10r5) (n10r4) (n6r10) (n8r10) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
            have n10r7 : A 7 4=9 :=
              narrow309 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n6r9) (n10r5) (n10r4) (n6r10) (n8r10) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
            have n10r8 : H 6 5=0 :=
              narrow310 (A 6 5) (H 6 4) (H 6 5) (n10r6) (n6r10) ((r.bounds 6 (by decide) 5).2.2) (r.high 6 (by decide) 5 (by decide) (by decide))
            have n10r9 : (3≤A 7 5 ∧ A 7 5≤13) :=
              narrow311 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) ((r.bounds 6 (by decide) 6).1) (n10r8) (n6r13) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
            have n10r10 : L 7 4=1 :=
              narrow066 (A 7 4) (L 7 4) (L 7 3) (n10r7) ((r.bounds 7 (by decide) 4).2.1) (n0r113) (r.low 7 (by decide) 3 (by decide) (by decide))
            have n10r11 : (9≤A 7 5 ∧ A 7 5≤13) :=
              narrow026 (A 7 5) (L 7 5) (L 7 4) (n10r9) ((r.bounds 7 (by decide) 5).2.1) (n10r10) (r.low 7 (by decide) 4 (by decide) (by decide))
            have n10r12 : A 8 4=0 :=
              narrow312 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n10r7) (n10r10) (n0r93) (n8r11) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
            have n10r13 : H 7 5=1 :=
              narrow313 (A 7 5) (H 7 4) (H 7 5) (n10r11) (n0r118) ((r.bounds 7 (by decide) 5).2.2) (r.high 7 (by decide) 5 (by decide) (by decide))
            have n10r14 : A 8 5≤9 :=
              narrow314 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n10r11) ((r.bounds 7 (by decide) 5).2.1) (n0r118) ((r.bounds 8 (by decide) 5).1) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
            have n10r15 : L 8 3=0 :=
              narrow315 (A 8 4) (L 8 4) (L 8 3) (n10r12) ((r.bounds 8 (by decide) 4).2.1) ((r.bounds 8 (by decide) 3).2.1) (r.low 8 (by decide) 3 (by decide) (by decide))
            have n10r16 : A 9 3=4 :=
              narrow316 (A 8 3) (L 8 3) (A 8 4) (H 8 3) (A 9 3) (n0r97) (n10r15) (n10r12) (n0r98) (n8r12) (r.even 8 (by decide) (by decide) 3 (by decide) (by decide))
            have n10r17 : H 8 4=0 :=
              narrow032 (A 8 4) (H 8 3) (H 8 4) (n10r12) (n0r98) ((r.bounds 8 (by decide) 4).2.2) (r.high 8 (by decide) 4 (by decide) (by decide))
            have n10r18 : A 9 4≤10 :=
              narrow317 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) ((r.bounds 8 (by decide) 4).2.1) (n10r14) (n10r17) (n8r13) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
            have n10r19 : H 8 5=0 :=
              narrow013 (A 8 5) (H 8 4) (H 8 5) (n10r14) (n10r17) ((r.bounds 8 (by decide) 5).2.2) (r.high 8 (by decide) 5 (by decide) (by decide))
            have n10r20 : (8≤A 10 3 ∧ A 10 3≤9) :=
              narrow318 (A 9 3) (L 9 3) (H 9 2) (A 10 3) (n10r16) ((r.bounds 9 (by decide) 3).2.1) (n0r43) (n8r14) (r.odd 9 (by decide) (by decide) 3 (by decide) (by decide))
            have n10r21 : (16≤A 11 2 ∧ A 11 2≤18) :=
              narrow319 (A 10 2) (L 10 2) (A 10 3) (H 10 2) (A 11 2) (n0r46) ((r.bounds 10 (by decide) 2).2.1) (n10r20) (n0r47) (n8r15) (r.even 10 (by decide) (by decide) 2 (by decide) (by decide))
            have n10r22 : H 10 3=0 :=
              narrow320 (A 10 3) (H 10 2) (H 10 3) (n10r20) (n0r47) ((r.bounds 10 (by decide) 3).2.2) (r.high 10 (by decide) 3 (by decide) (by decide))
            have n10r23 : A 2 7≤3 ∨ (10≤A 2 7 ∧ A 2 7≤13) :=
              narrow321 (A 2 6) (L 2 6) (A 2 7) (H 2 6) (A 3 6) (n8r0) ((r.bounds 2 (by decide) 6).2.1) (n8r21) ((r.bounds 2 (by decide) 6).2.2) (n10r0) (r.even 2 (by decide) (by decide) 6 (by decide) (by decide))
            have n10r24 : L 5 5=1 :=
              narrow322 (A 5 5) (L 5 5) (H 5 4) (A 6 5) (n10r1) ((r.bounds 5 (by decide) 5).2.1) (n4r14) (n10r6) (r.odd 5 (by decide) (by decide) 5 (by decide) (by decide))
            have n10r25 : (5≤A 6 6 ∧ A 6 6≤9) ∨ (15≤A 6 6 ∧ A 6 6≤18) :=
              narrow323 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) ((r.bounds 6 (by decide) 6).1) (n10r8) (n10r11) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
            have n10r26 : (9≤A 5 6 ∧ A 5 6≤18) :=
              narrow324 (A 5 6) (L 5 6) (L 5 5) (n10r2) ((r.bounds 5 (by decide) 6).2.1) (n10r24) (r.low 5 (by decide) 5 (by decide) (by decide))
            have n10r27 : A 5 6=9 ∨ (12≤A 5 6 ∧ A 5 6≤14) ∨ (17≤A 5 6 ∧ A 5 6≤18) :=
              narrow325 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n10r26) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n10r25) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
            have n10r28 : A 4 7=0 ∨ (2≤A 4 7 ∧ A 4 7≤5) ∨ (7≤A 4 7 ∧ A 4 7≤10) ∨ (12≤A 4 7 ∧ A 4 7≤15) ∨ (17≤A 4 7 ∧ A 4 7≤18) :=
              narrow326 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) ((r.bounds 4 (by decide) 7).1) (n8r26) (n10r27) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
            have n10r29 : H 5 6=1 :=
              narrow327 (A 5 6) (H 5 5) (H 5 6) (n10r27) (n10r3) ((r.bounds 5 (by decide) 6).2.2) (r.high 5 (by decide) 6 (by decide) (by decide))
            have branch10 : A 10 3=8 ∨ A 10 3=9 := by
              have hdomain := n10r20
              omega
            rcases branch10 with choice10a | choice10b
            ·
              have n11r0 : L 9 3=0 :=
                narrow328 (A 9 3) (L 9 3) (H 9 2) (A 10 3) (n10r16) ((r.bounds 9 (by decide) 3).2.1) (n0r43) (choice10a) (r.odd 9 (by decide) (by decide) 3 (by decide) (by decide))
              have n11r1 : L 10 2=0 :=
                narrow329 (A 10 3) (L 10 3) (L 10 2) (choice10a) ((r.bounds 10 (by decide) 3).2.1) ((r.bounds 10 (by decide) 2).2.1) (r.low 10 (by decide) 2 (by decide) (by decide))
              have n11r2 : A 11 2=16 :=
                narrow330 (A 10 2) (L 10 2) (A 10 3) (H 10 2) (A 11 2) (n0r46) (n11r1) (choice10a) (n0r47) (n10r21) (r.even 10 (by decide) (by decide) 2 (by decide) (by decide))
              have n11r3 : (8≤A 11 3 ∧ A 11 3≤18) :=
                narrow036 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) ((r.bounds 10 (by decide) 3).2.1) ((r.bounds 10 (by decide) 4).1) (n10r22) (terminal3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
              have n11r4 : A 9 4≤9 :=
                narrow011 (A 9 4) (L 9 4) (L 9 3) (n10r18) ((r.bounds 9 (by decide) 4).2.1) (n11r0) (r.low 9 (by decide) 3 (by decide) (by decide))
              have n11r5 : H 9 4=0 :=
                narrow013 (A 9 4) (H 9 3) (H 9 4) (n11r4) (n0r101) ((r.bounds 9 (by decide) 4).2.2) (r.high 9 (by decide) 4 (by decide) (by decide))
              have branch11 : L 10 3=0 ∨ L 10 3=1 := by
                have hdomain := (r.bounds 10 (by decide) 3).2.1
                omega
              rcases branch11 with choice11a | choice11b
              ·
                have n12r0 : A 10 4≤9 :=
                  narrow000 (A 10 4) (L 10 4) (L 10 3) ((r.bounds 10 (by decide) 4).1) ((r.bounds 10 (by decide) 4).2.1) (choice11a) (r.low 10 (by decide) 3 (by decide) (by decide))
                have n12r1 : (8≤A 11 3 ∧ A 11 3≤17) :=
                  narrow331 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11a) (n12r0) (n10r22) (n11r3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                have n12r2 : H 10 4=0 :=
                  narrow013 (A 10 4) (H 10 3) (H 10 4) (n12r0) (n10r22) ((r.bounds 10 (by decide) 4).2.2) (r.high 10 (by decide) 4 (by decide) (by decide))
                have n12r3 : A 9 4≤4 ∨ A 9 4=9 :=
                  narrow332 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n11r4) ((r.bounds 9 (by decide) 4).2.1) (n0r101) (n12r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                have n12r4 : A 8 5≤4 ∨ (8≤A 8 5 ∧ A 8 5≤9) :=
                  narrow333 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) ((r.bounds 8 (by decide) 4).2.1) (n10r14) (n10r17) (n12r3) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                have n12r5 : (9≤A 7 5 ∧ A 7 5≤11) ∨ A 7 5=13 :=
                  narrow334 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n10r11) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n12r4) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                have branch12 : L 0 4=0 ∨ L 0 4=1 := by
                  have hdomain := (r.bounds 0 (by decide) 4).2.1
                  omega
                rcases branch12 with choice12a | choice12b
                ·
                  have n13r0 : A 0 5=0 ∨ A 0 5=9 :=
                    narrow335 (A 0 5) (L 0 5) (L 0 4) (n6r49) ((r.bounds 0 (by decide) 5).2.1) (choice12a) (r.low 0 (by decide) 4 (by decide) (by decide))
                  have n13r1 : A 0 5=0 :=
                    narrow336 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n2r0) (choice12a) (n13r0) (n0r105) (n6r32) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
                  have n13r2 : H 0 5=0 :=
                    narrow003 (A 0 5) (H 0 4) (H 0 5) (n13r1) (n0r105) ((r.bounds 0 (by decide) 5).2.2) (r.high 0 (by decide) 5 (by decide) (by decide))
                  have n13r3 : (8≤A 0 6 ∧ A 0 6≤9) ∨ A 0 6=18 :=
                    narrow337 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) ((r.bounds 0 (by decide) 5).2.1) (n6r65) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                  have n13r4 : A 0 7≤3 ∨ (6≤A 0 7 ∧ A 0 7≤13) ∨ (16≤A 0 7 ∧ A 0 7≤18) :=
                    narrow338 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (n8r19) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have branch13 : L 8 4=0 ∨ L 8 4=1 := by
                    have hdomain := (r.bounds 8 (by decide) 4).2.1
                    omega
                  rcases branch13 with choice13a | choice13b
                  ·
                    have n14r0 : A 8 5≤4 ∨ A 8 5=9 :=
                      narrow339 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice13a) (n12r4) (n10r17) (n12r3) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                    have n14r1 : (9≤A 7 5 ∧ A 7 5≤11) :=
                      narrow340 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n12r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n14r0) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                    have n14r2 : (5≤A 6 6 ∧ A 6 6≤8) ∨ (15≤A 6 6 ∧ A 6 6≤18) :=
                      narrow341 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n10r25) (n10r8) (n14r1) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                    have n14r3 : (12≤A 5 6 ∧ A 5 6≤13) ∨ (17≤A 5 6 ∧ A 5 6≤18) :=
                      narrow342 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n10r27) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n14r2) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                    have n14r4 : (5≤A 7 6 ∧ A 7 6≤18) :=
                      narrow343 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n14r2) ((r.bounds 6 (by decide) 6).2.1) ((r.bounds 6 (by decide) 7).1) ((r.bounds 6 (by decide) 6).2.2) ((r.bounds 7 (by decide) 6).1) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                    have n14r5 : (2≤A 4 7 ∧ A 4 7≤4) ∨ (7≤A 4 7 ∧ A 4 7≤8) ∨ (12≤A 4 7 ∧ A 4 7≤14) ∨ (17≤A 4 7 ∧ A 4 7≤18) :=
                      narrow344 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n10r28) (n8r26) (n14r3) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                    have branch14 : L 9 4=0 ∨ L 9 4=1 := by
                      have hdomain := (r.bounds 9 (by decide) 4).2.1
                      omega
                    rcases branch14 with choice14a | choice14b
                    ·
                      have n15r0 : A 9 5≤9 :=
                        narrow000 (A 9 5) (L 9 5) (L 9 4) ((r.bounds 9 (by decide) 5).1) ((r.bounds 9 (by decide) 5).2.1) (choice14a) (r.low 9 (by decide) 4 (by decide) (by decide))
                      have n15r1 : A 9 4≤4 :=
                        narrow345 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n12r3) (choice14a) (n0r101) (n12r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                      have n15r2 : A 10 4=0 ∨ A 10 4=2 ∨ A 10 4=4 ∨ A 10 4=6 ∨ A 10 4=8 :=
                        narrow346 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n12r3) (choice14a) (n0r101) (n12r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                      have n15r3 : H 9 5=0 :=
                        narrow013 (A 9 5) (H 9 4) (H 9 5) (n15r0) (n11r5) ((r.bounds 9 (by decide) 5).2.2) (r.high 9 (by decide) 5 (by decide) (by decide))
                      have n15r4 : A 11 3=8 ∨ A 11 3=10 ∨ A 11 3=12 ∨ A 11 3=14 ∨ A 11 3=16 :=
                        narrow347 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11a) (n15r2) (n10r22) (n12r1) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                      have n15r5 : A 8 5≤4 :=
                        narrow348 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice13a) (n14r0) (n10r17) (n15r1) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                      have branch15 : L 10 4=0 ∨ L 10 4=1 := by
                        have hdomain := (r.bounds 10 (by decide) 4).2.1
                        omega
                      rcases branch15 with choice15a | choice15b
                      ·
                        have n16r0 : A 10 5≤9 :=
                          narrow000 (A 10 5) (L 10 5) (L 10 4) ((r.bounds 10 (by decide) 5).1) ((r.bounds 10 (by decide) 5).2.1) (choice15a) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n16r1 : A 11 4≤17 :=
                          narrow349 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n15r2) (choice15a) (n16r0) (n12r2) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n16r2 : H 10 5=0 :=
                          narrow013 (A 10 5) (H 10 4) (H 10 5) (n16r0) (n12r2) ((r.bounds 10 (by decide) 5).2.2) (r.high 10 (by decide) 5 (by decide) (by decide))
                        have n16r3 : A 9 5≤4 ∨ A 9 5=9 :=
                          narrow332 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n15r0) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n16r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have branch16 : L 0 5=0 ∨ L 0 5=1 := by
                          have hdomain := (r.bounds 0 (by decide) 5).2.1
                          omega
                        rcases branch16 with choice16a | choice16b
                        ·
                          have n17r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                            narrow350 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice16a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n17r1 : A 0 6=9 :=
                            narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice16a) (n17r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n17r2 : H 0 6=0 :=
                            narrow053 (A 0 6) (H 0 5) (H 0 6) (n17r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n17r3 : L 0 6=1 :=
                            narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n17r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n17r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n17r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                            narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n17r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n17r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n17r5 : False :=
                            narrow216 (A 0 6) (L 0 6) (L 0 5) (n17r1) (n17r3) (choice16a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          exact n17r5
                        ·
                          have n18r0 : A 0 6=9 ∨ A 0 6=18 :=
                            narrow354 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice16b) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n18r1 : A 0 6=18 :=
                            narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice16b) (n18r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n18r2 : H 0 6=1 :=
                            narrow356 (A 0 6) (H 0 5) (H 0 6) (n18r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n18r3 : L 0 6=0 :=
                            narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n18r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n18r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n18r4 : A 0 7=9 :=
                            narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n18r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n18r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n18r5 : A 1 6=8 :=
                            narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n18r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n18r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n18r6 : L 1 6=0 :=
                            narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n18r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n18r7 : A 2 6=16 :=
                            narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n18r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n18r8 : L 2 5=1 :=
                            narrow362 (A 2 6) (L 2 6) (L 2 5) (n18r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                          have n18r9 : False :=
                            narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n18r8) (n18r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                          exact n18r9
                      ·
                        have n19r0 : (9≤A 10 5 ∧ A 10 5≤18) :=
                          narrow364 (A 10 5) (L 10 5) (L 10 4) ((r.bounds 10 (by decide) 5).1) ((r.bounds 10 (by decide) 5).2.1) (choice15b) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n19r1 : (1≤A 11 4 ∧ A 11 4≤18) :=
                          narrow365 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n15r2) (choice15b) (n19r0) (n12r2) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n19r2 : (4≤A 9 5 ∧ A 9 5≤9) :=
                          narrow366 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n15r0) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n19r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have branch19 : L 0 5=0 ∨ L 0 5=1 := by
                          have hdomain := (r.bounds 0 (by decide) 5).2.1
                          omega
                        rcases branch19 with choice19a | choice19b
                        ·
                          have n20r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                            narrow350 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice19a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n20r1 : A 0 6=9 :=
                            narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice19a) (n20r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n20r2 : H 0 6=0 :=
                            narrow053 (A 0 6) (H 0 5) (H 0 6) (n20r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n20r3 : L 0 6=1 :=
                            narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n20r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n20r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n20r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                            narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n20r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n20r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n20r5 : False :=
                            narrow216 (A 0 6) (L 0 6) (L 0 5) (n20r1) (n20r3) (choice19a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          exact n20r5
                        ·
                          have n21r0 : A 0 6=9 ∨ A 0 6=18 :=
                            narrow354 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice19b) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n21r1 : A 0 6=18 :=
                            narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice19b) (n21r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n21r2 : H 0 6=1 :=
                            narrow356 (A 0 6) (H 0 5) (H 0 6) (n21r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n21r3 : L 0 6=0 :=
                            narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n21r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n21r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n21r4 : A 0 7=9 :=
                            narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n21r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n21r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n21r5 : A 1 6=8 :=
                            narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n21r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n21r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n21r6 : L 1 6=0 :=
                            narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n21r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n21r7 : A 2 6=16 :=
                            narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n21r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n21r8 : L 2 5=1 :=
                            narrow362 (A 2 6) (L 2 6) (L 2 5) (n21r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                          have n21r9 : False :=
                            narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n21r8) (n21r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                          exact n21r9
                    ·
                      have n22r0 : A 9 4≤4 :=
                        narrow367 (A 9 4) (L 9 4) (L 9 3) (n12r3) (choice14b) (n11r0) (r.low 9 (by decide) 3 (by decide) (by decide))
                      have n22r1 : (9≤A 9 5 ∧ A 9 5≤18) :=
                        narrow364 (A 9 5) (L 9 5) (L 9 4) ((r.bounds 9 (by decide) 5).1) ((r.bounds 9 (by decide) 5).2.1) (choice14b) (r.low 9 (by decide) 4 (by decide) (by decide))
                      have n22r2 : A 10 4=1 ∨ A 10 4=3 ∨ A 10 4=5 ∨ A 10 4=7 ∨ A 10 4=9 :=
                        narrow368 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n22r0) (choice14b) (n0r101) (n12r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                      have n22r3 : A 11 3=9 ∨ A 11 3=11 ∨ A 11 3=13 ∨ A 11 3=15 ∨ A 11 3=17 :=
                        narrow369 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11a) (n22r2) (n10r22) (n12r1) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                      have n22r4 : A 8 5≤4 :=
                        narrow348 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice13a) (n14r0) (n10r17) (n22r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                      have n22r5 : (4≤A 8 6 ∧ A 8 6≤9) ∨ (14≤A 8 6 ∧ A 8 6≤18) :=
                        narrow370 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n22r4) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n22r1) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                      have n22r6 : (9≤A 9 5 ∧ A 9 5≤14) :=
                        narrow371 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n22r4) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n22r1) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                      have n22r7 : (6≤A 7 6 ∧ A 7 6≤9) ∨ (11≤A 7 6 ∧ A 7 6≤14) ∨ (16≤A 7 6 ∧ A 7 6≤18) :=
                        narrow372 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n14r4) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n22r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                      have n22r8 : A 10 5≤9 ∨ A 10 5=18 :=
                        narrow373 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n22r6) ((r.bounds 9 (by decide) 5).2.1) (n11r5) ((r.bounds 10 (by decide) 5).1) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                      have branch22 : L 10 4=0 ∨ L 10 4=1 := by
                        have hdomain := (r.bounds 10 (by decide) 4).2.1
                        omega
                      rcases branch22 with choice22a | choice22b
                      ·
                        have n23r0 : A 10 5≤9 :=
                          narrow029 (A 10 5) (L 10 5) (L 10 4) (n22r8) ((r.bounds 10 (by decide) 5).2.1) (choice22a) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n23r1 : (1≤A 11 4 ∧ A 11 4≤18) :=
                          narrow374 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n22r2) (choice22a) (n23r0) (n12r2) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n23r2 : H 10 5=0 :=
                          narrow013 (A 10 5) (H 10 4) (H 10 5) (n23r0) (n12r2) ((r.bounds 10 (by decide) 5).2.2) (r.high 10 (by decide) 5 (by decide) (by decide))
                        have branch23 : L 0 5=0 ∨ L 0 5=1 := by
                          have hdomain := (r.bounds 0 (by decide) 5).2.1
                          omega
                        rcases branch23 with choice23a | choice23b
                        ·
                          have n24r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                            narrow350 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice23a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n24r1 : A 0 6=9 :=
                            narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice23a) (n24r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n24r2 : H 0 6=0 :=
                            narrow053 (A 0 6) (H 0 5) (H 0 6) (n24r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n24r3 : L 0 6=1 :=
                            narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n24r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n24r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n24r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                            narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n24r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n24r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n24r5 : False :=
                            narrow216 (A 0 6) (L 0 6) (L 0 5) (n24r1) (n24r3) (choice23a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          exact n24r5
                        ·
                          have n25r0 : A 0 6=9 ∨ A 0 6=18 :=
                            narrow354 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice23b) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n25r1 : A 0 6=18 :=
                            narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice23b) (n25r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n25r2 : H 0 6=1 :=
                            narrow356 (A 0 6) (H 0 5) (H 0 6) (n25r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n25r3 : L 0 6=0 :=
                            narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n25r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n25r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n25r4 : A 0 7=9 :=
                            narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n25r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n25r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n25r5 : A 1 6=8 :=
                            narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n25r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n25r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n25r6 : L 1 6=0 :=
                            narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n25r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n25r7 : A 2 6=16 :=
                            narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n25r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n25r8 : L 2 5=1 :=
                            narrow362 (A 2 6) (L 2 6) (L 2 5) (n25r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                          have n25r9 : False :=
                            narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n25r8) (n25r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                          exact n25r9
                      ·
                        have n26r0 : A 10 4=1 ∨ A 10 4=3 ∨ A 10 4=5 ∨ A 10 4=7 :=
                          narrow375 (A 10 4) (L 10 4) (L 10 3) (n22r2) (choice22b) (choice11a) (r.low 10 (by decide) 3 (by decide) (by decide))
                        have n26r1 : A 10 5=9 ∨ A 10 5=18 :=
                          narrow376 (A 10 5) (L 10 5) (L 10 4) (n22r8) ((r.bounds 10 (by decide) 5).2.1) (choice22b) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n26r2 : A 11 3=9 ∨ A 11 3=11 ∨ A 11 3=13 ∨ A 11 3=15 :=
                          narrow377 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11a) (n26r0) (n10r22) (n22r3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                        have n26r3 : (10≤A 11 4 ∧ A 11 4≤17) :=
                          narrow378 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n26r0) (choice22b) (n26r1) (n12r2) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n26r4 : A 9 4≤3 :=
                          narrow379 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n22r0) (choice14b) (n0r101) (n26r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                        have n26r5 : A 9 5=9 ∨ A 9 5=14 :=
                          narrow380 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n22r6) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n26r1) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have n26r6 : A 8 5≤3 :=
                          narrow381 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice13a) (n22r4) (n10r17) (n26r4) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                        have n26r7 : (5≤A 8 6 ∧ A 8 6≤9) ∨ (15≤A 8 6 ∧ A 8 6≤18) :=
                          narrow382 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n26r6) ((r.bounds 8 (by decide) 5).2.1) (n22r5) (n10r19) (n26r5) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                        have n26r8 : A 9 5=9 :=
                          narrow383 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n26r6) ((r.bounds 8 (by decide) 5).2.1) (n22r5) (n10r19) (n26r5) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                        have n26r9 : L 9 5=1 :=
                          narrow066 (A 9 5) (L 9 5) (L 9 4) (n26r8) ((r.bounds 9 (by decide) 5).2.1) (choice14b) (r.low 9 (by decide) 4 (by decide) (by decide))
                        have n26r10 : H 9 5=0 :=
                          narrow053 (A 9 5) (H 9 4) (H 9 5) (n26r8) (n11r5) ((r.bounds 9 (by decide) 5).2.2) (r.high 9 (by decide) 5 (by decide) (by decide))
                        have n26r11 : A 10 5=9 :=
                          narrow384 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n26r8) (n26r9) (n11r5) (n26r1) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have n26r12 : (7≤A 7 6 ∧ A 7 6≤9) ∨ (12≤A 7 6 ∧ A 7 6≤14) ∨ (17≤A 7 6 ∧ A 7 6≤18) :=
                          narrow385 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n22r7) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n26r7) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                        have n26r13 : (9≤A 9 6 ∧ A 9 6≤18) :=
                          narrow364 (A 9 6) (L 9 6) (L 9 5) ((r.bounds 9 (by decide) 6).1) ((r.bounds 9 (by decide) 6).2.1) (n26r9) (r.low 9 (by decide) 5 (by decide) (by decide))
                        have n26r14 : L 10 5=1 :=
                          narrow066 (A 10 5) (L 10 5) (L 10 4) (n26r11) ((r.bounds 10 (by decide) 5).2.1) (choice22b) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n26r15 : A 11 4=11 ∨ A 11 4=13 ∨ A 11 4=15 ∨ A 11 4=17 :=
                          narrow386 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n26r0) (choice22b) (n26r11) (n12r2) (n26r3) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n26r16 : H 10 5=0 :=
                          narrow053 (A 10 5) (H 10 4) (H 10 5) (n26r11) (n12r2) ((r.bounds 10 (by decide) 5).2.2) (r.high 10 (by decide) 5 (by decide) (by decide))
                        have n26r17 : A 11 5≤9 :=
                          narrow387 (A 10 5) (L 10 5) (A 10 6) (H 10 5) (A 11 5) (n26r11) (n26r14) ((r.bounds 10 (by decide) 6).1) (n26r16) (terminal5) (r.even 10 (by decide) (by decide) 5 (by decide) (by decide))
                        have n26r18 : (9≤A 10 6 ∧ A 10 6≤18) :=
                          narrow364 (A 10 6) (L 10 6) (L 10 5) ((r.bounds 10 (by decide) 6).1) ((r.bounds 10 (by decide) 6).2.1) (n26r14) (r.low 10 (by decide) 5 (by decide) (by decide))
                        have n26r19 : A 9 6=9 ∨ (14≤A 9 6 ∧ A 9 6≤18) :=
                          narrow388 (A 9 6) (L 9 6) (H 9 5) (A 10 6) (n26r13) ((r.bounds 9 (by decide) 6).2.1) (n26r10) (n26r18) (r.odd 9 (by decide) (by decide) 6 (by decide) (by decide))
                        have branch26 : L 0 5=0 ∨ L 0 5=1 := by
                          have hdomain := (r.bounds 0 (by decide) 5).2.1
                          omega
                        rcases branch26 with choice26a | choice26b
                        ·
                          have n27r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                            narrow350 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice26a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n27r1 : A 0 6=9 :=
                            narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice26a) (n27r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n27r2 : H 0 6=0 :=
                            narrow053 (A 0 6) (H 0 5) (H 0 6) (n27r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n27r3 : L 0 6=1 :=
                            narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n27r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n27r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n27r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                            narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n27r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n27r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n27r5 : False :=
                            narrow216 (A 0 6) (L 0 6) (L 0 5) (n27r1) (n27r3) (choice26a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          exact n27r5
                        ·
                          have n28r0 : A 0 6=9 ∨ A 0 6=18 :=
                            narrow354 (A 0 6) (L 0 6) (L 0 5) (n13r3) ((r.bounds 0 (by decide) 6).2.1) (choice26b) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n28r1 : A 0 6=18 :=
                            narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n13r1) (choice26b) (n28r0) (n13r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n28r2 : H 0 6=1 :=
                            narrow356 (A 0 6) (H 0 5) (H 0 6) (n28r1) (n13r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n28r3 : L 0 6=0 :=
                            narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n28r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n28r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n28r4 : A 0 7=9 :=
                            narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n28r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n28r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n28r5 : A 1 6=8 :=
                            narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n28r1) ((r.bounds 0 (by decide) 6).2.1) (n13r4) (n28r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n28r6 : L 1 6=0 :=
                            narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n28r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n28r7 : A 2 6=16 :=
                            narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n28r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n28r8 : L 2 5=1 :=
                            narrow362 (A 2 6) (L 2 6) (L 2 5) (n28r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                          have n28r9 : False :=
                            narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n28r8) (n28r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                          exact n28r9
                  ·
                    have n29r0 : A 8 5=9 :=
                      narrow389 (A 8 5) (L 8 5) (L 8 4) (n12r4) ((r.bounds 8 (by decide) 5).2.1) (choice13b) (r.low 8 (by decide) 4 (by decide) (by decide))
                    have n29r1 : L 8 5=1 :=
                      narrow390 (A 8 5) (L 8 5) (L 8 4) (n12r4) ((r.bounds 8 (by decide) 5).2.1) (choice13b) (r.low 8 (by decide) 4 (by decide) (by decide))
                    have n29r2 : (9≤A 8 6 ∧ A 8 6≤18) :=
                      narrow364 (A 8 6) (L 8 6) (L 8 5) ((r.bounds 8 (by decide) 6).1) ((r.bounds 8 (by decide) 6).2.1) (n29r1) (r.low 8 (by decide) 5 (by decide) (by decide))
                    have n29r3 : False :=
                      narrow391 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice13b) (n29r0) (n10r17) (n12r3) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                    exact n29r3
                ·
                  have n30r0 : (9≤A 0 5 ∧ A 0 5≤10) :=
                    narrow392 (A 0 5) (L 0 5) (L 0 4) (n6r49) ((r.bounds 0 (by decide) 5).2.1) (choice12b) (r.low 0 (by decide) 4 (by decide) (by decide))
                  have n30r1 : A 0 5=9 :=
                    narrow393 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n2r0) (choice12b) (n30r0) (n0r105) (n6r32) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
                  have n30r2 : H 0 5=1 :=
                    narrow046 (A 0 5) (H 0 4) (H 0 5) (n30r1) (n0r105) ((r.bounds 0 (by decide) 5).2.2) (r.high 0 (by decide) 5 (by decide) (by decide))
                  have n30r3 : (8≤A 0 6 ∧ A 0 6≤9) ∨ A 0 6=18 :=
                    narrow394 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n30r1) ((r.bounds 0 (by decide) 5).2.1) (n6r65) (n30r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                  have n30r4 : A 0 7≤3 ∨ (6≤A 0 7 ∧ A 0 7≤13) ∨ (16≤A 0 7 ∧ A 0 7≤18) :=
                    narrow338 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n30r3) ((r.bounds 0 (by decide) 6).2.1) (n8r19) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n30r5 : L 0 5=1 :=
                    narrow066 (A 0 5) (L 0 5) (L 0 4) (n30r1) ((r.bounds 0 (by decide) 5).2.1) (choice12b) (r.low 0 (by decide) 4 (by decide) (by decide))
                  have n30r6 : A 0 6=9 ∨ A 0 6=18 :=
                    narrow354 (A 0 6) (L 0 6) (L 0 5) (n30r3) ((r.bounds 0 (by decide) 6).2.1) (n30r5) (r.low 0 (by decide) 5 (by decide) (by decide))
                  have n30r7 : A 0 6=18 :=
                    narrow395 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n30r1) (n30r5) (n30r6) (n30r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                  have n30r8 : L 0 6=0 :=
                    narrow396 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n30r7) ((r.bounds 0 (by decide) 6).2.1) (n30r4) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n30r9 : A 0 7=0 ∨ (9≤A 0 7 ∧ A 0 7≤10) :=
                    narrow397 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n30r7) ((r.bounds 0 (by decide) 6).2.1) (n30r4) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n30r10 : A 1 6=8 :=
                    narrow398 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n30r7) ((r.bounds 0 (by decide) 6).2.1) (n30r4) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n30r11 : H 0 6=1 :=
                    narrow254 (A 0 6) (H 0 5) (H 0 6) (n30r7) (n30r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                  have n30r12 : A 0 7=9 :=
                    narrow399 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n30r7) (n30r8) (n30r9) (n30r11) (n30r10) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n30r13 : L 1 6=0 :=
                    narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n30r10) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                  have n30r14 : A 2 6=16 :=
                    narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n30r10) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                  have n30r15 : L 2 5=1 :=
                    narrow362 (A 2 6) (L 2 6) (L 2 5) (n30r14) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                  have n30r16 : False :=
                    narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n30r15) (n30r14) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                  exact n30r16
              ·
                have n31r0 : (9≤A 10 4 ∧ A 10 4≤18) :=
                  narrow364 (A 10 4) (L 10 4) (L 10 3) ((r.bounds 10 (by decide) 4).1) ((r.bounds 10 (by decide) 4).2.1) (choice11b) (r.low 10 (by decide) 3 (by decide) (by decide))
                have n31r1 : (9≤A 11 3 ∧ A 11 3≤18) :=
                  narrow400 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n31r0) (n10r22) (n11r3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                have n31r2 : (4≤A 9 4 ∧ A 9 4≤9) :=
                  narrow366 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n11r4) ((r.bounds 9 (by decide) 4).2.1) (n0r101) (n31r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                have n31r3 : (3≤A 8 5 ∧ A 8 5≤9) :=
                  narrow401 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) ((r.bounds 8 (by decide) 4).2.1) (n10r14) (n10r17) (n31r2) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                have n31r4 : A 7 5=9 ∨ (11≤A 7 5 ∧ A 7 5≤13) :=
                  narrow402 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n10r11) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n31r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                have branch31 : L 0 4=0 ∨ L 0 4=1 := by
                  have hdomain := (r.bounds 0 (by decide) 4).2.1
                  omega
                rcases branch31 with choice31a | choice31b
                ·
                  have n32r0 : A 0 5=0 ∨ A 0 5=9 :=
                    narrow335 (A 0 5) (L 0 5) (L 0 4) (n6r49) ((r.bounds 0 (by decide) 5).2.1) (choice31a) (r.low 0 (by decide) 4 (by decide) (by decide))
                  have n32r1 : A 0 5=0 :=
                    narrow336 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n2r0) (choice31a) (n32r0) (n0r105) (n6r32) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
                  have n32r2 : H 0 5=0 :=
                    narrow003 (A 0 5) (H 0 4) (H 0 5) (n32r1) (n0r105) ((r.bounds 0 (by decide) 5).2.2) (r.high 0 (by decide) 5 (by decide) (by decide))
                  have n32r3 : (8≤A 0 6 ∧ A 0 6≤9) ∨ A 0 6=18 :=
                    narrow337 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) ((r.bounds 0 (by decide) 5).2.1) (n6r65) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                  have n32r4 : A 0 7≤3 ∨ (6≤A 0 7 ∧ A 0 7≤13) ∨ (16≤A 0 7 ∧ A 0 7≤18) :=
                    narrow338 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (n8r19) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have branch32 : L 8 4=0 ∨ L 8 4=1 := by
                    have hdomain := (r.bounds 8 (by decide) 4).2.1
                    omega
                  rcases branch32 with choice32a | choice32b
                  ·
                    have n33r0 : (4≤A 8 5 ∧ A 8 5≤9) :=
                      narrow403 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n31r3) (n10r17) (n31r2) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                    have branch33 : L 9 4=0 ∨ L 9 4=1 := by
                      have hdomain := (r.bounds 9 (by decide) 4).2.1
                      omega
                    rcases branch33 with choice33a | choice33b
                    ·
                      have n34r0 : A 9 5≤9 :=
                        narrow000 (A 9 5) (L 9 5) (L 9 4) ((r.bounds 9 (by decide) 5).1) ((r.bounds 9 (by decide) 5).2.1) (choice33a) (r.low 9 (by decide) 4 (by decide) (by decide))
                      have n34r1 : (5≤A 9 4 ∧ A 9 4≤9) :=
                        narrow404 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n31r2) (choice33a) (n0r101) (n31r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                      have n34r2 : A 10 4=10 ∨ A 10 4=12 ∨ A 10 4=14 ∨ A 10 4=16 ∨ A 10 4=18 :=
                        narrow405 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n31r2) (choice33a) (n0r101) (n31r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                      have n34r3 : H 9 5=0 :=
                        narrow013 (A 9 5) (H 9 4) (H 9 5) (n34r0) (n11r5) ((r.bounds 9 (by decide) 5).2.2) (r.high 9 (by decide) 5 (by decide) (by decide))
                      have n34r4 : A 11 3=9 ∨ A 11 3=11 ∨ A 11 3=13 ∨ A 11 3=15 ∨ A 11 3=17 :=
                        narrow406 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n34r2) (n10r22) (n31r1) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                      have n34r5 : H 10 4=1 :=
                        narrow407 (A 10 4) (H 10 3) (H 10 4) (n34r2) (n10r22) ((r.bounds 10 (by decide) 4).2.2) (r.high 10 (by decide) 4 (by decide) (by decide))
                      have n34r6 : (5≤A 8 5 ∧ A 8 5≤9) :=
                        narrow408 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n33r0) (n10r17) (n34r1) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                      have n34r7 : A 7 5=9 ∨ (12≤A 7 5 ∧ A 7 5≤13) :=
                        narrow409 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n31r4) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n34r6) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                      have n34r8 : (5≤A 6 6 ∧ A 6 6≤6) ∨ (8≤A 6 6 ∧ A 6 6≤9) ∨ (15≤A 6 6 ∧ A 6 6≤16) ∨ A 6 6=18 :=
                        narrow410 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n10r25) (n10r8) (n34r7) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                      have branch34 : L 10 4=0 ∨ L 10 4=1 := by
                        have hdomain := (r.bounds 10 (by decide) 4).2.1
                        omega
                      rcases branch34 with choice34a | choice34b
                      ·
                        have n35r0 : A 10 5≤9 :=
                          narrow000 (A 10 5) (L 10 5) (L 10 4) ((r.bounds 10 (by decide) 5).1) ((r.bounds 10 (by decide) 5).2.1) (choice34a) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n35r1 : A 11 4≤17 :=
                          narrow411 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n34r2) (choice34a) (n35r0) (n34r5) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n35r2 : A 9 5≤4 ∨ A 9 5=9 :=
                          narrow332 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n34r0) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n35r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have n35r3 : A 8 6≤4 ∨ (9≤A 8 6 ∧ A 8 6≤14) :=
                          narrow412 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n34r6) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n35r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                        have n35r4 : A 7 6≤1 ∨ (4≤A 7 6 ∧ A 7 6≤6) ∨ (9≤A 7 6 ∧ A 7 6≤11) ∨ (14≤A 7 6 ∧ A 7 6≤16) :=
                          narrow413 (A 7 6) (L 7 6) (H 7 5) (A 8 6) ((r.bounds 7 (by decide) 6).1) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n35r3) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                        have branch35 : L 0 5=0 ∨ L 0 5=1 := by
                          have hdomain := (r.bounds 0 (by decide) 5).2.1
                          omega
                        rcases branch35 with choice35a | choice35b
                        ·
                          have n36r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                            narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice35a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n36r1 : A 0 6=9 :=
                            narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice35a) (n36r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n36r2 : H 0 6=0 :=
                            narrow053 (A 0 6) (H 0 5) (H 0 6) (n36r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n36r3 : L 0 6=1 :=
                            narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n36r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n36r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n36r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                            narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n36r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n36r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n36r5 : False :=
                            narrow216 (A 0 6) (L 0 6) (L 0 5) (n36r1) (n36r3) (choice35a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          exact n36r5
                        ·
                          have n37r0 : A 0 6=9 ∨ A 0 6=18 :=
                            narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice35b) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n37r1 : A 0 6=18 :=
                            narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice35b) (n37r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n37r2 : H 0 6=1 :=
                            narrow356 (A 0 6) (H 0 5) (H 0 6) (n37r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n37r3 : L 0 6=0 :=
                            narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n37r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n37r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n37r4 : A 0 7=9 :=
                            narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n37r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n37r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n37r5 : A 1 6=8 :=
                            narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n37r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n37r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n37r6 : L 1 6=0 :=
                            narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n37r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n37r7 : A 2 6=16 :=
                            narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n37r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n37r8 : L 2 5=1 :=
                            narrow362 (A 2 6) (L 2 6) (L 2 5) (n37r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                          have n37r9 : False :=
                            narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n37r8) (n37r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                          exact n37r9
                      ·
                        have n38r0 : (9≤A 10 5 ∧ A 10 5≤18) :=
                          narrow364 (A 10 5) (L 10 5) (L 10 4) ((r.bounds 10 (by decide) 5).1) ((r.bounds 10 (by decide) 5).2.1) (choice34b) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n38r1 : (1≤A 11 4 ∧ A 11 4≤18) :=
                          narrow414 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n34r2) (choice34b) (n38r0) (n34r5) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n38r2 : H 10 5=1 :=
                          narrow415 (A 10 5) (H 10 4) (H 10 5) (n38r0) (n34r5) ((r.bounds 10 (by decide) 5).2.2) (r.high 10 (by decide) 5 (by decide) (by decide))
                        have n38r3 : (4≤A 9 5 ∧ A 9 5≤9) :=
                          narrow366 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n34r0) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n38r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have branch38 : L 0 5=0 ∨ L 0 5=1 := by
                          have hdomain := (r.bounds 0 (by decide) 5).2.1
                          omega
                        rcases branch38 with choice38a | choice38b
                        ·
                          have n39r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                            narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice38a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n39r1 : A 0 6=9 :=
                            narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice38a) (n39r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n39r2 : H 0 6=0 :=
                            narrow053 (A 0 6) (H 0 5) (H 0 6) (n39r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n39r3 : L 0 6=1 :=
                            narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n39r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n39r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n39r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                            narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n39r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n39r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n39r5 : False :=
                            narrow216 (A 0 6) (L 0 6) (L 0 5) (n39r1) (n39r3) (choice38a) (r.low 0 (by decide) 5 (by decide) (by decide))
                          exact n39r5
                        ·
                          have n40r0 : A 0 6=9 ∨ A 0 6=18 :=
                            narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice38b) (r.low 0 (by decide) 5 (by decide) (by decide))
                          have n40r1 : A 0 6=18 :=
                            narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice38b) (n40r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                          have n40r2 : H 0 6=1 :=
                            narrow356 (A 0 6) (H 0 5) (H 0 6) (n40r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                          have n40r3 : L 0 6=0 :=
                            narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n40r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n40r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n40r4 : A 0 7=9 :=
                            narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n40r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n40r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n40r5 : A 1 6=8 :=
                            narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n40r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n40r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                          have n40r6 : L 1 6=0 :=
                            narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n40r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n40r7 : A 2 6=16 :=
                            narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n40r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                          have n40r8 : L 2 5=1 :=
                            narrow362 (A 2 6) (L 2 6) (L 2 5) (n40r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                          have n40r9 : False :=
                            narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n40r8) (n40r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                          exact n40r9
                    ·
                      have n41r0 : (4≤A 9 4 ∧ A 9 4≤8) :=
                        narrow416 (A 9 4) (L 9 4) (L 9 3) (n31r2) (choice33b) (n11r0) (r.low 9 (by decide) 3 (by decide) (by decide))
                      have n41r1 : (9≤A 9 5 ∧ A 9 5≤18) :=
                        narrow364 (A 9 5) (L 9 5) (L 9 4) ((r.bounds 9 (by decide) 5).1) ((r.bounds 9 (by decide) 5).2.1) (choice33b) (r.low 9 (by decide) 4 (by decide) (by decide))
                      have n41r2 : A 10 4=9 ∨ A 10 4=11 ∨ A 10 4=13 ∨ A 10 4=15 ∨ A 10 4=17 :=
                        narrow417 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n41r0) (choice33b) (n0r101) (n31r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                      have n41r3 : A 11 3=10 ∨ A 11 3=12 ∨ A 11 3=14 ∨ A 11 3=16 ∨ A 11 3=18 :=
                        narrow418 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n41r2) (n10r22) (n31r1) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                      have n41r4 : (4≤A 8 5 ∧ A 8 5≤8) :=
                        narrow419 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n33r0) (n10r17) (n41r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                      have n41r5 : (11≤A 7 5 ∧ A 7 5≤13) :=
                        narrow420 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n31r4) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n41r4) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                      have n41r6 : (7≤A 6 6 ∧ A 6 6≤9) ∨ (17≤A 6 6 ∧ A 6 6≤18) :=
                        narrow421 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n10r25) (n10r8) (n41r5) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                      have n41r7 : A 5 6=9 ∨ (13≤A 5 6 ∧ A 5 6≤14) ∨ A 5 6=18 :=
                        narrow422 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n10r27) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n41r6) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                      have n41r8 : A 4 7=0 ∨ (3≤A 4 7 ∧ A 4 7≤5) ∨ (8≤A 4 7 ∧ A 4 7≤10) ∨ (13≤A 4 7 ∧ A 4 7≤15) ∨ A 4 7=18 :=
                        narrow423 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n10r28) (n8r26) (n41r7) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                      have branch41 : L 10 4=0 ∨ L 10 4=1 := by
                        have hdomain := (r.bounds 10 (by decide) 4).2.1
                        omega
                      rcases branch41 with choice41a | choice41b
                      ·
                        have n42r0 : A 10 4=11 ∨ A 10 4=13 ∨ A 10 4=15 ∨ A 10 4=17 :=
                          narrow424 (A 10 4) (L 10 4) (L 10 3) (n41r2) (choice41a) (choice11b) (r.low 10 (by decide) 3 (by decide) (by decide))
                        have n42r1 : A 10 5≤9 :=
                          narrow000 (A 10 5) (L 10 5) (L 10 4) ((r.bounds 10 (by decide) 5).1) ((r.bounds 10 (by decide) 5).2.1) (choice41a) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n42r2 : A 11 3=10 ∨ A 11 3=12 ∨ A 11 3=14 ∨ A 11 3=16 :=
                          narrow425 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n42r0) (n10r22) (n41r3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                        have n42r3 : H 10 4=1 :=
                          narrow426 (A 10 4) (H 10 3) (H 10 4) (n42r0) (n10r22) ((r.bounds 10 (by decide) 4).2.2) (r.high 10 (by decide) 4 (by decide) (by decide))
                        have n42r4 : (1≤A 11 4 ∧ A 11 4≤16) :=
                          narrow427 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n42r0) (choice41a) (n42r1) (n42r3) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n42r5 : (5≤A 9 4 ∧ A 9 4≤8) :=
                          narrow428 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n41r0) (choice33b) (n0r101) (n42r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                        have n42r6 : (9≤A 9 5 ∧ A 9 5≤14) :=
                          narrow429 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n41r1) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n42r1) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have n42r7 : (5≤A 8 5 ∧ A 8 5≤8) :=
                          narrow430 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n41r4) (n10r17) (n42r5) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                        have n42r8 : (12≤A 7 5 ∧ A 7 5≤13) :=
                          narrow431 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n41r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n42r7) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                        have n42r9 : (8≤A 6 6 ∧ A 6 6≤9) ∨ A 6 6=18 :=
                          narrow432 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n41r6) (n10r8) (n42r8) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                        have branch42 : A 7 5=12 ∨ A 7 5=13 := by
                          have hdomain := n42r8
                          omega
                        rcases branch42 with choice42a | choice42b
                        ·
                          have n43r0 : (5≤A 8 5 ∧ A 8 5≤6) :=
                            narrow433 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice42a) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n42r7) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                          have n43r1 : (5≤A 9 4 ∧ A 9 4≤6) :=
                            narrow434 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n43r0) (n10r17) (n42r5) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                          have n43r2 : (2≤A 8 6 ∧ A 8 6≤9) ∨ (12≤A 8 6 ∧ A 8 6≤18) :=
                            narrow435 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n43r0) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n42r6) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                          have n43r3 : A 10 4=11 ∨ A 10 4=13 :=
                            narrow436 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n43r1) (choice33b) (n0r101) (n42r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                          have n43r4 : A 11 3=10 ∨ A 11 3=12 :=
                            narrow437 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n43r3) (n10r22) (n42r2) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                          have n43r5 : (1≤A 11 4 ∧ A 11 4≤12) :=
                            narrow438 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n43r3) (choice41a) (n42r1) (n42r3) (n42r4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                          have branch43 : A 10 4=11 ∨ A 10 4=13 := by
                            have hdomain := n43r3
                            omega
                          rcases branch43 with choice43a | choice43b
                          ·
                            have n44r0 : A 9 4=5 :=
                              narrow439 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n43r1) (choice33b) (n0r101) (choice43a) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                            have n44r1 : A 11 3=10 :=
                              narrow440 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice43a) (n10r22) (n43r4) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                            have n44r2 : (1≤A 11 4 ∧ A 11 4≤10) :=
                              narrow441 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice43a) (choice41a) (n42r1) (n42r3) (n43r5) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n44r3 : A 8 5=5 :=
                              narrow442 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n43r0) (n10r17) (n44r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                            have n44r4 : L 7 5=0 :=
                              narrow443 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice42a) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n44r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                            have n44r5 : (3≤A 8 6 ∧ A 8 6≤9) ∨ (13≤A 8 6 ∧ A 8 6≤18) :=
                              narrow444 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n44r3) ((r.bounds 8 (by decide) 5).2.1) (n43r2) (n10r19) (n42r6) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n44r6 : A 7 6≤9 :=
                              narrow000 (A 7 6) (L 7 6) (L 7 5) ((r.bounds 7 (by decide) 6).1) ((r.bounds 7 (by decide) 6).2.1) (n44r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                            have n44r7 : (1≤A 7 6 ∧ A 7 6≤4) ∨ (6≤A 7 6 ∧ A 7 6≤9) :=
                              narrow445 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n44r6) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n44r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                            have branch44 : L 0 5=0 ∨ L 0 5=1 := by
                              have hdomain := (r.bounds 0 (by decide) 5).2.1
                              omega
                            rcases branch44 with choice44a | choice44b
                            ·
                              have n45r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice44a) (r.low 0 (by decide) 5 (by decide) (by decide))
                              have n45r1 : A 0 6=9 :=
                                narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice44a) (n45r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                              have n45r2 : H 0 6=0 :=
                                narrow053 (A 0 6) (H 0 5) (H 0 6) (n45r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                              have n45r3 : L 0 6=1 :=
                                narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n45r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n45r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n45r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n45r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n45r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n45r5 : False :=
                                narrow216 (A 0 6) (L 0 6) (L 0 5) (n45r1) (n45r3) (choice44a) (r.low 0 (by decide) 5 (by decide) (by decide))
                              exact n45r5
                            ·
                              have n46r0 : A 0 6=9 ∨ A 0 6=18 :=
                                narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice44b) (r.low 0 (by decide) 5 (by decide) (by decide))
                              have n46r1 : A 0 6=18 :=
                                narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice44b) (n46r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                              have n46r2 : H 0 6=1 :=
                                narrow356 (A 0 6) (H 0 5) (H 0 6) (n46r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                              have n46r3 : L 0 6=0 :=
                                narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n46r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n46r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n46r4 : A 0 7=9 :=
                                narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n46r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n46r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n46r5 : A 1 6=8 :=
                                narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n46r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n46r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n46r6 : L 1 6=0 :=
                                narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n46r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                              have n46r7 : A 2 6=16 :=
                                narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n46r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                              have n46r8 : L 2 5=1 :=
                                narrow362 (A 2 6) (L 2 6) (L 2 5) (n46r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                              have n46r9 : False :=
                                narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n46r8) (n46r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                              exact n46r9
                          ·
                            have n47r0 : A 9 4=6 :=
                              narrow446 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n43r1) (choice33b) (n0r101) (choice43b) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                            have n47r1 : A 11 3=12 :=
                              narrow447 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice43b) (n10r22) (n43r4) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                            have n47r2 : (3≤A 11 4 ∧ A 11 4≤12) :=
                              narrow448 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice43b) (choice41a) (n42r1) (n42r3) (n43r5) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n47r3 : A 8 5=6 :=
                              narrow449 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n43r0) (n10r17) (n47r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                            have n47r4 : L 7 5=1 :=
                              narrow450 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice42a) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n47r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                            have n47r5 : (2≤A 8 6 ∧ A 8 6≤8) ∨ (12≤A 8 6 ∧ A 8 6≤18) :=
                              narrow451 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n47r3) ((r.bounds 8 (by decide) 5).2.1) (n43r2) (n10r19) (n42r6) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n47r6 : (9≤A 7 6 ∧ A 7 6≤18) :=
                              narrow364 (A 7 6) (L 7 6) (L 7 5) ((r.bounds 7 (by decide) 6).1) ((r.bounds 7 (by decide) 6).2.1) (n47r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                            have n47r7 : (10≤A 7 6 ∧ A 7 6≤13) ∨ (15≤A 7 6 ∧ A 7 6≤18) :=
                              narrow452 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n47r6) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n47r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                            have n47r8 : (2≤A 9 6 ∧ A 9 6≤18) :=
                              narrow197 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n47r5) ((r.bounds 8 (by decide) 6).2.1) ((r.bounds 8 (by decide) 7).1) ((r.bounds 8 (by decide) 6).2.2) ((r.bounds 9 (by decide) 6).1) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                            have n47r9 : H 7 6=1 :=
                              narrow453 (A 7 6) (H 7 5) (H 7 6) (n47r7) (n10r13) ((r.bounds 7 (by decide) 6).2.2) (r.high 7 (by decide) 6 (by decide) (by decide))
                            have branch47 : L 0 5=0 ∨ L 0 5=1 := by
                              have hdomain := (r.bounds 0 (by decide) 5).2.1
                              omega
                            rcases branch47 with choice47a | choice47b
                            ·
                              have n48r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice47a) (r.low 0 (by decide) 5 (by decide) (by decide))
                              have n48r1 : A 0 6=9 :=
                                narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice47a) (n48r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                              have n48r2 : H 0 6=0 :=
                                narrow053 (A 0 6) (H 0 5) (H 0 6) (n48r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                              have n48r3 : L 0 6=1 :=
                                narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n48r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n48r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n48r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n48r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n48r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n48r5 : False :=
                                narrow216 (A 0 6) (L 0 6) (L 0 5) (n48r1) (n48r3) (choice47a) (r.low 0 (by decide) 5 (by decide) (by decide))
                              exact n48r5
                            ·
                              have n49r0 : A 0 6=9 ∨ A 0 6=18 :=
                                narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice47b) (r.low 0 (by decide) 5 (by decide) (by decide))
                              have n49r1 : A 0 6=18 :=
                                narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice47b) (n49r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                              have n49r2 : H 0 6=1 :=
                                narrow356 (A 0 6) (H 0 5) (H 0 6) (n49r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                              have n49r3 : L 0 6=0 :=
                                narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n49r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n49r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n49r4 : A 0 7=9 :=
                                narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n49r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n49r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n49r5 : A 1 6=8 :=
                                narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n49r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n49r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n49r6 : L 1 6=0 :=
                                narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n49r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                              have n49r7 : A 2 6=16 :=
                                narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n49r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                              have n49r8 : L 2 5=1 :=
                                narrow362 (A 2 6) (L 2 6) (L 2 5) (n49r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                              have n49r9 : False :=
                                narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n49r8) (n49r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                              exact n49r9
                        ·
                          have n50r0 : L 6 5=1 :=
                            narrow454 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n42r9) (n10r8) (choice42b) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                          have n50r1 : A 6 6=9 :=
                            narrow455 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n42r9) (n10r8) (choice42b) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                          have n50r2 : H 6 6=0 :=
                            narrow053 (A 6 6) (H 6 5) (H 6 6) (n50r1) (n10r8) ((r.bounds 6 (by decide) 6).2.2) (r.high 6 (by decide) 6 (by decide) (by decide))
                          have n50r3 : (7≤A 8 5 ∧ A 8 5≤8) :=
                            narrow456 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice42b) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n42r7) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                          have n50r4 : (7≤A 9 4 ∧ A 9 4≤8) :=
                            narrow457 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n50r3) (n10r17) (n42r5) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                          have n50r5 : A 8 6≤7 ∨ (10≤A 8 6 ∧ A 8 6≤17) :=
                            narrow458 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n50r3) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n42r6) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                          have n50r6 : A 9 6≤17 :=
                            narrow459 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n50r5) ((r.bounds 8 (by decide) 6).2.1) ((r.bounds 8 (by decide) 7).1) ((r.bounds 8 (by decide) 6).2.2) ((r.bounds 9 (by decide) 6).1) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                          have n50r7 : A 10 4=15 ∨ A 10 4=17 :=
                            narrow460 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n50r4) (choice33b) (n0r101) (n42r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                          have n50r8 : A 11 3=14 ∨ A 11 3=16 :=
                            narrow461 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n50r7) (n10r22) (n42r2) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                          have n50r9 : (5≤A 11 4 ∧ A 11 4≤16) :=
                            narrow462 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n50r7) (choice41a) (n42r1) (n42r3) (n42r4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                          have n50r10 : L 6 6=1 :=
                            narrow066 (A 6 6) (L 6 6) (L 6 5) (n50r1) ((r.bounds 6 (by decide) 6).2.1) (n50r0) (r.low 6 (by decide) 5 (by decide) (by decide))
                          have n50r11 : A 5 6=9 ∨ A 5 6=14 :=
                            narrow463 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n41r7) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n50r1) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                          have n50r12 : L 5 6=0 :=
                            narrow464 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n41r7) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n50r1) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                          have n50r13 : A 7 6≤9 :=
                            narrow387 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n50r1) (n50r10) ((r.bounds 6 (by decide) 7).1) (n50r2) ((r.bounds 7 (by decide) 6).1) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                          have n50r14 : A 4 7=0 ∨ (4≤A 4 7 ∧ A 4 7≤5) ∨ (9≤A 4 7 ∧ A 4 7≤10) ∨ (14≤A 4 7 ∧ A 4 7≤15) :=
                            narrow465 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n41r8) (n8r26) (n50r11) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                          have n50r15 : A 5 6=14 :=
                            narrow466 (A 5 6) (L 5 6) (L 5 5) (n50r11) (n50r12) (n10r24) (r.low 5 (by decide) 5 (by decide) (by decide))
                          have n50r16 : (4≤A 4 7 ∧ A 4 7≤5) ∨ (14≤A 4 7 ∧ A 4 7≤15) :=
                            narrow467 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n50r14) (n8r26) (n50r15) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                          have branch50 : A 10 4=15 ∨ A 10 4=17 := by
                            have hdomain := n50r7
                            omega
                          rcases branch50 with choice50a | choice50b
                          ·
                            have n51r0 : A 9 4=7 :=
                              narrow468 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n50r4) (choice33b) (n0r101) (choice50a) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                            have n51r1 : A 11 3=14 :=
                              narrow469 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice50a) (n10r22) (n50r8) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                            have n51r2 : (5≤A 11 4 ∧ A 11 4≤14) :=
                              narrow470 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice50a) (choice41a) (n42r1) (n42r3) (n50r9) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n51r3 : A 8 5=7 :=
                              narrow471 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n50r3) (n10r17) (n51r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                            have n51r4 : L 7 5=0 :=
                              narrow472 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice42b) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n51r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                            have n51r5 : (1≤A 8 6 ∧ A 8 6≤7) ∨ (11≤A 8 6 ∧ A 8 6≤17) :=
                              narrow473 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n51r3) ((r.bounds 8 (by decide) 5).2.1) (n50r5) (n10r19) (n42r6) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n51r6 : A 7 6≤3 ∨ (5≤A 7 6 ∧ A 7 6≤8) :=
                              narrow474 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n50r13) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n51r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                            have n51r7 : (1≤A 9 6 ∧ A 9 6≤17) :=
                              narrow475 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n51r5) ((r.bounds 8 (by decide) 6).2.1) ((r.bounds 8 (by decide) 7).1) ((r.bounds 8 (by decide) 6).2.2) (n50r6) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                            have n51r8 : A 6 7≤3 ∨ (5≤A 6 7 ∧ A 6 7≤8) ∨ (10≤A 6 7 ∧ A 6 7≤13) ∨ (15≤A 6 7 ∧ A 6 7≤18) :=
                              narrow476 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n50r1) (n50r10) ((r.bounds 6 (by decide) 7).1) (n50r2) (n51r6) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                            have n51r9 : H 7 6=0 :=
                              narrow477 (A 7 6) (H 7 5) (H 7 6) (n51r6) (n10r13) ((r.bounds 7 (by decide) 6).2.2) (r.high 7 (by decide) 6 (by decide) (by decide))
                            have branch51 : L 0 5=0 ∨ L 0 5=1 := by
                              have hdomain := (r.bounds 0 (by decide) 5).2.1
                              omega
                            rcases branch51 with choice51a | choice51b
                            ·
                              have n52r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice51a) (r.low 0 (by decide) 5 (by decide) (by decide))
                              have n52r1 : A 0 6=9 :=
                                narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice51a) (n52r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                              have n52r2 : H 0 6=0 :=
                                narrow053 (A 0 6) (H 0 5) (H 0 6) (n52r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                              have n52r3 : L 0 6=1 :=
                                narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n52r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n52r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n52r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n52r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n52r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n52r5 : False :=
                                narrow216 (A 0 6) (L 0 6) (L 0 5) (n52r1) (n52r3) (choice51a) (r.low 0 (by decide) 5 (by decide) (by decide))
                              exact n52r5
                            ·
                              have n53r0 : A 0 6=9 ∨ A 0 6=18 :=
                                narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice51b) (r.low 0 (by decide) 5 (by decide) (by decide))
                              have n53r1 : A 0 6=18 :=
                                narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice51b) (n53r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                              have n53r2 : H 0 6=1 :=
                                narrow356 (A 0 6) (H 0 5) (H 0 6) (n53r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                              have n53r3 : L 0 6=0 :=
                                narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n53r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n53r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n53r4 : A 0 7=9 :=
                                narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n53r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n53r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n53r5 : A 1 6=8 :=
                                narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n53r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n53r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                              have n53r6 : L 1 6=0 :=
                                narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n53r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                              have n53r7 : A 2 6=16 :=
                                narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n53r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                              have n53r8 : L 2 5=1 :=
                                narrow362 (A 2 6) (L 2 6) (L 2 5) (n53r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                              have n53r9 : False :=
                                narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n53r8) (n53r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                              exact n53r9
                          ·
                            have n54r0 : A 9 4=8 :=
                              narrow478 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n50r4) (choice33b) (n0r101) (choice50b) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                            have n54r1 : A 11 3=16 :=
                              narrow479 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice50b) (n10r22) (n50r8) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                            have n54r2 : (7≤A 11 4 ∧ A 11 4≤16) :=
                              narrow480 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice50b) (choice41a) (n42r1) (n42r3) (n50r9) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n54r3 : A 8 5=8 :=
                              narrow481 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n50r3) (n10r17) (n54r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                            have n54r4 : L 7 5=1 :=
                              narrow482 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice42b) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n54r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                            have n54r5 : A 8 6≤6 ∨ (10≤A 8 6 ∧ A 8 6≤16) :=
                              narrow483 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n54r3) ((r.bounds 8 (by decide) 5).2.1) (n50r5) (n10r19) (n42r6) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n54r6 : A 7 6=9 :=
                              narrow484 (A 7 6) (L 7 6) (L 7 5) (n50r13) ((r.bounds 7 (by decide) 6).2.1) (n54r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                            have n54r7 : L 7 6=1 :=
                              narrow485 (A 7 6) (L 7 6) (L 7 5) (n50r13) ((r.bounds 7 (by decide) 6).2.1) (n54r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                            have n54r8 : A 8 6=0 :=
                              narrow486 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n54r6) (n54r7) (n10r13) (n54r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                            have n54r9 : L 8 5=0 :=
                              narrow315 (A 8 6) (L 8 6) (L 8 5) (n54r8) ((r.bounds 8 (by decide) 6).2.1) ((r.bounds 8 (by decide) 5).2.1) (r.low 8 (by decide) 5 (by decide) (by decide))
                            have n54r10 : False :=
                              narrow487 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n54r3) (n54r9) (n54r8) (n10r19) (n42r6) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            exact n54r10
                      ·
                        have n55r0 : (9≤A 10 5 ∧ A 10 5≤18) :=
                          narrow364 (A 10 5) (L 10 5) (L 10 4) ((r.bounds 10 (by decide) 5).1) ((r.bounds 10 (by decide) 5).2.1) (choice41b) (r.low 10 (by decide) 4 (by decide) (by decide))
                        have n55r1 : A 11 4≤17 :=
                          narrow488 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n41r2) (choice41b) (n55r0) ((r.bounds 10 (by decide) 4).2.2) (terminal4) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                        have n55r2 : A 9 5=9 ∨ (14≤A 9 5 ∧ A 9 5≤18) :=
                          narrow388 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n41r1) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n55r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                        have branch55 : H 10 4=0 ∨ H 10 4=1 := by
                          have hdomain := (r.bounds 10 (by decide) 4).2.2
                          omega
                        rcases branch55 with choice55a | choice55b
                        ·
                          have n56r0 : A 10 4=9 :=
                            narrow489 (A 10 4) (H 10 3) (H 10 4) (n41r2) (n10r22) (choice55a) (r.high 10 (by decide) 4 (by decide) (by decide))
                          have n56r1 : A 11 4≤9 :=
                            narrow490 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n56r0) (choice41b) (n55r0) (choice55a) (n55r1) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                          have n56r2 : A 9 4=4 :=
                            narrow491 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n41r0) (choice33b) (n0r101) (n56r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                          have n56r3 : A 11 3=18 :=
                            narrow492 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n56r0) (n10r22) (n41r3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                          have n56r4 : A 8 5=4 :=
                            narrow493 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n41r4) (n10r17) (n56r2) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                          have n56r5 : A 7 5=11 :=
                            narrow494 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n41r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n56r4) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                          have n56r6 : L 7 5=1 :=
                            narrow495 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n41r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n56r4) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                          have n56r7 : (4≤A 8 6 ∧ A 8 6≤5) ∨ A 8 6=9 ∨ (14≤A 8 6 ∧ A 8 6≤15) :=
                            narrow496 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n56r4) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                          have n56r8 : A 9 5=9 ∨ A 9 5=14 :=
                            narrow497 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n56r4) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                          have n56r9 : (7≤A 6 6 ∧ A 6 6≤8) ∨ (17≤A 6 6 ∧ A 6 6≤18) :=
                            narrow498 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n41r6) (n10r8) (n56r5) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                          have n56r10 : (9≤A 7 6 ∧ A 7 6≤18) :=
                            narrow364 (A 7 6) (L 7 6) (L 7 5) ((r.bounds 7 (by decide) 6).1) ((r.bounds 7 (by decide) 6).2.1) (n56r6) (r.low 7 (by decide) 5 (by decide) (by decide))
                          have n56r11 : A 7 6=9 ∨ (11≤A 7 6 ∧ A 7 6≤12) ∨ A 7 6=14 ∨ (16≤A 7 6 ∧ A 7 6≤17) :=
                            narrow499 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n56r10) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n56r7) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                          have n56r12 : A 10 5=9 ∨ A 10 5=18 :=
                            narrow500 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n56r8) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n55r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                          have n56r13 : A 5 6=13 ∨ A 5 6=18 :=
                            narrow501 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n41r7) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n56r9) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                          have n56r14 : H 7 6=1 :=
                            narrow502 (A 7 6) (H 7 5) (H 7 6) (n56r11) (n10r13) ((r.bounds 7 (by decide) 6).2.2) (r.high 7 (by decide) 6 (by decide) (by decide))
                          have n56r15 : (8≤A 11 4 ∧ A 11 4≤9) :=
                            narrow503 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n56r0) (choice41b) (n56r12) (choice55a) (n56r1) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                          have n56r16 : (3≤A 4 7 ∧ A 4 7≤4) ∨ A 4 7=8 ∨ (13≤A 4 7 ∧ A 4 7≤14) ∨ A 4 7=18 :=
                            narrow504 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n41r8) (n8r26) (n56r13) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                          have branch56 : A 10 5=9 ∨ A 10 5=18 := by
                            have hdomain := n56r12
                            omega
                          rcases branch56 with choice56a | choice56b
                          ·
                            have n57r0 : L 9 5=1 :=
                              narrow505 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n56r8) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (choice56a) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                            have n57r1 : L 10 5=1 :=
                              narrow066 (A 10 5) (L 10 5) (L 10 4) (choice56a) ((r.bounds 10 (by decide) 5).2.1) (choice41b) (r.low 10 (by decide) 4 (by decide) (by decide))
                            have n57r2 : (9≤A 10 6 ∧ A 10 6≤18) :=
                              narrow364 (A 10 6) (L 10 6) (L 10 5) ((r.bounds 10 (by decide) 6).1) ((r.bounds 10 (by decide) 6).2.1) (n57r1) (r.low 10 (by decide) 5 (by decide) (by decide))
                            have n57r3 : A 11 4=9 :=
                              narrow506 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n56r0) (choice41b) (choice56a) (choice55a) (n56r15) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n57r4 : H 10 5=0 :=
                              narrow053 (A 10 5) (H 10 4) (H 10 5) (choice56a) (choice55a) ((r.bounds 10 (by decide) 5).2.2) (r.high 10 (by decide) 5 (by decide) (by decide))
                            have n57r5 : A 11 5≤9 :=
                              narrow507 (A 10 5) (L 10 5) (A 10 6) (H 10 5) (A 11 5) (choice56a) (n57r1) (n57r2) (n57r4) (terminal5) (r.even 10 (by decide) (by decide) 5 (by decide) (by decide))
                            have n57r6 : (9≤A 9 6 ∧ A 9 6≤18) :=
                              narrow364 (A 9 6) (L 9 6) (L 9 5) ((r.bounds 9 (by decide) 6).1) ((r.bounds 9 (by decide) 6).2.1) (n57r0) (r.low 9 (by decide) 5 (by decide) (by decide))
                            have n57r7 : A 9 6=9 ∨ (14≤A 9 6 ∧ A 9 6≤18) :=
                              narrow508 (A 9 6) (L 9 6) (H 9 5) (A 10 6) (n57r6) ((r.bounds 9 (by decide) 6).2.1) ((r.bounds 9 (by decide) 5).2.2) (n57r2) (r.odd 9 (by decide) (by decide) 6 (by decide) (by decide))
                            have n57r8 : A 8 7=0 ∨ (2≤A 8 7 ∧ A 8 7≤10) ∨ (12≤A 8 7 ∧ A 8 7≤18) :=
                              narrow509 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n56r7) ((r.bounds 8 (by decide) 6).2.1) ((r.bounds 8 (by decide) 7).1) ((r.bounds 8 (by decide) 6).2.2) (n57r7) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                            have branch57 : A 9 5=9 ∨ A 9 5=14 := by
                              have hdomain := n56r8
                              omega
                            rcases branch57 with choice57a | choice57b
                            ·
                              have n58r0 : (4≤A 8 6 ∧ A 8 6≤5) ∨ (14≤A 8 6 ∧ A 8 6≤15) :=
                                narrow510 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n56r4) ((r.bounds 8 (by decide) 5).2.1) (n56r7) (n10r19) (choice57a) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n58r1 : (2≤A 8 7 ∧ A 8 7≤5) ∨ (7≤A 8 7 ∧ A 8 7≤9) ∨ (12≤A 8 7 ∧ A 8 7≤15) ∨ (17≤A 8 7 ∧ A 8 7≤18) :=
                                narrow511 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n58r0) ((r.bounds 8 (by decide) 6).2.1) (n57r8) ((r.bounds 8 (by decide) 6).2.2) (n57r7) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                              have n58r2 : A 9 6=9 ∨ (14≤A 9 6 ∧ A 9 6≤15) :=
                                narrow512 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n58r0) ((r.bounds 8 (by decide) 6).2.1) (n57r8) ((r.bounds 8 (by decide) 6).2.2) (n57r7) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                              have n58r3 : H 9 5=0 :=
                                narrow053 (A 9 5) (H 9 4) (H 9 5) (choice57a) (n11r5) ((r.bounds 9 (by decide) 5).2.2) (r.high 9 (by decide) 5 (by decide) (by decide))
                              have n58r4 : (9≤A 10 6 ∧ A 10 6≤11) ∨ A 10 6=18 :=
                                narrow513 (A 9 6) (L 9 6) (H 9 5) (A 10 6) (n58r2) ((r.bounds 9 (by decide) 6).2.1) (n58r3) (n57r2) (r.odd 9 (by decide) (by decide) 6 (by decide) (by decide))
                              have n58r5 : A 11 5≤1 ∨ (8≤A 11 5 ∧ A 11 5≤9) :=
                                narrow514 (A 10 5) (L 10 5) (A 10 6) (H 10 5) (A 11 5) (choice56a) (n57r1) (n58r4) (n57r4) (n57r5) (r.even 10 (by decide) (by decide) 5 (by decide) (by decide))
                              have n58r6 : (11≤A 7 6 ∧ A 7 6≤12) ∨ (16≤A 7 6 ∧ A 7 6≤17) :=
                                narrow515 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n56r11) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n58r0) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                              have n58r7 : (1≤A 6 7 ∧ A 6 7≤9) ∨ (11≤A 6 7 ∧ A 6 7≤18) :=
                                narrow516 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n56r9) ((r.bounds 6 (by decide) 6).2.1) ((r.bounds 6 (by decide) 7).1) ((r.bounds 6 (by decide) 6).2.2) (n58r6) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                              have branch58 : A 5 6=13 ∨ A 5 6=18 := by
                                have hdomain := n56r13
                                omega
                              rcases branch58 with choice58a | choice58b
                              ·
                                have n59r0 : (3≤A 4 7 ∧ A 4 7≤4) ∨ (13≤A 4 7 ∧ A 4 7≤14) :=
                                  narrow517 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n56r16) (n8r26) (choice58a) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                                have n59r1 : (7≤A 6 6 ∧ A 6 6≤8) :=
                                  narrow518 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (choice58a) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n56r9) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                                have n59r2 : L 6 5=0 :=
                                  narrow519 (A 6 6) (L 6 6) (L 6 5) (n59r1) ((r.bounds 6 (by decide) 6).2.1) ((r.bounds 6 (by decide) 5).2.1) (r.low 6 (by decide) 5 (by decide) (by decide))
                                have n59r3 : A 6 6=8 :=
                                  narrow520 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) (n59r2) (n59r1) (n10r8) (n56r5) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                                have n59r4 : H 6 6=0 :=
                                  narrow035 (A 6 6) (H 6 5) (H 6 6) (n59r3) (n10r8) ((r.bounds 6 (by decide) 6).2.2) (r.high 6 (by decide) 6 (by decide) (by decide))
                                have n59r5 : (2≤A 6 7 ∧ A 6 7≤4) ∨ (7≤A 6 7 ∧ A 6 7≤9) ∨ (12≤A 6 7 ∧ A 6 7≤14) ∨ (17≤A 6 7 ∧ A 6 7≤18) :=
                                  narrow521 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n59r3) ((r.bounds 6 (by decide) 6).2.1) (n58r7) (n59r4) (n58r6) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                                have n59r6 : L 5 6=1 :=
                                  narrow482 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (choice58a) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n59r3) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                                have branch59 : L 0 5=0 ∨ L 0 5=1 := by
                                  have hdomain := (r.bounds 0 (by decide) 5).2.1
                                  omega
                                rcases branch59 with choice59a | choice59b
                                ·
                                  have n60r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                    narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice59a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                  have n60r1 : A 0 6=9 :=
                                    narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice59a) (n60r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                  have n60r2 : H 0 6=0 :=
                                    narrow053 (A 0 6) (H 0 5) (H 0 6) (n60r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                  have n60r3 : L 0 6=1 :=
                                    narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n60r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n60r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n60r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                    narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n60r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n60r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n60r5 : False :=
                                    narrow216 (A 0 6) (L 0 6) (L 0 5) (n60r1) (n60r3) (choice59a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                  exact n60r5
                                ·
                                  have n61r0 : A 0 6=9 ∨ A 0 6=18 :=
                                    narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice59b) (r.low 0 (by decide) 5 (by decide) (by decide))
                                  have n61r1 : A 0 6=18 :=
                                    narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice59b) (n61r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                  have n61r2 : H 0 6=1 :=
                                    narrow356 (A 0 6) (H 0 5) (H 0 6) (n61r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                  have n61r3 : L 0 6=0 :=
                                    narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n61r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n61r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n61r4 : A 0 7=9 :=
                                    narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n61r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n61r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n61r5 : A 1 6=8 :=
                                    narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n61r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n61r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n61r6 : L 1 6=0 :=
                                    narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n61r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n61r7 : A 2 6=16 :=
                                    narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n61r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n61r8 : L 2 5=1 :=
                                    narrow362 (A 2 6) (L 2 6) (L 2 5) (n61r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                                  have n61r9 : False :=
                                    narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n61r8) (n61r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                                  exact n61r9
                              ·
                                have n62r0 : L 4 6=1 :=
                                  narrow522 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n56r16) (n8r26) (choice58b) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                                have n62r1 : A 4 7=8 ∨ A 4 7=18 :=
                                  narrow523 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n56r16) (n8r26) (choice58b) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                                have n62r2 : (17≤A 6 6 ∧ A 6 6≤18) :=
                                  narrow524 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (choice58b) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n56r9) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                                have n62r3 : L 6 5=1 :=
                                  narrow525 (A 6 6) (L 6 6) (L 6 5) (n62r2) ((r.bounds 6 (by decide) 6).2.1) ((r.bounds 6 (by decide) 5).2.1) (r.low 6 (by decide) 5 (by decide) (by decide))
                                have n62r4 : A 6 6=17 :=
                                  narrow526 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) (n62r3) (n62r2) (n10r8) (n56r5) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                                have n62r5 : H 6 6=1 :=
                                  narrow527 (A 6 6) (H 6 5) (H 6 6) (n62r4) (n10r8) ((r.bounds 6 (by decide) 6).2.2) (r.high 6 (by decide) 6 (by decide) (by decide))
                                have n62r6 : (2≤A 6 7 ∧ A 6 7≤4) ∨ (7≤A 6 7 ∧ A 6 7≤8) ∨ (12≤A 6 7 ∧ A 6 7≤14) ∨ (17≤A 6 7 ∧ A 6 7≤18) :=
                                  narrow528 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n62r4) ((r.bounds 6 (by decide) 6).2.1) (n58r7) (n62r5) (n58r6) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                                have n62r7 : L 5 6=0 :=
                                  narrow529 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (choice58b) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n62r4) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                                have branch62 : L 0 5=0 ∨ L 0 5=1 := by
                                  have hdomain := (r.bounds 0 (by decide) 5).2.1
                                  omega
                                rcases branch62 with choice62a | choice62b
                                ·
                                  have n63r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                    narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice62a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                  have n63r1 : A 0 6=9 :=
                                    narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice62a) (n63r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                  have n63r2 : H 0 6=0 :=
                                    narrow053 (A 0 6) (H 0 5) (H 0 6) (n63r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                  have n63r3 : L 0 6=1 :=
                                    narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n63r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n63r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n63r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                    narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n63r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n63r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n63r5 : False :=
                                    narrow216 (A 0 6) (L 0 6) (L 0 5) (n63r1) (n63r3) (choice62a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                  exact n63r5
                                ·
                                  have n64r0 : A 0 6=9 ∨ A 0 6=18 :=
                                    narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice62b) (r.low 0 (by decide) 5 (by decide) (by decide))
                                  have n64r1 : A 0 6=18 :=
                                    narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice62b) (n64r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                  have n64r2 : H 0 6=1 :=
                                    narrow356 (A 0 6) (H 0 5) (H 0 6) (n64r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                  have n64r3 : L 0 6=0 :=
                                    narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n64r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n64r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n64r4 : A 0 7=9 :=
                                    narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n64r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n64r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n64r5 : A 1 6=8 :=
                                    narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n64r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n64r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n64r6 : L 1 6=0 :=
                                    narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n64r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n64r7 : A 2 6=16 :=
                                    narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n64r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                  have n64r8 : L 2 5=1 :=
                                    narrow362 (A 2 6) (L 2 6) (L 2 5) (n64r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                                  have n64r9 : False :=
                                    narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n64r8) (n64r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                                  exact n64r9
                            ·
                              have n65r0 : L 8 5=1 :=
                                narrow530 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n56r4) ((r.bounds 8 (by decide) 5).2.1) (n56r7) (n10r19) (choice57b) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n65r1 : A 8 6=9 :=
                                narrow531 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n56r4) ((r.bounds 8 (by decide) 5).2.1) (n56r7) (n10r19) (choice57b) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n65r2 : H 8 6=0 :=
                                narrow053 (A 8 6) (H 8 5) (H 8 6) (n65r1) (n10r19) ((r.bounds 8 (by decide) 6).2.2) (r.high 8 (by decide) 6 (by decide) (by decide))
                              have n65r3 : A 8 7=0 ∨ (5≤A 8 7 ∧ A 8 7≤10) ∨ (15≤A 8 7 ∧ A 8 7≤18) :=
                                narrow532 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n65r1) ((r.bounds 8 (by decide) 6).2.1) (n57r8) (n65r2) (n57r7) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                              have n65r4 : H 9 5=1 :=
                                narrow533 (A 9 5) (H 9 4) (H 9 5) (choice57b) (n11r5) ((r.bounds 9 (by decide) 5).2.2) (r.high 9 (by decide) 5 (by decide) (by decide))
                              have n65r5 : H 9 6=1 :=
                                narrow534 (A 9 6) (H 9 5) (H 9 6) (n57r7) (n65r4) ((r.bounds 9 (by decide) 6).2.2) (r.high 9 (by decide) 6 (by decide) (by decide))
                              have n65r6 : L 8 6=1 :=
                                narrow066 (A 8 6) (L 8 6) (L 8 5) (n65r1) ((r.bounds 8 (by decide) 6).2.1) (n65r0) (r.low 8 (by decide) 5 (by decide) (by decide))
                              have n65r7 : A 7 6=9 ∨ A 7 6=14 :=
                                narrow535 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n56r11) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n65r1) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                              have n65r8 : L 7 6=0 :=
                                narrow536 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n56r11) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n65r1) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                              have n65r9 : A 8 7=9 :=
                                narrow537 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n65r1) (n65r6) (n65r3) (n65r2) (n57r7) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                              have n65r10 : A 9 6=9 :=
                                narrow538 (A 8 6) (L 8 6) (A 8 7) (H 8 6) (A 9 6) (n65r1) (n65r6) (n65r3) (n65r2) (n57r7) (r.even 8 (by decide) (by decide) 6 (by decide) (by decide))
                              have n65r11 : A 6 7≤2 ∨ (4≤A 6 7 ∧ A 6 7≤7) ∨ (9≤A 6 7 ∧ A 6 7≤12) ∨ (14≤A 6 7 ∧ A 6 7≤17) :=
                                narrow539 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n56r9) ((r.bounds 6 (by decide) 6).2.1) ((r.bounds 6 (by decide) 7).1) ((r.bounds 6 (by decide) 6).2.2) (n65r7) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                              have n65r12 : A 7 6=14 :=
                                narrow466 (A 7 6) (L 7 6) (L 7 5) (n65r7) (n65r8) (n56r6) (r.low 7 (by decide) 5 (by decide) (by decide))
                              have n65r13 : L 9 6=1 :=
                                narrow066 (A 9 6) (L 9 6) (L 9 5) (n65r10) ((r.bounds 9 (by decide) 6).2.1) (n57r0) (r.low 9 (by decide) 5 (by decide) (by decide))
                              have n65r14 : False :=
                                narrow540 (A 9 6) (L 9 6) (H 9 5) (A 10 6) (n65r10) (n65r13) (n65r4) (n57r2) (r.odd 9 (by decide) (by decide) 6 (by decide) (by decide))
                              exact n65r14
                          ·
                            have n66r0 : A 9 5=9 :=
                              narrow541 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n56r8) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (choice56b) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                            have n66r1 : L 9 5=0 :=
                              narrow542 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n56r8) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (choice56b) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                            have n66r2 : A 11 4=8 :=
                              narrow543 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n56r0) (choice41b) (choice56b) (choice55a) (n56r15) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n66r3 : H 10 5=1 :=
                              narrow356 (A 10 5) (H 10 4) (H 10 5) (choice56b) (choice55a) ((r.bounds 10 (by decide) 5).2.2) (r.high 10 (by decide) 5 (by decide) (by decide))
                            have n66r4 : (8≤A 11 5 ∧ A 11 5≤18) :=
                              narrow544 (A 10 5) (L 10 5) (A 10 6) (H 10 5) (A 11 5) (choice56b) ((r.bounds 10 (by decide) 5).2.1) ((r.bounds 10 (by decide) 6).1) (n66r3) (terminal5) (r.even 10 (by decide) (by decide) 5 (by decide) (by decide))
                            have n66r5 : (4≤A 8 6 ∧ A 8 6≤5) ∨ (14≤A 8 6 ∧ A 8 6≤15) :=
                              narrow510 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n56r4) ((r.bounds 8 (by decide) 5).2.1) (n56r7) (n10r19) (n66r0) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n66r6 : False :=
                              narrow545 (A 9 5) (L 9 5) (L 9 4) (n66r0) (n66r1) (choice33b) (r.low 9 (by decide) 4 (by decide) (by decide))
                            exact n66r6
                        ·
                          have n67r0 : A 10 4=11 ∨ A 10 4=13 ∨ A 10 4=15 ∨ A 10 4=17 :=
                            narrow546 (A 10 4) (H 10 3) (H 10 4) (n41r2) (n10r22) (choice55b) (r.high 10 (by decide) 4 (by decide) (by decide))
                          have n67r1 : (2≤A 11 4 ∧ A 11 4≤17) :=
                            narrow547 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n67r0) (choice41b) (n55r0) (choice55b) (n55r1) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                          have n67r2 : H 10 5=1 :=
                            narrow415 (A 10 5) (H 10 4) (H 10 5) (n55r0) (choice55b) ((r.bounds 10 (by decide) 5).2.2) (r.high 10 (by decide) 5 (by decide) (by decide))
                          have n67r3 : (5≤A 9 4 ∧ A 9 4≤8) :=
                            narrow428 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n41r0) (choice33b) (n0r101) (n67r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                          have n67r4 : A 11 3=10 ∨ A 11 3=12 ∨ A 11 3=14 ∨ A 11 3=16 :=
                            narrow425 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n67r0) (n10r22) (n41r3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                          have n67r5 : (5≤A 8 5 ∧ A 8 5≤8) :=
                            narrow430 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n41r4) (n10r17) (n67r3) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                          have n67r6 : (12≤A 7 5 ∧ A 7 5≤13) :=
                            narrow431 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n41r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n67r5) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                          have n67r7 : (8≤A 6 6 ∧ A 6 6≤9) ∨ A 6 6=18 :=
                            narrow432 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n41r6) (n10r8) (n67r6) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                          have branch67 : A 7 5=12 ∨ A 7 5=13 := by
                            have hdomain := n67r6
                            omega
                          rcases branch67 with choice67a | choice67b
                          ·
                            have n68r0 : (5≤A 8 5 ∧ A 8 5≤6) :=
                              narrow433 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice67a) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n67r5) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                            have n68r1 : (5≤A 9 4 ∧ A 9 4≤6) :=
                              narrow434 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n68r0) (n10r17) (n67r3) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                            have n68r2 : (2≤A 8 6 ∧ A 8 6≤4) ∨ (7≤A 8 6 ∧ A 8 6≤9) ∨ (12≤A 8 6 ∧ A 8 6≤14) ∨ (17≤A 8 6 ∧ A 8 6≤18) :=
                              narrow548 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n68r0) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n68r3 : A 9 5=9 ∨ (14≤A 9 5 ∧ A 9 5≤16) :=
                              narrow549 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n68r0) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n68r4 : A 10 4=11 ∨ A 10 4=13 :=
                              narrow436 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n68r1) (choice33b) (n0r101) (n67r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                            have n68r5 : (9≤A 10 5 ∧ A 10 5≤13) ∨ A 10 5=18 :=
                              narrow550 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n68r3) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n55r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                            have n68r6 : A 11 3=10 ∨ A 11 3=12 :=
                              narrow437 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n68r4) (n10r22) (n67r4) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                            have n68r7 : (2≤A 11 4 ∧ A 11 4≤8) ∨ A 11 4=11 ∨ A 11 4=13 :=
                              narrow551 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n68r4) (choice41b) (n68r5) (choice55b) (n67r1) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n68r8 : A 7 6≤1 ∨ (3≤A 7 6 ∧ A 7 6≤6) ∨ (8≤A 7 6 ∧ A 7 6≤11) ∨ (13≤A 7 6 ∧ A 7 6≤16) ∨ A 7 6=18 :=
                              narrow552 (A 7 6) (L 7 6) (H 7 5) (A 8 6) ((r.bounds 7 (by decide) 6).1) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n68r2) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                            have branch68 : A 10 4=11 ∨ A 10 4=13 := by
                              have hdomain := n68r4
                              omega
                            rcases branch68 with choice68a | choice68b
                            ·
                              have n69r0 : A 9 4=5 :=
                                narrow439 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n68r1) (choice33b) (n0r101) (choice68a) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                              have n69r1 : A 11 3=10 :=
                                narrow440 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice68a) (n10r22) (n68r6) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                              have n69r2 : (2≤A 11 4 ∧ A 11 4≤6) ∨ A 11 4=11 :=
                                narrow553 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice68a) (choice41b) (n68r5) (choice55b) (n68r7) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                              have n69r3 : A 8 5=5 :=
                                narrow442 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n68r0) (n10r17) (n69r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                              have n69r4 : L 7 5=0 :=
                                narrow443 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice67a) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n69r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                              have n69r5 : (3≤A 8 6 ∧ A 8 6≤4) ∨ (8≤A 8 6 ∧ A 8 6≤9) ∨ (13≤A 8 6 ∧ A 8 6≤14) ∨ A 8 6=18 :=
                                narrow554 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n69r3) ((r.bounds 8 (by decide) 5).2.1) (n68r2) (n10r19) (n68r3) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n69r6 : A 9 5=9 ∨ (14≤A 9 5 ∧ A 9 5≤15) :=
                                narrow555 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n69r3) ((r.bounds 8 (by decide) 5).2.1) (n68r2) (n10r19) (n68r3) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n69r7 : A 7 6≤1 ∨ (3≤A 7 6 ∧ A 7 6≤6) ∨ (8≤A 7 6 ∧ A 7 6≤9) :=
                                narrow556 (A 7 6) (L 7 6) (L 7 5) (n68r8) ((r.bounds 7 (by decide) 6).2.1) (n69r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                              have n69r8 : A 7 6=1 ∨ (3≤A 7 6 ∧ A 7 6≤4) ∨ A 7 6=6 ∨ (8≤A 7 6 ∧ A 7 6≤9) :=
                                narrow557 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n69r7) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n69r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                              have n69r9 : (9≤A 10 5 ∧ A 10 5≤11) ∨ A 10 5=18 :=
                                narrow558 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n69r6) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n68r5) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                              have n69r10 : (2≤A 11 4 ∧ A 11 4≤4) ∨ A 11 4=11 :=
                                narrow559 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice68a) (choice41b) (n69r9) (choice55b) (n69r2) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                              have branch69 : L 0 5=0 ∨ L 0 5=1 := by
                                have hdomain := (r.bounds 0 (by decide) 5).2.1
                                omega
                              rcases branch69 with choice69a | choice69b
                              ·
                                have n70r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                  narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice69a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                have n70r1 : A 0 6=9 :=
                                  narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice69a) (n70r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                have n70r2 : H 0 6=0 :=
                                  narrow053 (A 0 6) (H 0 5) (H 0 6) (n70r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                have n70r3 : L 0 6=1 :=
                                  narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n70r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n70r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n70r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                  narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n70r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n70r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n70r5 : False :=
                                  narrow216 (A 0 6) (L 0 6) (L 0 5) (n70r1) (n70r3) (choice69a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                exact n70r5
                              ·
                                have n71r0 : A 0 6=9 ∨ A 0 6=18 :=
                                  narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice69b) (r.low 0 (by decide) 5 (by decide) (by decide))
                                have n71r1 : A 0 6=18 :=
                                  narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice69b) (n71r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                have n71r2 : H 0 6=1 :=
                                  narrow356 (A 0 6) (H 0 5) (H 0 6) (n71r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                have n71r3 : L 0 6=0 :=
                                  narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n71r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n71r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n71r4 : A 0 7=9 :=
                                  narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n71r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n71r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n71r5 : A 1 6=8 :=
                                  narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n71r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n71r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n71r6 : L 1 6=0 :=
                                  narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n71r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                have n71r7 : A 2 6=16 :=
                                  narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n71r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                have n71r8 : L 2 5=1 :=
                                  narrow362 (A 2 6) (L 2 6) (L 2 5) (n71r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                                have n71r9 : False :=
                                  narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n71r8) (n71r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                                exact n71r9
                            ·
                              have n72r0 : A 9 4=6 :=
                                narrow446 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n68r1) (choice33b) (n0r101) (choice68b) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                              have n72r1 : A 11 3=12 :=
                                narrow447 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice68b) (n10r22) (n68r6) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                              have n72r2 : (4≤A 11 4 ∧ A 11 4≤8) ∨ A 11 4=13 :=
                                narrow560 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice68b) (choice41b) (n68r5) (choice55b) (n68r7) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                              have n72r3 : A 8 5=6 :=
                                narrow449 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n68r0) (n10r17) (n72r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                              have n72r4 : L 7 5=1 :=
                                narrow450 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice67a) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n72r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                              have n72r5 : (2≤A 8 6 ∧ A 8 6≤3) ∨ (7≤A 8 6 ∧ A 8 6≤9) ∨ (12≤A 8 6 ∧ A 8 6≤13) ∨ (17≤A 8 6 ∧ A 8 6≤18) :=
                                narrow561 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n72r3) ((r.bounds 8 (by decide) 5).2.1) (n68r2) (n10r19) (n68r3) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n72r6 : (9≤A 7 6 ∧ A 7 6≤11) ∨ (13≤A 7 6 ∧ A 7 6≤16) ∨ A 7 6=18 :=
                                narrow562 (A 7 6) (L 7 6) (L 7 5) (n68r8) ((r.bounds 7 (by decide) 6).2.1) (n72r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                              have n72r7 : H 7 6=1 :=
                                narrow563 (A 7 6) (H 7 5) (H 7 6) (n72r6) (n10r13) ((r.bounds 7 (by decide) 6).2.2) (r.high 7 (by decide) 6 (by decide) (by decide))
                              have branch72 : L 0 5=0 ∨ L 0 5=1 := by
                                have hdomain := (r.bounds 0 (by decide) 5).2.1
                                omega
                              rcases branch72 with choice72a | choice72b
                              ·
                                have n73r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                  narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice72a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                have n73r1 : A 0 6=9 :=
                                  narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice72a) (n73r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                have n73r2 : H 0 6=0 :=
                                  narrow053 (A 0 6) (H 0 5) (H 0 6) (n73r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                have n73r3 : L 0 6=1 :=
                                  narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n73r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n73r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n73r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                  narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n73r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n73r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n73r5 : False :=
                                  narrow216 (A 0 6) (L 0 6) (L 0 5) (n73r1) (n73r3) (choice72a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                exact n73r5
                              ·
                                have n74r0 : A 0 6=9 ∨ A 0 6=18 :=
                                  narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice72b) (r.low 0 (by decide) 5 (by decide) (by decide))
                                have n74r1 : A 0 6=18 :=
                                  narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice72b) (n74r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                have n74r2 : H 0 6=1 :=
                                  narrow356 (A 0 6) (H 0 5) (H 0 6) (n74r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                have n74r3 : L 0 6=0 :=
                                  narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n74r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n74r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n74r4 : A 0 7=9 :=
                                  narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n74r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n74r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n74r5 : A 1 6=8 :=
                                  narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n74r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n74r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n74r6 : L 1 6=0 :=
                                  narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n74r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                have n74r7 : A 2 6=16 :=
                                  narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n74r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                have n74r8 : L 2 5=1 :=
                                  narrow362 (A 2 6) (L 2 6) (L 2 5) (n74r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                                have n74r9 : False :=
                                  narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n74r8) (n74r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                                exact n74r9
                          ·
                            have n75r0 : L 6 5=1 :=
                              narrow454 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n67r7) (n10r8) (choice67b) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                            have n75r1 : A 6 6=9 :=
                              narrow455 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n67r7) (n10r8) (choice67b) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                            have n75r2 : H 6 6=0 :=
                              narrow053 (A 6 6) (H 6 5) (H 6 6) (n75r1) (n10r8) ((r.bounds 6 (by decide) 6).2.2) (r.high 6 (by decide) 6 (by decide) (by decide))
                            have n75r3 : (7≤A 8 5 ∧ A 8 5≤8) :=
                              narrow456 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice67b) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n67r5) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                            have n75r4 : (7≤A 9 4 ∧ A 9 4≤8) :=
                              narrow457 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n75r3) (n10r17) (n67r3) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                            have n75r5 : A 8 6≤2 ∨ (5≤A 8 6 ∧ A 8 6≤12) ∨ (15≤A 8 6 ∧ A 8 6≤18) :=
                              narrow564 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n75r3) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 6).1) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                            have n75r6 : A 10 4=15 ∨ A 10 4=17 :=
                              narrow460 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n75r4) (choice33b) (n0r101) (n67r0) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                            have n75r7 : A 11 3=14 ∨ A 11 3=16 :=
                              narrow461 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (n75r6) (n10r22) (n67r4) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                            have n75r8 : (6≤A 11 4 ∧ A 11 4≤17) :=
                              narrow565 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (n75r6) (choice41b) (n55r0) (choice55b) (n67r1) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                            have n75r9 : L 6 6=1 :=
                              narrow066 (A 6 6) (L 6 6) (L 6 5) (n75r1) ((r.bounds 6 (by decide) 6).2.1) (n75r0) (r.low 6 (by decide) 5 (by decide) (by decide))
                            have n75r10 : A 5 6=9 ∨ A 5 6=14 :=
                              narrow463 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n41r7) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n75r1) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                            have n75r11 : L 5 6=0 :=
                              narrow464 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n41r7) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n75r1) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
                            have n75r12 : A 7 6=0 ∨ (2≤A 7 6 ∧ A 7 6≤5) ∨ (7≤A 7 6 ∧ A 7 6≤10) ∨ (12≤A 7 6 ∧ A 7 6≤15) ∨ (17≤A 7 6 ∧ A 7 6≤18) :=
                              narrow566 (A 7 6) (L 7 6) (H 7 5) (A 8 6) ((r.bounds 7 (by decide) 6).1) ((r.bounds 7 (by decide) 6).2.1) (n10r13) (n75r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                            have n75r13 : A 6 7=0 ∨ (2≤A 6 7 ∧ A 6 7≤5) ∨ (7≤A 6 7 ∧ A 6 7≤10) ∨ (12≤A 6 7 ∧ A 6 7≤15) ∨ (17≤A 6 7 ∧ A 6 7≤18) :=
                              narrow567 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n75r1) (n75r9) ((r.bounds 6 (by decide) 7).1) (n75r2) (n75r12) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                            have n75r14 : A 7 6=0 ∨ (2≤A 7 6 ∧ A 7 6≤5) ∨ (7≤A 7 6 ∧ A 7 6≤9) :=
                              narrow568 (A 6 6) (L 6 6) (A 6 7) (H 6 6) (A 7 6) (n75r1) (n75r9) ((r.bounds 6 (by decide) 7).1) (n75r2) (n75r12) (r.even 6 (by decide) (by decide) 6 (by decide) (by decide))
                            have n75r15 : A 4 7=0 ∨ (4≤A 4 7 ∧ A 4 7≤5) ∨ (9≤A 4 7 ∧ A 4 7≤10) ∨ (14≤A 4 7 ∧ A 4 7≤15) :=
                              narrow465 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n41r8) (n8r26) (n75r10) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                            have n75r16 : A 5 6=14 :=
                              narrow466 (A 5 6) (L 5 6) (L 5 5) (n75r10) (n75r11) (n10r24) (r.low 5 (by decide) 5 (by decide) (by decide))
                            have n75r17 : (4≤A 4 7 ∧ A 4 7≤5) ∨ (14≤A 4 7 ∧ A 4 7≤15) :=
                              narrow467 (A 4 6) (L 4 6) (A 4 7) (H 4 6) (A 5 6) (choice8b) ((r.bounds 4 (by decide) 6).2.1) (n75r15) (n8r26) (n75r16) (r.even 4 (by decide) (by decide) 6 (by decide) (by decide))
                            have branch75 : A 10 4=15 ∨ A 10 4=17 := by
                              have hdomain := n75r6
                              omega
                            rcases branch75 with choice75a | choice75b
                            ·
                              have n76r0 : A 9 4=7 :=
                                narrow468 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n75r4) (choice33b) (n0r101) (choice75a) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                              have n76r1 : A 11 3=14 :=
                                narrow469 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice75a) (n10r22) (n75r7) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                              have n76r2 : (6≤A 11 4 ∧ A 11 4≤15) :=
                                narrow569 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice75a) (choice41b) (n55r0) (choice55b) (n75r8) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                              have n76r3 : A 8 5=7 :=
                                narrow471 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n75r3) (n10r17) (n76r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                              have n76r4 : L 7 5=0 :=
                                narrow472 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice67b) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n76r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                              have n76r5 : (1≤A 8 6 ∧ A 8 6≤2) ∨ (6≤A 8 6 ∧ A 8 6≤9) ∨ (11≤A 8 6 ∧ A 8 6≤12) ∨ (16≤A 8 6 ∧ A 8 6≤18) :=
                                narrow570 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n76r3) ((r.bounds 8 (by decide) 5).2.1) (n75r5) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n76r6 : A 9 5=9 ∨ (14≤A 9 5 ∧ A 9 5≤17) :=
                                narrow571 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n76r3) ((r.bounds 8 (by decide) 5).2.1) (n75r5) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n76r7 : (9≤A 10 5 ∧ A 10 5≤15) ∨ A 10 5=18 :=
                                narrow572 (A 9 5) (L 9 5) (H 9 4) (A 10 5) (n76r6) ((r.bounds 9 (by decide) 5).2.1) (n11r5) (n55r0) (r.odd 9 (by decide) (by decide) 5 (by decide) (by decide))
                              have n76r8 : (6≤A 11 4 ∧ A 11 4≤12) ∨ A 11 4=15 :=
                                narrow573 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice75a) (choice41b) (n76r7) (choice55b) (n76r2) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                              have branch76 : L 0 5=0 ∨ L 0 5=1 := by
                                have hdomain := (r.bounds 0 (by decide) 5).2.1
                                omega
                              rcases branch76 with choice76a | choice76b
                              ·
                                have n77r0 : (8≤A 0 6 ∧ A 0 6≤9) :=
                                  narrow350 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice76a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                have n77r1 : A 0 6=9 :=
                                  narrow351 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice76a) (n77r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                have n77r2 : H 0 6=0 :=
                                  narrow053 (A 0 6) (H 0 5) (H 0 6) (n77r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                have n77r3 : L 0 6=1 :=
                                  narrow352 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n77r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n77r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n77r4 : (2≤A 0 7 ∧ A 0 7≤3) ∨ (7≤A 0 7 ∧ A 0 7≤8) ∨ (12≤A 0 7 ∧ A 0 7≤13) ∨ (17≤A 0 7 ∧ A 0 7≤18) :=
                                  narrow353 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n77r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n77r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n77r5 : False :=
                                  narrow216 (A 0 6) (L 0 6) (L 0 5) (n77r1) (n77r3) (choice76a) (r.low 0 (by decide) 5 (by decide) (by decide))
                                exact n77r5
                              ·
                                have n78r0 : A 0 6=9 ∨ A 0 6=18 :=
                                  narrow354 (A 0 6) (L 0 6) (L 0 5) (n32r3) ((r.bounds 0 (by decide) 6).2.1) (choice76b) (r.low 0 (by decide) 5 (by decide) (by decide))
                                have n78r1 : A 0 6=18 :=
                                  narrow355 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n32r1) (choice76b) (n78r0) (n32r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                                have n78r2 : H 0 6=1 :=
                                  narrow356 (A 0 6) (H 0 5) (H 0 6) (n78r1) (n32r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                                have n78r3 : L 0 6=0 :=
                                  narrow357 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n78r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n78r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n78r4 : A 0 7=9 :=
                                  narrow358 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n78r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n78r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n78r5 : A 1 6=8 :=
                                  narrow359 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n78r1) ((r.bounds 0 (by decide) 6).2.1) (n32r4) (n78r2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                                have n78r6 : L 1 6=0 :=
                                  narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n78r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                have n78r7 : A 2 6=16 :=
                                  narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n78r5) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                                have n78r8 : L 2 5=1 :=
                                  narrow362 (A 2 6) (L 2 6) (L 2 5) (n78r7) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                                have n78r9 : False :=
                                  narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n78r8) (n78r7) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                                exact n78r9
                            ·
                              have n79r0 : A 9 4=8 :=
                                narrow478 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n75r4) (choice33b) (n0r101) (choice75b) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
                              have n79r1 : A 11 3=16 :=
                                narrow479 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10a) (choice11b) (choice75b) (n10r22) (n75r7) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
                              have n79r2 : (8≤A 11 4 ∧ A 11 4≤17) :=
                                narrow574 (A 10 4) (L 10 4) (A 10 5) (H 10 4) (A 11 4) (choice75b) (choice41b) (n55r0) (choice55b) (n75r8) (r.even 10 (by decide) (by decide) 4 (by decide) (by decide))
                              have n79r3 : A 8 5=8 :=
                                narrow481 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32a) (n75r3) (n10r17) (n79r0) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                              have n79r4 : L 7 5=1 :=
                                narrow482 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (choice67b) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n79r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                              have n79r5 : A 8 6≤1 ∨ (5≤A 8 6 ∧ A 8 6≤11) ∨ (15≤A 8 6 ∧ A 8 6≤18) :=
                                narrow575 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n79r3) ((r.bounds 8 (by decide) 5).2.1) (n75r5) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              have n79r6 : A 7 6=9 :=
                                narrow576 (A 7 6) (L 7 6) (L 7 5) (n75r14) ((r.bounds 7 (by decide) 6).2.1) (n79r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                              have n79r7 : L 7 6=1 :=
                                narrow577 (A 7 6) (L 7 6) (L 7 5) (n75r14) ((r.bounds 7 (by decide) 6).2.1) (n79r4) (r.low 7 (by decide) 5 (by decide) (by decide))
                              have n79r8 : A 8 6=0 :=
                                narrow578 (A 7 6) (L 7 6) (H 7 5) (A 8 6) (n79r6) (n79r7) (n10r13) (n79r5) (r.odd 7 (by decide) (by decide) 6 (by decide) (by decide))
                              have n79r9 : L 8 5=0 :=
                                narrow315 (A 8 6) (L 8 6) (L 8 5) (n79r8) ((r.bounds 8 (by decide) 6).2.1) ((r.bounds 8 (by decide) 5).2.1) (r.low 8 (by decide) 5 (by decide) (by decide))
                              have n79r10 : False :=
                                narrow579 (A 8 5) (L 8 5) (A 8 6) (H 8 5) (A 9 5) (n79r3) (n79r9) (n79r8) (n10r19) (n55r2) (r.even 8 (by decide) (by decide) 5 (by decide) (by decide))
                              exact n79r10
                  ·
                    have n80r0 : A 8 5=9 :=
                      narrow580 (A 8 5) (L 8 5) (L 8 4) (n31r3) ((r.bounds 8 (by decide) 5).2.1) (choice32b) (r.low 8 (by decide) 4 (by decide) (by decide))
                    have n80r1 : L 8 5=1 :=
                      narrow581 (A 8 5) (L 8 5) (L 8 4) (n31r3) ((r.bounds 8 (by decide) 5).2.1) (choice32b) (r.low 8 (by decide) 4 (by decide) (by decide))
                    have n80r2 : (9≤A 8 6 ∧ A 8 6≤18) :=
                      narrow364 (A 8 6) (L 8 6) (L 8 5) ((r.bounds 8 (by decide) 6).1) ((r.bounds 8 (by decide) 6).2.1) (n80r1) (r.low 8 (by decide) 5 (by decide) (by decide))
                    have n80r3 : False :=
                      narrow582 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (choice32b) (n80r0) (n10r17) (n31r2) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                    exact n80r3
                ·
                  have n81r0 : (9≤A 0 5 ∧ A 0 5≤10) :=
                    narrow392 (A 0 5) (L 0 5) (L 0 4) (n6r49) ((r.bounds 0 (by decide) 5).2.1) (choice31b) (r.low 0 (by decide) 4 (by decide) (by decide))
                  have n81r1 : A 0 5=9 :=
                    narrow393 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n2r0) (choice31b) (n81r0) (n0r105) (n6r32) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
                  have n81r2 : H 0 5=1 :=
                    narrow046 (A 0 5) (H 0 4) (H 0 5) (n81r1) (n0r105) ((r.bounds 0 (by decide) 5).2.2) (r.high 0 (by decide) 5 (by decide) (by decide))
                  have n81r3 : (8≤A 0 6 ∧ A 0 6≤9) ∨ A 0 6=18 :=
                    narrow394 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n81r1) ((r.bounds 0 (by decide) 5).2.1) (n6r65) (n81r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                  have n81r4 : A 0 7≤3 ∨ (6≤A 0 7 ∧ A 0 7≤13) ∨ (16≤A 0 7 ∧ A 0 7≤18) :=
                    narrow338 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n81r3) ((r.bounds 0 (by decide) 6).2.1) (n8r19) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n81r5 : L 0 5=1 :=
                    narrow066 (A 0 5) (L 0 5) (L 0 4) (n81r1) ((r.bounds 0 (by decide) 5).2.1) (choice31b) (r.low 0 (by decide) 4 (by decide) (by decide))
                  have n81r6 : A 0 6=9 ∨ A 0 6=18 :=
                    narrow354 (A 0 6) (L 0 6) (L 0 5) (n81r3) ((r.bounds 0 (by decide) 6).2.1) (n81r5) (r.low 0 (by decide) 5 (by decide) (by decide))
                  have n81r7 : A 0 6=18 :=
                    narrow395 (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5) (n81r1) (n81r5) (n81r6) (n81r2) (n6r60) (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
                  have n81r8 : L 0 6=0 :=
                    narrow396 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n81r7) ((r.bounds 0 (by decide) 6).2.1) (n81r4) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n81r9 : A 0 7=0 ∨ (9≤A 0 7 ∧ A 0 7≤10) :=
                    narrow397 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n81r7) ((r.bounds 0 (by decide) 6).2.1) (n81r4) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n81r10 : A 1 6=8 :=
                    narrow398 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n81r7) ((r.bounds 0 (by decide) 6).2.1) (n81r4) ((r.bounds 0 (by decide) 6).2.2) (n8r16) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n81r11 : H 0 6=1 :=
                    narrow254 (A 0 6) (H 0 5) (H 0 6) (n81r7) (n81r2) ((r.bounds 0 (by decide) 6).2.2) (r.high 0 (by decide) 6 (by decide) (by decide))
                  have n81r12 : A 0 7=9 :=
                    narrow399 (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (n81r7) (n81r8) (n81r9) (n81r11) (n81r10) (r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
                  have n81r13 : L 1 6=0 :=
                    narrow360 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n81r10) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                  have n81r14 : A 2 6=16 :=
                    narrow361 (A 1 6) (L 1 6) (H 1 5) (A 2 6) (n81r10) ((r.bounds 1 (by decide) 6).2.1) (n6r52) (n8r0) (r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))
                  have n81r15 : L 2 5=1 :=
                    narrow362 (A 2 6) (L 2 6) (L 2 5) (n81r14) ((r.bounds 2 (by decide) 6).2.1) ((r.bounds 2 (by decide) 5).2.1) (r.low 2 (by decide) 5 (by decide) (by decide))
                  have n81r16 : False :=
                    narrow363 (A 2 5) (L 2 5) (A 2 6) (H 2 5) (A 3 5) (n6r55) (n81r15) (n81r14) (n6r62) (choice6b) (r.even 2 (by decide) (by decide) 5 (by decide) (by decide))
                  exact n81r16
            ·
              have n82r0 : L 9 3=1 :=
                narrow583 (A 9 3) (L 9 3) (H 9 2) (A 10 3) (n10r16) ((r.bounds 9 (by decide) 3).2.1) (n0r43) (choice10b) (r.odd 9 (by decide) (by decide) 3 (by decide) (by decide))
              have n82r1 : (17≤A 11 2 ∧ A 11 2≤18) :=
                narrow584 (A 10 2) (L 10 2) (A 10 3) (H 10 2) (A 11 2) (n0r46) ((r.bounds 10 (by decide) 2).2.1) (choice10b) (n0r47) (n10r21) (r.even 10 (by decide) (by decide) 2 (by decide) (by decide))
              have n82r2 : (9≤A 9 4 ∧ A 9 4≤10) :=
                narrow005 (A 9 4) (L 9 4) (L 9 3) (n10r18) ((r.bounds 9 (by decide) 4).2.1) (n82r0) (r.low 9 (by decide) 3 (by decide) (by decide))
              have n82r3 : (8≤A 8 5 ∧ A 8 5≤9) :=
                narrow585 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) ((r.bounds 8 (by decide) 4).2.1) (n10r14) (n10r17) (n82r2) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
              have n82r4 : A 10 4≤1 ∨ A 10 4=9 ∨ A 10 4=18 :=
                narrow008 (A 9 4) (L 9 4) (H 9 3) (A 10 4) (n82r2) ((r.bounds 9 (by decide) 4).2.1) (n0r101) ((r.bounds 10 (by decide) 4).1) (r.odd 9 (by decide) (by decide) 4 (by decide) (by decide))
              have n82r5 : A 7 5=9 ∨ A 7 5=13 :=
                narrow586 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n10r11) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (n82r3) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
              have n82r6 : A 11 3≤1 ∨ (8≤A 11 3 ∧ A 11 3≤10) ∨ (17≤A 11 3 ∧ A 11 3≤18) :=
                narrow587 (A 10 3) (L 10 3) (A 10 4) (H 10 3) (A 11 3) (choice10b) ((r.bounds 10 (by decide) 3).2.1) (n82r4) (n10r22) (terminal3) (r.even 10 (by decide) (by decide) 3 (by decide) (by decide))
              have n82r7 : (5≤A 6 6 ∧ A 6 6≤6) ∨ A 6 6=9 ∨ (15≤A 6 6 ∧ A 6 6≤16) :=
                narrow588 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n10r25) (n10r8) (n82r5) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
              have n82r8 : A 5 6=9 ∨ A 5 6=12 ∨ A 5 6=14 ∨ A 5 6=17 :=
                narrow589 (A 5 6) (L 5 6) (H 5 5) (A 6 6) (n10r27) ((r.bounds 5 (by decide) 6).2.1) (n10r3) (n82r7) (r.odd 5 (by decide) (by decide) 6 (by decide) (by decide))
              have branch82 : A 8 5=8 ∨ A 8 5=9 := by
                have hdomain := n82r3
                omega
              rcases branch82 with choice82a | choice82b
              ·
                have n83r0 : A 7 5=13 :=
                  narrow590 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n82r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (choice82a) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                have n83r1 : L 7 5=1 :=
                  narrow591 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n82r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (choice82a) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                have n83r2 : L 8 4=0 :=
                  narrow329 (A 8 5) (L 8 5) (L 8 4) (choice82a) ((r.bounds 8 (by decide) 5).2.1) ((r.bounds 8 (by decide) 4).2.1) (r.low 8 (by decide) 4 (by decide) (by decide))
                have n83r3 : False :=
                  narrow592 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n10r12) (n83r2) (choice82a) (n10r17) (n82r2) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
                exact n83r3
              ·
                have n84r0 : A 7 5=9 :=
                  narrow593 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n82r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (choice82b) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                have n84r1 : L 7 5=0 :=
                  narrow594 (A 7 5) (L 7 5) (H 7 4) (A 8 5) (n82r5) ((r.bounds 7 (by decide) 5).2.1) (n0r118) (choice82b) (r.odd 7 (by decide) (by decide) 5 (by decide) (by decide))
                have n84r2 : (5≤A 6 6 ∧ A 6 6≤6) ∨ (15≤A 6 6 ∧ A 6 6≤16) :=
                  narrow595 (A 6 5) (L 6 5) (A 6 6) (H 6 5) (A 7 5) (n10r6) ((r.bounds 6 (by decide) 5).2.1) (n82r7) (n10r8) (n84r0) (r.even 6 (by decide) (by decide) 5 (by decide) (by decide))
                have n84r3 : False :=
                  narrow545 (A 7 5) (L 7 5) (L 7 4) (n84r0) (n84r1) (n10r10) (r.low 7 (by decide) 4 (by decide) (by decide))
                exact n84r3

theorem fields_excluded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (observed : Values (fun i d => Fields.column E (t+i) (c-d)))
    (inlets : Inlets (fun i d => Fields.inlet E (t+i) (c-d))) : False := by
  exact stencil_excluded _ _ _ (fields_rules E h t c ht hc heven ho) observed inlets

theorem first228_excluded (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (observed : Values (fun i d => Fields.column (edge228 Q) (t+i) (c-d)))
    (inlets : Inlets (fun i d => Fields.inlet (edge228 Q) (t+i) (c-d))) : False := by
  exact fields_excluded (edge228 Q) (First228Fields.first228_column_laws Q h (t+11))
    t c (Nat.le_refl _) hc heven ho observed inlets

theorem fields_normalized_excluded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (observed : Values (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d))))
    (inlets : Inlets (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))) : False := by
  exact stencil_excluded _ _ _
    (normalized_rules _ _ _ (fields_rules E h t c ht hc heven ho) rotation) observed inlets

theorem first228_normalized_excluded (Q : Nat → List Nat) (h : First228 Q)
    (rotation t c : Nat) (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (observed : Values (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))) : False := by
  exact fields_normalized_excluded (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+11)) rotation t c (Nat.le_refl _)
    hc heven ho observed inlets

#print axioms stencil_excluded
#print axioms fields_excluded
#print axioms first228_excluded
#print axioms fields_normalized_excluded
#print axioms first228_normalized_excluded
end UniformSixRelaxationProbe.Query20W12ObservedInlets
