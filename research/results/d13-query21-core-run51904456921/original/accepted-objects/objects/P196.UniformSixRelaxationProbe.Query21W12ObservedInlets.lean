import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! Exact arithmetic proof transcribed from one saved finite contradiction.
Every domain narrowing and exhaustive branch is proved in Lean.
No solver answer, terminal inlet, or hidden period is trusted. -/
namespace UniformSixRelaxationProbe.Query21W12ObservedInlets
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
  A 0 1=17 ∧ A 1 1=8 ∧ A 2 1=17 ∧ A 3 1=8 ∧ A 4 1=17 ∧ A 5 1=16 ∧ A 6 1=14 ∧ A 7 1=9 ∧ A 8 1=0 ∧ A 9 1=0 ∧ A 10 1=0 ∧ A 11 1=8

def Inlets (L : Nat → Nat → Nat) : Prop :=
  L 0 1=0 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=0 ∧ L 4 1=0 ∧ L 5 1=1 ∧ L 6 1=0 ∧ L 7 1=1 ∧ L 8 1=0 ∧ L 9 1=0 ∧ L 10 1=0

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
    (_h4 : x4=16)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 := by
  omega

private theorem narrow015 (x0 x1 x2 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow016 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow017 (x0 x1 x2 : Nat)
    (_h0 : (8≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow018 (x0 x1 x2 : Nat)
    (_h0 : x0=16)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow019 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=16)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_h3 : x3=14)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=1 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow020 (x0 x1 x2 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow021 (x0 x1 x2 : Nat)
    (_h0 : x0=14)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow022 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=14)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=1)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=4 := by
  omega

private theorem narrow023 (x0 x1 x2 : Nat)
    (_h0 : x0=4)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow024 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow025 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow026 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=1 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow027 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x3≤10 ∨ x3=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split2 with h2 | h2 <;> omega

private theorem narrow028 (x0 x1 x2 : Nat)
    (_h0 : x0≤10 ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : x0≤9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow029 (x0 x1 x2 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow030 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4=0)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=0 := by
  omega

private theorem narrow031 (x0 x1 x2 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow032 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x2=0 := by
  have split2 : x2=0 ∨ x2=1 := by omega
  rcases split2 with h2 | h2 <;> omega

private theorem narrow033 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : x2≤9)
    (_h3 : x3=0)
    (_h4 : x4=8)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 := by
  omega

private theorem narrow034 (x0 x1 x2 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow035 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤10))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x2 ∧ x2≤9) ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow036 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=10 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow037 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤10))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow038 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=4 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow039 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=8)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow040 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=11 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow041 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow042 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : (9≤x4 ∧ x4≤14))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow043 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow044 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow045 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=0)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow046 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤9) ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4=10)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow047 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : (8≤x2 ∧ x2≤9) ∨ x2=18)
    (_h3 : x3=0)
    (_h4 : x4=10)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=9 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow048 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow049 (x0 x1 x2 : Nat)
    (_h0 : x0=10)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow050 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=4)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x2 ∧ x2≤4) ∨ (13≤x2 ∧ x2≤14) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow051 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤3) ∨ (12≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow052 (x0 x1 x2 : Nat)
    (_h0 : x0≤18)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow053 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤9) ∨ (14≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=9 ∨ (11≤x0 ∧ x0≤14) ∨ (16≤x0 ∧ x0≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow054 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : (4≤x2 ∧ x2≤9) ∨ (14≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x2 ∧ x2≤5) ∨ (14≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow055 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5) ∨ (14≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow056 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : (9≤x0 ∧ x0≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow057 (x0 x1 x2 : Nat)
    (_h0 : x0=9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow058 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤9)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤4) ∨ (13≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=1 ∨ x0=6 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow059 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=9)
    (_h1 : x1=1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4=1 ∨ x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=1 ∨ x2=6 ∨ x2=11 ∨ x2=16 := by
  omega

private theorem narrow060 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4) ∨ (13≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤6 ∨ (9≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow061 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4) ∨ (13≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (3≤x4 ∧ x4≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow062 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow063 (x0 x1 x2 x3 : Nat)
    (_h0 : (3≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤3) ∨ (12≤x3 ∧ x3≤13))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=6 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow064 (x0 x1 x2 x3 : Nat)
    (_h0 : (3≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (2≤x3 ∧ x3≤3) ∨ (12≤x3 ∧ x3≤13))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (12≤x3 ∧ x3≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow065 (x0 x1 x2 : Nat)
    (_h0 : (12≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow066 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8)
    (_h1 : x1=1)
    (_h2 : (12≤x2 ∧ x2≤13))
    (_h3 : x3=0)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=12 := by
  omega

private theorem narrow067 (x0 x1 x2 : Nat)
    (_h0 : x0=12)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow068 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤14) ∨ (16≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤8) ∨ (15≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow069 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4=9 ∨ (11≤x4 ∧ x4≤14) ∨ (16≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4=9 ∨ (11≤x4 ∧ x4≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow070 (x0 x1 x2 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow071 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (11≤x0 ∧ x0≤12) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow072 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=9 ∨ (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (4≤x3 ∧ x3≤5) ∨ (14≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (4≤x3 ∧ x3≤5) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow073 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤5))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow074 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1=0)
    (_h2 : (4≤x2 ∧ x2≤5))
    (_h3 : x3=0)
    (_h4 : x4=9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=5 := by
  omega

private theorem narrow075 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (9≤x4 ∧ x4≤15))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (2≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow076 (x0 x1 x2 : Nat)
    (_h0 : (9≤x0 ∧ x0≤15))
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow077 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤4) ∨ (13≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=11 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow078 (x0 x1 x2 x3 : Nat)
    (_h0 : (9≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (3≤x3 ∧ x3≤4) ∨ (13≤x3 ∧ x3≤14))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (3≤x3 ∧ x3≤4) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow079 (x0 x1 x2 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4))
    (_h1 : x1≤1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow080 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=0)
    (_h1 : x1=0)
    (_h2 : (3≤x2 ∧ x2≤4))
    (_h3 : x3=0)
    (_h4 : x4=4)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=4 := by
  omega

private theorem narrow081 (x0 x1 x2 : Nat)
    (_h0 : x0=4)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow082 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤5 ∨ (10≤x2 ∧ x2≤15) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow083 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=4)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=0)
    (_h4 : x4≤9)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (4≤x4 ∧ x4≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow084 (x0 x1 x2 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow085 (x0 x1 x2 x3 : Nat)
    (_h0 : (4≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤18)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (8≤x3 ∧ x3≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow086 (x0 x1 x2 : Nat)
    (_h0 : x0=1 ∨ x0=6 ∨ x0=11 ∨ x0=16)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_rel : x2=(x0+x1)/10) : x0=11 ∨ x0=16 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow087 (x0 x1 x2 : Nat)
    (_h0 : x0=1 ∨ x0=6)
    (_h1 : x1=1)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow088 (x0 x1 x2 : Nat)
    (_h0 : x0=11 ∨ x0=16)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=1 := by
  omega

private theorem narrow089 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=11 ∨ x0=16)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3=1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (1≤x4 ∧ x4≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow090 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (3≤x0 ∧ x0≤4) ∨ (13≤x0 ∧ x0≤14))
    (_h1 : x1≤1)
    (_h2 : x2≤6 ∨ (9≤x2 ∧ x2≤16))
    (_h3 : x3≤1)
    (_h4 : x4=6)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2≤3 ∨ (10≤x2 ∧ x2≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow091 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤3 ∨ (10≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤13 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow092 (x0 x1 x2 x3 : Nat)
    (_h0 : x0≤13)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (5≤x3 ∧ x3≤8) ∨ (15≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9) ∨ (12≤x0 ∧ x0≤13) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow093 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=6)
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3=12)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow094 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : (5≤x2 ∧ x2≤8) ∨ (15≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : (11≤x4 ∧ x4≤12))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x2 ∧ x2≤8) ∨ (17≤x2 ∧ x2≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow095 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (7≤x0 ∧ x0≤8) ∨ (17≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (7≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow096 (x0 x1 x2 x3 : Nat)
    (_h0 : (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=5)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=12 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow097 (x0 x1 x2 x3 : Nat)
    (_h0 : (11≤x0 ∧ x0≤12))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=5)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=0 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow098 (x0 x1 x2 : Nat)
    (_h0 : x0=5)
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow099 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=5)
    (_h1 : x1≤1)
    (_h2 : (2≤x2 ∧ x2≤9) ∨ (12≤x2 ∧ x2≤18))
    (_h3 : x3=0)
    (_h4 : x4=11)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x2 ∧ x2≤6) ∨ (15≤x2 ∧ x2≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow100 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : (5≤x0 ∧ x0≤6) ∨ (15≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (5≤x4 ∧ x4≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow101 (x0 x1 x2 x3 : Nat)
    (_h0 : (5≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3≤5 ∨ (10≤x3 ∧ x3≤15))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (5≤x0 ∧ x0≤7) ∨ (9≤x0 ∧ x0≤12) ∨ (14≤x0 ∧ x0≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow102 (x0 x1 x2 x3 : Nat)
    (_h0 : x0=11)
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : x3=4)
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow103 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0≤5 ∨ (10≤x0 ∧ x0≤15))
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : x4≤18)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x4≤15 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow104 (x0 x1 x2 x3 : Nat)
    (_h0 : (1≤x0 ∧ x0≤16))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : x3≤3 ∨ (10≤x3 ∧ x3≤13))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : x0=1 ∨ (5≤x0 ∧ x0≤6) ∨ (10≤x0 ∧ x0≤11) ∨ (15≤x0 ∧ x0≤16) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow105 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9) ∨ (12≤x0 ∧ x0≤13))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow106 (x0 x1 x2 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1=0)
    (_h2 : x2≤1)
    (_rel : x2=(x0+x1)/10) : x2=0 := by
  omega

private theorem narrow107 (x0 x1 x2 x3 : Nat)
    (_h0 : (2≤x0 ∧ x0≤4) ∨ (7≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_h3 : (7≤x3 ∧ x3≤8) ∨ (17≤x3 ∧ x3≤18))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : (3≤x0 ∧ x0≤4) ∨ (8≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow108 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : (7≤x2 ∧ x2≤8) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x1=1 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow109 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=12)
    (_h1 : x1≤1)
    (_h2 : (7≤x2 ∧ x2≤8) ∨ (17≤x2 ∧ x2≤18))
    (_h3 : x3=1)
    (_h4 : x4=12)
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : x2=8 ∨ x2=18 := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow110 (x0 x1 x2 x3 x4 : Nat)
    (_h0 : x0=8 ∨ x0=18)
    (_h1 : x1≤1)
    (_h2 : x2≤18)
    (_h3 : x3≤1)
    (_h4 : (7≤x4 ∧ x4≤18))
    (_rel : x4=(x0+x1)%10+(x2+x3)%10) : (8≤x4 ∧ x4≤18) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  have split3 : x3=0 ∨ x3=1 := by omega
  rcases split1 with h1 | h1 <;> rcases split3 with h3 | h3 <;> omega

private theorem narrow111 (x0 x1 x2 : Nat)
    (_h0 : (8≤x0 ∧ x0≤18))
    (_h1 : x1≤1)
    (_h2 : x2=0)
    (_rel : x2=(x0+x1)/10) : (8≤x0 ∧ x0≤9) := by
  have split1 : x1=0 ∨ x1=1 := by omega
  rcases split1 with h1 | h1 <;> omega

private theorem narrow112 (x0 x1 x2 x3 : Nat)
    (_h0 : (8≤x0 ∧ x0≤9))
    (_h1 : x1≤1)
    (_h2 : x2=1)
    (_h3 : (5≤x3 ∧ x3≤6) ∨ (15≤x3 ∧ x3≤16))
    (_rel : x3=(x0+x1)%10+(x0+x2)%10) : False := by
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
  have n0r20 : A 4 2=8 :=
    narrow014 (A 4 1) (L 4 1) (A 4 2) (H 4 1) (A 5 1) (_v4) (_l4) (n0r18) (n0r19) (_v5) (r.even 4 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r21 : H 4 2=0 :=
    narrow015 (A 4 2) (H 4 1) (H 4 2) (n0r20) (n0r19) ((r.bounds 4 (by decide) 2).2.2) (r.high 4 (by decide) 2 (by decide) (by decide))
  have n0r22 : (8≤A 5 2 ∧ A 5 2≤18) :=
    narrow016 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) ((r.bounds 4 (by decide) 2).2.1) ((r.bounds 4 (by decide) 3).1) (n0r21) ((r.bounds 5 (by decide) 2).1) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r23 : (9≤A 5 2 ∧ A 5 2≤18) :=
    narrow017 (A 5 2) (L 5 2) (L 5 1) (n0r22) ((r.bounds 5 (by decide) 2).2.1) (_l5) (r.low 5 (by decide) 1 (by decide) (by decide))
  have n0r24 : H 5 1=1 :=
    narrow018 (A 5 1) (H 5 0) (H 5 1) (_v5) ((r.bounds 5 (by decide) 0).2.2) ((r.bounds 5 (by decide) 1).2.2) (r.high 5 (by decide) 1 (by decide) (by decide))
  have n0r25 : H 5 0=1 :=
    narrow019 (A 5 1) (L 5 1) (H 5 0) (A 6 1) (_v5) (_l5) ((r.bounds 5 (by decide) 0).2.2) (_v6) (r.odd 5 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r26 : H 5 2=1 :=
    narrow020 (A 5 2) (H 5 1) (H 5 2) (n0r23) (n0r24) ((r.bounds 5 (by decide) 2).2.2) (r.high 5 (by decide) 2 (by decide) (by decide))
  have n0r27 : A 6 2≤9 :=
    narrow000 (A 6 2) (L 6 2) (L 6 1) ((r.bounds 6 (by decide) 2).1) ((r.bounds 6 (by decide) 2).2.1) (_l6) (r.low 6 (by decide) 1 (by decide) (by decide))
  have n0r28 : H 6 1=1 :=
    narrow021 (A 6 1) (H 6 0) (H 6 1) (_v6) ((r.bounds 6 (by decide) 0).2.2) ((r.bounds 6 (by decide) 1).2.2) (r.high 6 (by decide) 1 (by decide) (by decide))
  have n0r29 : A 6 2=4 :=
    narrow022 (A 6 1) (L 6 1) (A 6 2) (H 6 1) (A 7 1) (_v6) (_l6) (n0r27) (n0r28) (_v7) (r.even 6 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r30 : H 6 2=0 :=
    narrow023 (A 6 2) (H 6 1) (H 6 2) (n0r29) (n0r28) ((r.bounds 6 (by decide) 2).2.2) (r.high 6 (by decide) 2 (by decide) (by decide))
  have n0r31 : (4≤A 7 2 ∧ A 7 2≤14) :=
    narrow024 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) ((r.bounds 6 (by decide) 2).2.1) ((r.bounds 6 (by decide) 3).1) (n0r30) ((r.bounds 7 (by decide) 2).1) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r32 : (9≤A 7 2 ∧ A 7 2≤14) :=
    narrow025 (A 7 2) (L 7 2) (L 7 1) (n0r31) ((r.bounds 7 (by decide) 2).2.1) (_l7) (r.low 7 (by decide) 1 (by decide) (by decide))
  have n0r33 : H 7 0=1 :=
    narrow026 (A 7 1) (L 7 1) (H 7 0) (A 8 1) (_v7) (_l7) ((r.bounds 7 (by decide) 0).2.2) (_v8) (r.odd 7 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r34 : A 8 2≤10 ∨ A 8 2=18 :=
    narrow027 (A 7 2) (L 7 2) (H 7 1) (A 8 2) (n0r32) ((r.bounds 7 (by decide) 2).2.1) ((r.bounds 7 (by decide) 1).2.2) ((r.bounds 8 (by decide) 2).1) (r.odd 7 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r35 : A 8 2≤9 :=
    narrow028 (A 8 2) (L 8 2) (L 8 1) (n0r34) ((r.bounds 8 (by decide) 2).2.1) (_l8) (r.low 8 (by decide) 1 (by decide) (by decide))
  have n0r36 : H 8 1=0 :=
    narrow029 (A 8 1) (H 8 0) (H 8 1) (_v8) ((r.bounds 8 (by decide) 0).2.2) ((r.bounds 8 (by decide) 1).2.2) (r.high 8 (by decide) 1 (by decide) (by decide))
  have n0r37 : A 8 2=0 :=
    narrow030 (A 8 1) (L 8 1) (A 8 2) (H 8 1) (A 9 1) (_v8) (_l8) (n0r35) (n0r36) (_v9) (r.even 8 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r38 : H 8 2=0 :=
    narrow031 (A 8 2) (H 8 1) (H 8 2) (n0r37) (n0r36) ((r.bounds 8 (by decide) 2).2.2) (r.high 8 (by decide) 2 (by decide) (by decide))
  have n0r39 : A 9 2≤10 :=
    narrow004 (A 8 2) (L 8 2) (A 8 3) (H 8 2) (A 9 2) (n0r37) ((r.bounds 8 (by decide) 2).2.1) ((r.bounds 8 (by decide) 3).1) (n0r38) ((r.bounds 9 (by decide) 2).1) (r.even 8 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r40 : A 9 2≤9 :=
    narrow011 (A 9 2) (L 9 2) (L 9 1) (n0r39) ((r.bounds 9 (by decide) 2).2.1) (_l9) (r.low 9 (by decide) 1 (by decide) (by decide))
  have n0r41 : H 9 1=0 :=
    narrow029 (A 9 1) (H 9 0) (H 9 1) (_v9) ((r.bounds 9 (by decide) 0).2.2) ((r.bounds 9 (by decide) 1).2.2) (r.high 9 (by decide) 1 (by decide) (by decide))
  have n0r42 : H 9 0=0 :=
    narrow032 (A 9 1) (L 9 1) (H 9 0) (A 10 1) (_v9) (_l9) ((r.bounds 9 (by decide) 0).2.2) (_v10) (r.odd 9 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r43 : H 9 2=0 :=
    narrow013 (A 9 2) (H 9 1) (H 9 2) (n0r40) (n0r41) ((r.bounds 9 (by decide) 2).2.2) (r.high 9 (by decide) 2 (by decide) (by decide))
  have n0r44 : A 10 2≤9 :=
    narrow000 (A 10 2) (L 10 2) (L 10 1) ((r.bounds 10 (by decide) 2).1) ((r.bounds 10 (by decide) 2).2.1) (_l10) (r.low 10 (by decide) 1 (by decide) (by decide))
  have n0r45 : H 10 1=0 :=
    narrow029 (A 10 1) (H 10 0) (H 10 1) (_v10) ((r.bounds 10 (by decide) 0).2.2) ((r.bounds 10 (by decide) 1).2.2) (r.high 10 (by decide) 1 (by decide) (by decide))
  have n0r46 : A 10 2=8 :=
    narrow033 (A 10 1) (L 10 1) (A 10 2) (H 10 1) (A 11 1) (_v10) (_l10) (n0r44) (n0r45) (_v11) (r.even 10 (by decide) (by decide) 1 (by decide) (by decide))
  have n0r47 : H 10 2=0 :=
    narrow034 (A 10 2) (H 10 1) (H 10 2) (n0r46) (n0r45) ((r.bounds 10 (by decide) 2).2.2) (r.high 10 (by decide) 2 (by decide) (by decide))
  have n0r48 : (8≤A 11 2 ∧ A 11 2≤18) :=
    narrow016 (A 10 2) (L 10 2) (A 10 3) (H 10 2) (A 11 2) (n0r46) ((r.bounds 10 (by decide) 2).2.1) ((r.bounds 10 (by decide) 3).1) (n0r47) (terminal2) (r.even 10 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r49 : (8≤A 0 3 ∧ A 0 3≤9) ∨ A 0 3=18 :=
    narrow035 (A 0 2) (L 0 2) (A 0 3) (H 0 2) (A 1 2) (n0r2) ((r.bounds 0 (by decide) 2).2.1) ((r.bounds 0 (by decide) 3).1) (n0r3) (n0r5) (r.even 0 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r50 : A 1 2=10 :=
    narrow036 (A 1 2) (L 1 2) (H 1 1) (A 2 2) (n0r5) ((r.bounds 1 (by decide) 2).2.1) (n0r6) (n0r11) (r.odd 1 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r51 : L 1 2=0 :=
    narrow037 (A 1 2) (L 1 2) (H 1 1) (A 2 2) (n0r5) ((r.bounds 1 (by decide) 2).2.1) (n0r6) (n0r11) (r.odd 1 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r52 : A 3 2=4 :=
    narrow038 (A 3 2) (L 3 2) (H 3 1) (A 4 2) (n0r14) ((r.bounds 3 (by decide) 2).2.1) (n0r15) (n0r20) (r.odd 3 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r53 : L 3 2=0 :=
    narrow039 (A 3 2) (L 3 2) (H 3 1) (A 4 2) (n0r14) ((r.bounds 3 (by decide) 2).2.1) (n0r15) (n0r20) (r.odd 3 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r54 : A 5 2=11 :=
    narrow040 (A 5 2) (L 5 2) (H 5 1) (A 6 2) (n0r23) ((r.bounds 5 (by decide) 2).2.1) (n0r24) (n0r29) (r.odd 5 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r55 : L 5 2=1 :=
    narrow041 (A 5 2) (L 5 2) (H 5 1) (A 6 2) (n0r23) ((r.bounds 5 (by decide) 2).2.1) (n0r24) (n0r29) (r.odd 5 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r56 : (4≤A 6 3 ∧ A 6 3≤9) ∨ (14≤A 6 3 ∧ A 6 3≤18) :=
    narrow042 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) ((r.bounds 6 (by decide) 2).2.1) ((r.bounds 6 (by decide) 3).1) (n0r30) (n0r32) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r57 : H 7 1=1 :=
    narrow043 (A 7 1) (H 7 0) (H 7 1) (_v7) (n0r33) ((r.bounds 7 (by decide) 1).2.2) (r.high 7 (by decide) 1 (by decide) (by decide))
  have n0r58 : A 7 2=9 :=
    narrow044 (A 7 2) (L 7 2) (H 7 1) (A 8 2) (n0r32) ((r.bounds 7 (by decide) 2).2.1) (n0r57) (n0r37) (r.odd 7 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r59 : L 7 2=1 :=
    narrow045 (A 7 2) (L 7 2) (H 7 1) (A 8 2) (n0r32) ((r.bounds 7 (by decide) 2).2.1) (n0r57) (n0r37) (r.odd 7 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r60 : A 9 2=4 :=
    narrow038 (A 9 2) (L 9 2) (H 9 1) (A 10 2) (n0r40) ((r.bounds 9 (by decide) 2).2.1) (n0r41) (n0r46) (r.odd 9 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r61 : L 9 2=0 :=
    narrow039 (A 9 2) (L 9 2) (H 9 1) (A 10 2) (n0r40) ((r.bounds 9 (by decide) 2).2.1) (n0r41) (n0r46) (r.odd 9 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r62 : L 0 2=1 :=
    narrow046 (A 0 2) (L 0 2) (A 0 3) (H 0 2) (A 1 2) (n0r2) ((r.bounds 0 (by decide) 2).2.1) (n0r49) (n0r3) (n0r50) (r.even 0 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r63 : A 0 3=9 :=
    narrow047 (A 0 2) (L 0 2) (A 0 3) (H 0 2) (A 1 2) (n0r2) ((r.bounds 0 (by decide) 2).2.1) (n0r49) (n0r3) (n0r50) (r.even 0 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r64 : H 0 3=0 :=
    narrow048 (A 0 3) (H 0 2) (H 0 3) (n0r63) (n0r3) ((r.bounds 0 (by decide) 3).2.2) (r.high 0 (by decide) 3 (by decide) (by decide))
  have n0r65 : H 1 2=1 :=
    narrow049 (A 1 2) (H 1 1) (H 1 2) (n0r50) (n0r6) ((r.bounds 1 (by decide) 2).2.2) (r.high 1 (by decide) 2 (by decide) (by decide))
  have n0r66 : A 1 3≤9 :=
    narrow000 (A 1 3) (L 1 3) (L 1 2) ((r.bounds 1 (by decide) 3).1) ((r.bounds 1 (by decide) 3).2.1) (n0r51) (r.low 1 (by decide) 2 (by decide) (by decide))
  have n0r67 : (3≤A 2 3 ∧ A 2 3≤4) ∨ (13≤A 2 3 ∧ A 2 3≤14) :=
    narrow050 (A 2 2) (L 2 2) (A 2 3) (H 2 2) (A 3 2) (n0r11) ((r.bounds 2 (by decide) 2).2.1) ((r.bounds 2 (by decide) 3).1) (n0r12) (n0r52) (r.even 2 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r68 : A 3 3≤9 :=
    narrow000 (A 3 3) (L 3 3) (L 3 2) ((r.bounds 3 (by decide) 3).1) ((r.bounds 3 (by decide) 3).2.1) (n0r53) (r.low 3 (by decide) 2 (by decide) (by decide))
  have n0r69 : (2≤A 4 3 ∧ A 4 3≤3) ∨ (12≤A 4 3 ∧ A 4 3≤13) :=
    narrow051 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) ((r.bounds 4 (by decide) 2).2.1) ((r.bounds 4 (by decide) 3).1) (n0r21) (n0r54) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r70 : (9≤A 5 3 ∧ A 5 3≤18) :=
    narrow052 (A 5 3) (L 5 3) (L 5 2) ((r.bounds 5 (by decide) 3).1) ((r.bounds 5 (by decide) 3).2.1) (n0r55) (r.low 5 (by decide) 2 (by decide) (by decide))
  have n0r71 : A 5 3=9 ∨ (11≤A 5 3 ∧ A 5 3≤14) ∨ (16≤A 5 3 ∧ A 5 3≤18) :=
    narrow053 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (n0r70) ((r.bounds 5 (by decide) 3).2.1) (n0r26) (n0r56) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r72 : (4≤A 6 3 ∧ A 6 3≤5) ∨ (14≤A 6 3 ∧ A 6 3≤15) :=
    narrow054 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) ((r.bounds 6 (by decide) 2).2.1) (n0r56) (n0r30) (n0r58) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r73 : (4≤A 7 3 ∧ A 7 3≤15) :=
    narrow055 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n0r72) ((r.bounds 6 (by decide) 3).2.1) ((r.bounds 6 (by decide) 4).1) ((r.bounds 6 (by decide) 3).2.2) ((r.bounds 7 (by decide) 3).1) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r74 : H 7 2=1 :=
    narrow043 (A 7 2) (H 7 1) (H 7 2) (n0r58) (n0r57) ((r.bounds 7 (by decide) 2).2.2) (r.high 7 (by decide) 2 (by decide) (by decide))
  have n0r75 : (9≤A 7 3 ∧ A 7 3≤15) :=
    narrow056 (A 7 3) (L 7 3) (L 7 2) (n0r73) ((r.bounds 7 (by decide) 3).2.1) (n0r59) (r.low 7 (by decide) 2 (by decide) (by decide))
  have n0r76 : (3≤A 8 3 ∧ A 8 3≤4) ∨ (13≤A 8 3 ∧ A 8 3≤14) :=
    narrow050 (A 8 2) (L 8 2) (A 8 3) (H 8 2) (A 9 2) (n0r37) ((r.bounds 8 (by decide) 2).2.1) ((r.bounds 8 (by decide) 3).1) (n0r38) (n0r60) (r.even 8 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r77 : A 9 3≤9 :=
    narrow000 (A 9 3) (L 9 3) (L 9 2) ((r.bounds 9 (by decide) 3).1) ((r.bounds 9 (by decide) 3).2.1) (n0r61) (r.low 9 (by decide) 2 (by decide) (by decide))
  have n0r78 : L 0 3=1 :=
    narrow057 (A 0 3) (L 0 3) (L 0 2) (n0r63) ((r.bounds 0 (by decide) 3).2.1) (n0r62) (r.low 0 (by decide) 2 (by decide) (by decide))
  have n0r79 : A 1 3=1 ∨ A 1 3=6 :=
    narrow058 (A 1 3) (L 1 3) (H 1 2) (A 2 3) (n0r66) ((r.bounds 1 (by decide) 3).2.1) (n0r65) (n0r67) (r.odd 1 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r80 : A 0 4=1 ∨ A 0 4=6 ∨ A 0 4=11 ∨ A 0 4=16 :=
    narrow059 (A 0 3) (L 0 3) (A 0 4) (H 0 3) (A 1 3) (n0r63) (n0r78) ((r.bounds 0 (by decide) 4).1) (n0r64) (n0r79) (r.even 0 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r81 : A 2 4≤6 ∨ (9≤A 2 4 ∧ A 2 4≤16) :=
    narrow060 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n0r67) ((r.bounds 2 (by decide) 3).2.1) ((r.bounds 2 (by decide) 4).1) ((r.bounds 2 (by decide) 3).2.2) (n0r68) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r82 : (3≤A 3 3 ∧ A 3 3≤9) :=
    narrow061 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n0r67) ((r.bounds 2 (by decide) 3).2.1) ((r.bounds 2 (by decide) 4).1) ((r.bounds 2 (by decide) 3).2.2) (n0r68) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r83 : H 3 3=0 :=
    narrow062 (A 3 3) (H 3 2) (H 3 3) (n0r82) (n0r17) ((r.bounds 3 (by decide) 3).2.2) (r.high 3 (by decide) 3 (by decide) (by decide))
  have n0r84 : A 3 3=6 :=
    narrow063 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r82) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n0r69) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r85 : (12≤A 4 3 ∧ A 4 3≤13) :=
    narrow064 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r82) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n0r69) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r86 : L 4 2=1 :=
    narrow065 (A 4 3) (L 4 3) (L 4 2) (n0r85) ((r.bounds 4 (by decide) 3).2.1) ((r.bounds 4 (by decide) 2).2.1) (r.low 4 (by decide) 2 (by decide) (by decide))
  have n0r87 : A 4 3=12 :=
    narrow066 (A 4 2) (L 4 2) (A 4 3) (H 4 2) (A 5 2) (n0r20) (n0r86) (n0r85) (n0r21) (n0r54) (r.even 4 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r88 : H 4 3=1 :=
    narrow067 (A 4 3) (H 4 2) (H 4 3) (n0r87) (n0r21) ((r.bounds 4 (by decide) 3).2.2) (r.high 4 (by decide) 3 (by decide) (by decide))
  have n0r89 : (5≤A 4 4 ∧ A 4 4≤8) ∨ (15≤A 4 4 ∧ A 4 4≤18) :=
    narrow068 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r87) ((r.bounds 4 (by decide) 3).2.1) ((r.bounds 4 (by decide) 4).1) (n0r88) (n0r71) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r90 : A 5 3=9 ∨ (11≤A 5 3 ∧ A 5 3≤12) :=
    narrow069 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r87) ((r.bounds 4 (by decide) 3).2.1) ((r.bounds 4 (by decide) 4).1) (n0r88) (n0r71) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r91 : H 5 3=1 :=
    narrow070 (A 5 3) (H 5 2) (H 5 3) (n0r90) (n0r26) ((r.bounds 5 (by decide) 3).2.2) (r.high 5 (by decide) 3 (by decide) (by decide))
  have n0r92 : (11≤A 5 3 ∧ A 5 3≤12) :=
    narrow071 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (n0r90) ((r.bounds 5 (by decide) 3).2.1) (n0r26) (n0r72) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r93 : (4≤A 6 3 ∧ A 6 3≤5) :=
    narrow072 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (n0r90) ((r.bounds 5 (by decide) 3).2.1) (n0r26) (n0r72) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r94 : L 6 2=0 :=
    narrow073 (A 6 3) (L 6 3) (L 6 2) (n0r93) ((r.bounds 6 (by decide) 3).2.1) ((r.bounds 6 (by decide) 2).2.1) (r.low 6 (by decide) 2 (by decide) (by decide))
  have n0r95 : A 6 3=5 :=
    narrow074 (A 6 2) (L 6 2) (A 6 3) (H 6 2) (A 7 2) (n0r29) (n0r94) (n0r93) (n0r30) (n0r58) (r.even 6 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r96 : (2≤A 6 4 ∧ A 6 4≤9) ∨ (12≤A 6 4 ∧ A 6 4≤18) :=
    narrow075 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n0r95) ((r.bounds 6 (by decide) 3).2.1) ((r.bounds 6 (by decide) 4).1) ((r.bounds 6 (by decide) 3).2.2) (n0r75) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r97 : H 7 3=1 :=
    narrow076 (A 7 3) (H 7 2) (H 7 3) (n0r75) (n0r74) ((r.bounds 7 (by decide) 3).2.2) (r.high 7 (by decide) 3 (by decide) (by decide))
  have n0r98 : A 7 3=11 :=
    narrow077 (A 7 3) (L 7 3) (H 7 2) (A 8 3) (n0r75) ((r.bounds 7 (by decide) 3).2.1) (n0r74) (n0r76) (r.odd 7 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r99 : (3≤A 8 3 ∧ A 8 3≤4) :=
    narrow078 (A 7 3) (L 7 3) (H 7 2) (A 8 3) (n0r75) ((r.bounds 7 (by decide) 3).2.1) (n0r74) (n0r76) (r.odd 7 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r100 : L 8 2=0 :=
    narrow079 (A 8 3) (L 8 3) (L 8 2) (n0r99) ((r.bounds 8 (by decide) 3).2.1) ((r.bounds 8 (by decide) 2).2.1) (r.low 8 (by decide) 2 (by decide) (by decide))
  have n0r101 : A 8 3=4 :=
    narrow080 (A 8 2) (L 8 2) (A 8 3) (H 8 2) (A 9 2) (n0r37) (n0r100) (n0r99) (n0r38) (n0r60) (r.even 8 (by decide) (by decide) 2 (by decide) (by decide))
  have n0r102 : H 8 3=0 :=
    narrow081 (A 8 3) (H 8 2) (H 8 3) (n0r101) (n0r38) ((r.bounds 8 (by decide) 3).2.2) (r.high 8 (by decide) 3 (by decide) (by decide))
  have n0r103 : A 8 4≤5 ∨ (10≤A 8 4 ∧ A 8 4≤15) :=
    narrow082 (A 8 3) (L 8 3) (A 8 4) (H 8 3) (A 9 3) (n0r101) ((r.bounds 8 (by decide) 3).2.1) ((r.bounds 8 (by decide) 4).1) (n0r102) (n0r77) (r.even 8 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r104 : (4≤A 9 3 ∧ A 9 3≤9) :=
    narrow083 (A 8 3) (L 8 3) (A 8 4) (H 8 3) (A 9 3) (n0r101) ((r.bounds 8 (by decide) 3).2.1) ((r.bounds 8 (by decide) 4).1) (n0r102) (n0r77) (r.even 8 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r105 : H 9 3=0 :=
    narrow084 (A 9 3) (H 9 2) (H 9 3) (n0r104) (n0r43) ((r.bounds 9 (by decide) 3).2.2) (r.high 9 (by decide) 3 (by decide) (by decide))
  have n0r106 : (8≤A 10 3 ∧ A 10 3≤18) :=
    narrow085 (A 9 3) (L 9 3) (H 9 2) (A 10 3) (n0r104) ((r.bounds 9 (by decide) 3).2.1) (n0r43) ((r.bounds 10 (by decide) 3).1) (r.odd 9 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r107 : A 0 4=11 ∨ A 0 4=16 :=
    narrow086 (A 0 4) (L 0 4) (L 0 3) (n0r80) ((r.bounds 0 (by decide) 4).2.1) (n0r78) (r.low 0 (by decide) 3 (by decide) (by decide))
  have n0r108 : H 1 3=0 :=
    narrow087 (A 1 3) (H 1 2) (H 1 3) (n0r79) (n0r65) ((r.bounds 1 (by decide) 3).2.2) (r.high 1 (by decide) 3 (by decide) (by decide))
  have n0r109 : H 0 4=1 :=
    narrow088 (A 0 4) (H 0 3) (H 0 4) (n0r107) (n0r64) ((r.bounds 0 (by decide) 4).2.2) (r.high 0 (by decide) 4 (by decide) (by decide))
  have n0r110 : (1≤A 1 4 ∧ A 1 4≤16) :=
    narrow089 (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) (n0r107) ((r.bounds 0 (by decide) 4).2.1) ((r.bounds 0 (by decide) 5).1) (n0r109) ((r.bounds 1 (by decide) 4).1) (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r111 : A 2 4≤3 ∨ (10≤A 2 4 ∧ A 2 4≤13) :=
    narrow090 (A 2 3) (L 2 3) (A 2 4) (H 2 3) (A 3 3) (n0r67) ((r.bounds 2 (by decide) 3).2.1) (n0r81) ((r.bounds 2 (by decide) 3).2.2) (n0r84) (r.even 2 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r112 : A 3 4≤13 :=
    narrow091 (A 2 4) (L 2 4) (A 2 5) (H 2 4) (A 3 4) (n0r111) ((r.bounds 2 (by decide) 4).2.1) ((r.bounds 2 (by decide) 5).1) ((r.bounds 2 (by decide) 4).2.2) ((r.bounds 3 (by decide) 4).1) (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r113 : (2≤A 3 4 ∧ A 3 4≤4) ∨ (7≤A 3 4 ∧ A 3 4≤9) ∨ (12≤A 3 4 ∧ A 3 4≤13) :=
    narrow092 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n0r112) ((r.bounds 3 (by decide) 4).2.1) (n0r83) (n0r89) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r114 : L 3 3=0 :=
    narrow093 (A 3 3) (L 3 3) (H 3 2) (A 4 3) (n0r84) ((r.bounds 3 (by decide) 3).2.1) (n0r17) (n0r87) (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r115 : (7≤A 4 4 ∧ A 4 4≤8) ∨ (17≤A 4 4 ∧ A 4 4≤18) :=
    narrow094 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r87) ((r.bounds 4 (by decide) 3).2.1) (n0r89) (n0r88) (n0r92) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r116 : (7≤A 5 4 ∧ A 5 4≤18) :=
    narrow095 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n0r115) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 5).1) ((r.bounds 4 (by decide) 4).2.2) ((r.bounds 5 (by decide) 4).1) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r117 : A 5 3=12 :=
    narrow096 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (n0r92) ((r.bounds 5 (by decide) 3).2.1) (n0r26) (n0r95) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r118 : L 5 3=0 :=
    narrow097 (A 5 3) (L 5 3) (H 5 2) (A 6 3) (n0r92) ((r.bounds 5 (by decide) 3).2.1) (n0r26) (n0r95) (r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r119 : H 6 3=0 :=
    narrow098 (A 6 3) (H 6 2) (H 6 3) (n0r95) (n0r30) ((r.bounds 6 (by decide) 3).2.2) (r.high 6 (by decide) 3 (by decide) (by decide))
  have n0r120 : (5≤A 6 4 ∧ A 6 4≤6) ∨ (15≤A 6 4 ∧ A 6 4≤16) :=
    narrow099 (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3) (n0r95) ((r.bounds 6 (by decide) 3).2.1) (n0r96) (n0r119) (n0r98) (r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r121 : (5≤A 7 4 ∧ A 7 4≤16) :=
    narrow100 (A 6 4) (L 6 4) (A 6 5) (H 6 4) (A 7 4) (n0r120) ((r.bounds 6 (by decide) 4).2.1) ((r.bounds 6 (by decide) 5).1) ((r.bounds 6 (by decide) 4).2.2) ((r.bounds 7 (by decide) 4).1) (r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r122 : (5≤A 7 4 ∧ A 7 4≤7) ∨ (9≤A 7 4 ∧ A 7 4≤12) ∨ (14≤A 7 4 ∧ A 7 4≤16) :=
    narrow101 (A 7 4) (L 7 4) (H 7 3) (A 8 4) (n0r121) ((r.bounds 7 (by decide) 4).2.1) (n0r97) (n0r103) (r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r123 : L 7 3=1 :=
    narrow102 (A 7 3) (L 7 3) (H 7 2) (A 8 3) (n0r98) ((r.bounds 7 (by decide) 3).2.1) (n0r74) (n0r101) (r.odd 7 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r124 : A 9 4≤15 :=
    narrow103 (A 8 4) (L 8 4) (A 8 5) (H 8 4) (A 9 4) (n0r103) ((r.bounds 8 (by decide) 4).2.1) ((r.bounds 8 (by decide) 5).1) ((r.bounds 8 (by decide) 4).2.2) ((r.bounds 9 (by decide) 4).1) (r.even 8 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r125 : A 1 4=1 ∨ (5≤A 1 4 ∧ A 1 4≤6) ∨ (10≤A 1 4 ∧ A 1 4≤11) ∨ (15≤A 1 4 ∧ A 1 4≤16) :=
    narrow104 (A 1 4) (L 1 4) (H 1 3) (A 2 4) (n0r110) ((r.bounds 1 (by decide) 4).2.1) (n0r108) (n0r111) (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r126 : (2≤A 3 4 ∧ A 3 4≤4) ∨ (7≤A 3 4 ∧ A 3 4≤9) :=
    narrow105 (A 3 4) (L 3 4) (L 3 3) (n0r113) ((r.bounds 3 (by decide) 4).2.1) (n0r114) (r.low 3 (by decide) 3 (by decide) (by decide))
  have n0r127 : H 3 4=0 :=
    narrow106 (A 3 4) (H 3 3) (H 3 4) (n0r126) (n0r83) ((r.bounds 3 (by decide) 4).2.2) (r.high 3 (by decide) 4 (by decide) (by decide))
  have n0r128 : (3≤A 3 4 ∧ A 3 4≤4) ∨ (8≤A 3 4 ∧ A 3 4≤9) :=
    narrow107 (A 3 4) (L 3 4) (H 3 3) (A 4 4) (n0r126) ((r.bounds 3 (by decide) 4).2.1) (n0r83) (n0r115) (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r129 : L 4 3=1 :=
    narrow108 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r87) ((r.bounds 4 (by decide) 3).2.1) (n0r115) (n0r88) (n0r117) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r130 : A 4 4=8 ∨ A 4 4=18 :=
    narrow109 (A 4 3) (L 4 3) (A 4 4) (H 4 3) (A 5 3) (n0r87) ((r.bounds 4 (by decide) 3).2.1) (n0r115) (n0r88) (n0r117) (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have n0r131 : (8≤A 5 4 ∧ A 5 4≤18) :=
    narrow110 (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4) (n0r130) ((r.bounds 4 (by decide) 4).2.1) ((r.bounds 4 (by decide) 5).1) ((r.bounds 4 (by decide) 4).2.2) (n0r116) (r.even 4 (by decide) (by decide) 4 (by decide) (by decide))
  have n0r132 : (8≤A 5 4 ∧ A 5 4≤9) :=
    narrow111 (A 5 4) (L 5 4) (L 5 3) (n0r131) ((r.bounds 5 (by decide) 4).2.1) (n0r118) (r.low 5 (by decide) 3 (by decide) (by decide))
  have n0r133 : False :=
    narrow112 (A 5 4) (L 5 4) (H 5 3) (A 6 4) (n0r132) ((r.bounds 5 (by decide) 4).2.1) (n0r91) (n0r120) (r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))
  exact n0r133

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
end UniformSixRelaxationProbe.Query21W12ObservedInlets
