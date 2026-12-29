import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedDAGCoverage
import Init.Data.List.TakeDrop

/-! Necessary correlated eight-cell predecessors of the high-three Q29
opening under the SAME complete phase26 and phase28 maps.
Both terminal16/10 outputs and the true aligned/reflected inlets remain.
The accepted generic prefix cover is reused without another induction.
The two finite decide certificates are source-only until native checking.
This is a raw full-map restriction, not a ReturningLeftCap construction
or a claim that any listed prefix extends to a complete physical word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentySixTwentyEightHighThreePrefixRows

def highThreeTargetPrefix : List Nat := [10,6,5,4,5,6,6,12]

def highThreePredecessorsLow : List (List Nat) := [
  [1,1,11,5,6,1,16,8],
  [1,1,11,5,6,6,6,9],
  [1,1,15,10,11,5,16,8],
  [1,1,15,15,1,1,16,8],
  [1,1,15,15,1,6,6,9],
  [1,1,15,15,5,11,11,9],
  [1,1,15,15,5,11,11,8],
  [1,6,5,11,1,1,16,8],
  [1,6,5,11,1,6,6,9],
  [1,6,5,11,5,11,11,9],
  [1,6,5,11,5,11,11,8]]

def highThreePredecessorsHigh : List (List Nat) := [
  [5,11,10,10,11,5,16,8],
  [5,11,10,10,15,11,1,9],
  [5,11,10,10,15,15,11,4],
  [5,11,10,10,15,15,11,9],
  [5,11,10,10,15,15,11,8],
  [5,11,10,10,15,15,15,18],
  [5,11,10,15,1,1,16,8],
  [5,11,10,15,1,6,6,9],
  [5,11,10,15,5,11,11,9],
  [5,11,10,15,5,11,11,8],
  [5,11,15,5,6,6,6,9]]

def highThreePredecessorRows : Nat → List (List Nat)
  | 0 => highThreePredecessorsLow
  | _+1 => highThreePredecessorsHigh

def phase26PrefixPossible (ys : List Nat) : Bool :=
  decide (prefixPreimages ys [] 0 0 0 0 0≠[] ∨
    prefixPreimages ys [] 0 0 0 1 0≠[])

/- Factored local certificates for the measured closed-evaluation failure.
Each finite calculation covers one cell only. Saved paths are composed through
accepted DAG coverage; generalized empty prefixes retain arbitrary suffixes. -/
/- Shared logical adapters for the unchanged ordinary inverse and accepted
carry-annotated DAG coverage. These helpers contain no closed inverse evaluation. -/
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage

private theorem hi3_raw_cover_of_ports
    (ys seed : List Nat) (l i r s p : Nat) (P : List Nat → Prop)
    (hCover : PrefixPortCover ys seed l i r s p (fun row => P row.1)) :
    ∀ xs, xs∈prefixPreimages ys seed l i r s p → P xs := by
  intro xs hxs
  have hMapped :
      xs∈(prefixPreimagesWithPorts ys seed l i r s p).map (fun row => row.1) := by
    rw [prefix_preimages_with_ports_forget]
    exact hxs
  obtain ⟨row,hrow,hEqual⟩ := List.mem_map.mp hMapped
  exact Eq.mp (congrArg P hEqual) (hCover row hrow)

private theorem hi3_raw_empty_of_ports
    (ys seed : List Nat) (l i r s p : Nat)
    (hCover : PrefixPortCover ys seed l i r s p (fun _ => False)) :
    prefixPreimages ys seed l i r s p=[] := by
  have hEmpty := hi3_raw_cover_of_ports ys seed l i r s p
    (fun _ => False) hCover
  cases hList : prefixPreimages ys seed l i r s p with
  | nil => rfl
  | cons xs rest =>
    have hMember : xs∈prefixPreimages ys seed l i r s p := by
      rw [hList]
      exact List.mem_cons.mpr (Or.inl rfl)
    exact False.elim (hEmpty xs hMember)

private theorem hi3_filter_check_of_ports
    (ys seed : List Nat) (l i r s p : Nat)
    (rows : List (List Nat)) (test : List Nat → Bool)
    (hCover : PrefixPortCover ys seed l i r s p
      (fun row => test row.1=true → row.1∈rows)) :
    ((prefixPreimages ys seed l i r s p).filter test).all
      (fun xs => decide (xs∈rows))=true := by
  apply List.all_eq_true.mpr
  intro xs hxs
  have hParts := List.mem_filter.mp hxs
  have hRaw := hi3_raw_cover_of_ports ys seed l i r s p
    (fun word => test word=true → word∈rows) hCover
  exact decide_eq_true (hRaw xs hParts.1 hParts.2)

private theorem hi3_row_of_empty
    (ys : List Nat) (rows : List (List Nat))
    (hZero : prefixPreimages ys [] 0 0 0 0 0=[])
    (hOne : prefixPreimages ys [] 0 0 0 1 0=[]) :
    phase26PrefixPossible ys=true → ys∈rows := by
  intro hTrue
  have hPossible : prefixPreimages ys [] 0 0 0 0 0≠[] ∨
      prefixPreimages ys [] 0 0 0 1 0≠[] := of_decide_eq_true hTrue
  rcases hPossible with hPossible | hPossible
  · exact False.elim (hPossible hZero)
  · exact False.elim (hPossible hOne)

private theorem hi3_cover_false_elim
    (ys seed : List Nat) (l i r s p : Nat) (P : EndpointRow → Prop)
    (hCover : PrefixPortCover ys seed l i r s p (fun _ => False)) :
    PrefixPortCover ys seed l i r s p P := by
  intro row hrow
  exact False.elim (hCover row hrow)

#print axioms hi3_raw_cover_of_ports
#print axioms hi3_raw_empty_of_ports
#print axioms hi3_filter_check_of_ports
#print axioms hi3_row_of_empty
#print axioms hi3_cover_false_elim

private abbrev hi3_outer_pred (s : Nat) (prefix : List Nat)
    (row : EndpointRow) : Prop :=
  phase26PrefixPossible (prefix++row.1)=true →
    prefix++row.1∈highThreePredecessorRows s

private theorem hi3_step_0 :
    prefixPortTransitions 11 [] 1 0 0 0 0=[] := by
  decide +kernel

#print axioms hi3_step_0

private theorem hi3_step_1 :
    prefixPortTransitions 11 [] 1 0 0 1 1=[] := by
  decide +kernel

#print axioms hi3_step_1

private theorem hi3_step_2 :
    prefixPortTransitions 1 [] 0 0 1 0 1=[(10,0,0),(10,0,1)] := by
  decide +kernel

#print axioms hi3_step_2

private theorem hi3_step_3 :
    prefixPortTransitions 1 [] 0 0 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_3

private theorem hi3_step_4 :
    prefixPortTransitions 1 [] 0 0 0 0 0=[(0,1,0),(0,1,1)] := by
  decide +kernel

#print axioms hi3_step_4

private theorem hi3_step_5 :
    prefixPortTransitions 0 [] 1 0 1 0 1=[] := by
  decide +kernel

#print axioms hi3_step_5

private theorem hi3_step_6 :
    prefixPortTransitions 0 [] 1 0 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_6

private theorem hi3_step_7 :
    prefixPortTransitions 11 [] 0 1 1 0 9=[(10,1,0),(10,1,1)] := by
  decide +kernel

#print axioms hi3_step_7

private theorem hi3_step_8 :
    prefixPortTransitions 0 [] 1 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_8

private theorem hi3_step_9 :
    prefixPortTransitions 0 [] 1 0 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_9

private theorem hi3_step_10 :
    prefixPortTransitions 11 [] 1 1 1 0 9=[(10,0,0),(10,0,1)] := by
  decide +kernel

#print axioms hi3_step_10

private theorem hi3_step_11 :
    prefixPortTransitions 1 [] 0 1 1 0 1=[(9,1,0),(14,1,0)] := by
  decide +kernel

#print axioms hi3_step_11

private theorem hi3_step_12 :
    prefixPortTransitions 1 [] 0 1 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_12

private theorem hi3_step_13 :
    prefixPortTransitions 1 [] 0 0 0 1 0=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_13

private theorem hi3_step_14 :
    prefixPortTransitions 1 [] 1 0 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_14

private theorem hi3_step_15 :
    prefixPortTransitions 1 [] 1 0 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_15

private theorem hi3_step_16 :
    prefixPortTransitions 5 [] 1 0 1 0 1=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_16

private theorem hi3_step_17 :
    prefixPortTransitions 1 [] 1 1 0 0 3=[] := by
  decide +kernel

#print axioms hi3_step_17

private theorem hi3_step_18 :
    prefixPortTransitions 1 [] 1 1 0 1 4=[] := by
  decide +kernel

#print axioms hi3_step_18

private theorem hi3_step_19 :
    prefixPortTransitions 5 [] 1 0 1 1 2=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_19

private theorem hi3_step_20 :
    prefixPortTransitions 1 [] 0 0 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_20

private theorem hi3_step_21 :
    prefixPortTransitions 1 [] 0 0 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_21

private theorem hi3_step_22 :
    prefixPortTransitions 5 [] 1 0 0 0 1=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_22

private theorem hi3_step_23 :
    prefixPortTransitions 1 [] 0 1 0 0 3=[] := by
  decide +kernel

#print axioms hi3_step_23

private theorem hi3_step_24 :
    prefixPortTransitions 1 [] 0 1 0 1 4=[] := by
  decide +kernel

#print axioms hi3_step_24

private theorem hi3_step_25 :
    prefixPortTransitions 5 [] 1 0 0 1 2=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_25

private theorem hi3_step_26 :
    prefixPortTransitions 1 [] 1 0 1 0 2=[] := by
  decide +kernel

#print axioms hi3_step_26

private theorem hi3_step_27 :
    prefixPortTransitions 1 [] 1 0 1 1 3=[] := by
  decide +kernel

#print axioms hi3_step_27

private theorem hi3_step_28 :
    prefixPortTransitions 6 [] 1 0 1 0 4=[(10,1,0),(10,1,1)] := by
  decide +kernel

#print axioms hi3_step_28

private theorem hi3_step_29 :
    prefixPortTransitions 14 [] 0 0 1 0 1=[] := by
  decide +kernel

#print axioms hi3_step_29

private theorem hi3_step_30 :
    prefixPortTransitions 14 [] 0 0 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_30

private theorem hi3_step_31 :
    prefixPortTransitions 11 [] 0 1 0 0 9=[(0,1,0),(0,1,1)] := by
  decide +kernel

#print axioms hi3_step_31

private theorem hi3_step_32 :
    prefixPortTransitions 14 [] 0 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_32

private theorem hi3_step_33 :
    prefixPortTransitions 14 [] 0 0 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_33

private theorem hi3_step_34 :
    prefixPortTransitions 11 [] 1 1 0 0 9=[(0,0,0),(0,0,1)] := by
  decide +kernel

#print axioms hi3_step_34

private theorem hi3_step_35 :
    prefixPortTransitions 1 [] 1 1 0 0 1=[(4,0,0),(9,0,0)] := by
  decide +kernel

#print axioms hi3_step_35

private theorem hi3_step_36 :
    prefixPortTransitions 1 [] 1 1 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_36

private theorem hi3_step_37 :
    prefixPortTransitions 6 [] 1 0 1 1 5=[(15,0,0),(15,0,1)] := by
  decide +kernel

#print axioms hi3_step_37

private theorem hi3_step_38 :
    prefixPortTransitions 1 [] 0 0 1 0 2=[] := by
  decide +kernel

#print axioms hi3_step_38

private theorem hi3_step_39 :
    prefixPortTransitions 1 [] 0 0 1 1 3=[] := by
  decide +kernel

#print axioms hi3_step_39

private theorem hi3_step_40 :
    prefixPortTransitions 6 [] 1 1 0 0 3=[(0,1,0),(0,1,1)] := by
  decide +kernel

#print axioms hi3_step_40

private theorem hi3_step_41 :
    prefixPortTransitions 14 [] 1 0 1 0 1=[] := by
  decide +kernel

#print axioms hi3_step_41

private theorem hi3_step_42 :
    prefixPortTransitions 14 [] 1 0 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_42

private theorem hi3_step_43 :
    prefixPortTransitions 1 [] 0 1 0 0 1=[(4,1,0)] := by
  decide +kernel

#print axioms hi3_step_43

private theorem hi3_step_44 :
    prefixPortTransitions 1 [] 0 1 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_44

private theorem hi3_step_45 :
    prefixPortTransitions 6 [] 1 1 0 1 4=[(5,0,0),(5,0,1)] := by
  decide +kernel

#print axioms hi3_step_45

private theorem hi3_step_46 :
    prefixPortTransitions 1 [] 1 0 0 0 2=[] := by
  decide +kernel

#print axioms hi3_step_46

private theorem hi3_step_47 :
    prefixPortTransitions 1 [] 1 0 0 1 3=[] := by
  decide +kernel

#print axioms hi3_step_47

private theorem hi3_step_48 :
    prefixPortTransitions 6 [] 0 0 1 0 4=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_48

private theorem hi3_step_49 :
    prefixPortTransitions 1 [] 1 1 1 0 1=[(14,0,0)] := by
  decide +kernel

#print axioms hi3_step_49

private theorem hi3_step_50 :
    prefixPortTransitions 1 [] 1 1 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_50

private theorem hi3_step_51 :
    prefixPortTransitions 6 [] 0 0 1 1 5=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_51

private theorem hi3_step_52 :
    prefixPortTransitions 1 [] 0 0 0 0 2=[] := by
  decide +kernel

#print axioms hi3_step_52

private theorem hi3_step_53 :
    prefixPortTransitions 1 [] 0 0 0 1 3=[] := by
  decide +kernel

#print axioms hi3_step_53

private theorem hi3_step_54 :
    prefixPortTransitions 6 [] 0 1 0 0 3=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_54

private theorem hi3_step_55 :
    prefixPortTransitions 14 [] 1 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_55

private theorem hi3_step_56 :
    prefixPortTransitions 14 [] 1 0 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_56

private theorem hi3_step_57 :
    prefixPortTransitions 6 [] 0 1 0 1 4=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_57

private theorem hi3_step_58 :
    prefixPortTransitions 18 [] 0 0 1 0 1=[] := by
  decide +kernel

#print axioms hi3_step_58

private theorem hi3_step_59 :
    prefixPortTransitions 18 [] 0 0 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_59

private theorem hi3_step_60 :
    prefixPortTransitions 18 [] 0 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_60

private theorem hi3_step_61 :
    prefixPortTransitions 18 [] 0 0 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_61

private theorem hi3_step_62 :
    prefixPortTransitions 18 [] 1 0 1 0 1=[] := by
  decide +kernel

#print axioms hi3_step_62

private theorem hi3_step_63 :
    prefixPortTransitions 18 [] 1 0 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_63

private theorem hi3_step_64 :
    prefixPortTransitions 18 [] 1 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_64

private theorem hi3_step_65 :
    prefixPortTransitions 18 [] 1 0 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_65

private theorem hi3_step_66 :
    prefixPortTransitions 6 [] 1 0 1 0 2=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_66

private theorem hi3_step_67 :
    prefixPortTransitions 6 [] 1 0 1 1 3=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_67

private theorem hi3_step_68 :
    prefixPortTransitions 6 [] 1 1 0 0 1=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_68

private theorem hi3_step_69 :
    prefixPortTransitions 6 [] 1 1 0 1 2=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_69

private theorem hi3_step_70 :
    prefixPortTransitions 1 [] 1 0 0 0 4=[] := by
  decide +kernel

#print axioms hi3_step_70

private theorem hi3_step_71 :
    prefixPortTransitions 1 [] 1 0 0 1 5=[] := by
  decide +kernel

#print axioms hi3_step_71

private theorem hi3_step_72 :
    prefixPortTransitions 6 [] 0 0 1 0 2=[(12,0,0),(12,0,1)] := by
  decide +kernel

#print axioms hi3_step_72

private theorem hi3_step_73 :
    prefixPortTransitions 1 [] 1 1 1 0 3=[] := by
  decide +kernel

#print axioms hi3_step_73

private theorem hi3_step_74 :
    prefixPortTransitions 1 [] 1 1 1 1 4=[] := by
  decide +kernel

#print axioms hi3_step_74

private theorem hi3_step_75 :
    prefixPortTransitions 6 [] 0 0 1 1 3=[(16,1,0),(16,1,1)] := by
  decide +kernel

#print axioms hi3_step_75

private theorem hi3_step_76 :
    prefixPortTransitions 1 [] 0 0 0 0 4=[] := by
  decide +kernel

#print axioms hi3_step_76

private theorem hi3_step_77 :
    prefixPortTransitions 1 [] 0 0 0 1 5=[] := by
  decide +kernel

#print axioms hi3_step_77

private theorem hi3_step_78 :
    prefixPortTransitions 6 [] 0 1 0 0 1=[(2,0,0),(2,0,1)] := by
  decide +kernel

#print axioms hi3_step_78

private theorem hi3_step_79 :
    prefixPortTransitions 1 [] 0 1 1 0 3=[] := by
  decide +kernel

#print axioms hi3_step_79

private theorem hi3_step_80 :
    prefixPortTransitions 1 [] 0 1 1 1 4=[] := by
  decide +kernel

#print axioms hi3_step_80

private theorem hi3_step_81 :
    prefixPortTransitions 6 [] 0 1 0 1 2=[(6,1,0),(6,1,1)] := by
  decide +kernel

#print axioms hi3_step_81

private theorem hi3_step_82 :
    prefixPortTransitions 6 [] 1 0 0 0 2=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_82

private theorem hi3_step_83 :
    prefixPortTransitions 6 [] 1 0 0 1 3=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_83

private theorem hi3_step_84 :
    prefixPortTransitions 6 [] 1 1 1 0 1=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_84

private theorem hi3_step_85 :
    prefixPortTransitions 6 [] 1 1 1 1 2=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_85

private theorem hi3_step_86 :
    prefixPortTransitions 6 [] 0 0 0 0 2=[(2,0,0),(2,0,1)] := by
  decide +kernel

#print axioms hi3_step_86

private theorem hi3_step_87 :
    prefixPortTransitions 6 [] 0 0 0 1 3=[(6,1,0),(6,1,1)] := by
  decide +kernel

#print axioms hi3_step_87

private theorem hi3_step_88 :
    prefixPortTransitions 6 [] 0 1 1 0 1=[(12,0,0),(12,0,1)] := by
  decide +kernel

#print axioms hi3_step_88

private theorem hi3_step_89 :
    prefixPortTransitions 6 [] 0 1 1 1 2=[(16,1,0),(16,1,1)] := by
  decide +kernel

#print axioms hi3_step_89

private theorem hi3_step_90 :
    prefixPortTransitions 15 [] 1 0 0 0 0=[] := by
  decide +kernel

#print axioms hi3_step_90

private theorem hi3_step_91 :
    prefixPortTransitions 15 [] 1 0 0 1 1=[] := by
  decide +kernel

#print axioms hi3_step_91

private theorem hi3_step_92 :
    prefixPortTransitions 1 [] 0 0 1 0 6=[] := by
  decide +kernel

#print axioms hi3_step_92

private theorem hi3_step_93 :
    prefixPortTransitions 1 [] 0 0 1 1 7=[] := by
  decide +kernel

#print axioms hi3_step_93

private theorem hi3_step_94 :
    prefixPortTransitions 11 [] 1 0 0 0 5=[(2,1,0),(2,1,1)] := by
  decide +kernel

#print axioms hi3_step_94

private theorem hi3_step_95 :
    prefixPortTransitions 1 [] 0 1 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_95

private theorem hi3_step_96 :
    prefixPortTransitions 1 [] 0 1 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_96

private theorem hi3_step_97 :
    prefixPortTransitions 11 [] 1 0 0 1 6=[(7,0,0),(7,0,1)] := by
  decide +kernel

#print axioms hi3_step_97

private theorem hi3_step_98 :
    prefixPortTransitions 10 [] 1 0 1 0 5=[(12,0,0),(12,0,1)] := by
  decide +kernel

#print axioms hi3_step_98

private theorem hi3_step_99 :
    prefixPortTransitions 1 [] 1 0 1 0 6=[] := by
  decide +kernel

#print axioms hi3_step_99

private theorem hi3_step_100 :
    prefixPortTransitions 1 [] 1 0 1 1 7=[] := by
  decide +kernel

#print axioms hi3_step_100

private theorem hi3_step_101 :
    prefixPortTransitions 11 [] 1 1 1 0 4=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_101

private theorem hi3_step_102 :
    prefixPortTransitions 1 [] 1 1 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_102

private theorem hi3_step_103 :
    prefixPortTransitions 1 [] 1 1 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_103

private theorem hi3_step_104 :
    prefixPortTransitions 11 [] 1 1 1 1 5=[(17,0,0),(17,0,1)] := by
  decide +kernel

#print axioms hi3_step_104

private theorem hi3_step_105 :
    prefixPortTransitions 10 [] 1 0 1 1 6=[(16,1,0),(16,1,1)] := by
  decide +kernel

#print axioms hi3_step_105

private theorem hi3_step_106 :
    prefixPortTransitions 15 [] 0 1 1 0 9=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_106

private theorem hi3_step_107 :
    prefixPortTransitions 1 [] 0 0 0 0 6=[] := by
  decide +kernel

#print axioms hi3_step_107

private theorem hi3_step_108 :
    prefixPortTransitions 1 [] 0 0 0 1 7=[] := by
  decide +kernel

#print axioms hi3_step_108

private theorem hi3_step_109 :
    prefixPortTransitions 11 [] 0 0 0 0 5=[(3,0,0),(3,0,1)] := by
  decide +kernel

#print axioms hi3_step_109

private theorem hi3_step_110 :
    prefixPortTransitions 1 [] 0 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_110

private theorem hi3_step_111 :
    prefixPortTransitions 1 [] 0 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_111

private theorem hi3_step_112 :
    prefixPortTransitions 11 [] 0 0 0 1 6=[(7,1,0),(7,1,1)] := by
  decide +kernel

#print axioms hi3_step_112

private theorem hi3_step_113 :
    prefixPortTransitions 10 [] 1 0 0 0 5=[(2,0,0),(2,0,1)] := by
  decide +kernel

#print axioms hi3_step_113

private theorem hi3_step_114 :
    prefixPortTransitions 1 [] 1 0 0 0 6=[] := by
  decide +kernel

#print axioms hi3_step_114

private theorem hi3_step_115 :
    prefixPortTransitions 1 [] 1 0 0 1 7=[] := by
  decide +kernel

#print axioms hi3_step_115

private theorem hi3_step_116 :
    prefixPortTransitions 11 [] 0 1 1 0 4=[(13,0,0),(13,0,1)] := by
  decide +kernel

#print axioms hi3_step_116

private theorem hi3_step_117 :
    prefixPortTransitions 1 [] 1 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_117

private theorem hi3_step_118 :
    prefixPortTransitions 1 [] 1 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_118

private theorem hi3_step_119 :
    prefixPortTransitions 11 [] 0 1 1 1 5=[(17,1,0),(17,1,1)] := by
  decide +kernel

#print axioms hi3_step_119

private theorem hi3_step_120 :
    prefixPortTransitions 10 [] 1 0 0 1 6=[(6,1,0),(6,1,1)] := by
  decide +kernel

#print axioms hi3_step_120

private theorem hi3_step_121 :
    prefixPortTransitions 15 [] 1 1 1 0 9=[(12,0,0),(12,0,1)] := by
  decide +kernel

#print axioms hi3_step_121

private theorem hi3_step_122 :
    prefixPortTransitions 5 [] 0 0 1 0 6=[] := by
  decide +kernel

#print axioms hi3_step_122

private theorem hi3_step_123 :
    prefixPortTransitions 5 [] 0 0 1 1 7=[] := by
  decide +kernel

#print axioms hi3_step_123

private theorem hi3_step_124 :
    prefixPortTransitions 5 [] 0 1 0 0 5=[(4,1,0)] := by
  decide +kernel

#print axioms hi3_step_124

private theorem hi3_step_125 :
    prefixPortTransitions 5 [] 0 1 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_125

private theorem hi3_step_126 :
    prefixPortTransitions 5 [] 1 0 1 0 6=[] := by
  decide +kernel

#print axioms hi3_step_126

private theorem hi3_step_127 :
    prefixPortTransitions 5 [] 1 0 1 1 7=[] := by
  decide +kernel

#print axioms hi3_step_127

private theorem hi3_step_128 :
    prefixPortTransitions 5 [] 1 1 0 0 5=[(4,0,0),(9,0,0)] := by
  decide +kernel

#print axioms hi3_step_128

private theorem hi3_step_129 :
    prefixPortTransitions 5 [] 1 1 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_129

private theorem hi3_step_130 :
    prefixPortTransitions 5 [] 0 0 0 0 6=[] := by
  decide +kernel

#print axioms hi3_step_130

private theorem hi3_step_131 :
    prefixPortTransitions 5 [] 0 0 0 1 7=[] := by
  decide +kernel

#print axioms hi3_step_131

private theorem hi3_step_132 :
    prefixPortTransitions 5 [] 0 1 1 0 5=[(9,1,0),(14,1,0)] := by
  decide +kernel

#print axioms hi3_step_132

private theorem hi3_step_133 :
    prefixPortTransitions 5 [] 0 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_133

private theorem hi3_step_134 :
    prefixPortTransitions 5 [] 1 0 0 0 6=[] := by
  decide +kernel

#print axioms hi3_step_134

private theorem hi3_step_135 :
    prefixPortTransitions 5 [] 1 0 0 1 7=[] := by
  decide +kernel

#print axioms hi3_step_135

private theorem hi3_step_136 :
    prefixPortTransitions 5 [] 1 1 1 0 5=[(14,0,0)] := by
  decide +kernel

#print axioms hi3_step_136

private theorem hi3_step_137 :
    prefixPortTransitions 5 [] 1 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_137

private theorem hi3_step_138 :
    prefixPortTransitions 15 [] 1 0 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_138

private theorem hi3_step_139 :
    prefixPortTransitions 11 [] 0 0 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_139

private theorem hi3_step_140 :
    prefixPortTransitions 11 [] 1 0 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_140

private theorem hi3_step_141 :
    prefixPortTransitions 15 [] 1 0 0 1 6=[(4,0,1),(9,0,1)] := by
  decide +kernel

#print axioms hi3_step_141

private theorem hi3_step_142 :
    prefixPortTransitions 15 [] 1 1 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_142

private theorem hi3_step_143 :
    prefixPortTransitions 15 [] 1 1 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_143

private theorem hi3_step_144 :
    prefixPortTransitions 15 [] 0 0 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_144

private theorem hi3_step_145 :
    prefixPortTransitions 11 [] 0 0 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_145

private theorem hi3_step_146 :
    prefixPortTransitions 15 [] 0 0 0 1 6=[(4,1,1)] := by
  decide +kernel

#print axioms hi3_step_146

private theorem hi3_step_147 :
    prefixPortTransitions 15 [] 0 1 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_147

private theorem hi3_step_148 :
    prefixPortTransitions 15 [] 0 1 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_148

private theorem hi3_step_149 :
    prefixPortTransitions 15 [] 0 0 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_149

private theorem hi3_step_150 :
    prefixPortTransitions 15 [] 1 0 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_150

private theorem hi3_step_151 :
    prefixPortTransitions 15 [] 0 0 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_151

private theorem hi3_step_152 :
    prefixPortTransitions 15 [] 1 0 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_152

private theorem hi3_step_153 :
    prefixPortTransitions 1 [] 1 0 0 1 0=[(5,0,0),(5,0,1)] := by
  decide +kernel

#print axioms hi3_step_153

private theorem hi3_step_154 :
    prefixPortTransitions 15 [] 1 0 1 1 6=[(14,0,1)] := by
  decide +kernel

#print axioms hi3_step_154

private theorem hi3_step_155 :
    prefixPortTransitions 4 [] 1 0 0 0 6=[] := by
  decide +kernel

#print axioms hi3_step_155

private theorem hi3_step_156 :
    prefixPortTransitions 4 [] 1 0 0 1 7=[] := by
  decide +kernel

#print axioms hi3_step_156

private theorem hi3_step_157 :
    prefixPortTransitions 11 [] 0 0 1 0 5=[(13,0,0),(13,0,1)] := by
  decide +kernel

#print axioms hi3_step_157

private theorem hi3_step_158 :
    prefixPortTransitions 4 [] 1 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_158

private theorem hi3_step_159 :
    prefixPortTransitions 4 [] 1 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_159

private theorem hi3_step_160 :
    prefixPortTransitions 11 [] 0 0 1 1 6=[(17,1,0),(17,1,1)] := by
  decide +kernel

#print axioms hi3_step_160

private theorem hi3_step_161 :
    prefixPortTransitions 11 [] 0 1 0 0 5=[(2,1,0),(2,1,1)] := by
  decide +kernel

#print axioms hi3_step_161

private theorem hi3_step_162 :
    prefixPortTransitions 4 [] 0 0 0 0 6=[] := by
  decide +kernel

#print axioms hi3_step_162

private theorem hi3_step_163 :
    prefixPortTransitions 4 [] 0 0 0 1 7=[] := by
  decide +kernel

#print axioms hi3_step_163

private theorem hi3_step_164 :
    prefixPortTransitions 11 [] 0 1 0 0 4=[(3,0,0),(3,0,1)] := by
  decide +kernel

#print axioms hi3_step_164

private theorem hi3_step_165 :
    prefixPortTransitions 4 [] 0 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_165

private theorem hi3_step_166 :
    prefixPortTransitions 4 [] 0 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_166

private theorem hi3_step_167 :
    prefixPortTransitions 11 [] 0 1 0 1 5=[(7,1,0),(7,1,1)] := by
  decide +kernel

#print axioms hi3_step_167

private theorem hi3_step_168 :
    prefixPortTransitions 11 [] 0 1 0 1 6=[(7,0,0),(7,0,1)] := by
  decide +kernel

#print axioms hi3_step_168

private theorem hi3_step_169 :
    prefixPortTransitions 5 [] 1 0 0 1 0=[(7,0,0),(7,0,1)] := by
  decide +kernel

#print axioms hi3_step_169

private theorem hi3_step_170 :
    prefixPortTransitions 4 [] 1 0 1 0 6=[] := by
  decide +kernel

#print axioms hi3_step_170

private theorem hi3_step_171 :
    prefixPortTransitions 4 [] 1 0 1 1 7=[] := by
  decide +kernel

#print axioms hi3_step_171

private theorem hi3_step_172 :
    prefixPortTransitions 11 [] 1 0 1 0 5=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_172

private theorem hi3_step_173 :
    prefixPortTransitions 4 [] 1 1 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_173

private theorem hi3_step_174 :
    prefixPortTransitions 4 [] 1 1 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_174

private theorem hi3_step_175 :
    prefixPortTransitions 11 [] 1 0 1 1 6=[(17,0,0),(17,0,1)] := by
  decide +kernel

#print axioms hi3_step_175

private theorem hi3_step_176 :
    prefixPortTransitions 11 [] 0 1 1 0 5=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_176

private theorem hi3_step_177 :
    prefixPortTransitions 4 [] 0 0 1 0 6=[] := by
  decide +kernel

#print axioms hi3_step_177

private theorem hi3_step_178 :
    prefixPortTransitions 4 [] 0 0 1 1 7=[] := by
  decide +kernel

#print axioms hi3_step_178

private theorem hi3_step_179 :
    prefixPortTransitions 11 [] 1 1 0 0 4=[(2,1,0),(2,1,1)] := by
  decide +kernel

#print axioms hi3_step_179

private theorem hi3_step_180 :
    prefixPortTransitions 4 [] 0 1 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_180

private theorem hi3_step_181 :
    prefixPortTransitions 4 [] 0 1 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_181

private theorem hi3_step_182 :
    prefixPortTransitions 11 [] 1 1 0 1 5=[(7,0,0),(7,0,1)] := by
  decide +kernel

#print axioms hi3_step_182

private theorem hi3_step_183 :
    prefixPortTransitions 11 [] 0 1 1 1 6=[(17,0,0),(17,0,1)] := by
  decide +kernel

#print axioms hi3_step_183

private theorem hi3_step_184 :
    prefixPortTransitions 5 [] 0 0 0 1 0=[(7,1,0),(7,1,1)] := by
  decide +kernel

#print axioms hi3_step_184

private theorem hi3_step_185 :
    prefixPortTransitions 15 [] 0 0 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_185

private theorem hi3_step_186 :
    prefixPortTransitions 18 [] 0 0 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_186

private theorem hi3_step_187 :
    prefixPortTransitions 18 [] 1 0 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_187

private theorem hi3_step_188 :
    prefixPortTransitions 15 [] 0 0 1 1 6=[(9,1,1),(14,1,1)] := by
  decide +kernel

#print axioms hi3_step_188

private theorem hi3_step_189 :
    prefixPortTransitions 15 [] 0 1 0 0 4=[] := by
  decide +kernel

#print axioms hi3_step_189

private theorem hi3_step_190 :
    prefixPortTransitions 15 [] 0 1 0 1 5=[] := by
  decide +kernel

#print axioms hi3_step_190

private theorem hi3_step_191 :
    prefixPortTransitions 18 [] 1 0 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_191

private theorem hi3_step_192 :
    prefixPortTransitions 15 [] 1 1 0 0 4=[] := by
  decide +kernel

#print axioms hi3_step_192

private theorem hi3_step_193 :
    prefixPortTransitions 15 [] 1 1 0 1 5=[] := by
  decide +kernel

#print axioms hi3_step_193

private theorem hi3_step_194 :
    prefixPortTransitions 16 [] 0 1 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_194

private theorem hi3_step_195 :
    prefixPortTransitions 16 [] 0 1 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_195

private theorem hi3_step_196 :
    prefixPortTransitions 16 [] 0 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_196

private theorem hi3_step_197 :
    prefixPortTransitions 16 [] 0 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_197

private theorem hi3_step_198 :
    prefixPortTransitions 1 [] 1 0 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_198

private theorem hi3_step_199 :
    prefixPortTransitions 1 [] 1 0 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_199

private theorem hi3_step_200 :
    prefixPortTransitions 6 [] 0 0 1 0 1=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_200

private theorem hi3_step_201 :
    prefixPortTransitions 1 [] 1 1 0 0 4=[] := by
  decide +kernel

#print axioms hi3_step_201

private theorem hi3_step_202 :
    prefixPortTransitions 1 [] 1 1 0 1 5=[] := by
  decide +kernel

#print axioms hi3_step_202

private theorem hi3_step_203 :
    prefixPortTransitions 6 [] 0 0 1 1 2=[(17,0,0),(17,0,1)] := by
  decide +kernel

#print axioms hi3_step_203

private theorem hi3_step_204 :
    prefixPortTransitions 11 [] 1 0 1 0 0=[] := by
  decide +kernel

#print axioms hi3_step_204

private theorem hi3_step_205 :
    prefixPortTransitions 11 [] 1 0 1 1 1=[] := by
  decide +kernel

#print axioms hi3_step_205

private theorem hi3_step_206 :
    prefixPortTransitions 5 [] 1 0 1 0 5=[(9,1,0),(9,1,1)] := by
  decide +kernel

#print axioms hi3_step_206

private theorem hi3_step_207 :
    prefixPortTransitions 5 [] 1 0 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_207

private theorem hi3_step_208 :
    prefixPortTransitions 5 [] 1 1 0 0 4=[] := by
  decide +kernel

#print axioms hi3_step_208

private theorem hi3_step_209 :
    prefixPortTransitions 11 [] 0 1 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_209

private theorem hi3_step_210 :
    prefixPortTransitions 11 [] 1 1 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_210

private theorem hi3_step_211 :
    prefixPortTransitions 5 [] 1 1 0 1 5=[(4,0,1),(9,0,1)] := by
  decide +kernel

#print axioms hi3_step_211

private theorem hi3_step_212 :
    prefixPortTransitions 11 [] 0 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_212

private theorem hi3_step_213 :
    prefixPortTransitions 1 [] 0 0 1 1 0=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_213

private theorem hi3_step_214 :
    prefixPortTransitions 11 [] 0 0 0 1 2=[(4,1,1)] := by
  decide +kernel

#print axioms hi3_step_214

private theorem hi3_step_215 :
    prefixPortTransitions 5 [] 1 0 0 0 4=[(0,0,0),(0,0,1)] := by
  decide +kernel

#print axioms hi3_step_215

private theorem hi3_step_216 :
    prefixPortTransitions 11 [] 0 1 1 0 0=[] := by
  decide +kernel

#print axioms hi3_step_216

private theorem hi3_step_217 :
    prefixPortTransitions 11 [] 0 1 1 1 1=[] := by
  decide +kernel

#print axioms hi3_step_217

private theorem hi3_step_218 :
    prefixPortTransitions 5 [] 1 0 0 1 5=[(4,1,0),(4,1,1)] := by
  decide +kernel

#print axioms hi3_step_218

private theorem hi3_step_219 :
    prefixPortTransitions 11 [] 1 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_219

private theorem hi3_step_220 :
    prefixPortTransitions 11 [] 1 0 0 1 2=[(4,0,1),(9,0,1)] := by
  decide +kernel

#print axioms hi3_step_220

private theorem hi3_step_221 :
    prefixPortTransitions 5 [] 1 1 1 0 3=[(10,0,0),(10,0,1)] := by
  decide +kernel

#print axioms hi3_step_221

private theorem hi3_step_222 :
    prefixPortTransitions 11 [] 1 1 1 0 0=[] := by
  decide +kernel

#print axioms hi3_step_222

private theorem hi3_step_223 :
    prefixPortTransitions 11 [] 1 1 1 1 1=[] := by
  decide +kernel

#print axioms hi3_step_223

private theorem hi3_step_224 :
    prefixPortTransitions 5 [] 1 1 1 1 4=[(14,1,0),(14,1,1)] := by
  decide +kernel

#print axioms hi3_step_224

private theorem hi3_step_225 :
    prefixPortTransitions 11 [] 1 1 1 0 5=[(12,0,0),(12,0,1)] := by
  decide +kernel

#print axioms hi3_step_225

private theorem hi3_step_226 :
    prefixPortTransitions 11 [] 1 1 1 1 6=[(16,1,0),(16,1,1)] := by
  decide +kernel

#print axioms hi3_step_226

private theorem hi3_step_227 :
    prefixPortTransitions 5 [] 0 0 1 1 0=[(17,1,0),(17,1,1)] := by
  decide +kernel

#print axioms hi3_step_227

private theorem hi3_step_228 :
    prefixPortTransitions 18 [] 0 0 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_228

private theorem hi3_step_229 :
    prefixPortTransitions 16 [] 1 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_229

private theorem hi3_step_230 :
    prefixPortTransitions 16 [] 1 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_230

private theorem hi3_step_231 :
    prefixPortTransitions 15 [] 1 0 1 0 0=[] := by
  decide +kernel

#print axioms hi3_step_231

private theorem hi3_step_232 :
    prefixPortTransitions 15 [] 1 0 1 1 1=[] := by
  decide +kernel

#print axioms hi3_step_232

private theorem hi3_step_233 :
    prefixPortTransitions 15 [] 0 1 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_233

private theorem hi3_step_234 :
    prefixPortTransitions 15 [] 1 1 0 1 0=[] := by
  decide +kernel

#print axioms hi3_step_234

private theorem hi3_step_235 :
    prefixPortTransitions 15 [] 0 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_235

private theorem hi3_step_236 :
    prefixPortTransitions 15 [] 0 0 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_236

private theorem hi3_step_237 :
    prefixPortTransitions 15 [] 0 1 1 0 0=[] := by
  decide +kernel

#print axioms hi3_step_237

private theorem hi3_step_238 :
    prefixPortTransitions 15 [] 0 1 1 1 1=[] := by
  decide +kernel

#print axioms hi3_step_238

private theorem hi3_step_239 :
    prefixPortTransitions 15 [] 1 0 0 0 1=[] := by
  decide +kernel

#print axioms hi3_step_239

private theorem hi3_step_240 :
    prefixPortTransitions 15 [] 1 0 0 1 2=[] := by
  decide +kernel

#print axioms hi3_step_240

private theorem hi3_step_241 :
    prefixPortTransitions 15 [] 1 1 1 0 0=[] := by
  decide +kernel

#print axioms hi3_step_241

private theorem hi3_step_242 :
    prefixPortTransitions 15 [] 1 1 1 1 1=[] := by
  decide +kernel

#print axioms hi3_step_242

private theorem hi3_step_243 :
    prefixPortTransitions 1 [] 0 0 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_243

private theorem hi3_step_244 :
    prefixPortTransitions 1 [] 0 0 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_244

private theorem hi3_step_245 :
    prefixPortTransitions 11 [] 1 0 0 0 6=[(2,0,0),(2,0,1)] := by
  decide +kernel

#print axioms hi3_step_245

private theorem hi3_step_246 :
    prefixPortTransitions 1 [] 0 1 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_246

private theorem hi3_step_247 :
    prefixPortTransitions 1 [] 0 1 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_247

private theorem hi3_step_248 :
    prefixPortTransitions 11 [] 1 0 0 1 7=[(6,1,0),(6,1,1)] := by
  decide +kernel

#print axioms hi3_step_248

private theorem hi3_step_249 :
    prefixPortTransitions 10 [] 0 0 1 0 4=[(13,0,0),(13,0,1)] := by
  decide +kernel

#print axioms hi3_step_249

private theorem hi3_step_250 :
    prefixPortTransitions 1 [] 1 0 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_250

private theorem hi3_step_251 :
    prefixPortTransitions 1 [] 1 0 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_251

private theorem hi3_step_252 :
    prefixPortTransitions 1 [] 1 1 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_252

private theorem hi3_step_253 :
    prefixPortTransitions 1 [] 1 1 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_253

private theorem hi3_step_254 :
    prefixPortTransitions 10 [] 0 0 1 1 5=[(17,1,0),(17,1,1)] := by
  decide +kernel

#print axioms hi3_step_254

private theorem hi3_step_255 :
    prefixPortTransitions 10 [] 1 0 0 0 6=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_255

private theorem hi3_step_256 :
    prefixPortTransitions 1 [] 0 0 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_256

private theorem hi3_step_257 :
    prefixPortTransitions 1 [] 0 0 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_257

private theorem hi3_step_258 :
    prefixPortTransitions 11 [] 0 0 0 0 6=[(2,1,0),(2,1,1)] := by
  decide +kernel

#print axioms hi3_step_258

private theorem hi3_step_259 :
    prefixPortTransitions 1 [] 0 1 0 0 4=[] := by
  decide +kernel

#print axioms hi3_step_259

private theorem hi3_step_260 :
    prefixPortTransitions 1 [] 0 1 0 1 5=[] := by
  decide +kernel

#print axioms hi3_step_260

private theorem hi3_step_261 :
    prefixPortTransitions 11 [] 0 0 0 1 7=[(7,0,0),(7,0,1)] := by
  decide +kernel

#print axioms hi3_step_261

private theorem hi3_step_262 :
    prefixPortTransitions 10 [] 0 1 0 0 3=[(3,0,0),(3,0,1)] := by
  decide +kernel

#print axioms hi3_step_262

private theorem hi3_step_263 :
    prefixPortTransitions 10 [] 0 1 0 1 4=[(7,1,0),(7,1,1)] := by
  decide +kernel

#print axioms hi3_step_263

private theorem hi3_step_264 :
    prefixPortTransitions 10 [] 1 0 0 1 7=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_264

private theorem hi3_step_265 :
    prefixPortTransitions 11 [] 1 0 1 0 6=[(12,0,0),(12,0,1)] := by
  decide +kernel

#print axioms hi3_step_265

private theorem hi3_step_266 :
    prefixPortTransitions 11 [] 1 0 1 1 7=[(16,1,0),(16,1,1)] := by
  decide +kernel

#print axioms hi3_step_266

private theorem hi3_step_267 :
    prefixPortTransitions 10 [] 1 0 1 0 4=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_267

private theorem hi3_step_268 :
    prefixPortTransitions 11 [] 1 1 0 0 5=[(2,0,0),(2,0,1)] := by
  decide +kernel

#print axioms hi3_step_268

private theorem hi3_step_269 :
    prefixPortTransitions 11 [] 1 1 0 1 6=[(6,1,0),(6,1,1)] := by
  decide +kernel

#print axioms hi3_step_269

private theorem hi3_step_270 :
    prefixPortTransitions 10 [] 1 0 1 1 5=[(17,0,0),(17,0,1)] := by
  decide +kernel

#print axioms hi3_step_270

private theorem hi3_step_271 :
    prefixPortTransitions 10 [] 1 1 1 0 5=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_271

private theorem hi3_step_272 :
    prefixPortTransitions 11 [] 0 0 1 0 6=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_272

private theorem hi3_step_273 :
    prefixPortTransitions 11 [] 0 0 1 1 7=[(17,0,0),(17,0,1)] := by
  decide +kernel

#print axioms hi3_step_273

private theorem hi3_step_274 :
    prefixPortTransitions 10 [] 1 1 0 0 3=[(2,1,0),(2,1,1)] := by
  decide +kernel

#print axioms hi3_step_274

private theorem hi3_step_275 :
    prefixPortTransitions 10 [] 1 1 0 1 4=[(7,0,0),(7,0,1)] := by
  decide +kernel

#print axioms hi3_step_275

private theorem hi3_step_276 :
    prefixPortTransitions 10 [] 1 1 1 1 6=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_276

private theorem hi3_step_277 :
    prefixPortTransitions 5 [] 0 0 0 0 0=[(2,1,0),(2,1,1)] := by
  decide +kernel

#print axioms hi3_step_277

private theorem hi3_step_278 :
    prefixPortTransitions 10 [] 1 1 1 0 4=[(12,0,0),(12,0,1)] := by
  decide +kernel

#print axioms hi3_step_278

private theorem hi3_step_279 :
    prefixPortTransitions 10 [] 1 1 1 1 5=[(16,1,0),(16,1,1)] := by
  decide +kernel

#print axioms hi3_step_279

private theorem hi3_step_280 :
    prefixPortTransitions 10 [] 0 0 0 0 5=[(2,1,0),(2,1,1)] := by
  decide +kernel

#print axioms hi3_step_280

private theorem hi3_step_281 :
    prefixPortTransitions 10 [] 0 0 0 1 6=[(7,0,0),(7,0,1)] := by
  decide +kernel

#print axioms hi3_step_281

private theorem hi3_step_282 :
    prefixPortTransitions 10 [] 1 1 0 0 4=[(2,0,0),(2,0,1)] := by
  decide +kernel

#print axioms hi3_step_282

private theorem hi3_step_283 :
    prefixPortTransitions 10 [] 0 1 1 0 4=[(12,1,0),(12,1,1)] := by
  decide +kernel

#print axioms hi3_step_283

private theorem hi3_step_284 :
    prefixPortTransitions 10 [] 0 1 1 1 5=[(17,0,0),(17,0,1)] := by
  decide +kernel

#print axioms hi3_step_284

private theorem hi3_step_285 :
    prefixPortTransitions 10 [] 1 1 0 1 5=[(6,1,0),(6,1,1)] := by
  decide +kernel

#print axioms hi3_step_285

private theorem hi3_step_286 :
    prefixPortTransitions 11 [] 0 0 0 0 0=[] := by
  decide +kernel

#print axioms hi3_step_286

private theorem hi3_step_287 :
    prefixPortTransitions 11 [] 0 0 0 1 1=[] := by
  decide +kernel

#print axioms hi3_step_287

private theorem hi3_step_288 :
    prefixPortTransitions 5 [] 0 0 0 0 5=[(0,0,0),(0,0,1)] := by
  decide +kernel

#print axioms hi3_step_288

private theorem hi3_step_289 :
    prefixPortTransitions 5 [] 0 0 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_289

private theorem hi3_step_290 :
    prefixPortTransitions 5 [] 0 1 1 0 4=[(10,0,0),(10,0,1)] := by
  decide +kernel

#print axioms hi3_step_290

private theorem hi3_step_291 :
    prefixPortTransitions 11 [] 0 1 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_291

private theorem hi3_step_292 :
    prefixPortTransitions 11 [] 1 1 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_292

private theorem hi3_step_293 :
    prefixPortTransitions 5 [] 0 1 1 1 5=[(9,1,1),(14,1,1)] := by
  decide +kernel

#print axioms hi3_step_293

private theorem hi3_step_294 :
    prefixPortTransitions 5 [] 1 0 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_294

private theorem hi3_step_295 :
    prefixPortTransitions 5 [] 1 0 0 1 6=[] := by
  decide +kernel

#print axioms hi3_step_295

private theorem hi3_step_296 :
    prefixPortTransitions 5 [] 1 1 1 0 4=[(9,1,0),(9,1,1)] := by
  decide +kernel

#print axioms hi3_step_296

private theorem hi3_step_297 :
    prefixPortTransitions 5 [] 1 1 1 1 5=[(14,0,1)] := by
  decide +kernel

#print axioms hi3_step_297

private theorem hi3_step_298 :
    prefixPortTransitions 5 [] 0 0 1 0 5=[(10,0,0),(10,0,1)] := by
  decide +kernel

#print axioms hi3_step_298

private theorem hi3_step_299 :
    prefixPortTransitions 5 [] 0 0 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_299

private theorem hi3_step_300 :
    prefixPortTransitions 5 [] 0 1 0 0 4=[(0,0,0),(0,0,1)] := by
  decide +kernel

#print axioms hi3_step_300

private theorem hi3_step_301 :
    prefixPortTransitions 5 [] 0 1 0 1 5=[(4,1,1)] := by
  decide +kernel

#print axioms hi3_step_301

private theorem hi3_step_302 :
    prefixPortTransitions 11 [] 0 0 0 0 9=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_302

private theorem hi3_step_303 :
    prefixPortTransitions 11 [] 1 0 0 0 9=[(0,1,0),(0,1,1)] := by
  decide +kernel

#print axioms hi3_step_303

private theorem hi3_step_304 :
    prefixPortTransitions 15 [] 1 0 0 0 6=[(4,0,0),(9,0,0)] := by
  decide +kernel

#print axioms hi3_step_304

private theorem hi3_step_305 :
    prefixPortTransitions 11 [] 0 1 1 0 8=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_305

private theorem hi3_step_306 :
    prefixPortTransitions 4 [] 1 1 0 0 9=[] := by
  decide +kernel

#print axioms hi3_step_306

private theorem hi3_step_307 :
    prefixPortTransitions 11 [] 0 1 1 1 9=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_307

private theorem hi3_step_308 :
    prefixPortTransitions 15 [] 1 0 0 1 7=[(8,1,0),(8,1,1)] := by
  decide +kernel

#print axioms hi3_step_308

private theorem hi3_step_309 :
    prefixPortTransitions 15 [] 1 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_309

private theorem hi3_step_310 :
    prefixPortTransitions 11 [] 1 1 1 0 8=[(10,1,0),(10,1,1)] := by
  decide +kernel

#print axioms hi3_step_310

private theorem hi3_step_311 :
    prefixPortTransitions 4 [] 0 1 0 0 9=[] := by
  decide +kernel

#print axioms hi3_step_311

private theorem hi3_step_312 :
    prefixPortTransitions 11 [] 1 1 1 1 9=[(15,0,0),(15,0,1)] := by
  decide +kernel

#print axioms hi3_step_312

private theorem hi3_step_313 :
    prefixPortTransitions 15 [] 1 1 1 1 6=[(18,1,0),(18,1,1)] := by
  decide +kernel

#print axioms hi3_step_313

private theorem hi3_step_314 :
    prefixPortTransitions 11 [] 0 0 1 0 9=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_314

private theorem hi3_step_315 :
    prefixPortTransitions 15 [] 0 0 0 0 6=[(4,1,0)] := by
  decide +kernel

#print axioms hi3_step_315

private theorem hi3_step_316 :
    prefixPortTransitions 11 [] 0 1 0 0 8=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_316

private theorem hi3_step_317 :
    prefixPortTransitions 4 [] 0 1 1 0 9=[] := by
  decide +kernel

#print axioms hi3_step_317

private theorem hi3_step_318 :
    prefixPortTransitions 4 [] 1 1 1 0 9=[] := by
  decide +kernel

#print axioms hi3_step_318

private theorem hi3_step_319 :
    prefixPortTransitions 11 [] 0 1 0 1 9=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_319

private theorem hi3_step_320 :
    prefixPortTransitions 15 [] 0 0 0 1 7=[(9,0,0),(9,0,1)] := by
  decide +kernel

#print axioms hi3_step_320

private theorem hi3_step_321 :
    prefixPortTransitions 15 [] 0 1 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_321

private theorem hi3_step_322 :
    prefixPortTransitions 15 [] 0 1 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_322

private theorem hi3_step_323 :
    prefixPortTransitions 15 [] 1 0 1 0 6=[(14,0,0)] := by
  decide +kernel

#print axioms hi3_step_323

private theorem hi3_step_324 :
    prefixPortTransitions 15 [] 1 0 1 1 7=[(18,1,0),(18,1,1)] := by
  decide +kernel

#print axioms hi3_step_324

private theorem hi3_step_325 :
    prefixPortTransitions 15 [] 1 1 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_325

private theorem hi3_step_326 :
    prefixPortTransitions 15 [] 1 1 0 1 6=[(8,1,0),(8,1,1)] := by
  decide +kernel

#print axioms hi3_step_326

private theorem hi3_step_327 :
    prefixPortTransitions 11 [] 1 0 1 0 9=[(10,1,0),(10,1,1)] := by
  decide +kernel

#print axioms hi3_step_327

private theorem hi3_step_328 :
    prefixPortTransitions 15 [] 0 0 1 0 6=[(9,1,0),(14,1,0)] := by
  decide +kernel

#print axioms hi3_step_328

private theorem hi3_step_329 :
    prefixPortTransitions 15 [] 0 0 1 1 7=[] := by
  decide +kernel

#print axioms hi3_step_329

private theorem hi3_step_330 :
    prefixPortTransitions 15 [] 0 1 0 0 5=[] := by
  decide +kernel

#print axioms hi3_step_330

private theorem hi3_step_331 :
    prefixPortTransitions 15 [] 0 1 0 1 6=[(9,0,0),(9,0,1)] := by
  decide +kernel

#print axioms hi3_step_331

private theorem hi3_step_332 :
    prefixPortTransitions 11 [] 1 0 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_332

private theorem hi3_step_333 :
    prefixPortTransitions 15 [] 0 0 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_333

private theorem hi3_step_334 :
    prefixPortTransitions 15 [] 0 0 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_334

private theorem hi3_step_335 :
    prefixPortTransitions 15 [] 0 1 0 0 3=[] := by
  decide +kernel

#print axioms hi3_step_335

private theorem hi3_step_336 :
    prefixPortTransitions 15 [] 0 1 0 1 4=[] := by
  decide +kernel

#print axioms hi3_step_336

private theorem hi3_step_337 :
    prefixPortTransitions 15 [] 1 0 1 0 4=[] := by
  decide +kernel

#print axioms hi3_step_337

private theorem hi3_step_338 :
    prefixPortTransitions 15 [] 1 0 1 1 5=[] := by
  decide +kernel

#print axioms hi3_step_338

private theorem hi3_step_339 :
    prefixPortTransitions 15 [] 1 1 0 0 3=[] := by
  decide +kernel

#print axioms hi3_step_339

private theorem hi3_step_340 :
    prefixPortTransitions 15 [] 1 1 0 1 4=[] := by
  decide +kernel

#print axioms hi3_step_340

private theorem hi3_step_341 :
    prefixPortTransitions 0 [] 0 0 0 0 9=[] := by
  decide +kernel

#print axioms hi3_step_341

private theorem hi3_step_342 :
    prefixPortTransitions 0 [] 1 0 0 0 9=[] := by
  decide +kernel

#print axioms hi3_step_342

private theorem hi3_step_343 :
    prefixPortTransitions 0 [] 0 1 1 0 8=[] := by
  decide +kernel

#print axioms hi3_step_343

private theorem hi3_step_344 :
    prefixPortTransitions 0 [] 0 1 1 1 9=[] := by
  decide +kernel

#print axioms hi3_step_344

private theorem hi3_step_345 :
    prefixPortTransitions 0 [] 1 1 1 0 8=[] := by
  decide +kernel

#print axioms hi3_step_345

private theorem hi3_step_346 :
    prefixPortTransitions 0 [] 1 1 1 1 9=[] := by
  decide +kernel

#print axioms hi3_step_346

private theorem hi3_step_347 :
    prefixPortTransitions 0 [] 1 0 0 1 0=[(4,1,0),(4,1,1)] := by
  decide +kernel

#print axioms hi3_step_347

private theorem hi3_step_348 :
    prefixPortTransitions 16 [] 0 1 1 0 0=[] := by
  decide +kernel

#print axioms hi3_step_348

private theorem hi3_step_349 :
    prefixPortTransitions 16 [] 0 1 1 1 1=[] := by
  decide +kernel

#print axioms hi3_step_349

private theorem hi3_step_350 :
    prefixPortTransitions 5 [] 0 0 0 0 9=[] := by
  decide +kernel

#print axioms hi3_step_350

private theorem hi3_step_351 :
    prefixPortTransitions 5 [] 1 0 0 0 9=[] := by
  decide +kernel

#print axioms hi3_step_351

private theorem hi3_step_352 :
    prefixPortTransitions 5 [] 0 1 1 0 8=[] := by
  decide +kernel

#print axioms hi3_step_352

private theorem hi3_step_353 :
    prefixPortTransitions 5 [] 0 1 1 1 9=[] := by
  decide +kernel

#print axioms hi3_step_353

private theorem hi3_step_354 :
    prefixPortTransitions 5 [] 1 1 1 0 8=[] := by
  decide +kernel

#print axioms hi3_step_354

private theorem hi3_step_355 :
    prefixPortTransitions 5 [] 1 1 1 1 9=[] := by
  decide +kernel

#print axioms hi3_step_355

private theorem hi3_step_356 :
    prefixPortTransitions 11 [] 0 0 1 0 1=[] := by
  decide +kernel

#print axioms hi3_step_356

private theorem hi3_step_357 :
    prefixPortTransitions 14 [] 0 0 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_357

private theorem hi3_step_358 :
    prefixPortTransitions 14 [] 1 0 1 1 0=[] := by
  decide +kernel

#print axioms hi3_step_358

private theorem hi3_step_359 :
    prefixPortTransitions 11 [] 0 0 1 1 2=[(9,1,1),(14,1,1)] := by
  decide +kernel

#print axioms hi3_step_359

private theorem hi3_step_360 :
    prefixPortTransitions 11 [] 0 1 0 0 0=[] := by
  decide +kernel

#print axioms hi3_step_360

private theorem hi3_step_361 :
    prefixPortTransitions 11 [] 0 1 0 1 1=[] := by
  decide +kernel

#print axioms hi3_step_361

private theorem hi3_step_362 :
    prefixPortTransitions 1 [] 0 0 0 1 1=[(5,0,0),(5,0,1)] := by
  decide +kernel

#print axioms hi3_step_362

private theorem hi3_step_363 :
    prefixPortTransitions 6 [] 0 1 0 0 5=[(0,0,0),(0,0,1)] := by
  decide +kernel

#print axioms hi3_step_363

private theorem hi3_step_364 :
    prefixPortTransitions 11 [] 1 1 0 0 0=[] := by
  decide +kernel

#print axioms hi3_step_364

private theorem hi3_step_365 :
    prefixPortTransitions 11 [] 1 1 0 1 1=[] := by
  decide +kernel

#print axioms hi3_step_365

private theorem hi3_step_366 :
    prefixPortTransitions 1 [] 0 1 1 1 0=[(15,0,0),(15,0,1)] := by
  decide +kernel

#print axioms hi3_step_366

private theorem hi3_step_367 :
    prefixPortTransitions 6 [] 0 1 0 1 6=[(4,1,1)] := by
  decide +kernel

#print axioms hi3_step_367

private theorem hi3_step_368 :
    prefixPortTransitions 16 [] 0 0 1 0 1=[] := by
  decide +kernel

#print axioms hi3_step_368

private theorem hi3_step_369 :
    prefixPortTransitions 16 [] 0 0 1 1 2=[] := by
  decide +kernel

#print axioms hi3_step_369

private theorem hi3_step_370 :
    prefixPortTransitions 16 [] 0 1 0 0 0=[] := by
  decide +kernel

#print axioms hi3_step_370

private theorem hi3_step_371 :
    prefixPortTransitions 16 [] 0 1 0 1 1=[] := by
  decide +kernel

#print axioms hi3_step_371

private theorem hi3_step_372 :
    prefixPortTransitions 16 [] 1 1 0 0 0=[] := by
  decide +kernel

#print axioms hi3_step_372

private theorem hi3_step_373 :
    prefixPortTransitions 16 [] 1 1 0 1 1=[] := by
  decide +kernel

#print axioms hi3_step_373

private theorem hi3_step_374 :
    prefixPortTransitions 6 [] 0 0 0 0 0=[(3,0,0),(3,0,1)] := by
  decide +kernel

#print axioms hi3_step_374

private theorem hi3_step_375 :
    prefixPortTransitions 6 [] 0 0 0 1 1=[(7,1,0),(7,1,1)] := by
  decide +kernel

#print axioms hi3_step_375

private theorem hi3_step_376 :
    prefixPortTransitions 6 [] 0 1 1 1 0=[(17,1,0),(17,1,1)] := by
  decide +kernel

#print axioms hi3_step_376

private theorem hi3_step_377 :
    prefixPortTransitions 16 [] 0 0 1 0 5=[] := by
  decide +kernel

#print axioms hi3_step_377

private theorem hi3_step_378 :
    prefixPortTransitions 16 [] 0 0 1 1 6=[] := by
  decide +kernel

#print axioms hi3_step_378

private theorem hi3_step_379 :
    prefixPortTransitions 10 [] 1 0 0 0 7=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_379

private theorem hi3_step_380 :
    prefixPortTransitions 6 [] 0 0 0 0 3=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_380

private theorem hi3_step_381 :
    prefixPortTransitions 5 [] 0 0 1 0 3=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_381

private theorem hi3_step_382 :
    prefixPortTransitions 4 [] 1 0 0 0 2=[(0,1,0),(0,1,1)] := by
  decide +kernel

#print axioms hi3_step_382

private theorem hi3_step_383 :
    prefixPortTransitions 5 [] 0 0 1 0 2=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_383

private theorem hi3_step_384 :
    prefixPortTransitions 6 [] 1 0 1 0 3=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_384

private theorem hi3_step_385 :
    prefixPortTransitions 6 [] 1 0 0 0 3=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_385

private theorem hi3_step_386 :
    prefixPortTransitions 12 [] 0 0 0 0 3=[(4,1,0)] := by
  decide +kernel

#print axioms hi3_step_386

private theorem hi3_step_387 :
    prefixPortTransitions 12 [] 0 0 0 1 4=[(9,0,0),(9,0,1)] := by
  decide +kernel

#print axioms hi3_step_387

private theorem hi3_step_388 :
    prefixPortTransitions 12 [] 0 1 1 0 2=[] := by
  decide +kernel

#print axioms hi3_step_388

private theorem hi3_step_389 :
    prefixPortTransitions 12 [] 0 1 1 1 3=[] := by
  decide +kernel

#print axioms hi3_step_389

private theorem hi3_step_390 :
    prefixPortTransitions 6 [] 1 0 0 1 4=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_390

private theorem hi3_step_391 :
    prefixPortTransitions 6 [] 1 0 1 1 4=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_391

private theorem hi3_step_392 :
    prefixPortTransitions 6 [] 1 1 1 0 2=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_392

private theorem hi3_step_393 :
    prefixPortTransitions 12 [] 1 0 0 0 3=[(4,0,0),(9,0,0)] := by
  decide +kernel

#print axioms hi3_step_393

private theorem hi3_step_394 :
    prefixPortTransitions 12 [] 1 0 0 1 4=[(8,1,0),(8,1,1)] := by
  decide +kernel

#print axioms hi3_step_394

private theorem hi3_step_395 :
    prefixPortTransitions 6 [] 1 1 1 1 3=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_395

private theorem hi3_step_396 :
    prefixPortTransitions 12 [] 1 1 1 0 2=[] := by
  decide +kernel

#print axioms hi3_step_396

private theorem hi3_step_397 :
    prefixPortTransitions 12 [] 1 1 1 1 3=[(18,1,0),(18,1,1)] := by
  decide +kernel

#print axioms hi3_step_397

private theorem hi3_step_398 :
    prefixPortTransitions 5 [] 0 0 1 1 3=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_398

private theorem hi3_step_399 :
    prefixPortTransitions 6 [] 1 1 0 0 2=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_399

private theorem hi3_step_400 :
    prefixPortTransitions 12 [] 0 0 1 0 3=[(9,1,0),(14,1,0)] := by
  decide +kernel

#print axioms hi3_step_400

private theorem hi3_step_401 :
    prefixPortTransitions 12 [] 0 0 1 1 4=[] := by
  decide +kernel

#print axioms hi3_step_401

private theorem hi3_step_402 :
    prefixPortTransitions 6 [] 0 0 0 1 4=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_402

private theorem hi3_step_403 :
    prefixPortTransitions 12 [] 0 1 0 0 2=[] := by
  decide +kernel

#print axioms hi3_step_403

private theorem hi3_step_404 :
    prefixPortTransitions 12 [] 0 1 0 1 3=[(9,0,0),(9,0,1)] := by
  decide +kernel

#print axioms hi3_step_404

private theorem hi3_step_405 :
    prefixPortTransitions 6 [] 1 1 0 1 3=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_405

private theorem hi3_step_406 :
    prefixPortTransitions 6 [] 0 1 1 0 2=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_406

private theorem hi3_step_407 :
    prefixPortTransitions 12 [] 1 0 1 0 3=[(14,0,0)] := by
  decide +kernel

#print axioms hi3_step_407

private theorem hi3_step_408 :
    prefixPortTransitions 12 [] 1 0 1 1 4=[(18,1,0),(18,1,1)] := by
  decide +kernel

#print axioms hi3_step_408

private theorem hi3_step_409 :
    prefixPortTransitions 6 [] 0 1 1 1 3=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_409

private theorem hi3_step_410 :
    prefixPortTransitions 12 [] 1 1 0 0 2=[] := by
  decide +kernel

#print axioms hi3_step_410

private theorem hi3_step_411 :
    prefixPortTransitions 12 [] 1 1 0 1 3=[(8,1,0),(8,1,1)] := by
  decide +kernel

#print axioms hi3_step_411

private theorem hi3_step_412 :
    prefixPortTransitions 4 [] 1 0 0 1 3=[(5,0,0),(5,0,1)] := by
  decide +kernel

#print axioms hi3_step_412

private theorem hi3_step_413 :
    prefixPortTransitions 5 [] 0 1 0 0 1=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_413

private theorem hi3_step_414 :
    prefixPortTransitions 6 [] 0 0 1 0 3=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_414

private theorem hi3_step_415 :
    prefixPortTransitions 6 [] 0 0 1 1 4=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_415

private theorem hi3_step_416 :
    prefixPortTransitions 5 [] 0 1 0 1 2=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_416

private theorem hi3_step_417 :
    prefixPortTransitions 6 [] 0 1 0 0 2=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_417

private theorem hi3_step_418 :
    prefixPortTransitions 6 [] 0 1 0 1 3=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_418

private theorem hi3_step_419 :
    prefixPortTransitions 5 [] 0 0 1 1 4=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_419

private theorem hi3_step_420 :
    prefixPortTransitions 4 [] 1 1 1 0 1=[(10,1,0),(10,1,1)] := by
  decide +kernel

#print axioms hi3_step_420

private theorem hi3_step_421 :
    prefixPortTransitions 5 [] 1 0 1 0 2=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_421

private theorem hi3_step_422 :
    prefixPortTransitions 5 [] 1 0 1 1 3=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_422

private theorem hi3_step_423 :
    prefixPortTransitions 4 [] 1 1 1 1 2=[(15,0,0),(15,0,1)] := by
  decide +kernel

#print axioms hi3_step_423

private theorem hi3_step_424 :
    prefixPortTransitions 5 [] 1 1 0 0 1=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_424

private theorem hi3_step_425 :
    prefixPortTransitions 5 [] 1 1 0 1 2=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_425

private theorem hi3_step_426 :
    prefixPortTransitions 5 [] 0 1 0 0 2=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_426

private theorem hi3_step_427 :
    prefixPortTransitions 4 [] 0 0 0 0 2=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_427

private theorem hi3_step_428 :
    prefixPortTransitions 5 [] 0 0 0 0 2=[(1,1,0),(1,1,1)] := by
  decide +kernel

#print axioms hi3_step_428

private theorem hi3_step_429 :
    prefixPortTransitions 5 [] 0 0 0 1 3=[(6,0,0),(6,0,1)] := by
  decide +kernel

#print axioms hi3_step_429

private theorem hi3_step_430 :
    prefixPortTransitions 4 [] 0 0 0 1 3=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_430

private theorem hi3_step_431 :
    prefixPortTransitions 5 [] 0 1 1 0 1=[(11,1,0),(11,1,1)] := by
  decide +kernel

#print axioms hi3_step_431

private theorem hi3_step_432 :
    prefixPortTransitions 5 [] 0 1 1 1 2=[(16,0,0),(16,0,1)] := by
  decide +kernel

#print axioms hi3_step_432

private theorem hi3_step_433 :
    prefixPortTransitions 5 [] 0 1 0 1 3=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_433

private theorem hi3_step_434 :
    prefixPortTransitions 4 [] 0 1 1 0 1=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_434

private theorem hi3_step_435 :
    prefixPortTransitions 5 [] 1 0 0 0 2=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_435

private theorem hi3_step_436 :
    prefixPortTransitions 5 [] 1 0 0 1 3=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_436

private theorem hi3_step_437 :
    prefixPortTransitions 4 [] 0 1 1 1 2=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_437

private theorem hi3_step_438 :
    prefixPortTransitions 5 [] 1 1 1 0 1=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_438

private theorem hi3_step_439 :
    prefixPortTransitions 5 [] 1 1 1 1 2=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_439

private theorem hi3_step_440 :
    prefixPortTransitions 10 [] 1 0 0 1 8=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_440

private theorem hi3_step_441 :
    prefixPortTransitions 5 [] 1 0 1 0 3=[(10,1,0),(10,1,1)] := by
  decide +kernel

#print axioms hi3_step_441

private theorem hi3_step_442 :
    prefixPortTransitions 4 [] 1 0 1 0 2=[(10,1,0),(10,1,1)] := by
  decide +kernel

#print axioms hi3_step_442

private theorem hi3_step_443 :
    prefixPortTransitions 4 [] 1 0 1 1 3=[(15,0,0),(15,0,1)] := by
  decide +kernel

#print axioms hi3_step_443

private theorem hi3_step_444 :
    prefixPortTransitions 5 [] 1 0 1 1 4=[(15,0,0),(15,0,1)] := by
  decide +kernel

#print axioms hi3_step_444

private theorem hi3_step_445 :
    prefixPortTransitions 4 [] 1 1 0 0 1=[(0,1,0),(0,1,1)] := by
  decide +kernel

#print axioms hi3_step_445

private theorem hi3_step_446 :
    prefixPortTransitions 4 [] 1 1 0 1 2=[(5,0,0),(5,0,1)] := by
  decide +kernel

#print axioms hi3_step_446

private theorem hi3_step_447 :
    prefixPortTransitions 5 [] 1 1 0 0 2=[(0,1,0),(0,1,1)] := by
  decide +kernel

#print axioms hi3_step_447

private theorem hi3_step_448 :
    prefixPortTransitions 4 [] 0 0 1 0 2=[(11,0,0),(11,0,1)] := by
  decide +kernel

#print axioms hi3_step_448

private theorem hi3_step_449 :
    prefixPortTransitions 4 [] 0 0 1 1 3=[(15,1,0),(15,1,1)] := by
  decide +kernel

#print axioms hi3_step_449

private theorem hi3_step_450 :
    prefixPortTransitions 5 [] 1 1 0 1 3=[(5,0,0),(5,0,1)] := by
  decide +kernel

#print axioms hi3_step_450

private theorem hi3_step_451 :
    prefixPortTransitions 4 [] 0 1 0 0 1=[(1,0,0),(1,0,1)] := by
  decide +kernel

#print axioms hi3_step_451

private theorem hi3_step_452 :
    prefixPortTransitions 4 [] 0 1 0 1 2=[(5,1,0),(5,1,1)] := by
  decide +kernel

#print axioms hi3_step_452

private theorem hi3_empty_0 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 0 0
    [] (fun _ => False) hi3_step_0 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_0

private theorem hi3_empty_1 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 1 1
    [] (fun _ => False) hi3_step_1 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_1

private theorem hi3_empty_2 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 0 1 0 1
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_2 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_2

private theorem hi3_empty_3 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_3 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_3

private theorem hi3_empty_4 (tail : List Nat) :
    PrefixPortCover ([1,1,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_2 ([]++tail)
  · exact hi3_empty_3 ([11]++tail)

#print axioms hi3_empty_4

private theorem hi3_empty_5 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_5 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_5

private theorem hi3_empty_6 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_6 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_6

private theorem hi3_empty_7 (tail : List Nat) :
    PrefixPortCover ([11,0]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([0]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_5 ([]++tail)
  · exact hi3_empty_6 ([]++tail)

#print axioms hi3_empty_7

private theorem hi3_empty_8 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_8 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_8

private theorem hi3_empty_9 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_9 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_9

private theorem hi3_empty_10 (tail : List Nat) :
    PrefixPortCover ([11,0]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([0]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_8 ([]++tail)
  · exact hi3_empty_9 ([]++tail)

#print axioms hi3_empty_10

private theorem hi3_empty_11 (tail : List Nat) :
    PrefixPortCover ([1,11,0]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,0]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_7 ([]++tail)
  · exact hi3_empty_10 ([]++tail)

#print axioms hi3_empty_11

private theorem hi3_empty_12 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 2
    [] (fun _ => False) hi3_step_12 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_12

private theorem hi3_empty_13 (tail : List Nat) :
    PrefixPortCover ([1,1,11,0]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,0]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_11 ([]++tail)
  · exact hi3_empty_12 ([11,0]++tail)

#print axioms hi3_empty_13

private theorem hi3_empty_14 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 4
    [] (fun _ => False) hi3_step_14 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_14

private theorem hi3_empty_15 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 5
    [] (fun _ => False) hi3_step_15 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_15

private theorem hi3_empty_16 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_14 ([]++tail)
  · exact hi3_empty_15 ([]++tail)

#print axioms hi3_empty_16

private theorem hi3_empty_17 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 3
    [] (fun _ => False) hi3_step_17 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_17

private theorem hi3_empty_18 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 4
    [] (fun _ => False) hi3_step_18 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_18

private theorem hi3_empty_19 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_17 ([]++tail)
  · exact hi3_empty_18 ([]++tail)

#print axioms hi3_empty_19

private theorem hi3_empty_20 (tail : List Nat) :
    PrefixPortCover ([11,5,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,1]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_16 ([]++tail)
  · exact hi3_empty_19 ([]++tail)

#print axioms hi3_empty_20

private theorem hi3_empty_21 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 4
    [] (fun _ => False) hi3_step_20 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_21

private theorem hi3_empty_22 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 5
    [] (fun _ => False) hi3_step_21 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_22

private theorem hi3_empty_23 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_21 ([]++tail)
  · exact hi3_empty_22 ([]++tail)

#print axioms hi3_empty_23

private theorem hi3_empty_24 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 0 3
    [] (fun _ => False) hi3_step_23 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_24

private theorem hi3_empty_25 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 4
    [] (fun _ => False) hi3_step_24 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_25

private theorem hi3_empty_26 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_24 ([]++tail)
  · exact hi3_empty_25 ([]++tail)

#print axioms hi3_empty_26

private theorem hi3_empty_27 (tail : List Nat) :
    PrefixPortCover ([11,5,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,1]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_23 ([]++tail)
  · exact hi3_empty_26 ([]++tail)

#print axioms hi3_empty_27

private theorem hi3_empty_28 (tail : List Nat) :
    PrefixPortCover ([1,11,5,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_20 ([]++tail)
  · exact hi3_empty_27 ([]++tail)

#print axioms hi3_empty_28

private theorem hi3_empty_29 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_28 ([]++tail)
  · exact hi3_empty_12 ([11,5,1]++tail)

#print axioms hi3_empty_29

private theorem hi3_empty_30 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 2
    [] (fun _ => False) hi3_step_26 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_30

private theorem hi3_empty_31 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 3
    [] (fun _ => False) hi3_step_27 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_31

private theorem hi3_empty_32 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 1 0 4
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_28 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_30 ([]++tail)
  · exact hi3_empty_31 ([]++tail)

#print axioms hi3_empty_32

private theorem hi3_empty_33 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_29 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_33

private theorem hi3_empty_34 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_30 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_34

private theorem hi3_empty_35 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 1 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_31 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_33 ([]++tail)
  · exact hi3_empty_34 ([]++tail)

#print axioms hi3_empty_35

private theorem hi3_empty_36 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_32 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_36

private theorem hi3_empty_37 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_33 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_37

private theorem hi3_empty_38 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 1 1 0 0 9
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_34 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_36 ([]++tail)
  · exact hi3_empty_37 ([]++tail)

#print axioms hi3_empty_38

private theorem hi3_empty_39 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_35 ([]++tail)
  · exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_39

private theorem hi3_empty_40 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 2
    [] (fun _ => False) hi3_step_36 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_40

private theorem hi3_empty_41 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_39 ([]++tail)
  · exact hi3_empty_40 ([11,14]++tail)

#print axioms hi3_empty_41

private theorem hi3_empty_42 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_32 ([11,14]++tail)
  · exact hi3_empty_41 ([]++tail)

#print axioms hi3_empty_42

private theorem hi3_empty_43 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 2
    [] (fun _ => False) hi3_step_38 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_43

private theorem hi3_empty_44 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 3
    [] (fun _ => False) hi3_step_39 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_44

private theorem hi3_empty_45 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 0 3
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_40 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_43 ([]++tail)
  · exact hi3_empty_44 ([]++tail)

#print axioms hi3_empty_45

private theorem hi3_empty_46 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_41 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_46

private theorem hi3_empty_47 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_42 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_47

private theorem hi3_empty_48 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_46 ([]++tail)
  · exact hi3_empty_47 ([]++tail)

#print axioms hi3_empty_48

private theorem hi3_empty_49 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) hi3_step_43 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_48 ([]++tail)

#print axioms hi3_empty_49

private theorem hi3_empty_50 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 2
    [] (fun _ => False) hi3_step_44 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_50

private theorem hi3_empty_51 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_49 ([]++tail)
  · exact hi3_empty_50 ([11,14]++tail)

#print axioms hi3_empty_51

private theorem hi3_empty_52 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_45 ([11,14]++tail)
  · exact hi3_empty_51 ([]++tail)

#print axioms hi3_empty_52

private theorem hi3_empty_53 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,14]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_42 ([]++tail)
  · exact hi3_empty_52 ([]++tail)

#print axioms hi3_empty_53

private theorem hi3_empty_54 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 2
    [] (fun _ => False) hi3_step_46 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_54

private theorem hi3_empty_55 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 3
    [] (fun _ => False) hi3_step_47 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_55

private theorem hi3_empty_56 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 4
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_48 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_56

private theorem hi3_empty_57 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_57

private theorem hi3_empty_58 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 2
    [] (fun _ => False) hi3_step_50 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_58

private theorem hi3_empty_59 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_57 ([]++tail)
  · exact hi3_empty_58 ([11,14]++tail)

#print axioms hi3_empty_59

private theorem hi3_empty_60 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_56 ([11,14]++tail)
  · exact hi3_empty_59 ([]++tail)

#print axioms hi3_empty_60

private theorem hi3_empty_61 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 2
    [] (fun _ => False) hi3_step_52 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_61

private theorem hi3_empty_62 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 3
    [] (fun _ => False) hi3_step_53 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_62

private theorem hi3_empty_63 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 0 3
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_54 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_63

private theorem hi3_empty_64 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_55 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_64

private theorem hi3_empty_65 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_56 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_65

private theorem hi3_empty_66 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_64 ([]++tail)
  · exact hi3_empty_65 ([]++tail)

#print axioms hi3_empty_66

private theorem hi3_empty_67 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_48 ([]++tail)
  · exact hi3_empty_66 ([]++tail)

#print axioms hi3_empty_67

private theorem hi3_empty_68 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 1 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_57 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_67 ([]++tail)
  · exact hi3_empty_12 ([11,14]++tail)

#print axioms hi3_empty_68

private theorem hi3_empty_69 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_63 ([11,14]++tail)
  · exact hi3_empty_68 ([]++tail)

#print axioms hi3_empty_69

private theorem hi3_empty_70 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,14]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_60 ([]++tail)
  · exact hi3_empty_69 ([]++tail)

#print axioms hi3_empty_70

private theorem hi3_empty_71 (tail : List Nat) :
    PrefixPortCover ([1,11,5,6,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,6,1,11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_53 ([]++tail)
  · exact hi3_empty_70 ([]++tail)

#print axioms hi3_empty_71

private theorem hi3_empty_72 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,6,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,6,1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_71 ([]++tail)
  · exact hi3_empty_12 ([11,5,6,1,11,14]++tail)

#print axioms hi3_empty_72

private theorem hi3_empty_73 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_58 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_73

private theorem hi3_empty_74 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_59 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_74

private theorem hi3_empty_75 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 1 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_31 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_73 ([]++tail)
  · exact hi3_empty_74 ([]++tail)

#print axioms hi3_empty_75

private theorem hi3_empty_76 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_60 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_76

private theorem hi3_empty_77 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_61 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_77

private theorem hi3_empty_78 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 1 1 0 0 9
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_34 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_76 ([]++tail)
  · exact hi3_empty_77 ([]++tail)

#print axioms hi3_empty_78

private theorem hi3_empty_79 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_75 ([]++tail)
  · exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_79

private theorem hi3_empty_80 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_79 ([]++tail)
  · exact hi3_empty_40 ([11,18]++tail)

#print axioms hi3_empty_80

private theorem hi3_empty_81 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_32 ([11,18]++tail)
  · exact hi3_empty_80 ([]++tail)

#print axioms hi3_empty_81

private theorem hi3_empty_82 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_62 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_82

private theorem hi3_empty_83 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_63 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_83

private theorem hi3_empty_84 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_82 ([]++tail)
  · exact hi3_empty_83 ([]++tail)

#print axioms hi3_empty_84

private theorem hi3_empty_85 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) hi3_step_43 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_84 ([]++tail)

#print axioms hi3_empty_85

private theorem hi3_empty_86 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_85 ([]++tail)
  · exact hi3_empty_50 ([11,18]++tail)

#print axioms hi3_empty_86

private theorem hi3_empty_87 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_45 ([11,18]++tail)
  · exact hi3_empty_86 ([]++tail)

#print axioms hi3_empty_87

private theorem hi3_empty_88 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,18]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_81 ([]++tail)
  · exact hi3_empty_87 ([]++tail)

#print axioms hi3_empty_88

private theorem hi3_empty_89 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_89

private theorem hi3_empty_90 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_89 ([]++tail)
  · exact hi3_empty_58 ([11,18]++tail)

#print axioms hi3_empty_90

private theorem hi3_empty_91 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_56 ([11,18]++tail)
  · exact hi3_empty_90 ([]++tail)

#print axioms hi3_empty_91

private theorem hi3_empty_92 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_64 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_92

private theorem hi3_empty_93 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_65 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_93

private theorem hi3_empty_94 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_92 ([]++tail)
  · exact hi3_empty_93 ([]++tail)

#print axioms hi3_empty_94

private theorem hi3_empty_95 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_84 ([]++tail)
  · exact hi3_empty_94 ([]++tail)

#print axioms hi3_empty_95

private theorem hi3_empty_96 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 0 1 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_57 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_95 ([]++tail)
  · exact hi3_empty_12 ([11,18]++tail)

#print axioms hi3_empty_96

private theorem hi3_empty_97 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_63 ([11,18]++tail)
  · exact hi3_empty_96 ([]++tail)

#print axioms hi3_empty_97

private theorem hi3_empty_98 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,18]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_91 ([]++tail)
  · exact hi3_empty_97 ([]++tail)

#print axioms hi3_empty_98

private theorem hi3_empty_99 (tail : List Nat) :
    PrefixPortCover ([1,11,5,6,1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,6,1,11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_88 ([]++tail)
  · exact hi3_empty_98 ([]++tail)

#print axioms hi3_empty_99

private theorem hi3_empty_100 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,6,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,6,1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_99 ([]++tail)
  · exact hi3_empty_12 ([11,5,6,1,11,18]++tail)

#print axioms hi3_empty_100

private theorem hi3_empty_101 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 1 0 2
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_66 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_14 ([]++tail)
  · exact hi3_empty_15 ([]++tail)

#print axioms hi3_empty_101

private theorem hi3_empty_102 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 1 1 3
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_67 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_17 ([]++tail)
  · exact hi3_empty_18 ([]++tail)

#print axioms hi3_empty_102

private theorem hi3_empty_103 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 0 1 0 4
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_28 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_101 ([]++tail)
  · exact hi3_empty_102 ([]++tail)

#print axioms hi3_empty_103

private theorem hi3_empty_104 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_68 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_21 ([]++tail)
  · exact hi3_empty_22 ([]++tail)

#print axioms hi3_empty_104

private theorem hi3_empty_105 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_69 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_24 ([]++tail)
  · exact hi3_empty_25 ([]++tail)

#print axioms hi3_empty_105

private theorem hi3_empty_106 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_104 ([]++tail)
  · exact hi3_empty_105 ([]++tail)

#print axioms hi3_empty_106

private theorem hi3_empty_107 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_103 ([]++tail)
  · exact hi3_empty_106 ([]++tail)

#print axioms hi3_empty_107

private theorem hi3_empty_108 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 4
    [] (fun _ => False) hi3_step_70 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_108

private theorem hi3_empty_109 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 5
    [] (fun _ => False) hi3_step_71 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_109

private theorem hi3_empty_110 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 2
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_72 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_108 ([]++tail)
  · exact hi3_empty_109 ([]++tail)

#print axioms hi3_empty_110

private theorem hi3_empty_111 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 0 3
    [] (fun _ => False) hi3_step_73 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_111

private theorem hi3_empty_112 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 4
    [] (fun _ => False) hi3_step_74 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_112

private theorem hi3_empty_113 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 1 3
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_75 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_111 ([]++tail)
  · exact hi3_empty_112 ([]++tail)

#print axioms hi3_empty_113

private theorem hi3_empty_114 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 1 0 0 3
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_40 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_110 ([]++tail)
  · exact hi3_empty_113 ([]++tail)

#print axioms hi3_empty_114

private theorem hi3_empty_115 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 4
    [] (fun _ => False) hi3_step_76 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_115

private theorem hi3_empty_116 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 5
    [] (fun _ => False) hi3_step_77 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_116

private theorem hi3_empty_117 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 0 1
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_78 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_115 ([]++tail)
  · exact hi3_empty_116 ([]++tail)

#print axioms hi3_empty_117

private theorem hi3_empty_118 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 0 3
    [] (fun _ => False) hi3_step_79 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_118

private theorem hi3_empty_119 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 4
    [] (fun _ => False) hi3_step_80 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_119

private theorem hi3_empty_120 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 1 2
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_81 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_118 ([]++tail)
  · exact hi3_empty_119 ([]++tail)

#print axioms hi3_empty_120

private theorem hi3_empty_121 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_117 ([]++tail)
  · exact hi3_empty_120 ([]++tail)

#print axioms hi3_empty_121

private theorem hi3_empty_122 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_114 ([]++tail)
  · exact hi3_empty_121 ([]++tail)

#print axioms hi3_empty_122

private theorem hi3_empty_123 (tail : List Nat) :
    PrefixPortCover ([11,5,6,6,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,6,1]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_107 ([]++tail)
  · exact hi3_empty_122 ([]++tail)

#print axioms hi3_empty_123

private theorem hi3_empty_124 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 0 0 2
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_82 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_21 ([]++tail)
  · exact hi3_empty_22 ([]++tail)

#print axioms hi3_empty_124

private theorem hi3_empty_125 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 0 1 3
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_83 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_24 ([]++tail)
  · exact hi3_empty_25 ([]++tail)

#print axioms hi3_empty_125

private theorem hi3_empty_126 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 0 1 0 4
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_48 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_124 ([]++tail)
  · exact hi3_empty_125 ([]++tail)

#print axioms hi3_empty_126

private theorem hi3_empty_127 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_84 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_14 ([]++tail)
  · exact hi3_empty_15 ([]++tail)

#print axioms hi3_empty_127

private theorem hi3_empty_128 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_85 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_17 ([]++tail)
  · exact hi3_empty_18 ([]++tail)

#print axioms hi3_empty_128

private theorem hi3_empty_129 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_127 ([]++tail)
  · exact hi3_empty_128 ([]++tail)

#print axioms hi3_empty_129

private theorem hi3_empty_130 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_126 ([]++tail)
  · exact hi3_empty_129 ([]++tail)

#print axioms hi3_empty_130

private theorem hi3_empty_131 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 0 2
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_86 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_115 ([]++tail)
  · exact hi3_empty_116 ([]++tail)

#print axioms hi3_empty_131

private theorem hi3_empty_132 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 1 3
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_87 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_118 ([]++tail)
  · exact hi3_empty_119 ([]++tail)

#print axioms hi3_empty_132

private theorem hi3_empty_133 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 0 3
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_54 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_131 ([]++tail)
  · exact hi3_empty_132 ([]++tail)

#print axioms hi3_empty_133

private theorem hi3_empty_134 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_108 ([]++tail)
  · exact hi3_empty_109 ([]++tail)

#print axioms hi3_empty_134

private theorem hi3_empty_135 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_111 ([]++tail)
  · exact hi3_empty_112 ([]++tail)

#print axioms hi3_empty_135

private theorem hi3_empty_136 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_57 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_134 ([]++tail)
  · exact hi3_empty_135 ([]++tail)

#print axioms hi3_empty_136

private theorem hi3_empty_137 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_133 ([]++tail)
  · exact hi3_empty_136 ([]++tail)

#print axioms hi3_empty_137

private theorem hi3_empty_138 (tail : List Nat) :
    PrefixPortCover ([11,5,6,6,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,6,1]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_130 ([]++tail)
  · exact hi3_empty_137 ([]++tail)

#print axioms hi3_empty_138

private theorem hi3_empty_139 (tail : List Nat) :
    PrefixPortCover ([1,11,5,6,6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,6,6,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_123 ([]++tail)
  · exact hi3_empty_138 ([]++tail)

#print axioms hi3_empty_139

private theorem hi3_empty_140 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,6,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,6,6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_139 ([]++tail)
  · exact hi3_empty_12 ([11,5,6,6,1]++tail)

#print axioms hi3_empty_140

private theorem hi3_empty_141 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 0 0
    [] (fun _ => False) hi3_step_90 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_141

private theorem hi3_empty_142 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 1 1
    [] (fun _ => False) hi3_step_91 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_142

private theorem hi3_empty_143 (tail : List Nat) :
    PrefixPortCover ([1,15]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15]++tail) [] 0 0 1 0 1
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_2 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_141 ([]++tail)
  · exact hi3_empty_142 ([]++tail)

#print axioms hi3_empty_143

private theorem hi3_empty_144 (tail : List Nat) :
    PrefixPortCover ([1,1,15]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_143 ([]++tail)
  · exact hi3_empty_3 ([15]++tail)

#print axioms hi3_empty_144

private theorem hi3_empty_145 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_92 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_145

private theorem hi3_empty_146 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_93 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_146

private theorem hi3_empty_147 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_145 ([]++tail)
  · exact hi3_empty_146 ([]++tail)

#print axioms hi3_empty_147

private theorem hi3_empty_148 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_95 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_148

private theorem hi3_empty_149 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_96 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_149

private theorem hi3_empty_150 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_148 ([]++tail)
  · exact hi3_empty_149 ([]++tail)

#print axioms hi3_empty_150

private theorem hi3_empty_151 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_147 ([]++tail)
  · exact hi3_empty_150 ([]++tail)

#print axioms hi3_empty_151

private theorem hi3_empty_152 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 6
    [] (fun _ => False) hi3_step_99 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_152

private theorem hi3_empty_153 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 7
    [] (fun _ => False) hi3_step_100 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_153

private theorem hi3_empty_154 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_101 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_152 ([]++tail)
  · exact hi3_empty_153 ([]++tail)

#print axioms hi3_empty_154

private theorem hi3_empty_155 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_102 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_155

private theorem hi3_empty_156 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 6
    [] (fun _ => False) hi3_step_103 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_156

private theorem hi3_empty_157 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_155 ([]++tail)
  · exact hi3_empty_156 ([]++tail)

#print axioms hi3_empty_157

private theorem hi3_empty_158 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_154 ([]++tail)
  · exact hi3_empty_157 ([]++tail)

#print axioms hi3_empty_158

private theorem hi3_empty_159 (tail : List Nat) :
    PrefixPortCover ([15,10,11,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,1]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_151 ([]++tail)
  · exact hi3_empty_158 ([]++tail)

#print axioms hi3_empty_159

private theorem hi3_empty_160 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_107 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_160

private theorem hi3_empty_161 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_108 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_161

private theorem hi3_empty_162 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 5
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_109 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_160 ([]++tail)
  · exact hi3_empty_161 ([]++tail)

#print axioms hi3_empty_162

private theorem hi3_empty_163 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_110 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_163

private theorem hi3_empty_164 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_111 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_164

private theorem hi3_empty_165 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_163 ([]++tail)
  · exact hi3_empty_164 ([]++tail)

#print axioms hi3_empty_165

private theorem hi3_empty_166 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_162 ([]++tail)
  · exact hi3_empty_165 ([]++tail)

#print axioms hi3_empty_166

private theorem hi3_empty_167 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_114 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_167

private theorem hi3_empty_168 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 7
    [] (fun _ => False) hi3_step_115 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_168

private theorem hi3_empty_169 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_116 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_167 ([]++tail)
  · exact hi3_empty_168 ([]++tail)

#print axioms hi3_empty_169

private theorem hi3_empty_170 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_117 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_170

private theorem hi3_empty_171 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_118 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_171

private theorem hi3_empty_172 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_119 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_170 ([]++tail)
  · exact hi3_empty_171 ([]++tail)

#print axioms hi3_empty_172

private theorem hi3_empty_173 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_169 ([]++tail)
  · exact hi3_empty_172 ([]++tail)

#print axioms hi3_empty_173

private theorem hi3_empty_174 (tail : List Nat) :
    PrefixPortCover ([15,10,11,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,1]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_166 ([]++tail)
  · exact hi3_empty_173 ([]++tail)

#print axioms hi3_empty_174

private theorem hi3_empty_175 (tail : List Nat) :
    PrefixPortCover ([1,15,10,11,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,11,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_159 ([]++tail)
  · exact hi3_empty_174 ([]++tail)

#print axioms hi3_empty_175

private theorem hi3_empty_176 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,11,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_175 ([]++tail)
  · exact hi3_empty_12 ([15,10,11,1]++tail)

#print axioms hi3_empty_176

private theorem hi3_empty_177 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_122 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_177

private theorem hi3_empty_178 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_123 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_178

private theorem hi3_empty_179 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_177 ([]++tail)
  · exact hi3_empty_178 ([]++tail)

#print axioms hi3_empty_179

private theorem hi3_empty_180 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 0 1 0 0 5
    [(4,1,0)] (fun _ => False) hi3_step_124 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_48 ([]++tail)

#print axioms hi3_empty_180

private theorem hi3_empty_181 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_125 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_181

private theorem hi3_empty_182 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_180 ([]++tail)
  · exact hi3_empty_181 ([11,14]++tail)

#print axioms hi3_empty_182

private theorem hi3_empty_183 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,14]++tail)
  · exact hi3_empty_182 ([]++tail)

#print axioms hi3_empty_183

private theorem hi3_empty_184 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 1 0 6
    [] (fun _ => False) hi3_step_126 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_184

private theorem hi3_empty_185 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 1 1 7
    [] (fun _ => False) hi3_step_127 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_185

private theorem hi3_empty_186 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_101 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_184 ([]++tail)
  · exact hi3_empty_185 ([]++tail)

#print axioms hi3_empty_186

private theorem hi3_empty_187 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_128 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_35 ([]++tail)
  · exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_187

private theorem hi3_empty_188 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 0 1 6
    [] (fun _ => False) hi3_step_129 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_188

private theorem hi3_empty_189 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_187 ([]++tail)
  · exact hi3_empty_188 ([11,14]++tail)

#print axioms hi3_empty_189

private theorem hi3_empty_190 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,14]++tail)
  · exact hi3_empty_189 ([]++tail)

#print axioms hi3_empty_190

private theorem hi3_empty_191 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,14]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_183 ([]++tail)
  · exact hi3_empty_190 ([]++tail)

#print axioms hi3_empty_191

private theorem hi3_empty_192 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_130 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_192

private theorem hi3_empty_193 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_131 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_193

private theorem hi3_empty_194 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 0 0 0 5
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_109 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_192 ([]++tail)
  · exact hi3_empty_193 ([]++tail)

#print axioms hi3_empty_194

private theorem hi3_empty_195 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_132 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_48 ([]++tail)
  · exact hi3_empty_66 ([]++tail)

#print axioms hi3_empty_195

private theorem hi3_empty_196 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_133 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_196

private theorem hi3_empty_197 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_195 ([]++tail)
  · exact hi3_empty_196 ([11,14]++tail)

#print axioms hi3_empty_197

private theorem hi3_empty_198 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_194 ([11,14]++tail)
  · exact hi3_empty_197 ([]++tail)

#print axioms hi3_empty_198

private theorem hi3_empty_199 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_134 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_199

private theorem hi3_empty_200 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 1 7
    [] (fun _ => False) hi3_step_135 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_200

private theorem hi3_empty_201 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 1 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_116 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_199 ([]++tail)
  · exact hi3_empty_200 ([]++tail)

#print axioms hi3_empty_201

private theorem hi3_empty_202 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 1 1 1 0 5
    [(14,0,0)] (fun _ => False) hi3_step_136 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_202

private theorem hi3_empty_203 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_137 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_203

private theorem hi3_empty_204 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 1 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_119 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_202 ([]++tail)
  · exact hi3_empty_203 ([11,14]++tail)

#print axioms hi3_empty_204

private theorem hi3_empty_205 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_201 ([11,14]++tail)
  · exact hi3_empty_204 ([]++tail)

#print axioms hi3_empty_205

private theorem hi3_empty_206 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,14]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_198 ([]++tail)
  · exact hi3_empty_205 ([]++tail)

#print axioms hi3_empty_206

private theorem hi3_empty_207 (tail : List Nat) :
    PrefixPortCover ([1,15,10,11,5,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,11,5,11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_191 ([]++tail)
  · exact hi3_empty_206 ([]++tail)

#print axioms hi3_empty_207

private theorem hi3_empty_208 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,5,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,11,5,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_207 ([]++tail)
  · exact hi3_empty_12 ([15,10,11,5,11,14]++tail)

#print axioms hi3_empty_208

private theorem hi3_empty_209 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 0 1 0 0 5
    [(4,1,0)] (fun _ => False) hi3_step_124 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_84 ([]++tail)

#print axioms hi3_empty_209

private theorem hi3_empty_210 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_209 ([]++tail)
  · exact hi3_empty_181 ([11,18]++tail)

#print axioms hi3_empty_210

private theorem hi3_empty_211 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,18]++tail)
  · exact hi3_empty_210 ([]++tail)

#print axioms hi3_empty_211

private theorem hi3_empty_212 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_128 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_75 ([]++tail)
  · exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_212

private theorem hi3_empty_213 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_212 ([]++tail)
  · exact hi3_empty_188 ([11,18]++tail)

#print axioms hi3_empty_213

private theorem hi3_empty_214 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,18]++tail)
  · exact hi3_empty_213 ([]++tail)

#print axioms hi3_empty_214

private theorem hi3_empty_215 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,18]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_211 ([]++tail)
  · exact hi3_empty_214 ([]++tail)

#print axioms hi3_empty_215

private theorem hi3_empty_216 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_132 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_84 ([]++tail)
  · exact hi3_empty_94 ([]++tail)

#print axioms hi3_empty_216

private theorem hi3_empty_217 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_216 ([]++tail)
  · exact hi3_empty_196 ([11,18]++tail)

#print axioms hi3_empty_217

private theorem hi3_empty_218 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_194 ([11,18]++tail)
  · exact hi3_empty_217 ([]++tail)

#print axioms hi3_empty_218

private theorem hi3_empty_219 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 1 1 1 0 5
    [(14,0,0)] (fun _ => False) hi3_step_136 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_219

private theorem hi3_empty_220 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 1 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_119 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_219 ([]++tail)
  · exact hi3_empty_203 ([11,18]++tail)

#print axioms hi3_empty_220

private theorem hi3_empty_221 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_201 ([11,18]++tail)
  · exact hi3_empty_220 ([]++tail)

#print axioms hi3_empty_221

private theorem hi3_empty_222 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,18]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_218 ([]++tail)
  · exact hi3_empty_221 ([]++tail)

#print axioms hi3_empty_222

private theorem hi3_empty_223 (tail : List Nat) :
    PrefixPortCover ([1,15,10,11,5,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,11,5,11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_215 ([]++tail)
  · exact hi3_empty_222 ([]++tail)

#print axioms hi3_empty_223

private theorem hi3_empty_224 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,5,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,11,5,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_223 ([]++tail)
  · exact hi3_empty_12 ([15,10,11,5,11,18]++tail)

#print axioms hi3_empty_224

private theorem hi3_empty_225 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_138 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_225

private theorem hi3_empty_226 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 1 0
    [] (fun _ => False) hi3_step_139 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_226

private theorem hi3_empty_227 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 1 0
    [] (fun _ => False) hi3_step_140 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_227

private theorem hi3_empty_228 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_226 ([]++tail)
  · exact hi3_empty_227 ([]++tail)

#print axioms hi3_empty_228

private theorem hi3_empty_229 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([11]++tail)
  · exact hi3_empty_228 ([]++tail)

#print axioms hi3_empty_229

private theorem hi3_empty_230 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 4
    [] (fun _ => False) hi3_step_142 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_230

private theorem hi3_empty_231 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 1 5
    [] (fun _ => False) hi3_step_143 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_231

private theorem hi3_empty_232 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_230 ([]++tail)
  · exact hi3_empty_231 ([]++tail)

#print axioms hi3_empty_232

private theorem hi3_empty_233 (tail : List Nat) :
    PrefixPortCover ([15,10,15,11]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,11]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_229 ([]++tail)
  · exact hi3_empty_232 ([11]++tail)

#print axioms hi3_empty_233

private theorem hi3_empty_234 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 0 5
    [] (fun _ => False) hi3_step_144 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_234

private theorem hi3_empty_235 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_145 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_235

private theorem hi3_empty_236 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_235 ([]++tail)

#print axioms hi3_empty_236

private theorem hi3_empty_237 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([11]++tail)
  · exact hi3_empty_236 ([]++tail)

#print axioms hi3_empty_237

private theorem hi3_empty_238 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 0 4
    [] (fun _ => False) hi3_step_147 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_238

private theorem hi3_empty_239 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 1 5
    [] (fun _ => False) hi3_step_148 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_239

private theorem hi3_empty_240 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_238 ([]++tail)
  · exact hi3_empty_239 ([]++tail)

#print axioms hi3_empty_240

private theorem hi3_empty_241 (tail : List Nat) :
    PrefixPortCover ([15,10,15,11]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,11]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_237 ([]++tail)
  · exact hi3_empty_240 ([11]++tail)

#print axioms hi3_empty_241

private theorem hi3_empty_242 (tail : List Nat) :
    PrefixPortCover ([1,15,10,15,11]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,15,11]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_233 ([]++tail)
  · exact hi3_empty_241 ([]++tail)

#print axioms hi3_empty_242

private theorem hi3_empty_243 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,15,11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,15,11]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_242 ([]++tail)
  · exact hi3_empty_12 ([15,10,15,11]++tail)

#print axioms hi3_empty_243

private theorem hi3_empty_244 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 1 0
    [] (fun _ => False) hi3_step_149 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_244

private theorem hi3_empty_245 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 1 0
    [] (fun _ => False) hi3_step_150 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_245

private theorem hi3_empty_246 (tail : List Nat) :
    PrefixPortCover ([15,15]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_244 ([]++tail)
  · exact hi3_empty_245 ([]++tail)

#print axioms hi3_empty_246

private theorem hi3_empty_247 (tail : List Nat) :
    PrefixPortCover ([10,15,15]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,15]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([15]++tail)
  · exact hi3_empty_246 ([]++tail)

#print axioms hi3_empty_247

private theorem hi3_empty_248 (tail : List Nat) :
    PrefixPortCover ([15,10,15,15]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,15]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_247 ([]++tail)
  · exact hi3_empty_232 ([15]++tail)

#print axioms hi3_empty_248

private theorem hi3_empty_249 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_151 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_249

private theorem hi3_empty_250 (tail : List Nat) :
    PrefixPortCover ([15,15]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_249 ([]++tail)

#print axioms hi3_empty_250

private theorem hi3_empty_251 (tail : List Nat) :
    PrefixPortCover ([10,15,15]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,15]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([15]++tail)
  · exact hi3_empty_250 ([]++tail)

#print axioms hi3_empty_251

private theorem hi3_empty_252 (tail : List Nat) :
    PrefixPortCover ([15,10,15,15]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,15]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_251 ([]++tail)
  · exact hi3_empty_240 ([15]++tail)

#print axioms hi3_empty_252

private theorem hi3_empty_253 (tail : List Nat) :
    PrefixPortCover ([1,15,10,15,15]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,15,15]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_248 ([]++tail)
  · exact hi3_empty_252 ([]++tail)

#print axioms hi3_empty_253

private theorem hi3_empty_254 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,15,15]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,15,15]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_253 ([]++tail)
  · exact hi3_empty_12 ([15,10,15,15]++tail)

#print axioms hi3_empty_254

private theorem hi3_empty_255 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 0 5
    [] (fun _ => False) hi3_step_152 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_255

private theorem hi3_empty_256 (tail : List Nat) :
    PrefixPortCover ([1,1,11,14]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,14]++tail) [] 1 0 0 1 0
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_153 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_49 ([]++tail)
  · exact hi3_empty_50 ([11,14]++tail)

#print axioms hi3_empty_256

private theorem hi3_empty_257 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,14]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_256 ([]++tail)

#print axioms hi3_empty_257

private theorem hi3_empty_258 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,14]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([1,1,11,14]++tail)
  · exact hi3_empty_257 ([]++tail)

#print axioms hi3_empty_258

private theorem hi3_empty_259 (tail : List Nat) :
    PrefixPortCover ([1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_67 ([]++tail)
  · exact hi3_empty_12 ([11,14]++tail)

#print axioms hi3_empty_259

private theorem hi3_empty_260 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,14]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,14]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_259 ([]++tail)
  · exact hi3_empty_256 ([]++tail)

#print axioms hi3_empty_260

private theorem hi3_empty_261 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,14]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,14]++tail)
  · exact hi3_empty_260 ([]++tail)

#print axioms hi3_empty_261

private theorem hi3_empty_262 (tail : List Nat) :
    PrefixPortCover ([1,15,15,1,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,1,1,11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_258 ([]++tail)
  · exact hi3_empty_261 ([]++tail)

#print axioms hi3_empty_262

private theorem hi3_empty_263 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,1,1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_262 ([]++tail)
  · exact hi3_empty_12 ([15,15,1,1,11,14]++tail)

#print axioms hi3_empty_263

private theorem hi3_empty_264 (tail : List Nat) :
    PrefixPortCover ([1,1,11,18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,18]++tail) [] 1 0 0 1 0
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_153 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_85 ([]++tail)
  · exact hi3_empty_50 ([11,18]++tail)

#print axioms hi3_empty_264

private theorem hi3_empty_265 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_264 ([]++tail)

#print axioms hi3_empty_265

private theorem hi3_empty_266 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,18]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([1,1,11,18]++tail)
  · exact hi3_empty_265 ([]++tail)

#print axioms hi3_empty_266

private theorem hi3_empty_267 (tail : List Nat) :
    PrefixPortCover ([1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_95 ([]++tail)
  · exact hi3_empty_12 ([11,18]++tail)

#print axioms hi3_empty_267

private theorem hi3_empty_268 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,18]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_267 ([]++tail)
  · exact hi3_empty_264 ([]++tail)

#print axioms hi3_empty_268

private theorem hi3_empty_269 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,18]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,18]++tail)
  · exact hi3_empty_268 ([]++tail)

#print axioms hi3_empty_269

private theorem hi3_empty_270 (tail : List Nat) :
    PrefixPortCover ([1,15,15,1,1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,1,1,11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_266 ([]++tail)
  · exact hi3_empty_269 ([]++tail)

#print axioms hi3_empty_270

private theorem hi3_empty_271 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,1,1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_270 ([]++tail)
  · exact hi3_empty_12 ([15,15,1,1,11,18]++tail)

#print axioms hi3_empty_271

private theorem hi3_empty_272 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 1 0 0 1 0
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_153 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_117 ([]++tail)
  · exact hi3_empty_120 ([]++tail)

#print axioms hi3_empty_272

private theorem hi3_empty_273 (tail : List Nat) :
    PrefixPortCover ([15,1,6,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,6,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_272 ([]++tail)

#print axioms hi3_empty_273

private theorem hi3_empty_274 (tail : List Nat) :
    PrefixPortCover ([15,15,1,6,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,6,1]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([1,6,1]++tail)
  · exact hi3_empty_273 ([]++tail)

#print axioms hi3_empty_274

private theorem hi3_empty_275 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_134 ([]++tail)
  · exact hi3_empty_135 ([]++tail)

#print axioms hi3_empty_275

private theorem hi3_empty_276 (tail : List Nat) :
    PrefixPortCover ([15,1,6,1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,6,1]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_275 ([]++tail)
  · exact hi3_empty_272 ([]++tail)

#print axioms hi3_empty_276

private theorem hi3_empty_277 (tail : List Nat) :
    PrefixPortCover ([15,15,1,6,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,6,1]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,6,1]++tail)
  · exact hi3_empty_276 ([]++tail)

#print axioms hi3_empty_277

private theorem hi3_empty_278 (tail : List Nat) :
    PrefixPortCover ([1,15,15,1,6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,1,6,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_274 ([]++tail)
  · exact hi3_empty_277 ([]++tail)

#print axioms hi3_empty_278

private theorem hi3_empty_279 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,1,6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_278 ([]++tail)
  · exact hi3_empty_12 ([15,15,1,6,1]++tail)

#print axioms hi3_empty_279

private theorem hi3_empty_280 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_155 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_280

private theorem hi3_empty_281 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 0 1 7
    [] (fun _ => False) hi3_step_156 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_281

private theorem hi3_empty_282 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_280 ([]++tail)
  · exact hi3_empty_281 ([]++tail)

#print axioms hi3_empty_282

private theorem hi3_empty_283 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_158 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_283

private theorem hi3_empty_284 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_159 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_284

private theorem hi3_empty_285 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_283 ([]++tail)
  · exact hi3_empty_284 ([]++tail)

#print axioms hi3_empty_285

private theorem hi3_empty_286 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_282 ([]++tail)
  · exact hi3_empty_285 ([]++tail)

#print axioms hi3_empty_286

private theorem hi3_empty_287 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_162 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_287

private theorem hi3_empty_288 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_163 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_288

private theorem hi3_empty_289 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 1 0 0 4
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_164 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_287 ([]++tail)
  · exact hi3_empty_288 ([]++tail)

#print axioms hi3_empty_289

private theorem hi3_empty_290 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_165 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_290

private theorem hi3_empty_291 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_166 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_291

private theorem hi3_empty_292 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_290 ([]++tail)
  · exact hi3_empty_291 ([]++tail)

#print axioms hi3_empty_292

private theorem hi3_empty_293 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_289 ([]++tail)
  · exact hi3_empty_292 ([]++tail)

#print axioms hi3_empty_293

private theorem hi3_empty_294 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_286 ([]++tail)
  · exact hi3_empty_293 ([]++tail)

#print axioms hi3_empty_294

private theorem hi3_empty_295 (tail : List Nat) :
    PrefixPortCover ([15,5,11,11,4]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,11,4]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_294 ([]++tail)

#print axioms hi3_empty_295

private theorem hi3_empty_296 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,11,4]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,11,4]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,11,11,4]++tail)
  · exact hi3_empty_295 ([]++tail)

#print axioms hi3_empty_296

private theorem hi3_empty_297 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 1 0 6
    [] (fun _ => False) hi3_step_170 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_297

private theorem hi3_empty_298 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 1 1 7
    [] (fun _ => False) hi3_step_171 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_298

private theorem hi3_empty_299 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_172 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_297 ([]++tail)
  · exact hi3_empty_298 ([]++tail)

#print axioms hi3_empty_299

private theorem hi3_empty_300 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_173 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_300

private theorem hi3_empty_301 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 0 1 6
    [] (fun _ => False) hi3_step_174 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_301

private theorem hi3_empty_302 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_300 ([]++tail)
  · exact hi3_empty_301 ([]++tail)

#print axioms hi3_empty_302

private theorem hi3_empty_303 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_299 ([]++tail)
  · exact hi3_empty_302 ([]++tail)

#print axioms hi3_empty_303

private theorem hi3_empty_304 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_177 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_304

private theorem hi3_empty_305 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_178 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_305

private theorem hi3_empty_306 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_304 ([]++tail)
  · exact hi3_empty_305 ([]++tail)

#print axioms hi3_empty_306

private theorem hi3_empty_307 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_180 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_307

private theorem hi3_empty_308 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_181 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_308

private theorem hi3_empty_309 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_307 ([]++tail)
  · exact hi3_empty_308 ([]++tail)

#print axioms hi3_empty_309

private theorem hi3_empty_310 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_306 ([]++tail)
  · exact hi3_empty_309 ([]++tail)

#print axioms hi3_empty_310

private theorem hi3_empty_311 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_303 ([]++tail)
  · exact hi3_empty_310 ([]++tail)

#print axioms hi3_empty_311

private theorem hi3_empty_312 (tail : List Nat) :
    PrefixPortCover ([15,5,11,11,4]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,11,4]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_311 ([]++tail)
  · exact hi3_empty_294 ([]++tail)

#print axioms hi3_empty_312

private theorem hi3_empty_313 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,11,4]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,11,4]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,11,4]++tail)
  · exact hi3_empty_312 ([]++tail)

#print axioms hi3_empty_313

private theorem hi3_empty_314 (tail : List Nat) :
    PrefixPortCover ([1,15,15,5,11,11,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,5,11,11,4]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_296 ([]++tail)
  · exact hi3_empty_313 ([]++tail)

#print axioms hi3_empty_314

private theorem hi3_empty_315 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,5,11,11,4]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_314 ([]++tail)
  · exact hi3_empty_12 ([15,15,5,11,11,4]++tail)

#print axioms hi3_empty_315

private theorem hi3_empty_316 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_185 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_316

private theorem hi3_empty_317 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_186 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_317

private theorem hi3_empty_318 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_187 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_318

private theorem hi3_empty_319 (tail : List Nat) :
    PrefixPortCover ([15,18]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([18]++tail) [] 0 0 1 1 6
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_188 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_317 ([]++tail)
  · exact hi3_empty_318 ([]++tail)

#print axioms hi3_empty_319

private theorem hi3_empty_320 (tail : List Nat) :
    PrefixPortCover ([11,15,18]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,18]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_316 ([18]++tail)
  · exact hi3_empty_319 ([]++tail)

#print axioms hi3_empty_320

private theorem hi3_empty_321 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 4
    [] (fun _ => False) hi3_step_189 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_321

private theorem hi3_empty_322 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 5
    [] (fun _ => False) hi3_step_190 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_322

private theorem hi3_empty_323 (tail : List Nat) :
    PrefixPortCover ([11,15]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_321 ([]++tail)
  · exact hi3_empty_322 ([]++tail)

#print axioms hi3_empty_323

private theorem hi3_empty_324 (tail : List Nat) :
    PrefixPortCover ([5,11,15,18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,18]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_320 ([]++tail)
  · exact hi3_empty_323 ([18]++tail)

#print axioms hi3_empty_324

private theorem hi3_empty_325 (tail : List Nat) :
    PrefixPortCover ([15,5,11,15,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,15,18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_324 ([]++tail)

#print axioms hi3_empty_325

private theorem hi3_empty_326 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,15,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,15,18]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,11,15,18]++tail)
  · exact hi3_empty_325 ([]++tail)

#print axioms hi3_empty_326

private theorem hi3_empty_327 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 0 1 0
    [] (fun _ => False) hi3_step_191 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_327

private theorem hi3_empty_328 (tail : List Nat) :
    PrefixPortCover ([15,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_327 ([]++tail)

#print axioms hi3_empty_328

private theorem hi3_empty_329 (tail : List Nat) :
    PrefixPortCover ([11,15,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([18]++tail)
  · exact hi3_empty_328 ([]++tail)

#print axioms hi3_empty_329

private theorem hi3_empty_330 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_192 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_330

private theorem hi3_empty_331 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 1 5
    [] (fun _ => False) hi3_step_193 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_331

private theorem hi3_empty_332 (tail : List Nat) :
    PrefixPortCover ([11,15]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_330 ([]++tail)
  · exact hi3_empty_331 ([]++tail)

#print axioms hi3_empty_332

private theorem hi3_empty_333 (tail : List Nat) :
    PrefixPortCover ([5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_329 ([]++tail)
  · exact hi3_empty_332 ([18]++tail)

#print axioms hi3_empty_333

private theorem hi3_empty_334 (tail : List Nat) :
    PrefixPortCover ([15,5,11,15,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,15,18]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_333 ([]++tail)
  · exact hi3_empty_324 ([]++tail)

#print axioms hi3_empty_334

private theorem hi3_empty_335 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,15,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,15,18]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,15,18]++tail)
  · exact hi3_empty_334 ([]++tail)

#print axioms hi3_empty_335

private theorem hi3_empty_336 (tail : List Nat) :
    PrefixPortCover ([1,15,15,5,11,15,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,5,11,15,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_326 ([]++tail)
  · exact hi3_empty_335 ([]++tail)

#print axioms hi3_empty_336

private theorem hi3_empty_337 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,5,11,15,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_336 ([]++tail)
  · exact hi3_empty_12 ([15,15,5,11,15,18]++tail)

#print axioms hi3_empty_337

private theorem hi3_empty_338 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_194 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_338

private theorem hi3_empty_339 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_195 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_339

private theorem hi3_empty_340 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_338 ([]++tail)
  · exact hi3_empty_339 ([]++tail)

#print axioms hi3_empty_340

private theorem hi3_empty_341 (tail : List Nat) :
    PrefixPortCover ([15,5,16]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,16]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_340 ([]++tail)

#print axioms hi3_empty_341

private theorem hi3_empty_342 (tail : List Nat) :
    PrefixPortCover ([15,15,5,16]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,16]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,16]++tail)
  · exact hi3_empty_341 ([]++tail)

#print axioms hi3_empty_342

private theorem hi3_empty_343 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_196 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_343

private theorem hi3_empty_344 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_197 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_344

private theorem hi3_empty_345 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_343 ([]++tail)
  · exact hi3_empty_344 ([]++tail)

#print axioms hi3_empty_345

private theorem hi3_empty_346 (tail : List Nat) :
    PrefixPortCover ([15,5,16]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,16]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_345 ([]++tail)
  · exact hi3_empty_340 ([]++tail)

#print axioms hi3_empty_346

private theorem hi3_empty_347 (tail : List Nat) :
    PrefixPortCover ([15,15,5,16]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,16]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,16]++tail)
  · exact hi3_empty_346 ([]++tail)

#print axioms hi3_empty_347

private theorem hi3_empty_348 (tail : List Nat) :
    PrefixPortCover ([1,15,15,5,16]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,5,16]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_342 ([]++tail)
  · exact hi3_empty_347 ([]++tail)

#print axioms hi3_empty_348

private theorem hi3_empty_349 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,5,16]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_348 ([]++tail)
  · exact hi3_empty_12 ([15,15,5,16]++tail)

#print axioms hi3_empty_349

private theorem hi3_empty_350 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 5
    [] (fun _ => False) hi3_step_198 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_350

private theorem hi3_empty_351 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 6
    [] (fun _ => False) hi3_step_199 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_351

private theorem hi3_empty_352 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_352

private theorem hi3_empty_353 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_201 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_353

private theorem hi3_empty_354 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 5
    [] (fun _ => False) hi3_step_202 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_354

private theorem hi3_empty_355 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_355

private theorem hi3_empty_356 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_352 ([]++tail)
  · exact hi3_empty_355 ([]++tail)

#print axioms hi3_empty_356

private theorem hi3_empty_357 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 0 0
    [] (fun _ => False) hi3_step_204 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_357

private theorem hi3_empty_358 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 1 1
    [] (fun _ => False) hi3_step_205 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_358

private theorem hi3_empty_359 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 0 1 0 5
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_206 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_357 ([]++tail)
  · exact hi3_empty_358 ([]++tail)

#print axioms hi3_empty_359

private theorem hi3_empty_360 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 1 1 6
    [] (fun _ => False) hi3_step_207 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_360

private theorem hi3_empty_361 (tail : List Nat) :
    PrefixPortCover ([6,5,11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_361

private theorem hi3_empty_362 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_208 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_362

private theorem hi3_empty_363 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 1 0
    [] (fun _ => False) hi3_step_209 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_363

private theorem hi3_empty_364 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 1 0
    [] (fun _ => False) hi3_step_210 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_364

private theorem hi3_empty_365 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 0 1 5
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_211 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_363 ([]++tail)
  · exact hi3_empty_364 ([]++tail)

#print axioms hi3_empty_365

private theorem hi3_empty_366 (tail : List Nat) :
    PrefixPortCover ([6,5,11]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_366

private theorem hi3_empty_367 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_361 ([]++tail)
  · exact hi3_empty_366 ([]++tail)

#print axioms hi3_empty_367

private theorem hi3_empty_368 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_212 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_368

private theorem hi3_empty_369 (tail : List Nat) :
    PrefixPortCover ([1,1,11,14]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,14]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_57 ([]++tail)
  · exact hi3_empty_58 ([11,14]++tail)

#print axioms hi3_empty_369

private theorem hi3_empty_370 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,14]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,14]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_369 ([]++tail)

#print axioms hi3_empty_370

private theorem hi3_empty_371 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,14]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,14]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([1,1,11,14]++tail)
  · exact hi3_empty_370 ([]++tail)

#print axioms hi3_empty_371

private theorem hi3_empty_372 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 0 0
    [] (fun _ => False) hi3_step_216 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_372

private theorem hi3_empty_373 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 1 1
    [] (fun _ => False) hi3_step_217 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_373

private theorem hi3_empty_374 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 0 0 1 5
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_218 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_372 ([]++tail)
  · exact hi3_empty_373 ([]++tail)

#print axioms hi3_empty_374

private theorem hi3_empty_375 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,14]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_371 ([]++tail)
  · exact hi3_empty_374 ([1,1,11,14]++tail)

#print axioms hi3_empty_375

private theorem hi3_empty_376 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_219 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_376

private theorem hi3_empty_377 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,14]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_259 ([]++tail)
  · exact hi3_empty_256 ([]++tail)

#print axioms hi3_empty_377

private theorem hi3_empty_378 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,14]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,14]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([1,1,11,14]++tail)
  · exact hi3_empty_377 ([]++tail)

#print axioms hi3_empty_378

private theorem hi3_empty_379 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 1 0 0
    [] (fun _ => False) hi3_step_222 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_379

private theorem hi3_empty_380 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 1 1 1
    [] (fun _ => False) hi3_step_223 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_380

private theorem hi3_empty_381 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 1 4
    [(14,1,0),(14,1,1)] (fun _ => False) hi3_step_224 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_379 ([]++tail)
  · exact hi3_empty_380 ([]++tail)

#print axioms hi3_empty_381

private theorem hi3_empty_382 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,14]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,14]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_378 ([]++tail)
  · exact hi3_empty_381 ([1,1,11,14]++tail)

#print axioms hi3_empty_382

private theorem hi3_empty_383 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,1,1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_375 ([]++tail)
  · exact hi3_empty_382 ([]++tail)

#print axioms hi3_empty_383

private theorem hi3_empty_384 (tail : List Nat) :
    PrefixPortCover ([1,1,11,18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,18]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_89 ([]++tail)
  · exact hi3_empty_58 ([11,18]++tail)

#print axioms hi3_empty_384

private theorem hi3_empty_385 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,18]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_384 ([]++tail)

#print axioms hi3_empty_385

private theorem hi3_empty_386 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,18]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,18]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([1,1,11,18]++tail)
  · exact hi3_empty_385 ([]++tail)

#print axioms hi3_empty_386

private theorem hi3_empty_387 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,18]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_386 ([]++tail)
  · exact hi3_empty_374 ([1,1,11,18]++tail)

#print axioms hi3_empty_387

private theorem hi3_empty_388 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,18]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_267 ([]++tail)
  · exact hi3_empty_264 ([]++tail)

#print axioms hi3_empty_388

private theorem hi3_empty_389 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,18]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,18]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([1,1,11,18]++tail)
  · exact hi3_empty_388 ([]++tail)

#print axioms hi3_empty_389

private theorem hi3_empty_390 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,18]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,18]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_389 ([]++tail)
  · exact hi3_empty_381 ([1,1,11,18]++tail)

#print axioms hi3_empty_390

private theorem hi3_empty_391 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,1,1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_387 ([]++tail)
  · exact hi3_empty_390 ([]++tail)

#print axioms hi3_empty_391

private theorem hi3_empty_392 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_127 ([]++tail)
  · exact hi3_empty_128 ([]++tail)

#print axioms hi3_empty_392

private theorem hi3_empty_393 (tail : List Nat) :
    PrefixPortCover ([11,1,6,1]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,6,1]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_392 ([]++tail)

#print axioms hi3_empty_393

private theorem hi3_empty_394 (tail : List Nat) :
    PrefixPortCover ([5,11,1,6,1]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,6,1]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([1,6,1]++tail)
  · exact hi3_empty_393 ([]++tail)

#print axioms hi3_empty_394

private theorem hi3_empty_395 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,6,1]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_394 ([]++tail)
  · exact hi3_empty_374 ([1,6,1]++tail)

#print axioms hi3_empty_395

private theorem hi3_empty_396 (tail : List Nat) :
    PrefixPortCover ([11,1,6,1]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,6,1]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_275 ([]++tail)
  · exact hi3_empty_272 ([]++tail)

#print axioms hi3_empty_396

private theorem hi3_empty_397 (tail : List Nat) :
    PrefixPortCover ([5,11,1,6,1]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,6,1]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([1,6,1]++tail)
  · exact hi3_empty_396 ([]++tail)

#print axioms hi3_empty_397

private theorem hi3_empty_398 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,6,1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,6,1]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_397 ([]++tail)
  · exact hi3_empty_381 ([1,6,1]++tail)

#print axioms hi3_empty_398

private theorem hi3_empty_399 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,1,6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_395 ([]++tail)
  · exact hi3_empty_398 ([]++tail)

#print axioms hi3_empty_399

private theorem hi3_empty_400 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_304 ([]++tail)
  · exact hi3_empty_305 ([]++tail)

#print axioms hi3_empty_400

private theorem hi3_empty_401 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_307 ([]++tail)
  · exact hi3_empty_308 ([]++tail)

#print axioms hi3_empty_401

private theorem hi3_empty_402 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_400 ([]++tail)
  · exact hi3_empty_401 ([]++tail)

#print axioms hi3_empty_402

private theorem hi3_empty_403 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_101 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_297 ([]++tail)
  · exact hi3_empty_298 ([]++tail)

#print axioms hi3_empty_403

private theorem hi3_empty_404 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_300 ([]++tail)
  · exact hi3_empty_301 ([]++tail)

#print axioms hi3_empty_404

private theorem hi3_empty_405 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_403 ([]++tail)
  · exact hi3_empty_404 ([]++tail)

#print axioms hi3_empty_405

private theorem hi3_empty_406 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_402 ([]++tail)
  · exact hi3_empty_405 ([]++tail)

#print axioms hi3_empty_406

private theorem hi3_empty_407 (tail : List Nat) :
    PrefixPortCover ([11,5,11,11,4]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,11,4]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_406 ([]++tail)

#print axioms hi3_empty_407

private theorem hi3_empty_408 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,11,4]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,11,4]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([5,11,11,4]++tail)
  · exact hi3_empty_407 ([]++tail)

#print axioms hi3_empty_408

private theorem hi3_empty_409 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,11,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,11,4]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_408 ([]++tail)
  · exact hi3_empty_374 ([5,11,11,4]++tail)

#print axioms hi3_empty_409

private theorem hi3_empty_410 (tail : List Nat) :
    PrefixPortCover ([11,5,11,11,4]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,11,4]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_311 ([]++tail)
  · exact hi3_empty_294 ([]++tail)

#print axioms hi3_empty_410

private theorem hi3_empty_411 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,11,4]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,11,4]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([5,11,11,4]++tail)
  · exact hi3_empty_410 ([]++tail)

#print axioms hi3_empty_411

private theorem hi3_empty_412 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,11,4]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,11,4]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_411 ([]++tail)
  · exact hi3_empty_381 ([5,11,11,4]++tail)

#print axioms hi3_empty_412

private theorem hi3_empty_413 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,5,11,11,4]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_409 ([]++tail)
  · exact hi3_empty_412 ([]++tail)

#print axioms hi3_empty_413

private theorem hi3_empty_414 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 1 0
    [] (fun _ => False) hi3_step_228 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_414

private theorem hi3_empty_415 (tail : List Nat) :
    PrefixPortCover ([15,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([18]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_414 ([]++tail)
  · exact hi3_empty_327 ([]++tail)

#print axioms hi3_empty_415

private theorem hi3_empty_416 (tail : List Nat) :
    PrefixPortCover ([11,15,18]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,18]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([18]++tail)
  · exact hi3_empty_415 ([]++tail)

#print axioms hi3_empty_416

private theorem hi3_empty_417 (tail : List Nat) :
    PrefixPortCover ([11,15]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_230 ([]++tail)
  · exact hi3_empty_231 ([]++tail)

#print axioms hi3_empty_417

private theorem hi3_empty_418 (tail : List Nat) :
    PrefixPortCover ([5,11,15,18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,18]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_416 ([]++tail)
  · exact hi3_empty_417 ([18]++tail)

#print axioms hi3_empty_418

private theorem hi3_empty_419 (tail : List Nat) :
    PrefixPortCover ([11,5,11,15,18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,15,18]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_418 ([]++tail)

#print axioms hi3_empty_419

private theorem hi3_empty_420 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,15,18]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,15,18]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([5,11,15,18]++tail)
  · exact hi3_empty_419 ([]++tail)

#print axioms hi3_empty_420

private theorem hi3_empty_421 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,15,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,15,18]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_420 ([]++tail)
  · exact hi3_empty_374 ([5,11,15,18]++tail)

#print axioms hi3_empty_421

private theorem hi3_empty_422 (tail : List Nat) :
    PrefixPortCover ([11,5,11,15,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,15,18]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_333 ([]++tail)
  · exact hi3_empty_324 ([]++tail)

#print axioms hi3_empty_422

private theorem hi3_empty_423 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,15,18]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,15,18]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([5,11,15,18]++tail)
  · exact hi3_empty_422 ([]++tail)

#print axioms hi3_empty_423

private theorem hi3_empty_424 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,15,18]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,15,18]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_423 ([]++tail)
  · exact hi3_empty_381 ([5,11,15,18]++tail)

#print axioms hi3_empty_424

private theorem hi3_empty_425 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,5,11,15,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_421 ([]++tail)
  · exact hi3_empty_424 ([]++tail)

#print axioms hi3_empty_425

private theorem hi3_empty_426 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_229 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_426

private theorem hi3_empty_427 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_230 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_427

private theorem hi3_empty_428 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_426 ([]++tail)
  · exact hi3_empty_427 ([]++tail)

#print axioms hi3_empty_428

private theorem hi3_empty_429 (tail : List Nat) :
    PrefixPortCover ([11,5,16]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,16]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_428 ([]++tail)

#print axioms hi3_empty_429

private theorem hi3_empty_430 (tail : List Nat) :
    PrefixPortCover ([5,11,5,16]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,16]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([5,16]++tail)
  · exact hi3_empty_429 ([]++tail)

#print axioms hi3_empty_430

private theorem hi3_empty_431 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,16]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,16]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_430 ([]++tail)
  · exact hi3_empty_374 ([5,16]++tail)

#print axioms hi3_empty_431

private theorem hi3_empty_432 (tail : List Nat) :
    PrefixPortCover ([11,5,16]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,16]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_345 ([]++tail)
  · exact hi3_empty_340 ([]++tail)

#print axioms hi3_empty_432

private theorem hi3_empty_433 (tail : List Nat) :
    PrefixPortCover ([5,11,5,16]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,16]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([5,16]++tail)
  · exact hi3_empty_432 ([]++tail)

#print axioms hi3_empty_433

private theorem hi3_empty_434 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,16]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,16]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_433 ([]++tail)
  · exact hi3_empty_381 ([5,16]++tail)

#print axioms hi3_empty_434

private theorem hi3_empty_435 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,5,16]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_431 ([]++tail)
  · exact hi3_empty_434 ([]++tail)

#print axioms hi3_empty_435

private theorem hi3_empty_436 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 0 0
    [] (fun _ => False) hi3_step_231 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_436

private theorem hi3_empty_437 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 1 1
    [] (fun _ => False) hi3_step_232 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_437

private theorem hi3_empty_438 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 0 1 0 5
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_206 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_436 ([]++tail)
  · exact hi3_empty_437 ([]++tail)

#print axioms hi3_empty_438

private theorem hi3_empty_439 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_438 ([]++tail)
  · exact hi3_empty_360 ([15]++tail)

#print axioms hi3_empty_439

private theorem hi3_empty_440 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 0
    [] (fun _ => False) hi3_step_233 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_440

private theorem hi3_empty_441 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 1 0
    [] (fun _ => False) hi3_step_234 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_441

private theorem hi3_empty_442 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 1 0 1 5
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_211 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_440 ([]++tail)
  · exact hi3_empty_441 ([]++tail)

#print axioms hi3_empty_442

private theorem hi3_empty_443 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([15]++tail)
  · exact hi3_empty_442 ([]++tail)

#print axioms hi3_empty_443

private theorem hi3_empty_444 (tail : List Nat) :
    PrefixPortCover ([1,6,5,15]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,15]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_439 ([]++tail)
  · exact hi3_empty_443 ([]++tail)

#print axioms hi3_empty_444

private theorem hi3_empty_445 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_235 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_445

private theorem hi3_empty_446 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_236 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_446

private theorem hi3_empty_447 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_445 ([]++tail)
  · exact hi3_empty_446 ([]++tail)

#print axioms hi3_empty_447

private theorem hi3_empty_448 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 0 0
    [] (fun _ => False) hi3_step_237 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_448

private theorem hi3_empty_449 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 1 1
    [] (fun _ => False) hi3_step_238 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_449

private theorem hi3_empty_450 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 0 0 1 5
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_218 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_448 ([]++tail)
  · exact hi3_empty_449 ([]++tail)

#print axioms hi3_empty_450

private theorem hi3_empty_451 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_447 ([]++tail)
  · exact hi3_empty_450 ([]++tail)

#print axioms hi3_empty_451

private theorem hi3_empty_452 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_239 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_452

private theorem hi3_empty_453 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_240 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_453

private theorem hi3_empty_454 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_452 ([]++tail)
  · exact hi3_empty_453 ([]++tail)

#print axioms hi3_empty_454

private theorem hi3_empty_455 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 0
    [] (fun _ => False) hi3_step_241 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_455

private theorem hi3_empty_456 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 1 1
    [] (fun _ => False) hi3_step_242 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_456

private theorem hi3_empty_457 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 1 1 1 4
    [(14,1,0),(14,1,1)] (fun _ => False) hi3_step_224 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_455 ([]++tail)
  · exact hi3_empty_456 ([]++tail)

#print axioms hi3_empty_457

private theorem hi3_empty_458 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_454 ([]++tail)
  · exact hi3_empty_457 ([]++tail)

#print axioms hi3_empty_458

private theorem hi3_empty_459 (tail : List Nat) :
    PrefixPortCover ([1,6,5,15]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,15]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_451 ([]++tail)
  · exact hi3_empty_458 ([]++tail)

#print axioms hi3_empty_459

private theorem hi3_empty_460 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 5
    [] (fun _ => False) hi3_step_243 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_460

private theorem hi3_empty_461 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 6
    [] (fun _ => False) hi3_step_244 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_461

private theorem hi3_empty_462 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 0 6
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_245 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_460 ([]++tail)
  · exact hi3_empty_461 ([]++tail)

#print axioms hi3_empty_462

private theorem hi3_empty_463 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 0 4
    [] (fun _ => False) hi3_step_246 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_463

private theorem hi3_empty_464 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 5
    [] (fun _ => False) hi3_step_247 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_464

private theorem hi3_empty_465 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 1 7
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_248 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_463 ([]++tail)
  · exact hi3_empty_464 ([]++tail)

#print axioms hi3_empty_465

private theorem hi3_empty_466 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_462 ([]++tail)
  · exact hi3_empty_465 ([]++tail)

#print axioms hi3_empty_466

private theorem hi3_empty_467 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_250 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_467

private theorem hi3_empty_468 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 6
    [] (fun _ => False) hi3_step_251 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_468

private theorem hi3_empty_469 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_467 ([]++tail)
  · exact hi3_empty_468 ([]++tail)

#print axioms hi3_empty_469

private theorem hi3_empty_470 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 0 4
    [] (fun _ => False) hi3_step_252 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_470

private theorem hi3_empty_471 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 5
    [] (fun _ => False) hi3_step_253 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_471

private theorem hi3_empty_472 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_470 ([]++tail)
  · exact hi3_empty_471 ([]++tail)

#print axioms hi3_empty_472

private theorem hi3_empty_473 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_469 ([]++tail)
  · exact hi3_empty_472 ([]++tail)

#print axioms hi3_empty_473

private theorem hi3_empty_474 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_466 ([]++tail)
  · exact hi3_empty_473 ([]++tail)

#print axioms hi3_empty_474

private theorem hi3_empty_475 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_256 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_475

private theorem hi3_empty_476 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_257 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_476

private theorem hi3_empty_477 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_258 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_475 ([]++tail)
  · exact hi3_empty_476 ([]++tail)

#print axioms hi3_empty_477

private theorem hi3_empty_478 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 0 4
    [] (fun _ => False) hi3_step_259 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_478

private theorem hi3_empty_479 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 5
    [] (fun _ => False) hi3_step_260 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_479

private theorem hi3_empty_480 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_261 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_478 ([]++tail)
  · exact hi3_empty_479 ([]++tail)

#print axioms hi3_empty_480

private theorem hi3_empty_481 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_477 ([]++tail)
  · exact hi3_empty_480 ([]++tail)

#print axioms hi3_empty_481

private theorem hi3_empty_482 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_482

private theorem hi3_empty_483 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_483

private theorem hi3_empty_484 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_482 ([]++tail)
  · exact hi3_empty_483 ([]++tail)

#print axioms hi3_empty_484

private theorem hi3_empty_485 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_481 ([]++tail)
  · exact hi3_empty_484 ([]++tail)

#print axioms hi3_empty_485

private theorem hi3_empty_486 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_474 ([]++tail)
  · exact hi3_empty_485 ([]++tail)

#print axioms hi3_empty_486

private theorem hi3_empty_487 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 6
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_265 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_467 ([]++tail)
  · exact hi3_empty_468 ([]++tail)

#print axioms hi3_empty_487

private theorem hi3_empty_488 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 1 7
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_266 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_470 ([]++tail)
  · exact hi3_empty_471 ([]++tail)

#print axioms hi3_empty_488

private theorem hi3_empty_489 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_487 ([]++tail)
  · exact hi3_empty_488 ([]++tail)

#print axioms hi3_empty_489

private theorem hi3_empty_490 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_268 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_460 ([]++tail)
  · exact hi3_empty_461 ([]++tail)

#print axioms hi3_empty_490

private theorem hi3_empty_491 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_269 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_463 ([]++tail)
  · exact hi3_empty_464 ([]++tail)

#print axioms hi3_empty_491

private theorem hi3_empty_492 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_490 ([]++tail)
  · exact hi3_empty_491 ([]++tail)

#print axioms hi3_empty_492

private theorem hi3_empty_493 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_489 ([]++tail)
  · exact hi3_empty_492 ([]++tail)

#print axioms hi3_empty_493

private theorem hi3_empty_494 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_272 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_494

private theorem hi3_empty_495 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_273 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_495

private theorem hi3_empty_496 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_494 ([]++tail)
  · exact hi3_empty_495 ([]++tail)

#print axioms hi3_empty_496

private theorem hi3_empty_497 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_475 ([]++tail)
  · exact hi3_empty_476 ([]++tail)

#print axioms hi3_empty_497

private theorem hi3_empty_498 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_478 ([]++tail)
  · exact hi3_empty_479 ([]++tail)

#print axioms hi3_empty_498

private theorem hi3_empty_499 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_497 ([]++tail)
  · exact hi3_empty_498 ([]++tail)

#print axioms hi3_empty_499

private theorem hi3_empty_500 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_496 ([]++tail)
  · exact hi3_empty_499 ([]++tail)

#print axioms hi3_empty_500

private theorem hi3_empty_501 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_493 ([]++tail)
  · exact hi3_empty_500 ([]++tail)

#print axioms hi3_empty_501

private theorem hi3_empty_502 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,1]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,1]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_486 ([]++tail)
  · exact hi3_empty_501 ([]++tail)

#print axioms hi3_empty_502

private theorem hi3_empty_503 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_166 ([]++tail)
  · exact hi3_empty_173 ([]++tail)

#print axioms hi3_empty_503

private theorem hi3_empty_504 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_147 ([]++tail)
  · exact hi3_empty_150 ([]++tail)

#print axioms hi3_empty_504

private theorem hi3_empty_505 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_154 ([]++tail)
  · exact hi3_empty_157 ([]++tail)

#print axioms hi3_empty_505

private theorem hi3_empty_506 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_504 ([]++tail)
  · exact hi3_empty_505 ([]++tail)

#print axioms hi3_empty_506

private theorem hi3_empty_507 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_503 ([]++tail)
  · exact hi3_empty_506 ([]++tail)

#print axioms hi3_empty_507

private theorem hi3_empty_508 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_167 ([]++tail)
  · exact hi3_empty_168 ([]++tail)

#print axioms hi3_empty_508

private theorem hi3_empty_509 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_170 ([]++tail)
  · exact hi3_empty_171 ([]++tail)

#print axioms hi3_empty_509

private theorem hi3_empty_510 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_508 ([]++tail)
  · exact hi3_empty_509 ([]++tail)

#print axioms hi3_empty_510

private theorem hi3_empty_511 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 0 4
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_164 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_160 ([]++tail)
  · exact hi3_empty_161 ([]++tail)

#print axioms hi3_empty_511

private theorem hi3_empty_512 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_163 ([]++tail)
  · exact hi3_empty_164 ([]++tail)

#print axioms hi3_empty_512

private theorem hi3_empty_513 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_511 ([]++tail)
  · exact hi3_empty_512 ([]++tail)

#print axioms hi3_empty_513

private theorem hi3_empty_514 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_510 ([]++tail)
  · exact hi3_empty_513 ([]++tail)

#print axioms hi3_empty_514

private theorem hi3_empty_515 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_172 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_152 ([]++tail)
  · exact hi3_empty_153 ([]++tail)

#print axioms hi3_empty_515

private theorem hi3_empty_516 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_155 ([]++tail)
  · exact hi3_empty_156 ([]++tail)

#print axioms hi3_empty_516

private theorem hi3_empty_517 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_515 ([]++tail)
  · exact hi3_empty_516 ([]++tail)

#print axioms hi3_empty_517

private theorem hi3_empty_518 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_145 ([]++tail)
  · exact hi3_empty_146 ([]++tail)

#print axioms hi3_empty_518

private theorem hi3_empty_519 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_148 ([]++tail)
  · exact hi3_empty_149 ([]++tail)

#print axioms hi3_empty_519

private theorem hi3_empty_520 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_518 ([]++tail)
  · exact hi3_empty_519 ([]++tail)

#print axioms hi3_empty_520

private theorem hi3_empty_521 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_517 ([]++tail)
  · exact hi3_empty_520 ([]++tail)

#print axioms hi3_empty_521

private theorem hi3_empty_522 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_514 ([]++tail)
  · exact hi3_empty_521 ([]++tail)

#print axioms hi3_empty_522

private theorem hi3_empty_523 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_507 ([]++tail)
  · exact hi3_empty_522 ([]++tail)

#print axioms hi3_empty_523

private theorem hi3_empty_524 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 0 0
    [] (fun _ => False) hi3_step_286 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_524

private theorem hi3_empty_525 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 1 1
    [] (fun _ => False) hi3_step_287 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_525

private theorem hi3_empty_526 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 0 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_288 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_524 ([]++tail)
  · exact hi3_empty_525 ([]++tail)

#print axioms hi3_empty_526

private theorem hi3_empty_527 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 1 6
    [] (fun _ => False) hi3_step_289 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_527

private theorem hi3_empty_528 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 0 0 6
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_245 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_526 ([]++tail)
  · exact hi3_empty_527 ([11]++tail)

#print axioms hi3_empty_528

private theorem hi3_empty_529 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 1 0 4
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_290 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_529

private theorem hi3_empty_530 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 1 0
    [] (fun _ => False) hi3_step_291 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_530

private theorem hi3_empty_531 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 1 1 0
    [] (fun _ => False) hi3_step_292 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_531

private theorem hi3_empty_532 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 1 1 5
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_293 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_530 ([]++tail)
  · exact hi3_empty_531 ([]++tail)

#print axioms hi3_empty_532

private theorem hi3_empty_533 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 0 1 7
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_248 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_529 ([]++tail)
  · exact hi3_empty_532 ([]++tail)

#print axioms hi3_empty_533

private theorem hi3_empty_534 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_528 ([]++tail)
  · exact hi3_empty_533 ([]++tail)

#print axioms hi3_empty_534

private theorem hi3_empty_535 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_294 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_535

private theorem hi3_empty_536 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 1 6
    [] (fun _ => False) hi3_step_295 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_536

private theorem hi3_empty_537 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_535 ([]++tail)
  · exact hi3_empty_536 ([]++tail)

#print axioms hi3_empty_537

private theorem hi3_empty_538 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 0 4
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_296 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_357 ([]++tail)
  · exact hi3_empty_358 ([]++tail)

#print axioms hi3_empty_538

private theorem hi3_empty_539 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 1 5
    [(14,0,1)] (fun _ => False) hi3_step_297 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_364 ([]++tail)

#print axioms hi3_empty_539

private theorem hi3_empty_540 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_538 ([]++tail)
  · exact hi3_empty_539 ([]++tail)

#print axioms hi3_empty_540

private theorem hi3_empty_541 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_537 ([11]++tail)
  · exact hi3_empty_540 ([]++tail)

#print axioms hi3_empty_541

private theorem hi3_empty_542 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_534 ([]++tail)
  · exact hi3_empty_541 ([]++tail)

#print axioms hi3_empty_542

private theorem hi3_empty_543 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 0 1 0 5
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_298 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_543

private theorem hi3_empty_544 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_299 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_544

private theorem hi3_empty_545 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_258 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_543 ([]++tail)
  · exact hi3_empty_544 ([11]++tail)

#print axioms hi3_empty_545

private theorem hi3_empty_546 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_300 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_524 ([]++tail)
  · exact hi3_empty_525 ([]++tail)

#print axioms hi3_empty_546

private theorem hi3_empty_547 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 0 1 5
    [(4,1,1)] (fun _ => False) hi3_step_301 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_530 ([]++tail)

#print axioms hi3_empty_547

private theorem hi3_empty_548 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_261 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_546 ([]++tail)
  · exact hi3_empty_547 ([]++tail)

#print axioms hi3_empty_548

private theorem hi3_empty_549 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_545 ([]++tail)
  · exact hi3_empty_548 ([]++tail)

#print axioms hi3_empty_549

private theorem hi3_empty_550 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_550

private theorem hi3_empty_551 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_551

private theorem hi3_empty_552 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_550 ([]++tail)
  · exact hi3_empty_551 ([]++tail)

#print axioms hi3_empty_552

private theorem hi3_empty_553 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_549 ([]++tail)
  · exact hi3_empty_552 ([]++tail)

#print axioms hi3_empty_553

private theorem hi3_empty_554 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_542 ([]++tail)
  · exact hi3_empty_553 ([]++tail)

#print axioms hi3_empty_554

private theorem hi3_empty_555 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 0 1 0 6
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_265 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_535 ([]++tail)
  · exact hi3_empty_536 ([]++tail)

#print axioms hi3_empty_555

private theorem hi3_empty_556 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 1 1 7
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_266 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_538 ([]++tail)
  · exact hi3_empty_539 ([]++tail)

#print axioms hi3_empty_556

private theorem hi3_empty_557 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_555 ([11]++tail)
  · exact hi3_empty_556 ([]++tail)

#print axioms hi3_empty_557

private theorem hi3_empty_558 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_268 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_526 ([]++tail)
  · exact hi3_empty_527 ([11]++tail)

#print axioms hi3_empty_558

private theorem hi3_empty_559 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_269 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_529 ([]++tail)
  · exact hi3_empty_532 ([]++tail)

#print axioms hi3_empty_559

private theorem hi3_empty_560 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_558 ([]++tail)
  · exact hi3_empty_559 ([]++tail)

#print axioms hi3_empty_560

private theorem hi3_empty_561 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_557 ([]++tail)
  · exact hi3_empty_560 ([]++tail)

#print axioms hi3_empty_561

private theorem hi3_empty_562 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_272 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_562

private theorem hi3_empty_563 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_273 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_563

private theorem hi3_empty_564 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_562 ([]++tail)
  · exact hi3_empty_563 ([]++tail)

#print axioms hi3_empty_564

private theorem hi3_empty_565 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_543 ([]++tail)
  · exact hi3_empty_544 ([11]++tail)

#print axioms hi3_empty_565

private theorem hi3_empty_566 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_546 ([]++tail)
  · exact hi3_empty_547 ([]++tail)

#print axioms hi3_empty_566

private theorem hi3_empty_567 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_565 ([]++tail)
  · exact hi3_empty_566 ([]++tail)

#print axioms hi3_empty_567

private theorem hi3_empty_568 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_564 ([]++tail)
  · exact hi3_empty_567 ([]++tail)

#print axioms hi3_empty_568

private theorem hi3_empty_569 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_561 ([]++tail)
  · exact hi3_empty_568 ([]++tail)

#print axioms hi3_empty_569

private theorem hi3_empty_570 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_554 ([]++tail)
  · exact hi3_empty_569 ([]++tail)

#print axioms hi3_empty_570

private theorem hi3_empty_571 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_198 ([]++tail)
  · exact hi3_empty_205 ([]++tail)

#print axioms hi3_empty_571

private theorem hi3_empty_572 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,14]++tail)
  · exact hi3_empty_182 ([]++tail)

#print axioms hi3_empty_572

private theorem hi3_empty_573 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,14]++tail)
  · exact hi3_empty_189 ([]++tail)

#print axioms hi3_empty_573

private theorem hi3_empty_574 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_572 ([]++tail)
  · exact hi3_empty_573 ([]++tail)

#print axioms hi3_empty_574

private theorem hi3_empty_575 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,14]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_571 ([]++tail)
  · exact hi3_empty_574 ([]++tail)

#print axioms hi3_empty_575

private theorem hi3_empty_576 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_199 ([]++tail)
  · exact hi3_empty_200 ([]++tail)

#print axioms hi3_empty_576

private theorem hi3_empty_577 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_202 ([]++tail)
  · exact hi3_empty_203 ([11,14]++tail)

#print axioms hi3_empty_577

private theorem hi3_empty_578 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_576 ([11,14]++tail)
  · exact hi3_empty_577 ([]++tail)

#print axioms hi3_empty_578

private theorem hi3_empty_579 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 1 0 0 4
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_164 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_192 ([]++tail)
  · exact hi3_empty_193 ([]++tail)

#print axioms hi3_empty_579

private theorem hi3_empty_580 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_195 ([]++tail)
  · exact hi3_empty_196 ([11,14]++tail)

#print axioms hi3_empty_580

private theorem hi3_empty_581 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_579 ([11,14]++tail)
  · exact hi3_empty_580 ([]++tail)

#print axioms hi3_empty_581

private theorem hi3_empty_582 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_578 ([]++tail)
  · exact hi3_empty_581 ([]++tail)

#print axioms hi3_empty_582

private theorem hi3_empty_583 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_172 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_184 ([]++tail)
  · exact hi3_empty_185 ([]++tail)

#print axioms hi3_empty_583

private theorem hi3_empty_584 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_187 ([]++tail)
  · exact hi3_empty_188 ([11,14]++tail)

#print axioms hi3_empty_584

private theorem hi3_empty_585 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_583 ([11,14]++tail)
  · exact hi3_empty_584 ([]++tail)

#print axioms hi3_empty_585

private theorem hi3_empty_586 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_177 ([]++tail)
  · exact hi3_empty_178 ([]++tail)

#print axioms hi3_empty_586

private theorem hi3_empty_587 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_180 ([]++tail)
  · exact hi3_empty_181 ([11,14]++tail)

#print axioms hi3_empty_587

private theorem hi3_empty_588 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_586 ([11,14]++tail)
  · exact hi3_empty_587 ([]++tail)

#print axioms hi3_empty_588

private theorem hi3_empty_589 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_585 ([]++tail)
  · exact hi3_empty_588 ([]++tail)

#print axioms hi3_empty_589

private theorem hi3_empty_590 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,14]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,14]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_582 ([]++tail)
  · exact hi3_empty_589 ([]++tail)

#print axioms hi3_empty_590

private theorem hi3_empty_591 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11,14]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_575 ([]++tail)
  · exact hi3_empty_590 ([]++tail)

#print axioms hi3_empty_591

private theorem hi3_empty_592 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_218 ([]++tail)
  · exact hi3_empty_221 ([]++tail)

#print axioms hi3_empty_592

private theorem hi3_empty_593 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,18]++tail)
  · exact hi3_empty_210 ([]++tail)

#print axioms hi3_empty_593

private theorem hi3_empty_594 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,18]++tail)
  · exact hi3_empty_213 ([]++tail)

#print axioms hi3_empty_594

private theorem hi3_empty_595 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_593 ([]++tail)
  · exact hi3_empty_594 ([]++tail)

#print axioms hi3_empty_595

private theorem hi3_empty_596 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_592 ([]++tail)
  · exact hi3_empty_595 ([]++tail)

#print axioms hi3_empty_596

private theorem hi3_empty_597 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_219 ([]++tail)
  · exact hi3_empty_203 ([11,18]++tail)

#print axioms hi3_empty_597

private theorem hi3_empty_598 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_576 ([11,18]++tail)
  · exact hi3_empty_597 ([]++tail)

#print axioms hi3_empty_598

private theorem hi3_empty_599 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_216 ([]++tail)
  · exact hi3_empty_196 ([11,18]++tail)

#print axioms hi3_empty_599

private theorem hi3_empty_600 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_579 ([11,18]++tail)
  · exact hi3_empty_599 ([]++tail)

#print axioms hi3_empty_600

private theorem hi3_empty_601 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_598 ([]++tail)
  · exact hi3_empty_600 ([]++tail)

#print axioms hi3_empty_601

private theorem hi3_empty_602 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_212 ([]++tail)
  · exact hi3_empty_188 ([11,18]++tail)

#print axioms hi3_empty_602

private theorem hi3_empty_603 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_583 ([11,18]++tail)
  · exact hi3_empty_602 ([]++tail)

#print axioms hi3_empty_603

private theorem hi3_empty_604 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_209 ([]++tail)
  · exact hi3_empty_181 ([11,18]++tail)

#print axioms hi3_empty_604

private theorem hi3_empty_605 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_586 ([11,18]++tail)
  · exact hi3_empty_604 ([]++tail)

#print axioms hi3_empty_605

private theorem hi3_empty_606 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_603 ([]++tail)
  · exact hi3_empty_605 ([]++tail)

#print axioms hi3_empty_606

private theorem hi3_empty_607 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,18]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,18]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_601 ([]++tail)
  · exact hi3_empty_606 ([]++tail)

#print axioms hi3_empty_607

private theorem hi3_empty_608 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_596 ([]++tail)
  · exact hi3_empty_607 ([]++tail)

#print axioms hi3_empty_608

private theorem hi3_empty_609 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 9
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_302 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_609

private theorem hi3_empty_610 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_303 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_43 ([]++tail)
  · exact hi3_empty_44 ([]++tail)

#print axioms hi3_empty_610

private theorem hi3_empty_611 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_609 ([]++tail)
  · exact hi3_empty_610 ([]++tail)

#print axioms hi3_empty_611

private theorem hi3_empty_612 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 8
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_305 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_612

private theorem hi3_empty_613 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 0 0 9
    [] (fun _ => False) hi3_step_306 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_613

private theorem hi3_empty_614 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([4]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_613 ([]++tail)

#print axioms hi3_empty_614

private theorem hi3_empty_615 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 0 1 1 1 9
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_307 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_614 ([]++tail)
  · exact hi3_empty_58 ([4]++tail)

#print axioms hi3_empty_615

private theorem hi3_empty_616 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_612 ([4]++tail)
  · exact hi3_empty_615 ([]++tail)

#print axioms hi3_empty_616

private theorem hi3_empty_617 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_611 ([4]++tail)
  · exact hi3_empty_616 ([]++tail)

#print axioms hi3_empty_617

private theorem hi3_empty_618 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_309 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_618

private theorem hi3_empty_619 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 0 8
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_310 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_30 ([]++tail)
  · exact hi3_empty_31 ([]++tail)

#print axioms hi3_empty_619

private theorem hi3_empty_620 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 0 9
    [] (fun _ => False) hi3_step_311 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_620

private theorem hi3_empty_621 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([4]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_620 ([]++tail)
  · exact hi3_empty_613 ([]++tail)

#print axioms hi3_empty_621

private theorem hi3_empty_622 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 1 1 1 1 9
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_312 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_621 ([]++tail)
  · exact hi3_empty_40 ([4]++tail)

#print axioms hi3_empty_622

private theorem hi3_empty_623 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_619 ([4]++tail)
  · exact hi3_empty_622 ([]++tail)

#print axioms hi3_empty_623

private theorem hi3_empty_624 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_618 ([11,1,4]++tail)
  · exact hi3_empty_623 ([]++tail)

#print axioms hi3_empty_624

private theorem hi3_empty_625 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_617 ([]++tail)
  · exact hi3_empty_624 ([]++tail)

#print axioms hi3_empty_625

private theorem hi3_empty_626 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 9
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_314 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_626

private theorem hi3_empty_627 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 0 0 0 0 6
    [(4,1,0)] (fun _ => False) hi3_step_315 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_626 ([]++tail)

#print axioms hi3_empty_627

private theorem hi3_empty_628 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 0 8
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_316 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_628

private theorem hi3_empty_629 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 1 0 9
    [] (fun _ => False) hi3_step_317 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_629

private theorem hi3_empty_630 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 1 0 9
    [] (fun _ => False) hi3_step_318 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_630

private theorem hi3_empty_631 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([4]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_629 ([]++tail)
  · exact hi3_empty_630 ([]++tail)

#print axioms hi3_empty_631

private theorem hi3_empty_632 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 0 1 0 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 0 1 0 1 9
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_319 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_631 ([]++tail)
  · exact hi3_empty_12 ([4]++tail)

#print axioms hi3_empty_632

private theorem hi3_empty_633 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 0 0 0 1 7
    [(9,0,0),(9,0,1)] (fun _ => False) hi3_step_320 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_628 ([4]++tail)
  · exact hi3_empty_632 ([]++tail)

#print axioms hi3_empty_633

private theorem hi3_empty_634 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_627 ([4]++tail)
  · exact hi3_empty_633 ([]++tail)

#print axioms hi3_empty_634

private theorem hi3_empty_635 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_321 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_635

private theorem hi3_empty_636 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_322 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_636

private theorem hi3_empty_637 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_635 ([]++tail)
  · exact hi3_empty_636 ([]++tail)

#print axioms hi3_empty_637

private theorem hi3_empty_638 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_634 ([]++tail)
  · exact hi3_empty_637 ([11,1,4]++tail)

#print axioms hi3_empty_638

private theorem hi3_empty_639 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11,1,4]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11,1,4]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_625 ([]++tail)
  · exact hi3_empty_638 ([]++tail)

#print axioms hi3_empty_639

private theorem hi3_empty_640 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 1 0 1 0 6
    [(14,0,0)] (fun _ => False) hi3_step_323 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_610 ([]++tail)

#print axioms hi3_empty_640

private theorem hi3_empty_641 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 0 1 1 7
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_324 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_619 ([4]++tail)
  · exact hi3_empty_622 ([]++tail)

#print axioms hi3_empty_641

private theorem hi3_empty_642 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_640 ([4]++tail)
  · exact hi3_empty_641 ([]++tail)

#print axioms hi3_empty_642

private theorem hi3_empty_643 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_325 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_643

private theorem hi3_empty_644 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 1 0 1 6
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_326 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_612 ([4]++tail)
  · exact hi3_empty_615 ([]++tail)

#print axioms hi3_empty_644

private theorem hi3_empty_645 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_643 ([11,1,4]++tail)
  · exact hi3_empty_644 ([]++tail)

#print axioms hi3_empty_645

private theorem hi3_empty_646 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_642 ([]++tail)
  · exact hi3_empty_645 ([]++tail)

#print axioms hi3_empty_646

private theorem hi3_empty_647 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_327 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_30 ([]++tail)
  · exact hi3_empty_31 ([]++tail)

#print axioms hi3_empty_647

private theorem hi3_empty_648 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 0 0 1 0 6
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_328 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_626 ([]++tail)
  · exact hi3_empty_647 ([]++tail)

#print axioms hi3_empty_648

private theorem hi3_empty_649 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_329 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_649

private theorem hi3_empty_650 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_648 ([]++tail)
  · exact hi3_empty_649 ([11,1]++tail)

#print axioms hi3_empty_650

private theorem hi3_empty_651 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_330 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_651

private theorem hi3_empty_652 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 0 1 0 1 6
    [(9,0,0),(9,0,1)] (fun _ => False) hi3_step_331 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_628 ([4]++tail)
  · exact hi3_empty_632 ([]++tail)

#print axioms hi3_empty_652

private theorem hi3_empty_653 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_651 ([11,1,4]++tail)
  · exact hi3_empty_652 ([]++tail)

#print axioms hi3_empty_653

private theorem hi3_empty_654 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_650 ([4]++tail)
  · exact hi3_empty_653 ([]++tail)

#print axioms hi3_empty_654

private theorem hi3_empty_655 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11,1,4]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11,1,4]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_646 ([]++tail)
  · exact hi3_empty_654 ([]++tail)

#print axioms hi3_empty_655

private theorem hi3_empty_656 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,15,11,1,4]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,15,11,1,4]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_639 ([]++tail)
  · exact hi3_empty_655 ([]++tail)

#print axioms hi3_empty_656

private theorem hi3_empty_657 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_237 ([]++tail)
  · exact hi3_empty_240 ([11]++tail)

#print axioms hi3_empty_657

private theorem hi3_empty_658 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([11]++tail)
  · exact hi3_empty_228 ([]++tail)

#print axioms hi3_empty_658

private theorem hi3_empty_659 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_230 ([]++tail)
  · exact hi3_empty_231 ([]++tail)

#print axioms hi3_empty_659

private theorem hi3_empty_660 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_658 ([]++tail)
  · exact hi3_empty_659 ([11]++tail)

#print axioms hi3_empty_660

private theorem hi3_empty_661 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_657 ([]++tail)
  · exact hi3_empty_660 ([]++tail)

#print axioms hi3_empty_661

private theorem hi3_empty_662 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_332 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_662

private theorem hi3_empty_663 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 0 0 1 1 6
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_188 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_235 ([]++tail)
  · exact hi3_empty_662 ([]++tail)

#print axioms hi3_empty_663

private theorem hi3_empty_664 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_316 ([11]++tail)
  · exact hi3_empty_663 ([]++tail)

#print axioms hi3_empty_664

private theorem hi3_empty_665 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_321 ([]++tail)
  · exact hi3_empty_322 ([]++tail)

#print axioms hi3_empty_665

private theorem hi3_empty_666 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_664 ([]++tail)
  · exact hi3_empty_665 ([11]++tail)

#print axioms hi3_empty_666

private theorem hi3_empty_667 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_227 ([]++tail)

#print axioms hi3_empty_667

private theorem hi3_empty_668 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([11]++tail)
  · exact hi3_empty_667 ([]++tail)

#print axioms hi3_empty_668

private theorem hi3_empty_669 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_330 ([]++tail)
  · exact hi3_empty_331 ([]++tail)

#print axioms hi3_empty_669

private theorem hi3_empty_670 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_668 ([]++tail)
  · exact hi3_empty_669 ([11]++tail)

#print axioms hi3_empty_670

private theorem hi3_empty_671 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_666 ([]++tail)
  · exact hi3_empty_670 ([]++tail)

#print axioms hi3_empty_671

private theorem hi3_empty_672 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,15,11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,15,11]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_661 ([]++tail)
  · exact hi3_empty_671 ([]++tail)

#print axioms hi3_empty_672

private theorem hi3_empty_673 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 0 4
    [] (fun _ => False) hi3_step_333 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_673

private theorem hi3_empty_674 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 5
    [] (fun _ => False) hi3_step_334 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_674

private theorem hi3_empty_675 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_673 ([]++tail)
  · exact hi3_empty_674 ([]++tail)

#print axioms hi3_empty_675

private theorem hi3_empty_676 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 3
    [] (fun _ => False) hi3_step_335 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_676

private theorem hi3_empty_677 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 4
    [] (fun _ => False) hi3_step_336 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_677

private theorem hi3_empty_678 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_676 ([]++tail)
  · exact hi3_empty_677 ([]++tail)

#print axioms hi3_empty_678

private theorem hi3_empty_679 (tail : List Nat) :
    PrefixPortCover ([11,10,15]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_675 ([]++tail)
  · exact hi3_empty_678 ([]++tail)

#print axioms hi3_empty_679

private theorem hi3_empty_680 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 0 4
    [] (fun _ => False) hi3_step_337 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_680

private theorem hi3_empty_681 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 1 5
    [] (fun _ => False) hi3_step_338 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_681

private theorem hi3_empty_682 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_680 ([]++tail)
  · exact hi3_empty_681 ([]++tail)

#print axioms hi3_empty_682

private theorem hi3_empty_683 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 3
    [] (fun _ => False) hi3_step_339 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_683

private theorem hi3_empty_684 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 1 4
    [] (fun _ => False) hi3_step_340 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_684

private theorem hi3_empty_685 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_683 ([]++tail)
  · exact hi3_empty_684 ([]++tail)

#print axioms hi3_empty_685

private theorem hi3_empty_686 (tail : List Nat) :
    PrefixPortCover ([11,10,15]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_682 ([]++tail)
  · exact hi3_empty_685 ([]++tail)

#print axioms hi3_empty_686

private theorem hi3_empty_687 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_679 ([]++tail)
  · exact hi3_empty_686 ([]++tail)

#print axioms hi3_empty_687

private theorem hi3_empty_688 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,14]++tail)
  · exact hi3_empty_260 ([]++tail)

#print axioms hi3_empty_688

private theorem hi3_empty_689 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,14]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_688 ([]++tail)
  · exact hi3_empty_232 ([1,1,11,14]++tail)

#print axioms hi3_empty_689

private theorem hi3_empty_690 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,14]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,14]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_369 ([]++tail)

#print axioms hi3_empty_690

private theorem hi3_empty_691 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,14]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,14]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([1,1,11,14]++tail)
  · exact hi3_empty_690 ([]++tail)

#print axioms hi3_empty_691

private theorem hi3_empty_692 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_238 ([]++tail)
  · exact hi3_empty_239 ([]++tail)

#print axioms hi3_empty_692

private theorem hi3_empty_693 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,14]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,14]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_691 ([]++tail)
  · exact hi3_empty_692 ([1,1,11,14]++tail)

#print axioms hi3_empty_693

private theorem hi3_empty_694 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,1,1,11,14]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_689 ([]++tail)
  · exact hi3_empty_693 ([]++tail)

#print axioms hi3_empty_694

private theorem hi3_empty_695 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,18]++tail)
  · exact hi3_empty_268 ([]++tail)

#print axioms hi3_empty_695

private theorem hi3_empty_696 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_695 ([]++tail)
  · exact hi3_empty_232 ([1,1,11,18]++tail)

#print axioms hi3_empty_696

private theorem hi3_empty_697 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,18]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_384 ([]++tail)

#print axioms hi3_empty_697

private theorem hi3_empty_698 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,18]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,18]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([1,1,11,18]++tail)
  · exact hi3_empty_697 ([]++tail)

#print axioms hi3_empty_698

private theorem hi3_empty_699 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,18]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,18]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_698 ([]++tail)
  · exact hi3_empty_692 ([1,1,11,18]++tail)

#print axioms hi3_empty_699

private theorem hi3_empty_700 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,1,1,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_696 ([]++tail)
  · exact hi3_empty_699 ([]++tail)

#print axioms hi3_empty_700

private theorem hi3_empty_701 (tail : List Nat) :
    PrefixPortCover ([10,15,1,6,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,6,1]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,6,1]++tail)
  · exact hi3_empty_276 ([]++tail)

#print axioms hi3_empty_701

private theorem hi3_empty_702 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,6,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,6,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_701 ([]++tail)
  · exact hi3_empty_232 ([1,6,1]++tail)

#print axioms hi3_empty_702

private theorem hi3_empty_703 (tail : List Nat) :
    PrefixPortCover ([15,1,6,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,6,1]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_392 ([]++tail)

#print axioms hi3_empty_703

private theorem hi3_empty_704 (tail : List Nat) :
    PrefixPortCover ([10,15,1,6,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,6,1]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([1,6,1]++tail)
  · exact hi3_empty_703 ([]++tail)

#print axioms hi3_empty_704

private theorem hi3_empty_705 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,6,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,6,1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_704 ([]++tail)
  · exact hi3_empty_692 ([1,6,1]++tail)

#print axioms hi3_empty_705

private theorem hi3_empty_706 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,1,6,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_702 ([]++tail)
  · exact hi3_empty_705 ([]++tail)

#print axioms hi3_empty_706

private theorem hi3_empty_707 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,11,4]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,11,4]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,11,4]++tail)
  · exact hi3_empty_312 ([]++tail)

#print axioms hi3_empty_707

private theorem hi3_empty_708 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,11,4]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,11,4]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_707 ([]++tail)
  · exact hi3_empty_232 ([5,11,11,4]++tail)

#print axioms hi3_empty_708

private theorem hi3_empty_709 (tail : List Nat) :
    PrefixPortCover ([15,5,11,11,4]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,11,4]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_406 ([]++tail)

#print axioms hi3_empty_709

private theorem hi3_empty_710 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,11,4]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,11,4]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([5,11,11,4]++tail)
  · exact hi3_empty_709 ([]++tail)

#print axioms hi3_empty_710

private theorem hi3_empty_711 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,11,4]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,11,4]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_710 ([]++tail)
  · exact hi3_empty_692 ([5,11,11,4]++tail)

#print axioms hi3_empty_711

private theorem hi3_empty_712 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,5,11,11,4]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_708 ([]++tail)
  · exact hi3_empty_711 ([]++tail)

#print axioms hi3_empty_712

private theorem hi3_empty_713 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,15,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,15,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,15,18]++tail)
  · exact hi3_empty_334 ([]++tail)

#print axioms hi3_empty_713

private theorem hi3_empty_714 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,15,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,15,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_713 ([]++tail)
  · exact hi3_empty_232 ([5,11,15,18]++tail)

#print axioms hi3_empty_714

private theorem hi3_empty_715 (tail : List Nat) :
    PrefixPortCover ([15,5,11,15,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,15,18]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_418 ([]++tail)

#print axioms hi3_empty_715

private theorem hi3_empty_716 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,15,18]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,15,18]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([5,11,15,18]++tail)
  · exact hi3_empty_715 ([]++tail)

#print axioms hi3_empty_716

private theorem hi3_empty_717 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,15,18]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,15,18]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_716 ([]++tail)
  · exact hi3_empty_692 ([5,11,15,18]++tail)

#print axioms hi3_empty_717

private theorem hi3_empty_718 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,5,11,15,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_714 ([]++tail)
  · exact hi3_empty_717 ([]++tail)

#print axioms hi3_empty_718

private theorem hi3_empty_719 (tail : List Nat) :
    PrefixPortCover ([10,15,5,16]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,16]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,16]++tail)
  · exact hi3_empty_346 ([]++tail)

#print axioms hi3_empty_719

private theorem hi3_empty_720 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,16]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_719 ([]++tail)
  · exact hi3_empty_232 ([5,16]++tail)

#print axioms hi3_empty_720

private theorem hi3_empty_721 (tail : List Nat) :
    PrefixPortCover ([15,5,16]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,16]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_428 ([]++tail)

#print axioms hi3_empty_721

private theorem hi3_empty_722 (tail : List Nat) :
    PrefixPortCover ([10,15,5,16]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,16]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([5,16]++tail)
  · exact hi3_empty_721 ([]++tail)

#print axioms hi3_empty_722

private theorem hi3_empty_723 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,16]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,16]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_722 ([]++tail)
  · exact hi3_empty_692 ([5,16]++tail)

#print axioms hi3_empty_723

private theorem hi3_empty_724 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,5,16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_720 ([]++tail)
  · exact hi3_empty_723 ([]++tail)

#print axioms hi3_empty_724

private theorem hi3_empty_725 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 0 0 0 9
    [] (fun _ => False) hi3_step_341 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_725

private theorem hi3_empty_726 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 0 9
    [] (fun _ => False) hi3_step_342 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_726

private theorem hi3_empty_727 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_725 ([]++tail)
  · exact hi3_empty_726 ([]++tail)

#print axioms hi3_empty_727

private theorem hi3_empty_728 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 1 1 0 8
    [] (fun _ => False) hi3_step_343 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_728

private theorem hi3_empty_729 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 1 1 1 9
    [] (fun _ => False) hi3_step_344 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_729

private theorem hi3_empty_730 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_728 ([]++tail)
  · exact hi3_empty_729 ([]++tail)

#print axioms hi3_empty_730

private theorem hi3_empty_731 (tail : List Nat) :
    PrefixPortCover ([11,15,0]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_727 ([]++tail)
  · exact hi3_empty_730 ([]++tail)

#print axioms hi3_empty_731

private theorem hi3_empty_732 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 1 1 0 8
    [] (fun _ => False) hi3_step_345 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_732

private theorem hi3_empty_733 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 1 1 1 9
    [] (fun _ => False) hi3_step_346 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_733

private theorem hi3_empty_734 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_732 ([]++tail)
  · exact hi3_empty_733 ([]++tail)

#print axioms hi3_empty_734

private theorem hi3_empty_735 (tail : List Nat) :
    PrefixPortCover ([11,15,0]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_618 ([0]++tail)
  · exact hi3_empty_734 ([]++tail)

#print axioms hi3_empty_735

private theorem hi3_empty_736 (tail : List Nat) :
    PrefixPortCover ([5,11,15,0]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,0]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_731 ([]++tail)
  · exact hi3_empty_735 ([]++tail)

#print axioms hi3_empty_736

private theorem hi3_empty_737 (tail : List Nat) :
    PrefixPortCover ([0,11]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([11]++tail) [] 1 0 0 1 0
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_347 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_372 ([]++tail)
  · exact hi3_empty_373 ([]++tail)

#print axioms hi3_empty_737

private theorem hi3_empty_738 (tail : List Nat) :
    PrefixPortCover ([15,0,11]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0,11]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_737 ([]++tail)

#print axioms hi3_empty_738

private theorem hi3_empty_739 (tail : List Nat) :
    PrefixPortCover ([11,15,0,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([0,11]++tail)
  · exact hi3_empty_738 ([]++tail)

#print axioms hi3_empty_739

private theorem hi3_empty_740 (tail : List Nat) :
    PrefixPortCover ([5,11,15,0,11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,0,11]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_739 ([]++tail)
  · exact hi3_empty_332 ([0,11]++tail)

#print axioms hi3_empty_740

private theorem hi3_empty_741 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 0 0
    [] (fun _ => False) hi3_step_348 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_741

private theorem hi3_empty_742 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 1 1
    [] (fun _ => False) hi3_step_349 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_742

private theorem hi3_empty_743 (tail : List Nat) :
    PrefixPortCover ([0,16]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([16]++tail) [] 1 0 0 1 0
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_347 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_741 ([]++tail)
  · exact hi3_empty_742 ([]++tail)

#print axioms hi3_empty_743

private theorem hi3_empty_744 (tail : List Nat) :
    PrefixPortCover ([15,0,16]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0,16]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_743 ([]++tail)

#print axioms hi3_empty_744

private theorem hi3_empty_745 (tail : List Nat) :
    PrefixPortCover ([11,15,0,16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0,16]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([0,16]++tail)
  · exact hi3_empty_744 ([]++tail)

#print axioms hi3_empty_745

private theorem hi3_empty_746 (tail : List Nat) :
    PrefixPortCover ([5,11,15,0,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,0,16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_745 ([]++tail)
  · exact hi3_empty_332 ([0,16]++tail)

#print axioms hi3_empty_746

private theorem hi3_empty_747 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 0 9
    [] (fun _ => False) hi3_step_350 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_747

private theorem hi3_empty_748 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 9
    [] (fun _ => False) hi3_step_351 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_748

private theorem hi3_empty_749 (tail : List Nat) :
    PrefixPortCover ([15,5]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_747 ([]++tail)
  · exact hi3_empty_748 ([]++tail)

#print axioms hi3_empty_749

private theorem hi3_empty_750 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 1 0 8
    [] (fun _ => False) hi3_step_352 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_750

private theorem hi3_empty_751 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 1 1 9
    [] (fun _ => False) hi3_step_353 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_751

private theorem hi3_empty_752 (tail : List Nat) :
    PrefixPortCover ([15,5]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_750 ([]++tail)
  · exact hi3_empty_751 ([]++tail)

#print axioms hi3_empty_752

private theorem hi3_empty_753 (tail : List Nat) :
    PrefixPortCover ([11,15,5]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_749 ([]++tail)
  · exact hi3_empty_752 ([]++tail)

#print axioms hi3_empty_753

private theorem hi3_empty_754 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 1 0 8
    [] (fun _ => False) hi3_step_354 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_754

private theorem hi3_empty_755 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 1 1 9
    [] (fun _ => False) hi3_step_355 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_755

private theorem hi3_empty_756 (tail : List Nat) :
    PrefixPortCover ([15,5]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_754 ([]++tail)
  · exact hi3_empty_755 ([]++tail)

#print axioms hi3_empty_756

private theorem hi3_empty_757 (tail : List Nat) :
    PrefixPortCover ([11,15,5]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_618 ([5]++tail)
  · exact hi3_empty_756 ([]++tail)

#print axioms hi3_empty_757

private theorem hi3_empty_758 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_753 ([]++tail)
  · exact hi3_empty_757 ([]++tail)

#print axioms hi3_empty_758

private theorem hi3_empty_759 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_148 ([]++tail)
  · exact hi3_empty_149 ([]++tail)

#print axioms hi3_empty_759

private theorem hi3_empty_760 (tail : List Nat) :
    PrefixPortCover ([15,5,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_759 ([]++tail)

#print axioms hi3_empty_760

private theorem hi3_empty_761 (tail : List Nat) :
    PrefixPortCover ([11,15,5,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,1]++tail)
  · exact hi3_empty_760 ([]++tail)

#print axioms hi3_empty_761

private theorem hi3_empty_762 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_761 ([]++tail)
  · exact hi3_empty_332 ([5,1]++tail)

#print axioms hi3_empty_762

private theorem hi3_empty_763 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_356 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_763

private theorem hi3_empty_764 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_357 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_764

private theorem hi3_empty_765 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_358 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_765

private theorem hi3_empty_766 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 0 1 1 2
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_359 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_764 ([]++tail)
  · exact hi3_empty_765 ([]++tail)

#print axioms hi3_empty_766

private theorem hi3_empty_767 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_763 ([14]++tail)
  · exact hi3_empty_766 ([]++tail)

#print axioms hi3_empty_767

private theorem hi3_empty_768 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 0 0
    [] (fun _ => False) hi3_step_360 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_768

private theorem hi3_empty_769 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 1 1
    [] (fun _ => False) hi3_step_361 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_769

private theorem hi3_empty_770 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 0 0 1 1
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_362 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_768 ([]++tail)
  · exact hi3_empty_769 ([]++tail)

#print axioms hi3_empty_770

private theorem hi3_empty_771 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_767 ([]++tail)
  · exact hi3_empty_770 ([14]++tail)

#print axioms hi3_empty_771

private theorem hi3_empty_772 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 0 0
    [] (fun _ => False) hi3_step_364 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_772

private theorem hi3_empty_773 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 1 1
    [] (fun _ => False) hi3_step_365 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_773

private theorem hi3_empty_774 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 1 1 1 0
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_366 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_772 ([]++tail)
  · exact hi3_empty_773 ([]++tail)

#print axioms hi3_empty_774

private theorem hi3_empty_775 (tail : List Nat) :
    PrefixPortCover ([6,1,11]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_774 ([]++tail)

#print axioms hi3_empty_775

private theorem hi3_empty_776 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_771 ([]++tail)
  · exact hi3_empty_775 ([14]++tail)

#print axioms hi3_empty_776

private theorem hi3_empty_777 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,1,11,14]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_776 ([]++tail)

#print axioms hi3_empty_777

private theorem hi3_empty_778 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,1,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,1,11,14]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,1,11,14]++tail)
  · exact hi3_empty_777 ([]++tail)

#print axioms hi3_empty_778

private theorem hi3_empty_779 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,1,11,14]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_778 ([]++tail)
  · exact hi3_empty_332 ([5,6,1,11,14]++tail)

#print axioms hi3_empty_779

private theorem hi3_empty_780 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 0 1 1 2
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_359 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_317 ([]++tail)
  · exact hi3_empty_318 ([]++tail)

#print axioms hi3_empty_780

private theorem hi3_empty_781 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_763 ([18]++tail)
  · exact hi3_empty_780 ([]++tail)

#print axioms hi3_empty_781

private theorem hi3_empty_782 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_781 ([]++tail)
  · exact hi3_empty_770 ([18]++tail)

#print axioms hi3_empty_782

private theorem hi3_empty_783 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_782 ([]++tail)
  · exact hi3_empty_775 ([18]++tail)

#print axioms hi3_empty_783

private theorem hi3_empty_784 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,1,11,18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_783 ([]++tail)

#print axioms hi3_empty_784

private theorem hi3_empty_785 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,1,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,1,11,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,1,11,18]++tail)
  · exact hi3_empty_784 ([]++tail)

#print axioms hi3_empty_785

private theorem hi3_empty_786 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,1,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_785 ([]++tail)
  · exact hi3_empty_332 ([5,6,1,11,18]++tail)

#print axioms hi3_empty_786

private theorem hi3_empty_787 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_368 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_787

private theorem hi3_empty_788 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_369 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_788

private theorem hi3_empty_789 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_787 ([]++tail)
  · exact hi3_empty_788 ([]++tail)

#print axioms hi3_empty_789

private theorem hi3_empty_790 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 0 0
    [] (fun _ => False) hi3_step_370 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_790

private theorem hi3_empty_791 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 1 1
    [] (fun _ => False) hi3_step_371 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_791

private theorem hi3_empty_792 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 0 0 1 1
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_362 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_790 ([]++tail)
  · exact hi3_empty_791 ([]++tail)

#print axioms hi3_empty_792

private theorem hi3_empty_793 (tail : List Nat) :
    PrefixPortCover ([6,1,16]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,16]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_789 ([]++tail)
  · exact hi3_empty_792 ([]++tail)

#print axioms hi3_empty_793

private theorem hi3_empty_794 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 0 0 0
    [] (fun _ => False) hi3_step_372 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_794

private theorem hi3_empty_795 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 0 1 1
    [] (fun _ => False) hi3_step_373 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_795

private theorem hi3_empty_796 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 1 1 1 0
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_366 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_794 ([]++tail)
  · exact hi3_empty_795 ([]++tail)

#print axioms hi3_empty_796

private theorem hi3_empty_797 (tail : List Nat) :
    PrefixPortCover ([6,1,16]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,16]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_796 ([]++tail)

#print axioms hi3_empty_797

private theorem hi3_empty_798 (tail : List Nat) :
    PrefixPortCover ([5,6,1,16]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,16]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_793 ([]++tail)
  · exact hi3_empty_797 ([]++tail)

#print axioms hi3_empty_798

private theorem hi3_empty_799 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,16]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,1,16]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_798 ([]++tail)

#print axioms hi3_empty_799

private theorem hi3_empty_800 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,1,16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,1,16]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,1,16]++tail)
  · exact hi3_empty_799 ([]++tail)

#print axioms hi3_empty_800

private theorem hi3_empty_801 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,1,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,1,16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_800 ([]++tail)
  · exact hi3_empty_332 ([5,6,1,16]++tail)

#print axioms hi3_empty_801

private theorem hi3_empty_802 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 0 0
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_374 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_160 ([]++tail)
  · exact hi3_empty_161 ([]++tail)

#print axioms hi3_empty_802

private theorem hi3_empty_803 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 1 1
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_375 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_163 ([]++tail)
  · exact hi3_empty_164 ([]++tail)

#print axioms hi3_empty_803

private theorem hi3_empty_804 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_802 ([]++tail)
  · exact hi3_empty_803 ([]++tail)

#print axioms hi3_empty_804

private theorem hi3_empty_805 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_376 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_170 ([]++tail)
  · exact hi3_empty_171 ([]++tail)

#print axioms hi3_empty_805

private theorem hi3_empty_806 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_805 ([]++tail)

#print axioms hi3_empty_806

private theorem hi3_empty_807 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_804 ([]++tail)
  · exact hi3_empty_806 ([]++tail)

#print axioms hi3_empty_807

private theorem hi3_empty_808 (tail : List Nat) :
    PrefixPortCover ([15,5,6,6,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,6,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_807 ([]++tail)

#print axioms hi3_empty_808

private theorem hi3_empty_809 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,6,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,6,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,6,1]++tail)
  · exact hi3_empty_808 ([]++tail)

#print axioms hi3_empty_809

private theorem hi3_empty_810 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,6,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_809 ([]++tail)
  · exact hi3_empty_332 ([5,6,6,1]++tail)

#print axioms hi3_empty_810

private theorem hi3_empty_811 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_377 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_811

private theorem hi3_empty_812 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_378 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_812

private theorem hi3_empty_813 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_811 ([]++tail)
  · exact hi3_empty_812 ([]++tail)

#print axioms hi3_empty_813

private theorem hi3_empty_814 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 1 0 2
    [] (fun _ => False) hi3_step_388 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_814

private theorem hi3_empty_815 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 1 1 3
    [] (fun _ => False) hi3_step_389 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_815

private theorem hi3_empty_816 (tail : List Nat) :
    PrefixPortCover ([6,12]++tail) [] 1 0 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([12]++tail) [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_814 ([]++tail)
  · exact hi3_empty_815 ([]++tail)

#print axioms hi3_empty_816

private theorem hi3_empty_817 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 1 1 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 1 1 1 0 2
    [] (fun _ => False) hi3_step_396 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_817

private theorem hi3_empty_818 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 0 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 0 1 1 4
    [] (fun _ => False) hi3_step_401 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_818

private theorem hi3_empty_819 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 0 0 2
    [] (fun _ => False) hi3_step_403 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_819

private theorem hi3_empty_820 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 1 1 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 1 1 0 0 2
    [] (fun _ => False) hi3_step_410 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_820

private theorem hi3_empty_821 (tail : List Nat) :
    PrefixPortCover ([6,12]++tail) [] 1 1 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([12]++tail) [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_814 ([]++tail)
  · exact hi3_empty_815 ([]++tail)

#print axioms hi3_empty_821

private theorem hi3_excluded_0 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,11,11,1,4]=true → [1,1,11,0,11,11,1,4]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,11,11,1,4] rows
    (hi3_raw_empty_of_ports [1,1,11,0,11,11,1,4] [] 0 0 0 0 0
      (hi3_empty_4 [0,11,11,1,4]))
    (hi3_raw_empty_of_ports [1,1,11,0,11,11,1,4] [] 0 0 0 1 0
      (hi3_empty_13 [11,11,1,4]))

#print axioms hi3_excluded_0

private theorem hi3_excluded_1 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,11,11,1,9]=true → [1,1,11,0,11,11,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,11,11,1,9] rows
    (hi3_raw_empty_of_ports [1,1,11,0,11,11,1,9] [] 0 0 0 0 0
      (hi3_empty_4 [0,11,11,1,9]))
    (hi3_raw_empty_of_ports [1,1,11,0,11,11,1,9] [] 0 0 0 1 0
      (hi3_empty_13 [11,11,1,9]))

#print axioms hi3_excluded_1

private theorem hi3_excluded_2 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,11,15,11,4]=true → [1,1,11,0,11,15,11,4]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,11,15,11,4] rows
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,11,4] [] 0 0 0 0 0
      (hi3_empty_4 [0,11,15,11,4]))
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,11,4] [] 0 0 0 1 0
      (hi3_empty_13 [11,15,11,4]))

#print axioms hi3_excluded_2

private theorem hi3_excluded_3 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,11,15,11,8]=true → [1,1,11,0,11,15,11,8]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,11,15,11,8] rows
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,11,8] [] 0 0 0 0 0
      (hi3_empty_4 [0,11,15,11,8]))
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,11,8] [] 0 0 0 1 0
      (hi3_empty_13 [11,15,11,8]))

#print axioms hi3_excluded_3

private theorem hi3_excluded_4 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,11,15,11,9]=true → [1,1,11,0,11,15,11,9]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,11,15,11,9] rows
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,11,9] [] 0 0 0 0 0
      (hi3_empty_4 [0,11,15,11,9]))
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,11,9] [] 0 0 0 1 0
      (hi3_empty_13 [11,15,11,9]))

#print axioms hi3_excluded_4

private theorem hi3_excluded_5 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,11,15,15,18]=true → [1,1,11,0,11,15,15,18]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,11,15,15,18] rows
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,15,18] [] 0 0 0 0 0
      (hi3_empty_4 [0,11,15,15,18]))
    (hi3_raw_empty_of_ports [1,1,11,0,11,15,15,18] [] 0 0 0 1 0
      (hi3_empty_13 [11,15,15,18]))

#print axioms hi3_excluded_5

private theorem hi3_excluded_6 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,16,1,1,14]=true → [1,1,11,0,16,1,1,14]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,16,1,1,14] rows
    (hi3_raw_empty_of_ports [1,1,11,0,16,1,1,14] [] 0 0 0 0 0
      (hi3_empty_4 [0,16,1,1,14]))
    (hi3_raw_empty_of_ports [1,1,11,0,16,1,1,14] [] 0 0 0 1 0
      (hi3_empty_13 [16,1,1,14]))

#print axioms hi3_excluded_6

private theorem hi3_excluded_7 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,16,1,1,9]=true → [1,1,11,0,16,1,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,16,1,1,9] rows
    (hi3_raw_empty_of_ports [1,1,11,0,16,1,1,9] [] 0 0 0 0 0
      (hi3_empty_4 [0,16,1,1,9]))
    (hi3_raw_empty_of_ports [1,1,11,0,16,1,1,9] [] 0 0 0 1 0
      (hi3_empty_13 [16,1,1,9]))

#print axioms hi3_excluded_7

private theorem hi3_excluded_8 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,16,1,6,9]=true → [1,1,11,0,16,1,6,9]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,16,1,6,9] rows
    (hi3_raw_empty_of_ports [1,1,11,0,16,1,6,9] [] 0 0 0 0 0
      (hi3_empty_4 [0,16,1,6,9]))
    (hi3_raw_empty_of_ports [1,1,11,0,16,1,6,9] [] 0 0 0 1 0
      (hi3_empty_13 [16,1,6,9]))

#print axioms hi3_excluded_8

private theorem hi3_excluded_9 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,16,5,11,14]=true → [1,1,11,0,16,5,11,14]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,16,5,11,14] rows
    (hi3_raw_empty_of_ports [1,1,11,0,16,5,11,14] [] 0 0 0 0 0
      (hi3_empty_4 [0,16,5,11,14]))
    (hi3_raw_empty_of_ports [1,1,11,0,16,5,11,14] [] 0 0 0 1 0
      (hi3_empty_13 [16,5,11,14]))

#print axioms hi3_excluded_9

private theorem hi3_excluded_10 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,16,5,11,18]=true → [1,1,11,0,16,5,11,18]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,16,5,11,18] rows
    (hi3_raw_empty_of_ports [1,1,11,0,16,5,11,18] [] 0 0 0 0 0
      (hi3_empty_4 [0,16,5,11,18]))
    (hi3_raw_empty_of_ports [1,1,11,0,16,5,11,18] [] 0 0 0 1 0
      (hi3_empty_13 [16,5,11,18]))

#print axioms hi3_excluded_10

private theorem hi3_excluded_11 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,0,16,5,16,8]=true → [1,1,11,0,16,5,16,8]∈rows := by
  exact hi3_row_of_empty [1,1,11,0,16,5,16,8] rows
    (hi3_raw_empty_of_ports [1,1,11,0,16,5,16,8] [] 0 0 0 0 0
      (hi3_empty_4 [0,16,5,16,8]))
    (hi3_raw_empty_of_ports [1,1,11,0,16,5,16,8] [] 0 0 0 1 0
      (hi3_empty_13 [16,5,16,8]))

#print axioms hi3_excluded_11

private theorem hi3_excluded_12 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,1,11,11,4]=true → [1,1,11,5,1,11,11,4]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,1,11,11,4] rows
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,11,4] [] 0 0 0 0 0
      (hi3_empty_4 [5,1,11,11,4]))
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,11,4] [] 0 0 0 1 0
      (hi3_empty_29 [11,11,4]))

#print axioms hi3_excluded_12

private theorem hi3_excluded_13 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,1,11,11,8]=true → [1,1,11,5,1,11,11,8]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,1,11,11,8] rows
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,11,8] [] 0 0 0 0 0
      (hi3_empty_4 [5,1,11,11,8]))
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,11,8] [] 0 0 0 1 0
      (hi3_empty_29 [11,11,8]))

#print axioms hi3_excluded_13

private theorem hi3_excluded_14 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,1,11,11,9]=true → [1,1,11,5,1,11,11,9]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,1,11,11,9] rows
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,11,9] [] 0 0 0 0 0
      (hi3_empty_4 [5,1,11,11,9]))
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,11,9] [] 0 0 0 1 0
      (hi3_empty_29 [11,11,9]))

#print axioms hi3_excluded_14

private theorem hi3_excluded_15 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,1,11,15,18]=true → [1,1,11,5,1,11,15,18]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,1,11,15,18] rows
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,15,18] [] 0 0 0 0 0
      (hi3_empty_4 [5,1,11,15,18]))
    (hi3_raw_empty_of_ports [1,1,11,5,1,11,15,18] [] 0 0 0 1 0
      (hi3_empty_29 [11,15,18]))

#print axioms hi3_excluded_15

private theorem hi3_excluded_16 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,1,16,1,4]=true → [1,1,11,5,1,16,1,4]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,1,16,1,4] rows
    (hi3_raw_empty_of_ports [1,1,11,5,1,16,1,4] [] 0 0 0 0 0
      (hi3_empty_4 [5,1,16,1,4]))
    (hi3_raw_empty_of_ports [1,1,11,5,1,16,1,4] [] 0 0 0 1 0
      (hi3_empty_29 [16,1,4]))

#print axioms hi3_excluded_16

private theorem hi3_excluded_17 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,1,16,1,9]=true → [1,1,11,5,1,16,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,1,16,1,9] rows
    (hi3_raw_empty_of_ports [1,1,11,5,1,16,1,9] [] 0 0 0 0 0
      (hi3_empty_4 [5,1,16,1,9]))
    (hi3_raw_empty_of_ports [1,1,11,5,1,16,1,9] [] 0 0 0 1 0
      (hi3_empty_29 [16,1,9]))

#print axioms hi3_excluded_17

private theorem hi3_excluded_18 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,6,1,11,14]=true → [1,1,11,5,6,1,11,14]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,6,1,11,14] rows
    (hi3_raw_empty_of_ports [1,1,11,5,6,1,11,14] [] 0 0 0 0 0
      (hi3_empty_4 [5,6,1,11,14]))
    (hi3_raw_empty_of_ports [1,1,11,5,6,1,11,14] [] 0 0 0 1 0
      (hi3_empty_72 []))

#print axioms hi3_excluded_18

private theorem hi3_excluded_19 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,6,1,11,18]=true → [1,1,11,5,6,1,11,18]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,6,1,11,18] rows
    (hi3_raw_empty_of_ports [1,1,11,5,6,1,11,18] [] 0 0 0 0 0
      (hi3_empty_4 [5,6,1,11,18]))
    (hi3_raw_empty_of_ports [1,1,11,5,6,1,11,18] [] 0 0 0 1 0
      (hi3_empty_100 []))

#print axioms hi3_excluded_19

private theorem hi3_excluded_20 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,6,6,1,14]=true → [1,1,11,5,6,6,1,14]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,6,6,1,14] rows
    (hi3_raw_empty_of_ports [1,1,11,5,6,6,1,14] [] 0 0 0 0 0
      (hi3_empty_4 [5,6,6,1,14]))
    (hi3_raw_empty_of_ports [1,1,11,5,6,6,1,14] [] 0 0 0 1 0
      (hi3_empty_140 [14]))

#print axioms hi3_excluded_20

private theorem hi3_excluded_21 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,11,5,6,6,1,9]=true → [1,1,11,5,6,6,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,11,5,6,6,1,9] rows
    (hi3_raw_empty_of_ports [1,1,11,5,6,6,1,9] [] 0 0 0 0 0
      (hi3_empty_4 [5,6,6,1,9]))
    (hi3_raw_empty_of_ports [1,1,11,5,6,6,1,9] [] 0 0 0 1 0
      (hi3_empty_140 [9]))

#print axioms hi3_excluded_21

private theorem hi3_excluded_22 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,11,1,1,14]=true → [1,1,15,10,11,1,1,14]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,11,1,1,14] rows
    (hi3_raw_empty_of_ports [1,1,15,10,11,1,1,14] [] 0 0 0 0 0
      (hi3_empty_144 [10,11,1,1,14]))
    (hi3_raw_empty_of_ports [1,1,15,10,11,1,1,14] [] 0 0 0 1 0
      (hi3_empty_176 [1,14]))

#print axioms hi3_excluded_22

private theorem hi3_excluded_23 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,11,1,1,9]=true → [1,1,15,10,11,1,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,11,1,1,9] rows
    (hi3_raw_empty_of_ports [1,1,15,10,11,1,1,9] [] 0 0 0 0 0
      (hi3_empty_144 [10,11,1,1,9]))
    (hi3_raw_empty_of_ports [1,1,15,10,11,1,1,9] [] 0 0 0 1 0
      (hi3_empty_176 [1,9]))

#print axioms hi3_excluded_23

private theorem hi3_excluded_24 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,11,1,6,9]=true → [1,1,15,10,11,1,6,9]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,11,1,6,9] rows
    (hi3_raw_empty_of_ports [1,1,15,10,11,1,6,9] [] 0 0 0 0 0
      (hi3_empty_144 [10,11,1,6,9]))
    (hi3_raw_empty_of_ports [1,1,15,10,11,1,6,9] [] 0 0 0 1 0
      (hi3_empty_176 [6,9]))

#print axioms hi3_excluded_24

private theorem hi3_excluded_25 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,11,5,11,14]=true → [1,1,15,10,11,5,11,14]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,11,5,11,14] rows
    (hi3_raw_empty_of_ports [1,1,15,10,11,5,11,14] [] 0 0 0 0 0
      (hi3_empty_144 [10,11,5,11,14]))
    (hi3_raw_empty_of_ports [1,1,15,10,11,5,11,14] [] 0 0 0 1 0
      (hi3_empty_208 []))

#print axioms hi3_excluded_25

private theorem hi3_excluded_26 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,11,5,11,18]=true → [1,1,15,10,11,5,11,18]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,11,5,11,18] rows
    (hi3_raw_empty_of_ports [1,1,15,10,11,5,11,18] [] 0 0 0 0 0
      (hi3_empty_144 [10,11,5,11,18]))
    (hi3_raw_empty_of_ports [1,1,15,10,11,5,11,18] [] 0 0 0 1 0
      (hi3_empty_224 []))

#print axioms hi3_excluded_26

private theorem hi3_excluded_27 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,15,11,1,4]=true → [1,1,15,10,15,11,1,4]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,15,11,1,4] rows
    (hi3_raw_empty_of_ports [1,1,15,10,15,11,1,4] [] 0 0 0 0 0
      (hi3_empty_144 [10,15,11,1,4]))
    (hi3_raw_empty_of_ports [1,1,15,10,15,11,1,4] [] 0 0 0 1 0
      (hi3_empty_243 [1,4]))

#print axioms hi3_excluded_27

private theorem hi3_excluded_28 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,15,11,1,9]=true → [1,1,15,10,15,11,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,15,11,1,9] rows
    (hi3_raw_empty_of_ports [1,1,15,10,15,11,1,9] [] 0 0 0 0 0
      (hi3_empty_144 [10,15,11,1,9]))
    (hi3_raw_empty_of_ports [1,1,15,10,15,11,1,9] [] 0 0 0 1 0
      (hi3_empty_243 [1,9]))

#print axioms hi3_excluded_28

private theorem hi3_excluded_29 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,15,15,11,4]=true → [1,1,15,10,15,15,11,4]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,15,15,11,4] rows
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,11,4] [] 0 0 0 0 0
      (hi3_empty_144 [10,15,15,11,4]))
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,11,4] [] 0 0 0 1 0
      (hi3_empty_254 [11,4]))

#print axioms hi3_excluded_29

private theorem hi3_excluded_30 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,15,15,11,8]=true → [1,1,15,10,15,15,11,8]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,15,15,11,8] rows
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,11,8] [] 0 0 0 0 0
      (hi3_empty_144 [10,15,15,11,8]))
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,11,8] [] 0 0 0 1 0
      (hi3_empty_254 [11,8]))

#print axioms hi3_excluded_30

private theorem hi3_excluded_31 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,15,15,11,9]=true → [1,1,15,10,15,15,11,9]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,15,15,11,9] rows
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,11,9] [] 0 0 0 0 0
      (hi3_empty_144 [10,15,15,11,9]))
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,11,9] [] 0 0 0 1 0
      (hi3_empty_254 [11,9]))

#print axioms hi3_excluded_31

private theorem hi3_excluded_32 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,10,15,15,15,18]=true → [1,1,15,10,15,15,15,18]∈rows := by
  exact hi3_row_of_empty [1,1,15,10,15,15,15,18] rows
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,15,18] [] 0 0 0 0 0
      (hi3_empty_144 [10,15,15,15,18]))
    (hi3_raw_empty_of_ports [1,1,15,10,15,15,15,18] [] 0 0 0 1 0
      (hi3_empty_254 [15,18]))

#print axioms hi3_excluded_32

private theorem hi3_excluded_33 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,1,1,11,14]=true → [1,1,15,15,1,1,11,14]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,1,1,11,14] rows
    (hi3_raw_empty_of_ports [1,1,15,15,1,1,11,14] [] 0 0 0 0 0
      (hi3_empty_144 [15,1,1,11,14]))
    (hi3_raw_empty_of_ports [1,1,15,15,1,1,11,14] [] 0 0 0 1 0
      (hi3_empty_263 []))

#print axioms hi3_excluded_33

private theorem hi3_excluded_34 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,1,1,11,18]=true → [1,1,15,15,1,1,11,18]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,1,1,11,18] rows
    (hi3_raw_empty_of_ports [1,1,15,15,1,1,11,18] [] 0 0 0 0 0
      (hi3_empty_144 [15,1,1,11,18]))
    (hi3_raw_empty_of_ports [1,1,15,15,1,1,11,18] [] 0 0 0 1 0
      (hi3_empty_271 []))

#print axioms hi3_excluded_34

private theorem hi3_excluded_35 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,1,6,1,14]=true → [1,1,15,15,1,6,1,14]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,1,6,1,14] rows
    (hi3_raw_empty_of_ports [1,1,15,15,1,6,1,14] [] 0 0 0 0 0
      (hi3_empty_144 [15,1,6,1,14]))
    (hi3_raw_empty_of_ports [1,1,15,15,1,6,1,14] [] 0 0 0 1 0
      (hi3_empty_279 [14]))

#print axioms hi3_excluded_35

private theorem hi3_excluded_36 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,1,6,1,9]=true → [1,1,15,15,1,6,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,1,6,1,9] rows
    (hi3_raw_empty_of_ports [1,1,15,15,1,6,1,9] [] 0 0 0 0 0
      (hi3_empty_144 [15,1,6,1,9]))
    (hi3_raw_empty_of_ports [1,1,15,15,1,6,1,9] [] 0 0 0 1 0
      (hi3_empty_279 [9]))

#print axioms hi3_excluded_36

private theorem hi3_excluded_37 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,5,11,11,4]=true → [1,1,15,15,5,11,11,4]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,5,11,11,4] rows
    (hi3_raw_empty_of_ports [1,1,15,15,5,11,11,4] [] 0 0 0 0 0
      (hi3_empty_144 [15,5,11,11,4]))
    (hi3_raw_empty_of_ports [1,1,15,15,5,11,11,4] [] 0 0 0 1 0
      (hi3_empty_315 []))

#print axioms hi3_excluded_37

private theorem hi3_excluded_38 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,5,11,15,18]=true → [1,1,15,15,5,11,15,18]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,5,11,15,18] rows
    (hi3_raw_empty_of_ports [1,1,15,15,5,11,15,18] [] 0 0 0 0 0
      (hi3_empty_144 [15,5,11,15,18]))
    (hi3_raw_empty_of_ports [1,1,15,15,5,11,15,18] [] 0 0 0 1 0
      (hi3_empty_337 []))

#print axioms hi3_excluded_38

private theorem hi3_excluded_39 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,5,16,1,4]=true → [1,1,15,15,5,16,1,4]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,5,16,1,4] rows
    (hi3_raw_empty_of_ports [1,1,15,15,5,16,1,4] [] 0 0 0 0 0
      (hi3_empty_144 [15,5,16,1,4]))
    (hi3_raw_empty_of_ports [1,1,15,15,5,16,1,4] [] 0 0 0 1 0
      (hi3_empty_349 [1,4]))

#print axioms hi3_excluded_39

private theorem hi3_excluded_40 (rows : List (List Nat)) :
    phase26PrefixPossible [1,1,15,15,5,16,1,9]=true → [1,1,15,15,5,16,1,9]∈rows := by
  exact hi3_row_of_empty [1,1,15,15,5,16,1,9] rows
    (hi3_raw_empty_of_ports [1,1,15,15,5,16,1,9] [] 0 0 0 0 0
      (hi3_empty_144 [15,5,16,1,9]))
    (hi3_raw_empty_of_ports [1,1,15,15,5,16,1,9] [] 0 0 0 1 0
      (hi3_empty_349 [1,9]))

#print axioms hi3_excluded_40

private theorem hi3_excluded_41 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,1,11,11,4]=true → [1,6,1,1,1,11,11,4]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,1,11,11,4] rows
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,11,4] [] 0 0 0 0 0
      (hi3_empty_356 [1,1,11,11,4]))
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,11,4] [] 0 0 0 1 0
      (hi3_empty_275 [1,1,11,11,4]))

#print axioms hi3_excluded_41

private theorem hi3_excluded_42 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,1,11,11,8]=true → [1,6,1,1,1,11,11,8]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,1,11,11,8] rows
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,11,8] [] 0 0 0 0 0
      (hi3_empty_356 [1,1,11,11,8]))
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,11,8] [] 0 0 0 1 0
      (hi3_empty_275 [1,1,11,11,8]))

#print axioms hi3_excluded_42

private theorem hi3_excluded_43 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,1,11,11,9]=true → [1,6,1,1,1,11,11,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,1,11,11,9] rows
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,11,9] [] 0 0 0 0 0
      (hi3_empty_356 [1,1,11,11,9]))
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,11,9] [] 0 0 0 1 0
      (hi3_empty_275 [1,1,11,11,9]))

#print axioms hi3_excluded_43

private theorem hi3_excluded_44 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,1,11,15,18]=true → [1,6,1,1,1,11,15,18]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,1,11,15,18] rows
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,15,18] [] 0 0 0 0 0
      (hi3_empty_356 [1,1,11,15,18]))
    (hi3_raw_empty_of_ports [1,6,1,1,1,11,15,18] [] 0 0 0 1 0
      (hi3_empty_275 [1,1,11,15,18]))

#print axioms hi3_excluded_44

private theorem hi3_excluded_45 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,1,16,1,4]=true → [1,6,1,1,1,16,1,4]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,1,16,1,4] rows
    (hi3_raw_empty_of_ports [1,6,1,1,1,16,1,4] [] 0 0 0 0 0
      (hi3_empty_356 [1,1,16,1,4]))
    (hi3_raw_empty_of_ports [1,6,1,1,1,16,1,4] [] 0 0 0 1 0
      (hi3_empty_275 [1,1,16,1,4]))

#print axioms hi3_excluded_45

private theorem hi3_excluded_46 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,1,16,1,9]=true → [1,6,1,1,1,16,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,1,16,1,9] rows
    (hi3_raw_empty_of_ports [1,6,1,1,1,16,1,9] [] 0 0 0 0 0
      (hi3_empty_356 [1,1,16,1,9]))
    (hi3_raw_empty_of_ports [1,6,1,1,1,16,1,9] [] 0 0 0 1 0
      (hi3_empty_275 [1,1,16,1,9]))

#print axioms hi3_excluded_46

private theorem hi3_excluded_47 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,6,1,11,14]=true → [1,6,1,1,6,1,11,14]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,6,1,11,14] rows
    (hi3_raw_empty_of_ports [1,6,1,1,6,1,11,14] [] 0 0 0 0 0
      (hi3_empty_356 [1,6,1,11,14]))
    (hi3_raw_empty_of_ports [1,6,1,1,6,1,11,14] [] 0 0 0 1 0
      (hi3_empty_275 [1,6,1,11,14]))

#print axioms hi3_excluded_47

private theorem hi3_excluded_48 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,6,1,11,18]=true → [1,6,1,1,6,1,11,18]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,6,1,11,18] rows
    (hi3_raw_empty_of_ports [1,6,1,1,6,1,11,18] [] 0 0 0 0 0
      (hi3_empty_356 [1,6,1,11,18]))
    (hi3_raw_empty_of_ports [1,6,1,1,6,1,11,18] [] 0 0 0 1 0
      (hi3_empty_275 [1,6,1,11,18]))

#print axioms hi3_excluded_48

private theorem hi3_excluded_49 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,6,1,16,8]=true → [1,6,1,1,6,1,16,8]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,6,1,16,8] rows
    (hi3_raw_empty_of_ports [1,6,1,1,6,1,16,8] [] 0 0 0 0 0
      (hi3_empty_356 [1,6,1,16,8]))
    (hi3_raw_empty_of_ports [1,6,1,1,6,1,16,8] [] 0 0 0 1 0
      (hi3_empty_275 [1,6,1,16,8]))

#print axioms hi3_excluded_49

private theorem hi3_excluded_50 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,6,6,1,14]=true → [1,6,1,1,6,6,1,14]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,6,6,1,14] rows
    (hi3_raw_empty_of_ports [1,6,1,1,6,6,1,14] [] 0 0 0 0 0
      (hi3_empty_356 [1,6,6,1,14]))
    (hi3_raw_empty_of_ports [1,6,1,1,6,6,1,14] [] 0 0 0 1 0
      (hi3_empty_275 [1,6,6,1,14]))

#print axioms hi3_excluded_50

private theorem hi3_excluded_51 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,6,6,1,9]=true → [1,6,1,1,6,6,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,6,6,1,9] rows
    (hi3_raw_empty_of_ports [1,6,1,1,6,6,1,9] [] 0 0 0 0 0
      (hi3_empty_356 [1,6,6,1,9]))
    (hi3_raw_empty_of_ports [1,6,1,1,6,6,1,9] [] 0 0 0 1 0
      (hi3_empty_275 [1,6,6,1,9]))

#print axioms hi3_excluded_51

private theorem hi3_excluded_52 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,1,6,6,6,9]=true → [1,6,1,1,6,6,6,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,1,6,6,6,9] rows
    (hi3_raw_empty_of_ports [1,6,1,1,6,6,6,9] [] 0 0 0 0 0
      (hi3_empty_356 [1,6,6,6,9]))
    (hi3_raw_empty_of_ports [1,6,1,1,6,6,6,9] [] 0 0 0 1 0
      (hi3_empty_275 [1,6,6,6,9]))

#print axioms hi3_excluded_52

private theorem hi3_excluded_53 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,11,11,1,4]=true → [1,6,1,5,11,11,1,4]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,11,11,1,4] rows
    (hi3_raw_empty_of_ports [1,6,1,5,11,11,1,4] [] 0 0 0 0 0
      (hi3_empty_356 [5,11,11,1,4]))
    (hi3_raw_empty_of_ports [1,6,1,5,11,11,1,4] [] 0 0 0 1 0
      (hi3_empty_275 [5,11,11,1,4]))

#print axioms hi3_excluded_53

private theorem hi3_excluded_54 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,11,11,1,9]=true → [1,6,1,5,11,11,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,11,11,1,9] rows
    (hi3_raw_empty_of_ports [1,6,1,5,11,11,1,9] [] 0 0 0 0 0
      (hi3_empty_356 [5,11,11,1,9]))
    (hi3_raw_empty_of_ports [1,6,1,5,11,11,1,9] [] 0 0 0 1 0
      (hi3_empty_275 [5,11,11,1,9]))

#print axioms hi3_excluded_54

private theorem hi3_excluded_55 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,11,15,11,4]=true → [1,6,1,5,11,15,11,4]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,11,15,11,4] rows
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,11,4] [] 0 0 0 0 0
      (hi3_empty_356 [5,11,15,11,4]))
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,11,4] [] 0 0 0 1 0
      (hi3_empty_275 [5,11,15,11,4]))

#print axioms hi3_excluded_55

private theorem hi3_excluded_56 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,11,15,11,8]=true → [1,6,1,5,11,15,11,8]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,11,15,11,8] rows
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,11,8] [] 0 0 0 0 0
      (hi3_empty_356 [5,11,15,11,8]))
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,11,8] [] 0 0 0 1 0
      (hi3_empty_275 [5,11,15,11,8]))

#print axioms hi3_excluded_56

private theorem hi3_excluded_57 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,11,15,11,9]=true → [1,6,1,5,11,15,11,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,11,15,11,9] rows
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,11,9] [] 0 0 0 0 0
      (hi3_empty_356 [5,11,15,11,9]))
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,11,9] [] 0 0 0 1 0
      (hi3_empty_275 [5,11,15,11,9]))

#print axioms hi3_excluded_57

private theorem hi3_excluded_58 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,11,15,15,18]=true → [1,6,1,5,11,15,15,18]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,11,15,15,18] rows
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,15,18] [] 0 0 0 0 0
      (hi3_empty_356 [5,11,15,15,18]))
    (hi3_raw_empty_of_ports [1,6,1,5,11,15,15,18] [] 0 0 0 1 0
      (hi3_empty_275 [5,11,15,15,18]))

#print axioms hi3_excluded_58

private theorem hi3_excluded_59 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,16,1,1,14]=true → [1,6,1,5,16,1,1,14]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,16,1,1,14] rows
    (hi3_raw_empty_of_ports [1,6,1,5,16,1,1,14] [] 0 0 0 0 0
      (hi3_empty_356 [5,16,1,1,14]))
    (hi3_raw_empty_of_ports [1,6,1,5,16,1,1,14] [] 0 0 0 1 0
      (hi3_empty_275 [5,16,1,1,14]))

#print axioms hi3_excluded_59

private theorem hi3_excluded_60 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,16,1,1,9]=true → [1,6,1,5,16,1,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,16,1,1,9] rows
    (hi3_raw_empty_of_ports [1,6,1,5,16,1,1,9] [] 0 0 0 0 0
      (hi3_empty_356 [5,16,1,1,9]))
    (hi3_raw_empty_of_ports [1,6,1,5,16,1,1,9] [] 0 0 0 1 0
      (hi3_empty_275 [5,16,1,1,9]))

#print axioms hi3_excluded_60

private theorem hi3_excluded_61 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,16,1,6,9]=true → [1,6,1,5,16,1,6,9]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,16,1,6,9] rows
    (hi3_raw_empty_of_ports [1,6,1,5,16,1,6,9] [] 0 0 0 0 0
      (hi3_empty_356 [5,16,1,6,9]))
    (hi3_raw_empty_of_ports [1,6,1,5,16,1,6,9] [] 0 0 0 1 0
      (hi3_empty_275 [5,16,1,6,9]))

#print axioms hi3_excluded_61

private theorem hi3_excluded_62 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,16,5,11,14]=true → [1,6,1,5,16,5,11,14]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,16,5,11,14] rows
    (hi3_raw_empty_of_ports [1,6,1,5,16,5,11,14] [] 0 0 0 0 0
      (hi3_empty_356 [5,16,5,11,14]))
    (hi3_raw_empty_of_ports [1,6,1,5,16,5,11,14] [] 0 0 0 1 0
      (hi3_empty_275 [5,16,5,11,14]))

#print axioms hi3_excluded_62

private theorem hi3_excluded_63 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,16,5,11,18]=true → [1,6,1,5,16,5,11,18]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,16,5,11,18] rows
    (hi3_raw_empty_of_ports [1,6,1,5,16,5,11,18] [] 0 0 0 0 0
      (hi3_empty_356 [5,16,5,11,18]))
    (hi3_raw_empty_of_ports [1,6,1,5,16,5,11,18] [] 0 0 0 1 0
      (hi3_empty_275 [5,16,5,11,18]))

#print axioms hi3_excluded_63

private theorem hi3_excluded_64 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,1,5,16,5,16,8]=true → [1,6,1,5,16,5,16,8]∈rows := by
  exact hi3_row_of_empty [1,6,1,5,16,5,16,8] rows
    (hi3_raw_empty_of_ports [1,6,1,5,16,5,16,8] [] 0 0 0 0 0
      (hi3_empty_356 [5,16,5,16,8]))
    (hi3_raw_empty_of_ports [1,6,1,5,16,5,16,8] [] 0 0 0 1 0
      (hi3_empty_275 [5,16,5,16,8]))

#print axioms hi3_excluded_64

private theorem hi3_excluded_65 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,1,1,11,14]=true → [1,6,5,11,1,1,11,14]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,1,1,11,14] rows
    (hi3_raw_empty_of_ports [1,6,5,11,1,1,11,14] [] 0 0 0 0 0
      (hi3_empty_367 [1,1,11,14]))
    (hi3_raw_empty_of_ports [1,6,5,11,1,1,11,14] [] 0 0 0 1 0
      (hi3_empty_383 []))

#print axioms hi3_excluded_65

private theorem hi3_excluded_66 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,1,1,11,18]=true → [1,6,5,11,1,1,11,18]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,1,1,11,18] rows
    (hi3_raw_empty_of_ports [1,6,5,11,1,1,11,18] [] 0 0 0 0 0
      (hi3_empty_367 [1,1,11,18]))
    (hi3_raw_empty_of_ports [1,6,5,11,1,1,11,18] [] 0 0 0 1 0
      (hi3_empty_391 []))

#print axioms hi3_excluded_66

private theorem hi3_excluded_67 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,1,6,1,14]=true → [1,6,5,11,1,6,1,14]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,1,6,1,14] rows
    (hi3_raw_empty_of_ports [1,6,5,11,1,6,1,14] [] 0 0 0 0 0
      (hi3_empty_367 [1,6,1,14]))
    (hi3_raw_empty_of_ports [1,6,5,11,1,6,1,14] [] 0 0 0 1 0
      (hi3_empty_399 [14]))

#print axioms hi3_excluded_67

private theorem hi3_excluded_68 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,1,6,1,9]=true → [1,6,5,11,1,6,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,1,6,1,9] rows
    (hi3_raw_empty_of_ports [1,6,5,11,1,6,1,9] [] 0 0 0 0 0
      (hi3_empty_367 [1,6,1,9]))
    (hi3_raw_empty_of_ports [1,6,5,11,1,6,1,9] [] 0 0 0 1 0
      (hi3_empty_399 [9]))

#print axioms hi3_excluded_68

private theorem hi3_excluded_69 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,5,11,11,4]=true → [1,6,5,11,5,11,11,4]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,5,11,11,4] rows
    (hi3_raw_empty_of_ports [1,6,5,11,5,11,11,4] [] 0 0 0 0 0
      (hi3_empty_367 [5,11,11,4]))
    (hi3_raw_empty_of_ports [1,6,5,11,5,11,11,4] [] 0 0 0 1 0
      (hi3_empty_413 []))

#print axioms hi3_excluded_69

private theorem hi3_excluded_70 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,5,11,15,18]=true → [1,6,5,11,5,11,15,18]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,5,11,15,18] rows
    (hi3_raw_empty_of_ports [1,6,5,11,5,11,15,18] [] 0 0 0 0 0
      (hi3_empty_367 [5,11,15,18]))
    (hi3_raw_empty_of_ports [1,6,5,11,5,11,15,18] [] 0 0 0 1 0
      (hi3_empty_425 []))

#print axioms hi3_excluded_70

private theorem hi3_excluded_71 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,5,16,1,4]=true → [1,6,5,11,5,16,1,4]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,5,16,1,4] rows
    (hi3_raw_empty_of_ports [1,6,5,11,5,16,1,4] [] 0 0 0 0 0
      (hi3_empty_367 [5,16,1,4]))
    (hi3_raw_empty_of_ports [1,6,5,11,5,16,1,4] [] 0 0 0 1 0
      (hi3_empty_435 [1,4]))

#print axioms hi3_excluded_71

private theorem hi3_excluded_72 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,11,5,16,1,9]=true → [1,6,5,11,5,16,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,5,11,5,16,1,9] rows
    (hi3_raw_empty_of_ports [1,6,5,11,5,16,1,9] [] 0 0 0 0 0
      (hi3_empty_367 [5,16,1,9]))
    (hi3_raw_empty_of_ports [1,6,5,11,5,16,1,9] [] 0 0 0 1 0
      (hi3_empty_435 [1,9]))

#print axioms hi3_excluded_72

private theorem hi3_excluded_73 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,11,1,1,14]=true → [1,6,5,15,11,1,1,14]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,11,1,1,14] rows
    (hi3_raw_empty_of_ports [1,6,5,15,11,1,1,14] [] 0 0 0 0 0
      (hi3_empty_444 [11,1,1,14]))
    (hi3_raw_empty_of_ports [1,6,5,15,11,1,1,14] [] 0 0 0 1 0
      (hi3_empty_459 [11,1,1,14]))

#print axioms hi3_excluded_73

private theorem hi3_excluded_74 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,11,1,1,9]=true → [1,6,5,15,11,1,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,11,1,1,9] rows
    (hi3_raw_empty_of_ports [1,6,5,15,11,1,1,9] [] 0 0 0 0 0
      (hi3_empty_444 [11,1,1,9]))
    (hi3_raw_empty_of_ports [1,6,5,15,11,1,1,9] [] 0 0 0 1 0
      (hi3_empty_459 [11,1,1,9]))

#print axioms hi3_excluded_74

private theorem hi3_excluded_75 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,11,1,6,9]=true → [1,6,5,15,11,1,6,9]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,11,1,6,9] rows
    (hi3_raw_empty_of_ports [1,6,5,15,11,1,6,9] [] 0 0 0 0 0
      (hi3_empty_444 [11,1,6,9]))
    (hi3_raw_empty_of_ports [1,6,5,15,11,1,6,9] [] 0 0 0 1 0
      (hi3_empty_459 [11,1,6,9]))

#print axioms hi3_excluded_75

private theorem hi3_excluded_76 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,11,5,11,14]=true → [1,6,5,15,11,5,11,14]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,11,5,11,14] rows
    (hi3_raw_empty_of_ports [1,6,5,15,11,5,11,14] [] 0 0 0 0 0
      (hi3_empty_444 [11,5,11,14]))
    (hi3_raw_empty_of_ports [1,6,5,15,11,5,11,14] [] 0 0 0 1 0
      (hi3_empty_459 [11,5,11,14]))

#print axioms hi3_excluded_76

private theorem hi3_excluded_77 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,11,5,11,18]=true → [1,6,5,15,11,5,11,18]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,11,5,11,18] rows
    (hi3_raw_empty_of_ports [1,6,5,15,11,5,11,18] [] 0 0 0 0 0
      (hi3_empty_444 [11,5,11,18]))
    (hi3_raw_empty_of_ports [1,6,5,15,11,5,11,18] [] 0 0 0 1 0
      (hi3_empty_459 [11,5,11,18]))

#print axioms hi3_excluded_77

private theorem hi3_excluded_78 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,11,5,16,8]=true → [1,6,5,15,11,5,16,8]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,11,5,16,8] rows
    (hi3_raw_empty_of_ports [1,6,5,15,11,5,16,8] [] 0 0 0 0 0
      (hi3_empty_444 [11,5,16,8]))
    (hi3_raw_empty_of_ports [1,6,5,15,11,5,16,8] [] 0 0 0 1 0
      (hi3_empty_459 [11,5,16,8]))

#print axioms hi3_excluded_78

private theorem hi3_excluded_79 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,15,11,1,4]=true → [1,6,5,15,15,11,1,4]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,15,11,1,4] rows
    (hi3_raw_empty_of_ports [1,6,5,15,15,11,1,4] [] 0 0 0 0 0
      (hi3_empty_444 [15,11,1,4]))
    (hi3_raw_empty_of_ports [1,6,5,15,15,11,1,4] [] 0 0 0 1 0
      (hi3_empty_459 [15,11,1,4]))

#print axioms hi3_excluded_79

private theorem hi3_excluded_80 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,15,11,1,9]=true → [1,6,5,15,15,11,1,9]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,15,11,1,9] rows
    (hi3_raw_empty_of_ports [1,6,5,15,15,11,1,9] [] 0 0 0 0 0
      (hi3_empty_444 [15,11,1,9]))
    (hi3_raw_empty_of_ports [1,6,5,15,15,11,1,9] [] 0 0 0 1 0
      (hi3_empty_459 [15,11,1,9]))

#print axioms hi3_excluded_80

private theorem hi3_excluded_81 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,15,15,11,4]=true → [1,6,5,15,15,15,11,4]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,15,15,11,4] rows
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,11,4] [] 0 0 0 0 0
      (hi3_empty_444 [15,15,11,4]))
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,11,4] [] 0 0 0 1 0
      (hi3_empty_459 [15,15,11,4]))

#print axioms hi3_excluded_81

private theorem hi3_excluded_82 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,15,15,11,8]=true → [1,6,5,15,15,15,11,8]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,15,15,11,8] rows
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,11,8] [] 0 0 0 0 0
      (hi3_empty_444 [15,15,11,8]))
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,11,8] [] 0 0 0 1 0
      (hi3_empty_459 [15,15,11,8]))

#print axioms hi3_excluded_82

private theorem hi3_excluded_83 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,15,15,11,9]=true → [1,6,5,15,15,15,11,9]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,15,15,11,9] rows
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,11,9] [] 0 0 0 0 0
      (hi3_empty_444 [15,15,11,9]))
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,11,9] [] 0 0 0 1 0
      (hi3_empty_459 [15,15,11,9]))

#print axioms hi3_excluded_83

private theorem hi3_excluded_84 (rows : List (List Nat)) :
    phase26PrefixPossible [1,6,5,15,15,15,15,18]=true → [1,6,5,15,15,15,15,18]∈rows := by
  exact hi3_row_of_empty [1,6,5,15,15,15,15,18] rows
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,15,18] [] 0 0 0 0 0
      (hi3_empty_444 [15,15,15,18]))
    (hi3_raw_empty_of_ports [1,6,5,15,15,15,15,18] [] 0 0 0 1 0
      (hi3_empty_459 [15,15,15,18]))

#print axioms hi3_excluded_84

private theorem hi3_excluded_85 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,10,11,1,1,14]=true → [5,11,10,10,11,1,1,14]∈rows := by
  exact hi3_row_of_empty [5,11,10,10,11,1,1,14] rows
    (hi3_raw_empty_of_ports [5,11,10,10,11,1,1,14] [] 0 0 0 0 0
      (hi3_empty_502 [1,14]))
    (hi3_raw_empty_of_ports [5,11,10,10,11,1,1,14] [] 0 0 0 1 0
      (hi3_empty_523 [1,14]))

#print axioms hi3_excluded_85

private theorem hi3_excluded_86 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,10,11,1,1,9]=true → [5,11,10,10,11,1,1,9]∈rows := by
  exact hi3_row_of_empty [5,11,10,10,11,1,1,9] rows
    (hi3_raw_empty_of_ports [5,11,10,10,11,1,1,9] [] 0 0 0 0 0
      (hi3_empty_502 [1,9]))
    (hi3_raw_empty_of_ports [5,11,10,10,11,1,1,9] [] 0 0 0 1 0
      (hi3_empty_523 [1,9]))

#print axioms hi3_excluded_86

private theorem hi3_excluded_87 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,10,11,1,6,9]=true → [5,11,10,10,11,1,6,9]∈rows := by
  exact hi3_row_of_empty [5,11,10,10,11,1,6,9] rows
    (hi3_raw_empty_of_ports [5,11,10,10,11,1,6,9] [] 0 0 0 0 0
      (hi3_empty_502 [6,9]))
    (hi3_raw_empty_of_ports [5,11,10,10,11,1,6,9] [] 0 0 0 1 0
      (hi3_empty_523 [6,9]))

#print axioms hi3_excluded_87

private theorem hi3_excluded_88 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,10,11,5,11,14]=true → [5,11,10,10,11,5,11,14]∈rows := by
  exact hi3_row_of_empty [5,11,10,10,11,5,11,14] rows
    (hi3_raw_empty_of_ports [5,11,10,10,11,5,11,14] [] 0 0 0 0 0
      (hi3_empty_570 [14]))
    (hi3_raw_empty_of_ports [5,11,10,10,11,5,11,14] [] 0 0 0 1 0
      (hi3_empty_591 []))

#print axioms hi3_excluded_88

private theorem hi3_excluded_89 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,10,11,5,11,18]=true → [5,11,10,10,11,5,11,18]∈rows := by
  exact hi3_row_of_empty [5,11,10,10,11,5,11,18] rows
    (hi3_raw_empty_of_ports [5,11,10,10,11,5,11,18] [] 0 0 0 0 0
      (hi3_empty_570 [18]))
    (hi3_raw_empty_of_ports [5,11,10,10,11,5,11,18] [] 0 0 0 1 0
      (hi3_empty_608 []))

#print axioms hi3_excluded_89

private theorem hi3_excluded_90 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,10,15,11,1,4]=true → [5,11,10,10,15,11,1,4]∈rows := by
  exact hi3_row_of_empty [5,11,10,10,15,11,1,4] rows
    (hi3_raw_empty_of_ports [5,11,10,10,15,11,1,4] [] 0 0 0 0 0
      (hi3_empty_656 []))
    (hi3_raw_empty_of_ports [5,11,10,10,15,11,1,4] [] 0 0 0 1 0
      (hi3_empty_672 [1,4]))

#print axioms hi3_excluded_90

private theorem hi3_excluded_91 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,1,1,11,14]=true → [5,11,10,15,1,1,11,14]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,1,1,11,14] rows
    (hi3_raw_empty_of_ports [5,11,10,15,1,1,11,14] [] 0 0 0 0 0
      (hi3_empty_687 [1,1,11,14]))
    (hi3_raw_empty_of_ports [5,11,10,15,1,1,11,14] [] 0 0 0 1 0
      (hi3_empty_694 []))

#print axioms hi3_excluded_91

private theorem hi3_excluded_92 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,1,1,11,18]=true → [5,11,10,15,1,1,11,18]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,1,1,11,18] rows
    (hi3_raw_empty_of_ports [5,11,10,15,1,1,11,18] [] 0 0 0 0 0
      (hi3_empty_687 [1,1,11,18]))
    (hi3_raw_empty_of_ports [5,11,10,15,1,1,11,18] [] 0 0 0 1 0
      (hi3_empty_700 []))

#print axioms hi3_excluded_92

private theorem hi3_excluded_93 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,1,6,1,14]=true → [5,11,10,15,1,6,1,14]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,1,6,1,14] rows
    (hi3_raw_empty_of_ports [5,11,10,15,1,6,1,14] [] 0 0 0 0 0
      (hi3_empty_687 [1,6,1,14]))
    (hi3_raw_empty_of_ports [5,11,10,15,1,6,1,14] [] 0 0 0 1 0
      (hi3_empty_706 [14]))

#print axioms hi3_excluded_93

private theorem hi3_excluded_94 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,1,6,1,9]=true → [5,11,10,15,1,6,1,9]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,1,6,1,9] rows
    (hi3_raw_empty_of_ports [5,11,10,15,1,6,1,9] [] 0 0 0 0 0
      (hi3_empty_687 [1,6,1,9]))
    (hi3_raw_empty_of_ports [5,11,10,15,1,6,1,9] [] 0 0 0 1 0
      (hi3_empty_706 [9]))

#print axioms hi3_excluded_94

private theorem hi3_excluded_95 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,5,11,11,4]=true → [5,11,10,15,5,11,11,4]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,5,11,11,4] rows
    (hi3_raw_empty_of_ports [5,11,10,15,5,11,11,4] [] 0 0 0 0 0
      (hi3_empty_687 [5,11,11,4]))
    (hi3_raw_empty_of_ports [5,11,10,15,5,11,11,4] [] 0 0 0 1 0
      (hi3_empty_712 []))

#print axioms hi3_excluded_95

private theorem hi3_excluded_96 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,5,11,15,18]=true → [5,11,10,15,5,11,15,18]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,5,11,15,18] rows
    (hi3_raw_empty_of_ports [5,11,10,15,5,11,15,18] [] 0 0 0 0 0
      (hi3_empty_687 [5,11,15,18]))
    (hi3_raw_empty_of_ports [5,11,10,15,5,11,15,18] [] 0 0 0 1 0
      (hi3_empty_718 []))

#print axioms hi3_excluded_96

private theorem hi3_excluded_97 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,5,16,1,4]=true → [5,11,10,15,5,16,1,4]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,5,16,1,4] rows
    (hi3_raw_empty_of_ports [5,11,10,15,5,16,1,4] [] 0 0 0 0 0
      (hi3_empty_687 [5,16,1,4]))
    (hi3_raw_empty_of_ports [5,11,10,15,5,16,1,4] [] 0 0 0 1 0
      (hi3_empty_724 [1,4]))

#print axioms hi3_excluded_97

private theorem hi3_excluded_98 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,10,15,5,16,1,9]=true → [5,11,10,15,5,16,1,9]∈rows := by
  exact hi3_row_of_empty [5,11,10,15,5,16,1,9] rows
    (hi3_raw_empty_of_ports [5,11,10,15,5,16,1,9] [] 0 0 0 0 0
      (hi3_empty_687 [5,16,1,9]))
    (hi3_raw_empty_of_ports [5,11,10,15,5,16,1,9] [] 0 0 0 1 0
      (hi3_empty_724 [1,9]))

#print axioms hi3_excluded_98

private theorem hi3_excluded_99 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,11,11,1,4]=true → [5,11,15,0,11,11,1,4]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,11,11,1,4] rows
    (hi3_raw_empty_of_ports [5,11,15,0,11,11,1,4] [] 0 0 0 0 0
      (hi3_empty_736 [11,11,1,4]))
    (hi3_raw_empty_of_ports [5,11,15,0,11,11,1,4] [] 0 0 0 1 0
      (hi3_empty_740 [11,1,4]))

#print axioms hi3_excluded_99

private theorem hi3_excluded_100 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,11,11,1,9]=true → [5,11,15,0,11,11,1,9]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,11,11,1,9] rows
    (hi3_raw_empty_of_ports [5,11,15,0,11,11,1,9] [] 0 0 0 0 0
      (hi3_empty_736 [11,11,1,9]))
    (hi3_raw_empty_of_ports [5,11,15,0,11,11,1,9] [] 0 0 0 1 0
      (hi3_empty_740 [11,1,9]))

#print axioms hi3_excluded_100

private theorem hi3_excluded_101 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,11,15,11,4]=true → [5,11,15,0,11,15,11,4]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,11,15,11,4] rows
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,11,4] [] 0 0 0 0 0
      (hi3_empty_736 [11,15,11,4]))
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,11,4] [] 0 0 0 1 0
      (hi3_empty_740 [15,11,4]))

#print axioms hi3_excluded_101

private theorem hi3_excluded_102 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,11,15,11,8]=true → [5,11,15,0,11,15,11,8]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,11,15,11,8] rows
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,11,8] [] 0 0 0 0 0
      (hi3_empty_736 [11,15,11,8]))
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,11,8] [] 0 0 0 1 0
      (hi3_empty_740 [15,11,8]))

#print axioms hi3_excluded_102

private theorem hi3_excluded_103 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,11,15,11,9]=true → [5,11,15,0,11,15,11,9]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,11,15,11,9] rows
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,11,9] [] 0 0 0 0 0
      (hi3_empty_736 [11,15,11,9]))
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,11,9] [] 0 0 0 1 0
      (hi3_empty_740 [15,11,9]))

#print axioms hi3_excluded_103

private theorem hi3_excluded_104 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,11,15,15,18]=true → [5,11,15,0,11,15,15,18]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,11,15,15,18] rows
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,15,18] [] 0 0 0 0 0
      (hi3_empty_736 [11,15,15,18]))
    (hi3_raw_empty_of_ports [5,11,15,0,11,15,15,18] [] 0 0 0 1 0
      (hi3_empty_740 [15,15,18]))

#print axioms hi3_excluded_104

private theorem hi3_excluded_105 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,16,1,1,14]=true → [5,11,15,0,16,1,1,14]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,16,1,1,14] rows
    (hi3_raw_empty_of_ports [5,11,15,0,16,1,1,14] [] 0 0 0 0 0
      (hi3_empty_736 [16,1,1,14]))
    (hi3_raw_empty_of_ports [5,11,15,0,16,1,1,14] [] 0 0 0 1 0
      (hi3_empty_746 [1,1,14]))

#print axioms hi3_excluded_105

private theorem hi3_excluded_106 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,16,1,1,9]=true → [5,11,15,0,16,1,1,9]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,16,1,1,9] rows
    (hi3_raw_empty_of_ports [5,11,15,0,16,1,1,9] [] 0 0 0 0 0
      (hi3_empty_736 [16,1,1,9]))
    (hi3_raw_empty_of_ports [5,11,15,0,16,1,1,9] [] 0 0 0 1 0
      (hi3_empty_746 [1,1,9]))

#print axioms hi3_excluded_106

private theorem hi3_excluded_107 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,16,1,6,9]=true → [5,11,15,0,16,1,6,9]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,16,1,6,9] rows
    (hi3_raw_empty_of_ports [5,11,15,0,16,1,6,9] [] 0 0 0 0 0
      (hi3_empty_736 [16,1,6,9]))
    (hi3_raw_empty_of_ports [5,11,15,0,16,1,6,9] [] 0 0 0 1 0
      (hi3_empty_746 [1,6,9]))

#print axioms hi3_excluded_107

private theorem hi3_excluded_108 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,16,5,11,14]=true → [5,11,15,0,16,5,11,14]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,16,5,11,14] rows
    (hi3_raw_empty_of_ports [5,11,15,0,16,5,11,14] [] 0 0 0 0 0
      (hi3_empty_736 [16,5,11,14]))
    (hi3_raw_empty_of_ports [5,11,15,0,16,5,11,14] [] 0 0 0 1 0
      (hi3_empty_746 [5,11,14]))

#print axioms hi3_excluded_108

private theorem hi3_excluded_109 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,16,5,11,18]=true → [5,11,15,0,16,5,11,18]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,16,5,11,18] rows
    (hi3_raw_empty_of_ports [5,11,15,0,16,5,11,18] [] 0 0 0 0 0
      (hi3_empty_736 [16,5,11,18]))
    (hi3_raw_empty_of_ports [5,11,15,0,16,5,11,18] [] 0 0 0 1 0
      (hi3_empty_746 [5,11,18]))

#print axioms hi3_excluded_109

private theorem hi3_excluded_110 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,0,16,5,16,8]=true → [5,11,15,0,16,5,16,8]∈rows := by
  exact hi3_row_of_empty [5,11,15,0,16,5,16,8] rows
    (hi3_raw_empty_of_ports [5,11,15,0,16,5,16,8] [] 0 0 0 0 0
      (hi3_empty_736 [16,5,16,8]))
    (hi3_raw_empty_of_ports [5,11,15,0,16,5,16,8] [] 0 0 0 1 0
      (hi3_empty_746 [5,16,8]))

#print axioms hi3_excluded_110

private theorem hi3_excluded_111 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,1,11,11,4]=true → [5,11,15,5,1,11,11,4]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,1,11,11,4] rows
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,11,4] [] 0 0 0 0 0
      (hi3_empty_758 [1,11,11,4]))
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,11,4] [] 0 0 0 1 0
      (hi3_empty_762 [11,11,4]))

#print axioms hi3_excluded_111

private theorem hi3_excluded_112 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,1,11,11,8]=true → [5,11,15,5,1,11,11,8]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,1,11,11,8] rows
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,11,8] [] 0 0 0 0 0
      (hi3_empty_758 [1,11,11,8]))
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,11,8] [] 0 0 0 1 0
      (hi3_empty_762 [11,11,8]))

#print axioms hi3_excluded_112

private theorem hi3_excluded_113 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,1,11,11,9]=true → [5,11,15,5,1,11,11,9]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,1,11,11,9] rows
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,11,9] [] 0 0 0 0 0
      (hi3_empty_758 [1,11,11,9]))
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,11,9] [] 0 0 0 1 0
      (hi3_empty_762 [11,11,9]))

#print axioms hi3_excluded_113

private theorem hi3_excluded_114 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,1,11,15,18]=true → [5,11,15,5,1,11,15,18]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,1,11,15,18] rows
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,15,18] [] 0 0 0 0 0
      (hi3_empty_758 [1,11,15,18]))
    (hi3_raw_empty_of_ports [5,11,15,5,1,11,15,18] [] 0 0 0 1 0
      (hi3_empty_762 [11,15,18]))

#print axioms hi3_excluded_114

private theorem hi3_excluded_115 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,1,16,1,4]=true → [5,11,15,5,1,16,1,4]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,1,16,1,4] rows
    (hi3_raw_empty_of_ports [5,11,15,5,1,16,1,4] [] 0 0 0 0 0
      (hi3_empty_758 [1,16,1,4]))
    (hi3_raw_empty_of_ports [5,11,15,5,1,16,1,4] [] 0 0 0 1 0
      (hi3_empty_762 [16,1,4]))

#print axioms hi3_excluded_115

private theorem hi3_excluded_116 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,1,16,1,9]=true → [5,11,15,5,1,16,1,9]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,1,16,1,9] rows
    (hi3_raw_empty_of_ports [5,11,15,5,1,16,1,9] [] 0 0 0 0 0
      (hi3_empty_758 [1,16,1,9]))
    (hi3_raw_empty_of_ports [5,11,15,5,1,16,1,9] [] 0 0 0 1 0
      (hi3_empty_762 [16,1,9]))

#print axioms hi3_excluded_116

private theorem hi3_excluded_117 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,6,1,11,14]=true → [5,11,15,5,6,1,11,14]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,6,1,11,14] rows
    (hi3_raw_empty_of_ports [5,11,15,5,6,1,11,14] [] 0 0 0 0 0
      (hi3_empty_758 [6,1,11,14]))
    (hi3_raw_empty_of_ports [5,11,15,5,6,1,11,14] [] 0 0 0 1 0
      (hi3_empty_779 []))

#print axioms hi3_excluded_117

private theorem hi3_excluded_118 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,6,1,11,18]=true → [5,11,15,5,6,1,11,18]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,6,1,11,18] rows
    (hi3_raw_empty_of_ports [5,11,15,5,6,1,11,18] [] 0 0 0 0 0
      (hi3_empty_758 [6,1,11,18]))
    (hi3_raw_empty_of_ports [5,11,15,5,6,1,11,18] [] 0 0 0 1 0
      (hi3_empty_786 []))

#print axioms hi3_excluded_118

private theorem hi3_excluded_119 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,6,1,16,8]=true → [5,11,15,5,6,1,16,8]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,6,1,16,8] rows
    (hi3_raw_empty_of_ports [5,11,15,5,6,1,16,8] [] 0 0 0 0 0
      (hi3_empty_758 [6,1,16,8]))
    (hi3_raw_empty_of_ports [5,11,15,5,6,1,16,8] [] 0 0 0 1 0
      (hi3_empty_801 [8]))

#print axioms hi3_excluded_119

private theorem hi3_excluded_120 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,6,6,1,14]=true → [5,11,15,5,6,6,1,14]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,6,6,1,14] rows
    (hi3_raw_empty_of_ports [5,11,15,5,6,6,1,14] [] 0 0 0 0 0
      (hi3_empty_758 [6,6,1,14]))
    (hi3_raw_empty_of_ports [5,11,15,5,6,6,1,14] [] 0 0 0 1 0
      (hi3_empty_810 [14]))

#print axioms hi3_excluded_120

private theorem hi3_excluded_121 (rows : List (List Nat)) :
    phase26PrefixPossible [5,11,15,5,6,6,1,9]=true → [5,11,15,5,6,6,1,9]∈rows := by
  exact hi3_row_of_empty [5,11,15,5,6,6,1,9] rows
    (hi3_raw_empty_of_ports [5,11,15,5,6,6,1,9] [] 0 0 0 0 0
      (hi3_empty_758 [6,6,1,9]))
    (hi3_raw_empty_of_ports [5,11,15,5,6,6,1,9] [] 0 0 0 1 0
      (hi3_empty_810 [9]))

#print axioms hi3_excluded_121

private theorem hi3_excluded_122 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,1,1,11,14]=true → [5,16,0,11,1,1,11,14]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,1,1,11,14] rows
    (hi3_raw_empty_of_ports [5,16,0,11,1,1,11,14] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,1,1,11,14]))
    (hi3_raw_empty_of_ports [5,16,0,11,1,1,11,14] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,1,1,11,14]))

#print axioms hi3_excluded_122

private theorem hi3_excluded_123 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,1,1,11,18]=true → [5,16,0,11,1,1,11,18]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,1,1,11,18] rows
    (hi3_raw_empty_of_ports [5,16,0,11,1,1,11,18] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,1,1,11,18]))
    (hi3_raw_empty_of_ports [5,16,0,11,1,1,11,18] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,1,1,11,18]))

#print axioms hi3_excluded_123

private theorem hi3_excluded_124 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,1,1,16,8]=true → [5,16,0,11,1,1,16,8]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,1,1,16,8] rows
    (hi3_raw_empty_of_ports [5,16,0,11,1,1,16,8] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,1,1,16,8]))
    (hi3_raw_empty_of_ports [5,16,0,11,1,1,16,8] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,1,1,16,8]))

#print axioms hi3_excluded_124

private theorem hi3_excluded_125 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,1,6,1,14]=true → [5,16,0,11,1,6,1,14]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,1,6,1,14] rows
    (hi3_raw_empty_of_ports [5,16,0,11,1,6,1,14] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,1,6,1,14]))
    (hi3_raw_empty_of_ports [5,16,0,11,1,6,1,14] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,1,6,1,14]))

#print axioms hi3_excluded_125

private theorem hi3_excluded_126 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,1,6,1,9]=true → [5,16,0,11,1,6,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,1,6,1,9] rows
    (hi3_raw_empty_of_ports [5,16,0,11,1,6,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,1,6,1,9]))
    (hi3_raw_empty_of_ports [5,16,0,11,1,6,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,1,6,1,9]))

#print axioms hi3_excluded_126

private theorem hi3_excluded_127 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,1,6,6,9]=true → [5,16,0,11,1,6,6,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,1,6,6,9] rows
    (hi3_raw_empty_of_ports [5,16,0,11,1,6,6,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,1,6,6,9]))
    (hi3_raw_empty_of_ports [5,16,0,11,1,6,6,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,1,6,6,9]))

#print axioms hi3_excluded_127

private theorem hi3_excluded_128 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,5,11,11,4]=true → [5,16,0,11,5,11,11,4]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,5,11,11,4] rows
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,11,4] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,5,11,11,4]))
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,11,4] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,5,11,11,4]))

#print axioms hi3_excluded_128

private theorem hi3_excluded_129 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,5,11,11,8]=true → [5,16,0,11,5,11,11,8]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,5,11,11,8] rows
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,11,8] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,5,11,11,8]))
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,11,8] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,5,11,11,8]))

#print axioms hi3_excluded_129

private theorem hi3_excluded_130 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,5,11,11,9]=true → [5,16,0,11,5,11,11,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,5,11,11,9] rows
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,11,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,5,11,11,9]))
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,11,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,5,11,11,9]))

#print axioms hi3_excluded_130

private theorem hi3_excluded_131 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,5,11,15,18]=true → [5,16,0,11,5,11,15,18]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,5,11,15,18] rows
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,15,18] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,5,11,15,18]))
    (hi3_raw_empty_of_ports [5,16,0,11,5,11,15,18] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,5,11,15,18]))

#print axioms hi3_excluded_131

private theorem hi3_excluded_132 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,5,16,1,4]=true → [5,16,0,11,5,16,1,4]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,5,16,1,4] rows
    (hi3_raw_empty_of_ports [5,16,0,11,5,16,1,4] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,5,16,1,4]))
    (hi3_raw_empty_of_ports [5,16,0,11,5,16,1,4] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,5,16,1,4]))

#print axioms hi3_excluded_132

private theorem hi3_excluded_133 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,11,5,16,1,9]=true → [5,16,0,11,5,16,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,11,5,16,1,9] rows
    (hi3_raw_empty_of_ports [5,16,0,11,5,16,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,11,5,16,1,9]))
    (hi3_raw_empty_of_ports [5,16,0,11,5,16,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,11,5,16,1,9]))

#print axioms hi3_excluded_133

private theorem hi3_excluded_134 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,11,1,1,14]=true → [5,16,0,15,11,1,1,14]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,11,1,1,14] rows
    (hi3_raw_empty_of_ports [5,16,0,15,11,1,1,14] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,11,1,1,14]))
    (hi3_raw_empty_of_ports [5,16,0,15,11,1,1,14] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,11,1,1,14]))

#print axioms hi3_excluded_134

private theorem hi3_excluded_135 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,11,1,1,9]=true → [5,16,0,15,11,1,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,11,1,1,9] rows
    (hi3_raw_empty_of_ports [5,16,0,15,11,1,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,11,1,1,9]))
    (hi3_raw_empty_of_ports [5,16,0,15,11,1,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,11,1,1,9]))

#print axioms hi3_excluded_135

private theorem hi3_excluded_136 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,11,1,6,9]=true → [5,16,0,15,11,1,6,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,11,1,6,9] rows
    (hi3_raw_empty_of_ports [5,16,0,15,11,1,6,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,11,1,6,9]))
    (hi3_raw_empty_of_ports [5,16,0,15,11,1,6,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,11,1,6,9]))

#print axioms hi3_excluded_136

private theorem hi3_excluded_137 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,11,5,11,14]=true → [5,16,0,15,11,5,11,14]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,11,5,11,14] rows
    (hi3_raw_empty_of_ports [5,16,0,15,11,5,11,14] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,11,5,11,14]))
    (hi3_raw_empty_of_ports [5,16,0,15,11,5,11,14] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,11,5,11,14]))

#print axioms hi3_excluded_137

private theorem hi3_excluded_138 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,11,5,11,18]=true → [5,16,0,15,11,5,11,18]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,11,5,11,18] rows
    (hi3_raw_empty_of_ports [5,16,0,15,11,5,11,18] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,11,5,11,18]))
    (hi3_raw_empty_of_ports [5,16,0,15,11,5,11,18] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,11,5,11,18]))

#print axioms hi3_excluded_138

private theorem hi3_excluded_139 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,11,5,16,8]=true → [5,16,0,15,11,5,16,8]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,11,5,16,8] rows
    (hi3_raw_empty_of_ports [5,16,0,15,11,5,16,8] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,11,5,16,8]))
    (hi3_raw_empty_of_ports [5,16,0,15,11,5,16,8] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,11,5,16,8]))

#print axioms hi3_excluded_139

private theorem hi3_excluded_140 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,15,11,1,4]=true → [5,16,0,15,15,11,1,4]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,15,11,1,4] rows
    (hi3_raw_empty_of_ports [5,16,0,15,15,11,1,4] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,15,11,1,4]))
    (hi3_raw_empty_of_ports [5,16,0,15,15,11,1,4] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,15,11,1,4]))

#print axioms hi3_excluded_140

private theorem hi3_excluded_141 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,15,11,1,9]=true → [5,16,0,15,15,11,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,15,11,1,9] rows
    (hi3_raw_empty_of_ports [5,16,0,15,15,11,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,15,11,1,9]))
    (hi3_raw_empty_of_ports [5,16,0,15,15,11,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,15,11,1,9]))

#print axioms hi3_excluded_141

private theorem hi3_excluded_142 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,15,15,11,4]=true → [5,16,0,15,15,15,11,4]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,15,15,11,4] rows
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,11,4] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,15,15,11,4]))
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,11,4] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,15,15,11,4]))

#print axioms hi3_excluded_142

private theorem hi3_excluded_143 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,15,15,11,8]=true → [5,16,0,15,15,15,11,8]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,15,15,11,8] rows
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,11,8] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,15,15,11,8]))
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,11,8] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,15,15,11,8]))

#print axioms hi3_excluded_143

private theorem hi3_excluded_144 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,15,15,11,9]=true → [5,16,0,15,15,15,11,9]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,15,15,11,9] rows
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,11,9] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,15,15,11,9]))
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,11,9] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,15,15,11,9]))

#print axioms hi3_excluded_144

private theorem hi3_excluded_145 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,0,15,15,15,15,18]=true → [5,16,0,15,15,15,15,18]∈rows := by
  exact hi3_row_of_empty [5,16,0,15,15,15,15,18] rows
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,15,18] [] 0 0 0 0 0
      (hi3_empty_813 [0,15,15,15,15,18]))
    (hi3_raw_empty_of_ports [5,16,0,15,15,15,15,18] [] 0 0 0 1 0
      (hi3_empty_345 [0,15,15,15,15,18]))

#print axioms hi3_excluded_145

private theorem hi3_excluded_146 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,1,11,11,4]=true → [5,16,5,1,1,11,11,4]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,1,11,11,4] rows
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,11,4] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,1,11,11,4]))
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,11,4] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,1,11,11,4]))

#print axioms hi3_excluded_146

private theorem hi3_excluded_147 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,1,11,11,8]=true → [5,16,5,1,1,11,11,8]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,1,11,11,8] rows
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,11,8] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,1,11,11,8]))
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,11,8] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,1,11,11,8]))

#print axioms hi3_excluded_147

private theorem hi3_excluded_148 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,1,11,11,9]=true → [5,16,5,1,1,11,11,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,1,11,11,9] rows
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,11,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,1,11,11,9]))
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,11,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,1,11,11,9]))

#print axioms hi3_excluded_148

private theorem hi3_excluded_149 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,1,11,15,18]=true → [5,16,5,1,1,11,15,18]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,1,11,15,18] rows
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,15,18] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,1,11,15,18]))
    (hi3_raw_empty_of_ports [5,16,5,1,1,11,15,18] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,1,11,15,18]))

#print axioms hi3_excluded_149

private theorem hi3_excluded_150 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,1,16,1,4]=true → [5,16,5,1,1,16,1,4]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,1,16,1,4] rows
    (hi3_raw_empty_of_ports [5,16,5,1,1,16,1,4] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,1,16,1,4]))
    (hi3_raw_empty_of_ports [5,16,5,1,1,16,1,4] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,1,16,1,4]))

#print axioms hi3_excluded_150

private theorem hi3_excluded_151 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,1,16,1,9]=true → [5,16,5,1,1,16,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,1,16,1,9] rows
    (hi3_raw_empty_of_ports [5,16,5,1,1,16,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,1,16,1,9]))
    (hi3_raw_empty_of_ports [5,16,5,1,1,16,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,1,16,1,9]))

#print axioms hi3_excluded_151

private theorem hi3_excluded_152 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,6,1,11,14]=true → [5,16,5,1,6,1,11,14]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,6,1,11,14] rows
    (hi3_raw_empty_of_ports [5,16,5,1,6,1,11,14] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,6,1,11,14]))
    (hi3_raw_empty_of_ports [5,16,5,1,6,1,11,14] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,6,1,11,14]))

#print axioms hi3_excluded_152

private theorem hi3_excluded_153 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,6,1,11,18]=true → [5,16,5,1,6,1,11,18]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,6,1,11,18] rows
    (hi3_raw_empty_of_ports [5,16,5,1,6,1,11,18] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,6,1,11,18]))
    (hi3_raw_empty_of_ports [5,16,5,1,6,1,11,18] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,6,1,11,18]))

#print axioms hi3_excluded_153

private theorem hi3_excluded_154 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,6,1,16,8]=true → [5,16,5,1,6,1,16,8]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,6,1,16,8] rows
    (hi3_raw_empty_of_ports [5,16,5,1,6,1,16,8] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,6,1,16,8]))
    (hi3_raw_empty_of_ports [5,16,5,1,6,1,16,8] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,6,1,16,8]))

#print axioms hi3_excluded_154

private theorem hi3_excluded_155 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,6,6,1,14]=true → [5,16,5,1,6,6,1,14]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,6,6,1,14] rows
    (hi3_raw_empty_of_ports [5,16,5,1,6,6,1,14] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,6,6,1,14]))
    (hi3_raw_empty_of_ports [5,16,5,1,6,6,1,14] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,6,6,1,14]))

#print axioms hi3_excluded_155

private theorem hi3_excluded_156 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,6,6,1,9]=true → [5,16,5,1,6,6,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,6,6,1,9] rows
    (hi3_raw_empty_of_ports [5,16,5,1,6,6,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,6,6,1,9]))
    (hi3_raw_empty_of_ports [5,16,5,1,6,6,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,6,6,1,9]))

#print axioms hi3_excluded_156

private theorem hi3_excluded_157 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,1,6,6,6,9]=true → [5,16,5,1,6,6,6,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,1,6,6,6,9] rows
    (hi3_raw_empty_of_ports [5,16,5,1,6,6,6,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,1,6,6,6,9]))
    (hi3_raw_empty_of_ports [5,16,5,1,6,6,6,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,1,6,6,6,9]))

#print axioms hi3_excluded_157

private theorem hi3_excluded_158 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,11,11,1,4]=true → [5,16,5,5,11,11,1,4]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,11,11,1,4] rows
    (hi3_raw_empty_of_ports [5,16,5,5,11,11,1,4] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,11,11,1,4]))
    (hi3_raw_empty_of_ports [5,16,5,5,11,11,1,4] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,11,11,1,4]))

#print axioms hi3_excluded_158

private theorem hi3_excluded_159 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,11,11,1,9]=true → [5,16,5,5,11,11,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,11,11,1,9] rows
    (hi3_raw_empty_of_ports [5,16,5,5,11,11,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,11,11,1,9]))
    (hi3_raw_empty_of_ports [5,16,5,5,11,11,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,11,11,1,9]))

#print axioms hi3_excluded_159

private theorem hi3_excluded_160 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,11,15,11,4]=true → [5,16,5,5,11,15,11,4]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,11,15,11,4] rows
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,11,4] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,11,15,11,4]))
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,11,4] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,11,15,11,4]))

#print axioms hi3_excluded_160

private theorem hi3_excluded_161 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,11,15,11,8]=true → [5,16,5,5,11,15,11,8]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,11,15,11,8] rows
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,11,8] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,11,15,11,8]))
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,11,8] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,11,15,11,8]))

#print axioms hi3_excluded_161

private theorem hi3_excluded_162 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,11,15,11,9]=true → [5,16,5,5,11,15,11,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,11,15,11,9] rows
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,11,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,11,15,11,9]))
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,11,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,11,15,11,9]))

#print axioms hi3_excluded_162

private theorem hi3_excluded_163 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,11,15,15,18]=true → [5,16,5,5,11,15,15,18]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,11,15,15,18] rows
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,15,18] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,11,15,15,18]))
    (hi3_raw_empty_of_ports [5,16,5,5,11,15,15,18] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,11,15,15,18]))

#print axioms hi3_excluded_163

private theorem hi3_excluded_164 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,16,1,1,14]=true → [5,16,5,5,16,1,1,14]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,16,1,1,14] rows
    (hi3_raw_empty_of_ports [5,16,5,5,16,1,1,14] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,16,1,1,14]))
    (hi3_raw_empty_of_ports [5,16,5,5,16,1,1,14] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,16,1,1,14]))

#print axioms hi3_excluded_164

private theorem hi3_excluded_165 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,16,1,1,9]=true → [5,16,5,5,16,1,1,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,16,1,1,9] rows
    (hi3_raw_empty_of_ports [5,16,5,5,16,1,1,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,16,1,1,9]))
    (hi3_raw_empty_of_ports [5,16,5,5,16,1,1,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,16,1,1,9]))

#print axioms hi3_excluded_165

private theorem hi3_excluded_166 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,16,1,6,9]=true → [5,16,5,5,16,1,6,9]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,16,1,6,9] rows
    (hi3_raw_empty_of_ports [5,16,5,5,16,1,6,9] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,16,1,6,9]))
    (hi3_raw_empty_of_ports [5,16,5,5,16,1,6,9] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,16,1,6,9]))

#print axioms hi3_excluded_166

private theorem hi3_excluded_167 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,16,5,11,14]=true → [5,16,5,5,16,5,11,14]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,16,5,11,14] rows
    (hi3_raw_empty_of_ports [5,16,5,5,16,5,11,14] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,16,5,11,14]))
    (hi3_raw_empty_of_ports [5,16,5,5,16,5,11,14] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,16,5,11,14]))

#print axioms hi3_excluded_167

private theorem hi3_excluded_168 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,16,5,11,18]=true → [5,16,5,5,16,5,11,18]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,16,5,11,18] rows
    (hi3_raw_empty_of_ports [5,16,5,5,16,5,11,18] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,16,5,11,18]))
    (hi3_raw_empty_of_ports [5,16,5,5,16,5,11,18] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,16,5,11,18]))

#print axioms hi3_excluded_168

private theorem hi3_excluded_169 (rows : List (List Nat)) :
    phase26PrefixPossible [5,16,5,5,16,5,16,8]=true → [5,16,5,5,16,5,16,8]∈rows := by
  exact hi3_row_of_empty [5,16,5,5,16,5,16,8] rows
    (hi3_raw_empty_of_ports [5,16,5,5,16,5,16,8] [] 0 0 0 0 0
      (hi3_empty_813 [5,5,16,5,16,8]))
    (hi3_raw_empty_of_ports [5,16,5,5,16,5,16,8] [] 0 0 0 1 0
      (hi3_empty_345 [5,5,16,5,16,8]))

#print axioms hi3_excluded_169

private theorem hi3_allowed_20 :
    phase26PrefixPossible [1,1,11,5,6,1,16,8]=true → [1,1,11,5,6,1,16,8]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_20

private theorem hi3_allowed_23 :
    phase26PrefixPossible [1,1,11,5,6,6,6,9]=true → [1,1,11,5,6,6,6,9]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_23

private theorem hi3_allowed_29 :
    phase26PrefixPossible [1,1,15,10,11,5,16,8]=true → [1,1,15,10,11,5,16,8]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_29

private theorem hi3_allowed_38 :
    phase26PrefixPossible [1,1,15,15,1,1,16,8]=true → [1,1,15,15,1,1,16,8]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_38

private theorem hi3_allowed_41 :
    phase26PrefixPossible [1,1,15,15,1,6,6,9]=true → [1,1,15,15,1,6,6,9]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_41

private theorem hi3_allowed_43 :
    phase26PrefixPossible [1,1,15,15,5,11,11,9]=true → [1,1,15,15,5,11,11,9]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_43

private theorem hi3_allowed_44 :
    phase26PrefixPossible [1,1,15,15,5,11,11,8]=true → [1,1,15,15,5,11,11,8]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_44

private theorem hi3_allowed_74 :
    phase26PrefixPossible [1,6,5,11,1,1,16,8]=true → [1,6,5,11,1,1,16,8]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_74

private theorem hi3_allowed_77 :
    phase26PrefixPossible [1,6,5,11,1,6,6,9]=true → [1,6,5,11,1,6,6,9]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_77

private theorem hi3_allowed_79 :
    phase26PrefixPossible [1,6,5,11,5,11,11,9]=true → [1,6,5,11,5,11,11,9]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_79

private theorem hi3_allowed_80 :
    phase26PrefixPossible [1,6,5,11,5,11,11,8]=true → [1,6,5,11,5,11,11,8]∈highThreePredecessorRows 0 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_80

private theorem hi3_allowed_101 :
    phase26PrefixPossible [5,11,10,10,11,5,16,8]=true → [5,11,10,10,11,5,16,8]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_101

private theorem hi3_allowed_103 :
    phase26PrefixPossible [5,11,10,10,15,11,1,9]=true → [5,11,10,10,15,11,1,9]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_103

private theorem hi3_allowed_104 :
    phase26PrefixPossible [5,11,10,10,15,15,11,4]=true → [5,11,10,10,15,15,11,4]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_104

private theorem hi3_allowed_105 :
    phase26PrefixPossible [5,11,10,10,15,15,11,9]=true → [5,11,10,10,15,15,11,9]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_105

private theorem hi3_allowed_106 :
    phase26PrefixPossible [5,11,10,10,15,15,11,8]=true → [5,11,10,10,15,15,11,8]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_106

private theorem hi3_allowed_107 :
    phase26PrefixPossible [5,11,10,10,15,15,15,18]=true → [5,11,10,10,15,15,15,18]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_107

private theorem hi3_allowed_110 :
    phase26PrefixPossible [5,11,10,15,1,1,16,8]=true → [5,11,10,15,1,1,16,8]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_110

private theorem hi3_allowed_113 :
    phase26PrefixPossible [5,11,10,15,1,6,6,9]=true → [5,11,10,15,1,6,6,9]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_113

private theorem hi3_allowed_115 :
    phase26PrefixPossible [5,11,10,15,5,11,11,9]=true → [5,11,10,15,5,11,11,9]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_115

private theorem hi3_allowed_116 :
    phase26PrefixPossible [5,11,10,15,5,11,11,8]=true → [5,11,10,15,5,11,11,8]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_116

private theorem hi3_allowed_143 :
    phase26PrefixPossible [5,11,15,5,6,6,6,9]=true → [5,11,15,5,6,6,6,9]∈highThreePredecessorRows 1 := by
  intro _
  decide +kernel

#print axioms hi3_allowed_143

private theorem hi3_path_1 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,11,0,11,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,11,0,11,11,1,4]) (hi3_excluded_0 (highThreePredecessorRows 0))

#print axioms hi3_path_1

private theorem hi3_path_4 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,0,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,0,11,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,11,0,11,11,1,9]) (hi3_excluded_1 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,11,0,11,11,1,9]) (hi3_excluded_1 (highThreePredecessorRows 0))

#print axioms hi3_path_4

private theorem hi3_path_5 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,11,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,11,0,11,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_1
  · exact hi3_path_4

#print axioms hi3_path_5

private theorem hi3_path_6 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,0,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,11,0,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_5
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,0,11,11]) (hi3_empty_816 [])

#print axioms hi3_path_6

private theorem hi3_path_9 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,11,0,11,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,1,11,0,11,15,11,4]) (hi3_excluded_2 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,11,0,11,15,11,9]) (hi3_excluded_4 (highThreePredecessorRows 0))

#print axioms hi3_path_9

private theorem hi3_path_12 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,0,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,0,11,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,0,11,15,11,8]) (hi3_excluded_3 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,0,11,15,11,8]) (hi3_excluded_3 (highThreePredecessorRows 0))

#print axioms hi3_path_12

private theorem hi3_path_13 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,11,0,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,11,0,11,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_9
  · exact hi3_path_12

#print axioms hi3_path_13

private theorem hi3_path_16 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,0,11,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,0,11,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,0,11,15,15,18]) (hi3_excluded_5 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,0,11,15,15,18]) (hi3_excluded_5 (highThreePredecessorRows 0))

#print axioms hi3_path_16

private theorem hi3_path_17 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,0,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,11,0,11,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,11,0,11,15,15]) (hi3_empty_817 [])
  · exact hi3_path_16

#print axioms hi3_path_17

private theorem hi3_path_18 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,0,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,11,0,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_13
  · exact hi3_path_17

#print axioms hi3_path_18

private theorem hi3_path_19 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 0 2
      (hi3_outer_pred 0 [1,1,11,0]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,0]) hi3_step_383 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_6
  · exact hi3_path_18

#print axioms hi3_path_19

private theorem hi3_path_22 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,0,16,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,11,0,16,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,11,0,16,1,1,9]) (hi3_excluded_7 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,1,11,0,16,1,1,14]) (hi3_excluded_6 (highThreePredecessorRows 0))

#print axioms hi3_path_22

private theorem hi3_path_23 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_22
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,0,16,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_23

private theorem hi3_path_26 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,0,16,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,0,16,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,11,0,16,1,6,9]) (hi3_excluded_8 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,11,0,16,1,6,9]) (hi3_excluded_8 (highThreePredecessorRows 0))

#print axioms hi3_path_26

private theorem hi3_path_27 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,0,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,0,16,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,0,16,1,6]) (hi3_empty_819 [])
  · exact hi3_path_26

#print axioms hi3_path_27

private theorem hi3_path_28 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,0,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,11,0,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_23
  · exact hi3_path_27

#print axioms hi3_path_28

private theorem hi3_path_30 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,0,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,11,0,16,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,11,0,16,5,11,14]) (hi3_excluded_9 (highThreePredecessorRows 0))

#print axioms hi3_path_30

private theorem hi3_path_33 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,0,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,0,16,5,11,18]) (hi3_excluded_10 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,0,16,5,11,18]) (hi3_excluded_10 (highThreePredecessorRows 0))

#print axioms hi3_path_33

private theorem hi3_path_34 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,1,11,0,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_30
  · exact hi3_path_33

#print axioms hi3_path_34

private theorem hi3_path_37 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,0,16,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,0,16,5,16,8]) (hi3_excluded_11 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,0,16,5,16,8]) (hi3_excluded_11 (highThreePredecessorRows 0))

#print axioms hi3_path_37

private theorem hi3_path_38 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,0,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,0,16,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,0,16,5,16]) (hi3_empty_820 [])
  · exact hi3_path_37

#print axioms hi3_path_38

private theorem hi3_path_39 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,0,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,1,11,0,16]) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_34
  · exact hi3_path_38

#print axioms hi3_path_39

private theorem hi3_path_40 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 1 3
      (hi3_outer_pred 0 [1,1,11,0]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,0]) hi3_step_398 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_28
  · exact hi3_path_39

#print axioms hi3_path_40

private theorem hi3_path_41 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 0 0 2
      (hi3_outer_pred 0 [1,1,11]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 0 0 2
    [(0,1,0),(0,1,1)] (hi3_outer_pred 0 [1,1,11]) hi3_step_382 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_19
  · exact hi3_path_40

#print axioms hi3_path_41

private theorem hi3_path_44 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,5,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,11,5,1,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,1,11,5,1,11,11,4]) (hi3_excluded_12 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,11,5,1,11,11,9]) (hi3_excluded_14 (highThreePredecessorRows 0))

#print axioms hi3_path_44

private theorem hi3_path_47 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,5,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,5,1,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,5,1,11,11,8]) (hi3_excluded_13 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,5,1,11,11,8]) (hi3_excluded_13 (highThreePredecessorRows 0))

#print axioms hi3_path_47

private theorem hi3_path_48 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,11,5,1,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_44
  · exact hi3_path_47

#print axioms hi3_path_48

private theorem hi3_path_51 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,5,1,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,5,1,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,5,1,11,15,18]) (hi3_excluded_15 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,5,1,11,15,18]) (hi3_excluded_15 (highThreePredecessorRows 0))

#print axioms hi3_path_51

private theorem hi3_path_52 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,11,5,1,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,11,5,1,11,15]) (hi3_empty_817 [])
  · exact hi3_path_51

#print axioms hi3_path_52

private theorem hi3_path_53 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,5,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_48
  · exact hi3_path_52

#print axioms hi3_path_53

private theorem hi3_path_55 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,5,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,11,5,1,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,11,5,1,16,1,4]) (hi3_excluded_16 (highThreePredecessorRows 0))

#print axioms hi3_path_55

private theorem hi3_path_58 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,5,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,5,1,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,11,5,1,16,1,9]) (hi3_excluded_17 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,11,5,1,16,1,9]) (hi3_excluded_17 (highThreePredecessorRows 0))

#print axioms hi3_path_58

private theorem hi3_path_59 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,1,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,11,5,1,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_55
  · exact hi3_path_58

#print axioms hi3_path_59

private theorem hi3_path_60 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,5,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_59
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,1,16]) (hi3_empty_821 [])

#print axioms hi3_path_60

private theorem hi3_path_61 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 0 1
      (hi3_outer_pred 0 [1,1,11,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 0 1
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,5]) hi3_step_413 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_53
  · exact hi3_path_60

#print axioms hi3_path_61

private theorem hi3_path_63 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,11,5,6,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,11,5,6,1,11,14]) (hi3_excluded_18 (highThreePredecessorRows 0))

#print axioms hi3_path_63

private theorem hi3_path_66 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,5,6,1,11,18]) (hi3_excluded_19 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,5,6,1,11,18]) (hi3_excluded_19 (highThreePredecessorRows 0))

#print axioms hi3_path_66

private theorem hi3_path_67 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_63
  · exact hi3_path_66

#print axioms hi3_path_67

private theorem hi3_path_70 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,11,5,6,1,16,8]) hi3_allowed_20
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,11,5,6,1,16,8]) hi3_allowed_20

#print axioms hi3_path_70

private theorem hi3_path_71 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,5,6,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,6,1,16]) (hi3_empty_820 [])
  · exact hi3_path_70

#print axioms hi3_path_71

private theorem hi3_path_72 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,5,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_67
  · exact hi3_path_71

#print axioms hi3_path_72

private theorem hi3_path_75 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,6,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,11,5,6,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,11,5,6,6,1,9]) (hi3_excluded_21 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,1,11,5,6,6,1,14]) (hi3_excluded_20 (highThreePredecessorRows 0))

#print axioms hi3_path_75

private theorem hi3_path_76 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_75
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,6,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_76

private theorem hi3_path_79 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,5,6,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,11,5,6,6,6,9]) hi3_allowed_23
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,11,5,6,6,6,9]) hi3_allowed_23

#print axioms hi3_path_79

private theorem hi3_path_80 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,5,6,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,6,6,6]) (hi3_empty_819 [])
  · exact hi3_path_79

#print axioms hi3_path_80

private theorem hi3_path_81 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,5,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_76
  · exact hi3_path_80

#print axioms hi3_path_81

private theorem hi3_path_82 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 0 [1,1,11,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 1 2
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,5]) hi3_step_416 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_72
  · exact hi3_path_81

#print axioms hi3_path_82

private theorem hi3_path_83 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 0 1 3
      (hi3_outer_pred 0 [1,1,11]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 0 1 3
    [(5,0,0),(5,0,1)] (hi3_outer_pred 0 [1,1,11]) hi3_step_412 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_61
  · exact hi3_path_82

#print axioms hi3_path_83

private theorem hi3_path_84 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1]) hi3_step_381 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_41
  · exact hi3_path_83

#print axioms hi3_path_84

private theorem hi3_path_87 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,10,11,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,15,10,11,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,15,10,11,1,1,9]) (hi3_excluded_23 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,1,15,10,11,1,1,14]) (hi3_excluded_22 (highThreePredecessorRows 0))

#print axioms hi3_path_87

private theorem hi3_path_88 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_87
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,10,11,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_88

private theorem hi3_path_91 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,10,11,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,10,11,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,15,10,11,1,6,9]) (hi3_excluded_24 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,15,10,11,1,6,9]) (hi3_excluded_24 (highThreePredecessorRows 0))

#print axioms hi3_path_91

private theorem hi3_path_92 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,15,10,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,10,11,1,6]) (hi3_empty_819 [])
  · exact hi3_path_91

#print axioms hi3_path_92

private theorem hi3_path_93 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,10,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_88
  · exact hi3_path_92

#print axioms hi3_path_93

private theorem hi3_path_95 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,10,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,15,10,11,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,15,10,11,5,11,14]) (hi3_excluded_25 (highThreePredecessorRows 0))

#print axioms hi3_path_95

private theorem hi3_path_98 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,10,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,10,11,5,11,18]) (hi3_excluded_26 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,10,11,5,11,18]) (hi3_excluded_26 (highThreePredecessorRows 0))

#print axioms hi3_path_98

private theorem hi3_path_99 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,10,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_95
  · exact hi3_path_98

#print axioms hi3_path_99

private theorem hi3_path_102 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,10,11,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,10,11,5,16,8]) hi3_allowed_29
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,10,11,5,16,8]) hi3_allowed_29

#print axioms hi3_path_102

private theorem hi3_path_103 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,15,10,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,10,11,5,16]) (hi3_empty_820 [])
  · exact hi3_path_102

#print axioms hi3_path_103

private theorem hi3_path_104 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,1,15,10,11]) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_99
  · exact hi3_path_103

#print axioms hi3_path_104

private theorem hi3_path_105 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 0 [1,1,15,10]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,10]) hi3_step_421 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_93
  · exact hi3_path_104

#print axioms hi3_path_105

private theorem hi3_path_107 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,15,10,15,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,15,10,15,11,1,4]) (hi3_excluded_27 (highThreePredecessorRows 0))

#print axioms hi3_path_107

private theorem hi3_path_110 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,10,15,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,15,10,15,11,1,9]) (hi3_excluded_28 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,15,10,15,11,1,9]) (hi3_excluded_28 (highThreePredecessorRows 0))

#print axioms hi3_path_110

private theorem hi3_path_111 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,10,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_107
  · exact hi3_path_110

#print axioms hi3_path_111

private theorem hi3_path_112 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,10,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,10,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_111
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,15,11]) (hi3_empty_816 [])

#print axioms hi3_path_112

private theorem hi3_path_115 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,15,10,15,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,1,15,10,15,15,11,4]) (hi3_excluded_29 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,15,10,15,15,11,9]) (hi3_excluded_31 (highThreePredecessorRows 0))

#print axioms hi3_path_115

private theorem hi3_path_118 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,10,15,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,10,15,15,11,8]) (hi3_excluded_30 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,10,15,15,11,8]) (hi3_excluded_30 (highThreePredecessorRows 0))

#print axioms hi3_path_118

private theorem hi3_path_119 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,10,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,10,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_115
  · exact hi3_path_118

#print axioms hi3_path_119

private theorem hi3_path_122 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,15,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,10,15,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,10,15,15,15,18]) (hi3_excluded_32 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,10,15,15,15,18]) (hi3_excluded_32 (highThreePredecessorRows 0))

#print axioms hi3_path_122

private theorem hi3_path_123 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,10,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,10,15,15,15]) (hi3_empty_817 [])
  · exact hi3_path_122

#print axioms hi3_path_123

private theorem hi3_path_124 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,10,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_119
  · exact hi3_path_123

#print axioms hi3_path_124

private theorem hi3_path_125 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 0 [1,1,15,10]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,10]) hi3_step_422 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_112
  · exact hi3_path_124

#print axioms hi3_path_125

private theorem hi3_path_126 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 1 0 1
      (hi3_outer_pred 0 [1,1,15]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 1 0 1
    [(10,1,0),(10,1,1)] (hi3_outer_pred 0 [1,1,15]) hi3_step_420 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_105
  · exact hi3_path_125

#print axioms hi3_path_126

private theorem hi3_path_128 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,15,15,1,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,15,15,1,1,11,14]) (hi3_excluded_33 (highThreePredecessorRows 0))

#print axioms hi3_path_128

private theorem hi3_path_131 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,15,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,15,1,1,11,18]) (hi3_excluded_34 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,15,1,1,11,18]) (hi3_excluded_34 (highThreePredecessorRows 0))

#print axioms hi3_path_131

private theorem hi3_path_132 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_128
  · exact hi3_path_131

#print axioms hi3_path_132

private theorem hi3_path_135 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,15,1,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,15,1,1,16,8]) hi3_allowed_38
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,15,1,1,16,8]) hi3_allowed_38

#print axioms hi3_path_135

private theorem hi3_path_136 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,15,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,15,15,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,15,1,1,16]) (hi3_empty_820 [])
  · exact hi3_path_135

#print axioms hi3_path_136

private theorem hi3_path_137 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,15,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,15,15,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_132
  · exact hi3_path_136

#print axioms hi3_path_137

private theorem hi3_path_140 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,1,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,15,15,1,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,15,15,1,6,1,9]) (hi3_excluded_36 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,1,15,15,1,6,1,14]) (hi3_excluded_35 (highThreePredecessorRows 0))

#print axioms hi3_path_140

private theorem hi3_path_141 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,15,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_140
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,15,1,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_141

private theorem hi3_path_144 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,15,1,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,15,1,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,15,15,1,6,6,9]) hi3_allowed_41
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,15,15,1,6,6,9]) hi3_allowed_41

#print axioms hi3_path_144

private theorem hi3_path_145 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,15,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,15,15,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,15,1,6,6]) (hi3_empty_819 [])
  · exact hi3_path_144

#print axioms hi3_path_145

private theorem hi3_path_146 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,15,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,15,15,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_141
  · exact hi3_path_145

#print axioms hi3_path_146

private theorem hi3_path_147 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 0 [1,1,15,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 0 1
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,15]) hi3_step_424 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_137
  · exact hi3_path_146

#print axioms hi3_path_147

private theorem hi3_path_150 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,15,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,15,15,5,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,1,15,15,5,11,11,4]) (hi3_excluded_37 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,1,15,15,5,11,11,9]) hi3_allowed_43

#print axioms hi3_path_150

private theorem hi3_path_153 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,15,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,15,5,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,15,5,11,11,8]) hi3_allowed_44
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,15,5,11,11,8]) hi3_allowed_44

#print axioms hi3_path_153

private theorem hi3_path_154 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,15,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_150
  · exact hi3_path_153

#print axioms hi3_path_154

private theorem hi3_path_157 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,15,5,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,15,5,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,1,15,15,5,11,15,18]) (hi3_excluded_38 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,1,15,15,5,11,15,18]) (hi3_excluded_38 (highThreePredecessorRows 0))

#print axioms hi3_path_157

private theorem hi3_path_158 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,15,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,15,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,15,5,11,15]) (hi3_empty_817 [])
  · exact hi3_path_157

#print axioms hi3_path_158

private theorem hi3_path_159 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,15,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,15,15,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_154
  · exact hi3_path_158

#print axioms hi3_path_159

private theorem hi3_path_161 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,15,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,15,15,5,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,1,15,15,5,16,1,4]) (hi3_excluded_39 (highThreePredecessorRows 0))

#print axioms hi3_path_161

private theorem hi3_path_164 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,15,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,15,5,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,1,15,15,5,16,1,9]) (hi3_excluded_40 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,1,15,15,5,16,1,9]) (hi3_excluded_40 (highThreePredecessorRows 0))

#print axioms hi3_path_164

private theorem hi3_path_165 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,15,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,15,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_161
  · exact hi3_path_164

#print axioms hi3_path_165

private theorem hi3_path_166 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,15,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,15,15,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_165
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,15,5,16]) (hi3_empty_821 [])

#print axioms hi3_path_166

private theorem hi3_path_167 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 0 [1,1,15,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,1,15,15]) hi3_step_425 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_159
  · exact hi3_path_166

#print axioms hi3_path_167

private theorem hi3_path_168 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 1 1 2
      (hi3_outer_pred 0 [1,1,15]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 1 1 2
    [(15,0,0),(15,0,1)] (hi3_outer_pred 0 [1,1,15]) hi3_step_423 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_147
  · exact hi3_path_167

#print axioms hi3_path_168

private theorem hi3_path_169 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1]) hi3_step_419 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_126
  · exact hi3_path_168

#print axioms hi3_path_169

private theorem hi3_path_170 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1]) := by
  refine prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_84
  · exact hi3_path_169

#print axioms hi3_path_170

private theorem hi3_path_173 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,1,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,1,1,1,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,6,1,1,1,11,11,4]) (hi3_excluded_41 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,1,1,1,11,11,9]) (hi3_excluded_43 (highThreePredecessorRows 0))

#print axioms hi3_path_173

private theorem hi3_path_176 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,1,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,1,1,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,1,1,11,11,8]) (hi3_excluded_42 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,1,1,11,11,8]) (hi3_excluded_42 (highThreePredecessorRows 0))

#print axioms hi3_path_176

private theorem hi3_path_177 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,1,1,1,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_173
  · exact hi3_path_176

#print axioms hi3_path_177

private theorem hi3_path_180 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,1,1,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,1,1,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,1,1,11,15,18]) (hi3_excluded_44 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,1,1,11,15,18]) (hi3_excluded_44 (highThreePredecessorRows 0))

#print axioms hi3_path_180

private theorem hi3_path_181 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,1,1,1,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,1,1,1,11,15]) (hi3_empty_817 [])
  · exact hi3_path_180

#print axioms hi3_path_181

private theorem hi3_path_182 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_177
  · exact hi3_path_181

#print axioms hi3_path_182

private theorem hi3_path_184 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,1,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,1,1,1,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,1,1,16,1,4]) (hi3_excluded_45 (highThreePredecessorRows 0))

#print axioms hi3_path_184

private theorem hi3_path_187 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,1,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,1,1,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,1,1,1,16,1,9]) (hi3_excluded_46 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,1,1,1,16,1,9]) (hi3_excluded_46 (highThreePredecessorRows 0))

#print axioms hi3_path_187

private theorem hi3_path_188 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,1,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1,1,1,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_184
  · exact hi3_path_187

#print axioms hi3_path_188

private theorem hi3_path_189 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_188
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,1,16]) (hi3_empty_821 [])

#print axioms hi3_path_189

private theorem hi3_path_190 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 0 2
      (hi3_outer_pred 0 [1,6,1,1]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,1]) hi3_step_428 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_182
  · exact hi3_path_189

#print axioms hi3_path_190

private theorem hi3_path_192 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,1,1,6,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,1,1,6,1,11,14]) (hi3_excluded_47 (highThreePredecessorRows 0))

#print axioms hi3_path_192

private theorem hi3_path_195 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,1,6,1,11,18]) (hi3_excluded_48 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,1,6,1,11,18]) (hi3_excluded_48 (highThreePredecessorRows 0))

#print axioms hi3_path_195

private theorem hi3_path_196 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_192
  · exact hi3_path_195

#print axioms hi3_path_196

private theorem hi3_path_199 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,1,6,1,16,8]) (hi3_excluded_49 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,1,6,1,16,8]) (hi3_excluded_49 (highThreePredecessorRows 0))

#print axioms hi3_path_199

private theorem hi3_path_200 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,1,6,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,6,1,16]) (hi3_empty_820 [])
  · exact hi3_path_199

#print axioms hi3_path_200

private theorem hi3_path_201 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_196
  · exact hi3_path_200

#print axioms hi3_path_201

private theorem hi3_path_204 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,6,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,1,1,6,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,1,6,6,1,9]) (hi3_excluded_51 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,1,6,6,1,14]) (hi3_excluded_50 (highThreePredecessorRows 0))

#print axioms hi3_path_204

private theorem hi3_path_205 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_204
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,6,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_205

private theorem hi3_path_208 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,1,6,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,1,1,6,6,6,9]) (hi3_excluded_52 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,1,1,6,6,6,9]) (hi3_excluded_52 (highThreePredecessorRows 0))

#print axioms hi3_path_208

private theorem hi3_path_209 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,1,6,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,6,6,6]) (hi3_empty_819 [])
  · exact hi3_path_208

#print axioms hi3_path_209

private theorem hi3_path_210 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_205
  · exact hi3_path_209

#print axioms hi3_path_210

private theorem hi3_path_211 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 1 3
      (hi3_outer_pred 0 [1,6,1,1]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,1]) hi3_step_429 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_201
  · exact hi3_path_210

#print axioms hi3_path_211

private theorem hi3_path_212 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 0 0 2
      (hi3_outer_pred 0 [1,6,1]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1]) hi3_step_427 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_190
  · exact hi3_path_211

#print axioms hi3_path_212

private theorem hi3_path_214 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,1,5,11,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,5,11,11,1,4]) (hi3_excluded_53 (highThreePredecessorRows 0))

#print axioms hi3_path_214

private theorem hi3_path_217 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,5,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,5,11,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,1,5,11,11,1,9]) (hi3_excluded_54 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,1,5,11,11,1,9]) (hi3_excluded_54 (highThreePredecessorRows 0))

#print axioms hi3_path_217

private theorem hi3_path_218 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,11,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1,5,11,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_214
  · exact hi3_path_217

#print axioms hi3_path_218

private theorem hi3_path_219 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,1,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_218
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,5,11,11]) (hi3_empty_816 [])

#print axioms hi3_path_219

private theorem hi3_path_222 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,1,5,11,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,6,1,5,11,15,11,4]) (hi3_excluded_55 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,1,5,11,15,11,9]) (hi3_excluded_57 (highThreePredecessorRows 0))

#print axioms hi3_path_222

private theorem hi3_path_225 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,5,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,5,11,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,11,15,11,8]) (hi3_excluded_56 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,11,15,11,8]) (hi3_excluded_56 (highThreePredecessorRows 0))

#print axioms hi3_path_225

private theorem hi3_path_226 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,1,5,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,1,5,11,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_222
  · exact hi3_path_225

#print axioms hi3_path_226

private theorem hi3_path_229 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,5,11,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,5,11,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,11,15,15,18]) (hi3_excluded_58 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,11,15,15,18]) (hi3_excluded_58 (highThreePredecessorRows 0))

#print axioms hi3_path_229

private theorem hi3_path_230 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,5,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,1,5,11,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,1,5,11,15,15]) (hi3_empty_817 [])
  · exact hi3_path_229

#print axioms hi3_path_230

private theorem hi3_path_231 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,1,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_226
  · exact hi3_path_230

#print axioms hi3_path_231

private theorem hi3_path_232 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 0 1
      (hi3_outer_pred 0 [1,6,1,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 0 1
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,5]) hi3_step_431 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_219
  · exact hi3_path_231

#print axioms hi3_path_232

private theorem hi3_path_235 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,5,16,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,1,5,16,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,5,16,1,1,9]) (hi3_excluded_60 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,5,16,1,1,14]) (hi3_excluded_59 (highThreePredecessorRows 0))

#print axioms hi3_path_235

private theorem hi3_path_236 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_235
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,5,16,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_236

private theorem hi3_path_239 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,5,16,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,5,16,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,1,5,16,1,6,9]) (hi3_excluded_61 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,1,5,16,1,6,9]) (hi3_excluded_61 (highThreePredecessorRows 0))

#print axioms hi3_path_239

private theorem hi3_path_240 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,5,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,5,16,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,5,16,1,6]) (hi3_empty_819 [])
  · exact hi3_path_239

#print axioms hi3_path_240

private theorem hi3_path_241 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_236
  · exact hi3_path_240

#print axioms hi3_path_241

private theorem hi3_path_243 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,1,5,16,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,1,5,16,5,11,14]) (hi3_excluded_62 (highThreePredecessorRows 0))

#print axioms hi3_path_243

private theorem hi3_path_246 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,16,5,11,18]) (hi3_excluded_63 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,16,5,11,18]) (hi3_excluded_63 (highThreePredecessorRows 0))

#print axioms hi3_path_246

private theorem hi3_path_247 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,6,1,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_243
  · exact hi3_path_246

#print axioms hi3_path_247

private theorem hi3_path_250 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,5,16,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,16,5,16,8]) (hi3_excluded_64 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,16,5,16,8]) (hi3_excluded_64 (highThreePredecessorRows 0))

#print axioms hi3_path_250

private theorem hi3_path_251 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,5,16,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,5,16,5,16]) (hi3_empty_820 [])
  · exact hi3_path_250

#print axioms hi3_path_251

private theorem hi3_path_252 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,1,5,16]) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_247
  · exact hi3_path_251

#print axioms hi3_path_252

private theorem hi3_path_253 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 0 [1,6,1,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 1 2
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,5]) hi3_step_432 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_241
  · exact hi3_path_252

#print axioms hi3_path_253

private theorem hi3_path_254 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 0 1 3
      (hi3_outer_pred 0 [1,6,1]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,1]) hi3_step_430 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_232
  · exact hi3_path_253

#print axioms hi3_path_254

private theorem hi3_path_255 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6]) hi3_step_426 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_212
  · exact hi3_path_254

#print axioms hi3_path_255

private theorem hi3_path_257 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,5,11,1,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,11,1,1,11,14]) (hi3_excluded_65 (highThreePredecessorRows 0))

#print axioms hi3_path_257

private theorem hi3_path_260 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,1,1,11,18]) (hi3_excluded_66 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,1,1,11,18]) (hi3_excluded_66 (highThreePredecessorRows 0))

#print axioms hi3_path_260

private theorem hi3_path_261 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_257
  · exact hi3_path_260

#print axioms hi3_path_261

private theorem hi3_path_264 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,1,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,1,1,16,8]) hi3_allowed_74
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,1,1,16,8]) hi3_allowed_74

#print axioms hi3_path_264

private theorem hi3_path_265 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,5,11,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,1,1,16]) (hi3_empty_820 [])
  · exact hi3_path_264

#print axioms hi3_path_265

private theorem hi3_path_266 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,5,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_261
  · exact hi3_path_265

#print axioms hi3_path_266

private theorem hi3_path_269 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,1,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,5,11,1,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,11,1,6,1,9]) (hi3_excluded_68 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,11,1,6,1,14]) (hi3_excluded_67 (highThreePredecessorRows 0))

#print axioms hi3_path_269

private theorem hi3_path_270 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_269
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,1,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_270

private theorem hi3_path_273 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,1,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,11,1,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,11,1,6,6,9]) hi3_allowed_77
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,11,1,6,6,9]) hi3_allowed_77

#print axioms hi3_path_273

private theorem hi3_path_274 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,5,11,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,1,6,6]) (hi3_empty_819 [])
  · exact hi3_path_273

#print axioms hi3_path_274

private theorem hi3_path_275 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,5,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_270
  · exact hi3_path_274

#print axioms hi3_path_275

private theorem hi3_path_276 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 0 2
      (hi3_outer_pred 0 [1,6,5,11]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,11]) hi3_step_435 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_266
  · exact hi3_path_275

#print axioms hi3_path_276

private theorem hi3_path_279 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,5,11,5,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,4]) (hi3_excluded_69 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,9]) hi3_allowed_79

#print axioms hi3_path_279

private theorem hi3_path_282 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,11,5,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,8]) hi3_allowed_80
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,8]) hi3_allowed_80

#print axioms hi3_path_282

private theorem hi3_path_283 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,11,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_279
  · exact hi3_path_282

#print axioms hi3_path_283

private theorem hi3_path_286 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,11,5,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,11,5,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,5,11,15,18]) (hi3_excluded_70 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,15,18]) (hi3_excluded_70 (highThreePredecessorRows 0))

#print axioms hi3_path_286

private theorem hi3_path_287 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,11,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,11,5,11,15]) (hi3_empty_817 [])
  · exact hi3_path_286

#print axioms hi3_path_287

private theorem hi3_path_288 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,5,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_283
  · exact hi3_path_287

#print axioms hi3_path_288

private theorem hi3_path_290 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,5,11,5,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,11,5,16,1,4]) (hi3_excluded_71 (highThreePredecessorRows 0))

#print axioms hi3_path_290

private theorem hi3_path_293 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,11,5,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,11,5,16,1,9]) (hi3_excluded_72 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,11,5,16,1,9]) (hi3_excluded_72 (highThreePredecessorRows 0))

#print axioms hi3_path_293

private theorem hi3_path_294 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,11,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_290
  · exact hi3_path_293

#print axioms hi3_path_294

private theorem hi3_path_295 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,5,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_294
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,5,16]) (hi3_empty_821 [])

#print axioms hi3_path_295

private theorem hi3_path_296 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 1 3
      (hi3_outer_pred 0 [1,6,5,11]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,5,11]) hi3_step_436 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_288
  · exact hi3_path_295

#print axioms hi3_path_296

private theorem hi3_path_297 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 1 0 1
      (hi3_outer_pred 0 [1,6,5]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 1 0 1
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5]) hi3_step_434 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_276
  · exact hi3_path_296

#print axioms hi3_path_297

private theorem hi3_path_300 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,15,11,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,5,15,11,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,15,11,1,1,9]) (hi3_excluded_74 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,15,11,1,1,14]) (hi3_excluded_73 (highThreePredecessorRows 0))

#print axioms hi3_path_300

private theorem hi3_path_301 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_300
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,15,11,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_301

private theorem hi3_path_304 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,15,11,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,15,11,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,15,11,1,6,9]) (hi3_excluded_75 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,15,11,1,6,9]) (hi3_excluded_75 (highThreePredecessorRows 0))

#print axioms hi3_path_304

private theorem hi3_path_305 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,5,15,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,15,11,1,6]) (hi3_empty_819 [])
  · exact hi3_path_304

#print axioms hi3_path_305

private theorem hi3_path_306 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_301
  · exact hi3_path_305

#print axioms hi3_path_306

private theorem hi3_path_308 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,15,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,5,15,11,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,15,11,5,11,14]) (hi3_excluded_76 (highThreePredecessorRows 0))

#print axioms hi3_path_308

private theorem hi3_path_311 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,15,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,11,5,11,18]) (hi3_excluded_77 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,11,5,11,18]) (hi3_excluded_77 (highThreePredecessorRows 0))

#print axioms hi3_path_311

private theorem hi3_path_312 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_308
  · exact hi3_path_311

#print axioms hi3_path_312

private theorem hi3_path_315 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,15,11,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,11,5,16,8]) (hi3_excluded_78 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,11,5,16,8]) (hi3_excluded_78 (highThreePredecessorRows 0))

#print axioms hi3_path_315

private theorem hi3_path_316 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,5,15,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,15,11,5,16]) (hi3_empty_820 [])
  · exact hi3_path_315

#print axioms hi3_path_316

private theorem hi3_path_317 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,5,15,11]) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_312
  · exact hi3_path_316

#print axioms hi3_path_317

private theorem hi3_path_318 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 0 1
      (hi3_outer_pred 0 [1,6,5,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 0 1
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,15]) hi3_step_438 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_306
  · exact hi3_path_317

#print axioms hi3_path_318

private theorem hi3_path_320 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,5,15,15,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,15,15,11,1,4]) (hi3_excluded_79 (highThreePredecessorRows 0))

#print axioms hi3_path_320

private theorem hi3_path_323 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,15,15,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,15,15,11,1,9]) (hi3_excluded_80 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,15,15,11,1,9]) (hi3_excluded_80 (highThreePredecessorRows 0))

#print axioms hi3_path_323

private theorem hi3_path_324 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,15,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_320
  · exact hi3_path_323

#print axioms hi3_path_324

private theorem hi3_path_325 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_324
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,15,11]) (hi3_empty_816 [])

#print axioms hi3_path_325

private theorem hi3_path_328 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,5,15,15,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,4]) (hi3_excluded_81 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,9]) (hi3_excluded_83 (highThreePredecessorRows 0))

#print axioms hi3_path_328

private theorem hi3_path_331 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,15,15,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,8]) (hi3_excluded_82 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,8]) (hi3_excluded_82 (highThreePredecessorRows 0))

#print axioms hi3_path_331

private theorem hi3_path_332 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,15,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_328
  · exact hi3_path_331

#print axioms hi3_path_332

private theorem hi3_path_335 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,15,15,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,15,15,15,18]) (hi3_excluded_84 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,15,18]) (hi3_excluded_84 (highThreePredecessorRows 0))

#print axioms hi3_path_335

private theorem hi3_path_336 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,15,15,15]) (hi3_empty_817 [])
  · exact hi3_path_335

#print axioms hi3_path_336

private theorem hi3_path_337 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_332
  · exact hi3_path_336

#print axioms hi3_path_337

private theorem hi3_path_338 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 1 2
      (hi3_outer_pred 0 [1,6,5,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15]) hi3_step_439 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_325
  · exact hi3_path_337

#print axioms hi3_path_338

private theorem hi3_path_339 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 0 [1,6,5]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5]) hi3_step_437 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_318
  · exact hi3_path_338

#print axioms hi3_path_339

private theorem hi3_path_340 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6]) hi3_step_433 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_297
  · exact hi3_path_339

#print axioms hi3_path_340

private theorem hi3_path_341 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1]) := by
  refine prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_255
  · exact hi3_path_340

#print axioms hi3_path_341

private theorem hi3_path_342 :
    PrefixPortCover [10,6,5,4,5,6,6,12] [] 1 0 0 0 7
      (hi3_outer_pred 0 []) := by
  refine prefix_cons_cover_of_edges 10 [6,5,4,5,6,6,12] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 []) hi3_step_379 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_170
  · exact hi3_path_341

#print axioms hi3_path_342

private theorem hi3_path_345 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,10,10,11,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,10,11,1,1,9]) (hi3_excluded_86 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,10,11,1,1,14]) (hi3_excluded_85 (highThreePredecessorRows 1))

#print axioms hi3_path_345

private theorem hi3_path_346 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_345
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_346

private theorem hi3_path_349 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,10,11,1,6,9]) (hi3_excluded_87 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,10,11,1,6,9]) (hi3_excluded_87 (highThreePredecessorRows 1))

#print axioms hi3_path_349

private theorem hi3_path_350 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,10,11,1,6]) (hi3_empty_819 [])
  · exact hi3_path_349

#print axioms hi3_path_350

private theorem hi3_path_351 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,10,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_346
  · exact hi3_path_350

#print axioms hi3_path_351

private theorem hi3_path_353 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,10,10,11,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,10,11,5,11,14]) (hi3_excluded_88 (highThreePredecessorRows 1))

#print axioms hi3_path_353

private theorem hi3_path_356 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,11,5,11,18]) (hi3_excluded_89 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,11,5,11,18]) (hi3_excluded_89 (highThreePredecessorRows 1))

#print axioms hi3_path_356

private theorem hi3_path_357 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_353
  · exact hi3_path_356

#print axioms hi3_path_357

private theorem hi3_path_360 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,11,5,16,8]) hi3_allowed_101
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,11,5,16,8]) hi3_allowed_101

#print axioms hi3_path_360

private theorem hi3_path_361 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,10,11,5,16]) (hi3_empty_820 [])
  · exact hi3_path_360

#print axioms hi3_path_361

private theorem hi3_path_362 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,10,10,11]) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_357
  · exact hi3_path_361

#print axioms hi3_path_362

private theorem hi3_path_363 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 1 [5,11,10,10]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10]) hi3_step_421 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_351
  · exact hi3_path_362

#print axioms hi3_path_363

private theorem hi3_path_365 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,10,10,15,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,10,15,11,1,4]) (hi3_excluded_90 (highThreePredecessorRows 1))

#print axioms hi3_path_365

private theorem hi3_path_368 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,10,15,11,1,9]) hi3_allowed_103
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,10,15,11,1,9]) hi3_allowed_103

#print axioms hi3_path_368

private theorem hi3_path_369 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_365
  · exact hi3_path_368

#print axioms hi3_path_369

private theorem hi3_path_370 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_369
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,11]) (hi3_empty_816 [])

#print axioms hi3_path_370

private theorem hi3_path_373 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,10,10,15,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,4]) hi3_allowed_104
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,9]) hi3_allowed_105

#print axioms hi3_path_373

private theorem hi3_path_376 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,8]) hi3_allowed_106
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,8]) hi3_allowed_106

#print axioms hi3_path_376

private theorem hi3_path_377 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_373
  · exact hi3_path_376

#print axioms hi3_path_377

private theorem hi3_path_380 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,15,15,15,18]) hi3_allowed_107
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,15,18]) hi3_allowed_107

#print axioms hi3_path_380

private theorem hi3_path_381 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15,15,15]) (hi3_empty_817 [])
  · exact hi3_path_380

#print axioms hi3_path_381

private theorem hi3_path_382 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_377
  · exact hi3_path_381

#print axioms hi3_path_382

private theorem hi3_path_383 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 1 [5,11,10,10]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10]) hi3_step_422 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_370
  · exact hi3_path_382

#print axioms hi3_path_383

private theorem hi3_path_384 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 1 [5,11,10]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 1 0 2
    [(10,1,0),(10,1,1)] (hi3_outer_pred 1 [5,11,10]) hi3_step_442 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_363
  · exact hi3_path_383

#print axioms hi3_path_384

private theorem hi3_path_386 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,10,15,1,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,15,1,1,11,14]) (hi3_excluded_91 (highThreePredecessorRows 1))

#print axioms hi3_path_386

private theorem hi3_path_389 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,1,1,11,18]) (hi3_excluded_92 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,1,1,11,18]) (hi3_excluded_92 (highThreePredecessorRows 1))

#print axioms hi3_path_389

private theorem hi3_path_390 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_386
  · exact hi3_path_389

#print axioms hi3_path_390

private theorem hi3_path_393 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,1,1,16,8]) hi3_allowed_110
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,1,1,16,8]) hi3_allowed_110

#print axioms hi3_path_393

private theorem hi3_path_394 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,1,1,16]) (hi3_empty_820 [])
  · exact hi3_path_393

#print axioms hi3_path_394

private theorem hi3_path_395 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,15,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_390
  · exact hi3_path_394

#print axioms hi3_path_395

private theorem hi3_path_398 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,10,15,1,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,15,1,6,1,9]) (hi3_excluded_94 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,15,1,6,1,14]) (hi3_excluded_93 (highThreePredecessorRows 1))

#print axioms hi3_path_398

private theorem hi3_path_399 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_398
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_399

private theorem hi3_path_402 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,15,1,6,6,9]) hi3_allowed_113
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,15,1,6,6,9]) hi3_allowed_113

#print axioms hi3_path_402

private theorem hi3_path_403 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,1,6,6]) (hi3_empty_819 [])
  · exact hi3_path_402

#print axioms hi3_path_403

private theorem hi3_path_404 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,15,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_399
  · exact hi3_path_403

#print axioms hi3_path_404

private theorem hi3_path_405 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 1 [5,11,10,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 0 1
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,15]) hi3_step_424 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_395
  · exact hi3_path_404

#print axioms hi3_path_405

private theorem hi3_path_408 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,10,15,5,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,4]) (hi3_excluded_95 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,9]) hi3_allowed_115

#print axioms hi3_path_408

private theorem hi3_path_411 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,8]) hi3_allowed_116
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,8]) hi3_allowed_116

#print axioms hi3_path_411

private theorem hi3_path_412 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_408
  · exact hi3_path_411

#print axioms hi3_path_412

private theorem hi3_path_415 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,15,5,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,5,11,15,18]) (hi3_excluded_96 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,15,18]) (hi3_excluded_96 (highThreePredecessorRows 1))

#print axioms hi3_path_415

private theorem hi3_path_416 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,15,5,11,15]) (hi3_empty_817 [])
  · exact hi3_path_415

#print axioms hi3_path_416

private theorem hi3_path_417 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,15,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,15,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_412
  · exact hi3_path_416

#print axioms hi3_path_417

private theorem hi3_path_419 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,10,15,5,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,15,5,16,1,4]) (hi3_excluded_97 (highThreePredecessorRows 1))

#print axioms hi3_path_419

private theorem hi3_path_422 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,15,5,16,1,9]) (hi3_excluded_98 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,15,5,16,1,9]) (hi3_excluded_98 (highThreePredecessorRows 1))

#print axioms hi3_path_422

private theorem hi3_path_423 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_419
  · exact hi3_path_422

#print axioms hi3_path_423

private theorem hi3_path_424 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,15,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,15,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_423
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,5,16]) (hi3_empty_821 [])

#print axioms hi3_path_424

private theorem hi3_path_425 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 1 [5,11,10,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,10,15]) hi3_step_425 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_417
  · exact hi3_path_424

#print axioms hi3_path_425

private theorem hi3_path_426 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 1 [5,11,10]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 1 1 3
    [(15,0,0),(15,0,1)] (hi3_outer_pred 1 [5,11,10]) hi3_step_443 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_405
  · exact hi3_path_425

#print axioms hi3_path_426

private theorem hi3_path_427 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 0 1 0 3
    [(10,1,0),(10,1,1)] (hi3_outer_pred 1 [5,11]) hi3_step_441 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_384
  · exact hi3_path_426

#print axioms hi3_path_427

private theorem hi3_path_429 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,15,0,11,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,0,11,11,1,4]) (hi3_excluded_99 (highThreePredecessorRows 1))

#print axioms hi3_path_429

private theorem hi3_path_432 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,0,11,11,1,9]) (hi3_excluded_100 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,0,11,11,1,9]) (hi3_excluded_100 (highThreePredecessorRows 1))

#print axioms hi3_path_432

private theorem hi3_path_433 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_429
  · exact hi3_path_432

#print axioms hi3_path_433

private theorem hi3_path_434 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,0,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_433
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,11]) (hi3_empty_816 [])

#print axioms hi3_path_434

private theorem hi3_path_437 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,15,0,11,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,4]) (hi3_excluded_101 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,9]) (hi3_excluded_103 (highThreePredecessorRows 1))

#print axioms hi3_path_437

private theorem hi3_path_440 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,8]) (hi3_excluded_102 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,8]) (hi3_excluded_102 (highThreePredecessorRows 1))

#print axioms hi3_path_440

private theorem hi3_path_441 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_437
  · exact hi3_path_440

#print axioms hi3_path_441

private theorem hi3_path_444 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,11,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,11,15,15,18]) (hi3_excluded_104 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,15,18]) (hi3_excluded_104 (highThreePredecessorRows 1))

#print axioms hi3_path_444

private theorem hi3_path_445 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,11,15,15]) (hi3_empty_817 [])
  · exact hi3_path_444

#print axioms hi3_path_445

private theorem hi3_path_446 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,0,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_441
  · exact hi3_path_445

#print axioms hi3_path_446

private theorem hi3_path_447 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 0 2
      (hi3_outer_pred 1 [5,11,15,0]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,0]) hi3_step_383 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_434
  · exact hi3_path_446

#print axioms hi3_path_447

private theorem hi3_path_450 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,15,0,16,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,0,16,1,1,9]) (hi3_excluded_106 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,0,16,1,1,14]) (hi3_excluded_105 (highThreePredecessorRows 1))

#print axioms hi3_path_450

private theorem hi3_path_451 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_450
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_451

private theorem hi3_path_454 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,0,16,1,6,9]) (hi3_excluded_107 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,0,16,1,6,9]) (hi3_excluded_107 (highThreePredecessorRows 1))

#print axioms hi3_path_454

private theorem hi3_path_455 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,0,16,1,6]) (hi3_empty_819 [])
  · exact hi3_path_454

#print axioms hi3_path_455

private theorem hi3_path_456 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,0,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,0,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_451
  · exact hi3_path_455

#print axioms hi3_path_456

private theorem hi3_path_458 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,15,0,16,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,0,16,5,11,14]) (hi3_excluded_108 (highThreePredecessorRows 1))

#print axioms hi3_path_458

private theorem hi3_path_461 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,16,5,11,18]) (hi3_excluded_109 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,16,5,11,18]) (hi3_excluded_109 (highThreePredecessorRows 1))

#print axioms hi3_path_461

private theorem hi3_path_462 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_458
  · exact hi3_path_461

#print axioms hi3_path_462

private theorem hi3_path_465 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,16,5,16,8]) (hi3_excluded_110 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,16,5,16,8]) (hi3_excluded_110 (highThreePredecessorRows 1))

#print axioms hi3_path_465

private theorem hi3_path_466 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,0,16,5,16]) (hi3_empty_820 [])
  · exact hi3_path_465

#print axioms hi3_path_466

private theorem hi3_path_467 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,15,0,16]) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_462
  · exact hi3_path_466

#print axioms hi3_path_467

private theorem hi3_path_468 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 1 3
      (hi3_outer_pred 1 [5,11,15,0]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,0]) hi3_step_398 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_456
  · exact hi3_path_467

#print axioms hi3_path_468

private theorem hi3_path_469 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 1 [5,11,15]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 0 0 1
    [(0,1,0),(0,1,1)] (hi3_outer_pred 1 [5,11,15]) hi3_step_445 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_447
  · exact hi3_path_468

#print axioms hi3_path_469

private theorem hi3_path_472 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,15,5,1,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,4]) (hi3_excluded_111 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,9]) (hi3_excluded_113 (highThreePredecessorRows 1))

#print axioms hi3_path_472

private theorem hi3_path_475 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,8]) (hi3_excluded_112 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,8]) (hi3_excluded_112 (highThreePredecessorRows 1))

#print axioms hi3_path_475

private theorem hi3_path_476 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_472
  · exact hi3_path_475

#print axioms hi3_path_476

private theorem hi3_path_479 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,5,1,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,1,11,15,18]) (hi3_excluded_114 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,15,18]) (hi3_excluded_114 (highThreePredecessorRows 1))

#print axioms hi3_path_479

private theorem hi3_path_480 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,5,1,11,15]) (hi3_empty_817 [])
  · exact hi3_path_479

#print axioms hi3_path_480

private theorem hi3_path_481 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,5,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_476
  · exact hi3_path_480

#print axioms hi3_path_481

private theorem hi3_path_483 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,15,5,1,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,5,1,16,1,4]) (hi3_excluded_115 (highThreePredecessorRows 1))

#print axioms hi3_path_483

private theorem hi3_path_486 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,5,1,16,1,9]) (hi3_excluded_116 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,5,1,16,1,9]) (hi3_excluded_116 (highThreePredecessorRows 1))

#print axioms hi3_path_486

private theorem hi3_path_487 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,1,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_483
  · exact hi3_path_486

#print axioms hi3_path_487

private theorem hi3_path_488 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,5,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_487
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,1,16]) (hi3_empty_821 [])

#print axioms hi3_path_488

private theorem hi3_path_489 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 0 1
      (hi3_outer_pred 1 [5,11,15,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 0 1
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5]) hi3_step_413 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_481
  · exact hi3_path_488

#print axioms hi3_path_489

private theorem hi3_path_491 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,15,5,6,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,5,6,1,11,14]) (hi3_excluded_117 (highThreePredecessorRows 1))

#print axioms hi3_path_491

private theorem hi3_path_494 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,6,1,11,18]) (hi3_excluded_118 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,6,1,11,18]) (hi3_excluded_118 (highThreePredecessorRows 1))

#print axioms hi3_path_494

private theorem hi3_path_495 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_491
  · exact hi3_path_494

#print axioms hi3_path_495

private theorem hi3_path_498 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,6,1,16,8]) (hi3_excluded_119 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,6,1,16,8]) (hi3_excluded_119 (highThreePredecessorRows 1))

#print axioms hi3_path_498

private theorem hi3_path_499 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6,1,16]) (hi3_empty_820 [])
  · exact hi3_path_498

#print axioms hi3_path_499

private theorem hi3_path_500 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_495
  · exact hi3_path_499

#print axioms hi3_path_500

private theorem hi3_path_503 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,15,5,6,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,5,6,6,1,9]) (hi3_excluded_121 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,5,6,6,1,14]) (hi3_excluded_120 (highThreePredecessorRows 1))

#print axioms hi3_path_503

private theorem hi3_path_504 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_503
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_504

private theorem hi3_path_507 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,5,6,6,6,9]) hi3_allowed_143
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,5,6,6,6,9]) hi3_allowed_143

#print axioms hi3_path_507

private theorem hi3_path_508 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6,6,6]) (hi3_empty_819 [])
  · exact hi3_path_507

#print axioms hi3_path_508

private theorem hi3_path_509 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_504
  · exact hi3_path_508

#print axioms hi3_path_509

private theorem hi3_path_510 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 1 [5,11,15,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 1 2
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5]) hi3_step_416 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_500
  · exact hi3_path_509

#print axioms hi3_path_510

private theorem hi3_path_511 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 1 [5,11,15]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 0 1 2
    [(5,0,0),(5,0,1)] (hi3_outer_pred 1 [5,11,15]) hi3_step_446 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_489
  · exact hi3_path_510

#print axioms hi3_path_511

private theorem hi3_path_512 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 0 1 1 4
    [(15,0,0),(15,0,1)] (hi3_outer_pred 1 [5,11]) hi3_step_444 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_469
  · exact hi3_path_511

#print axioms hi3_path_512

private theorem hi3_path_513 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5]) := by
  refine prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_427
  · exact hi3_path_512

#print axioms hi3_path_513

private theorem hi3_path_515 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,0,11,1,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,11,1,1,11,14]) (hi3_excluded_122 (highThreePredecessorRows 1))

#print axioms hi3_path_515

private theorem hi3_path_518 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,1,1,11,18]) (hi3_excluded_123 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,1,1,11,18]) (hi3_excluded_123 (highThreePredecessorRows 1))

#print axioms hi3_path_518

private theorem hi3_path_519 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_515
  · exact hi3_path_518

#print axioms hi3_path_519

private theorem hi3_path_522 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,1,1,16,8]) (hi3_excluded_124 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,1,1,16,8]) (hi3_excluded_124 (highThreePredecessorRows 1))

#print axioms hi3_path_522

private theorem hi3_path_523 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,1,1,16]) (hi3_empty_820 [])
  · exact hi3_path_522

#print axioms hi3_path_523

private theorem hi3_path_524 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_519
  · exact hi3_path_523

#print axioms hi3_path_524

private theorem hi3_path_527 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,0,11,1,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,11,1,6,1,9]) (hi3_excluded_126 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,11,1,6,1,14]) (hi3_excluded_125 (highThreePredecessorRows 1))

#print axioms hi3_path_527

private theorem hi3_path_528 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_527
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_528

private theorem hi3_path_531 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,0,11,1,6,6,9]) (hi3_excluded_127 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,0,11,1,6,6,9]) (hi3_excluded_127 (highThreePredecessorRows 1))

#print axioms hi3_path_531

private theorem hi3_path_532 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,1,6,6]) (hi3_empty_819 [])
  · exact hi3_path_531

#print axioms hi3_path_532

private theorem hi3_path_533 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_528
  · exact hi3_path_532

#print axioms hi3_path_533

private theorem hi3_path_534 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 0 2
      (hi3_outer_pred 1 [5,16,0,11]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,11]) hi3_step_435 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_524
  · exact hi3_path_533

#print axioms hi3_path_534

private theorem hi3_path_537 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,0,11,5,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,4]) (hi3_excluded_128 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,9]) (hi3_excluded_130 (highThreePredecessorRows 1))

#print axioms hi3_path_537

private theorem hi3_path_540 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,8]) (hi3_excluded_129 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,8]) (hi3_excluded_129 (highThreePredecessorRows 1))

#print axioms hi3_path_540

private theorem hi3_path_541 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_537
  · exact hi3_path_540

#print axioms hi3_path_541

private theorem hi3_path_544 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,11,5,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,5,11,15,18]) (hi3_excluded_131 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,15,18]) (hi3_excluded_131 (highThreePredecessorRows 1))

#print axioms hi3_path_544

private theorem hi3_path_545 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,11,5,11,15]) (hi3_empty_817 [])
  · exact hi3_path_544

#print axioms hi3_path_545

private theorem hi3_path_546 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_541
  · exact hi3_path_545

#print axioms hi3_path_546

private theorem hi3_path_548 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,0,11,5,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,11,5,16,1,4]) (hi3_excluded_132 (highThreePredecessorRows 1))

#print axioms hi3_path_548

private theorem hi3_path_551 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,0,11,5,16,1,9]) (hi3_excluded_133 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,0,11,5,16,1,9]) (hi3_excluded_133 (highThreePredecessorRows 1))

#print axioms hi3_path_551

private theorem hi3_path_552 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_548
  · exact hi3_path_551

#print axioms hi3_path_552

private theorem hi3_path_553 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_552
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,5,16]) (hi3_empty_821 [])

#print axioms hi3_path_553

private theorem hi3_path_554 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 1 3
      (hi3_outer_pred 1 [5,16,0,11]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,0,11]) hi3_step_436 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_546
  · exact hi3_path_553

#print axioms hi3_path_554

private theorem hi3_path_555 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 1 0 2
      (hi3_outer_pred 1 [5,16,0]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0]) hi3_step_448 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_534
  · exact hi3_path_554

#print axioms hi3_path_555

private theorem hi3_path_558 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,15,11,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,0,15,11,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,15,11,1,1,9]) (hi3_excluded_135 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,15,11,1,1,14]) (hi3_excluded_134 (highThreePredecessorRows 1))

#print axioms hi3_path_558

private theorem hi3_path_559 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_558
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,15,11,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_559

private theorem hi3_path_562 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,15,11,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,15,11,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,0,15,11,1,6,9]) (hi3_excluded_136 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,0,15,11,1,6,9]) (hi3_excluded_136 (highThreePredecessorRows 1))

#print axioms hi3_path_562

private theorem hi3_path_563 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,15,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,15,11,1,6]) (hi3_empty_819 [])
  · exact hi3_path_562

#print axioms hi3_path_563

private theorem hi3_path_564 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_559
  · exact hi3_path_563

#print axioms hi3_path_564

private theorem hi3_path_566 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,15,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,0,15,11,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,15,11,5,11,14]) (hi3_excluded_137 (highThreePredecessorRows 1))

#print axioms hi3_path_566

private theorem hi3_path_569 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,15,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,15,11,5,11,18]) (hi3_excluded_138 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,15,11,5,11,18]) (hi3_excluded_138 (highThreePredecessorRows 1))

#print axioms hi3_path_569

private theorem hi3_path_570 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,15,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_566
  · exact hi3_path_569

#print axioms hi3_path_570

private theorem hi3_path_573 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,15,11,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,15,11,5,16,8]) (hi3_excluded_139 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,15,11,5,16,8]) (hi3_excluded_139 (highThreePredecessorRows 1))

#print axioms hi3_path_573

private theorem hi3_path_574 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,15,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,15,11,5,16]) (hi3_empty_820 [])
  · exact hi3_path_573

#print axioms hi3_path_574

private theorem hi3_path_575 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,0,15,11]) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_570
  · exact hi3_path_574

#print axioms hi3_path_575

private theorem hi3_path_576 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 0 1
      (hi3_outer_pred 1 [5,16,0,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 0 1
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,15]) hi3_step_438 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_564
  · exact hi3_path_575

#print axioms hi3_path_576

private theorem hi3_path_578 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,0,15,15,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,15,15,11,1,4]) (hi3_excluded_140 (highThreePredecessorRows 1))

#print axioms hi3_path_578

private theorem hi3_path_581 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,15,15,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,0,15,15,11,1,9]) (hi3_excluded_141 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,0,15,15,11,1,9]) (hi3_excluded_141 (highThreePredecessorRows 1))

#print axioms hi3_path_581

private theorem hi3_path_582 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,15,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_578
  · exact hi3_path_581

#print axioms hi3_path_582

private theorem hi3_path_583 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_582
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,15,11]) (hi3_empty_816 [])

#print axioms hi3_path_583

private theorem hi3_path_586 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,0,15,15,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,15,15,15,11,4]) (hi3_excluded_142 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,15,15,15,11,9]) (hi3_excluded_144 (highThreePredecessorRows 1))

#print axioms hi3_path_586

private theorem hi3_path_589 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,15,15,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,15,15,15,11,8]) (hi3_excluded_143 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,15,15,15,11,8]) (hi3_excluded_143 (highThreePredecessorRows 1))

#print axioms hi3_path_589

private theorem hi3_path_590 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,15,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,15,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_586
  · exact hi3_path_589

#print axioms hi3_path_590

private theorem hi3_path_593 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,15,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,15,15,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,15,15,15,15,18]) (hi3_excluded_145 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,15,15,15,15,18]) (hi3_excluded_145 (highThreePredecessorRows 1))

#print axioms hi3_path_593

private theorem hi3_path_594 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,15,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,15,15,15,15]) (hi3_empty_817 [])
  · exact hi3_path_593

#print axioms hi3_path_594

private theorem hi3_path_595 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_590
  · exact hi3_path_594

#print axioms hi3_path_595

private theorem hi3_path_596 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 1 2
      (hi3_outer_pred 1 [5,16,0,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,15]) hi3_step_439 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_583
  · exact hi3_path_595

#print axioms hi3_path_596

private theorem hi3_path_597 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 1 1 3
      (hi3_outer_pred 1 [5,16,0]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0]) hi3_step_449 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_576
  · exact hi3_path_596

#print axioms hi3_path_597

private theorem hi3_path_598 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 1 0 0 2
    [(0,1,0),(0,1,1)] (hi3_outer_pred 1 [5,16]) hi3_step_447 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_555
  · exact hi3_path_597

#print axioms hi3_path_598

private theorem hi3_path_601 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,1,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,5,1,1,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,16,5,1,1,11,11,4]) (hi3_excluded_146 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,5,1,1,11,11,9]) (hi3_excluded_148 (highThreePredecessorRows 1))

#print axioms hi3_path_601

private theorem hi3_path_604 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,1,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,1,1,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,1,1,11,11,8]) (hi3_excluded_147 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,1,1,11,11,8]) (hi3_excluded_147 (highThreePredecessorRows 1))

#print axioms hi3_path_604

private theorem hi3_path_605 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,5,1,1,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_601
  · exact hi3_path_604

#print axioms hi3_path_605

private theorem hi3_path_608 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,1,1,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,1,1,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,1,1,11,15,18]) (hi3_excluded_149 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,1,1,11,15,18]) (hi3_excluded_149 (highThreePredecessorRows 1))

#print axioms hi3_path_608

private theorem hi3_path_609 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,5,1,1,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,5,1,1,11,15]) (hi3_empty_817 [])
  · exact hi3_path_608

#print axioms hi3_path_609

private theorem hi3_path_610 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_605
  · exact hi3_path_609

#print axioms hi3_path_610

private theorem hi3_path_612 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,1,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,5,1,1,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,5,1,1,16,1,4]) (hi3_excluded_150 (highThreePredecessorRows 1))

#print axioms hi3_path_612

private theorem hi3_path_615 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,1,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,1,1,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,5,1,1,16,1,9]) (hi3_excluded_151 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,5,1,1,16,1,9]) (hi3_excluded_151 (highThreePredecessorRows 1))

#print axioms hi3_path_615

private theorem hi3_path_616 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,1,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5,1,1,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_612
  · exact hi3_path_615

#print axioms hi3_path_616

private theorem hi3_path_617 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_616
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,1,16]) (hi3_empty_821 [])

#print axioms hi3_path_617

private theorem hi3_path_618 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 0 2
      (hi3_outer_pred 1 [5,16,5,1]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,1]) hi3_step_428 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_610
  · exact hi3_path_617

#print axioms hi3_path_618

private theorem hi3_path_620 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,5,1,6,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,5,1,6,1,11,14]) (hi3_excluded_152 (highThreePredecessorRows 1))

#print axioms hi3_path_620

private theorem hi3_path_623 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,1,6,1,11,18]) (hi3_excluded_153 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,1,6,1,11,18]) (hi3_excluded_153 (highThreePredecessorRows 1))

#print axioms hi3_path_623

private theorem hi3_path_624 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_620
  · exact hi3_path_623

#print axioms hi3_path_624

private theorem hi3_path_627 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,1,6,1,16,8]) (hi3_excluded_154 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,1,6,1,16,8]) (hi3_excluded_154 (highThreePredecessorRows 1))

#print axioms hi3_path_627

private theorem hi3_path_628 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,1,6,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,6,1,16]) (hi3_empty_820 [])
  · exact hi3_path_627

#print axioms hi3_path_628

private theorem hi3_path_629 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_624
  · exact hi3_path_628

#print axioms hi3_path_629

private theorem hi3_path_632 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,6,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,5,1,6,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,5,1,6,6,1,9]) (hi3_excluded_156 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,16,5,1,6,6,1,14]) (hi3_excluded_155 (highThreePredecessorRows 1))

#print axioms hi3_path_632

private theorem hi3_path_633 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_632
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,6,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_633

private theorem hi3_path_636 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,1,6,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,5,1,6,6,6,9]) (hi3_excluded_157 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,5,1,6,6,6,9]) (hi3_excluded_157 (highThreePredecessorRows 1))

#print axioms hi3_path_636

private theorem hi3_path_637 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,1,6,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,6,6,6]) (hi3_empty_819 [])
  · exact hi3_path_636

#print axioms hi3_path_637

private theorem hi3_path_638 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_633
  · exact hi3_path_637

#print axioms hi3_path_638

private theorem hi3_path_639 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 1 3
      (hi3_outer_pred 1 [5,16,5,1]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,1]) hi3_step_429 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_629
  · exact hi3_path_638

#print axioms hi3_path_639

private theorem hi3_path_640 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 0 0 1
      (hi3_outer_pred 1 [5,16,5]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 0 0 1
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5]) hi3_step_451 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_618
  · exact hi3_path_639

#print axioms hi3_path_640

private theorem hi3_path_642 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,5,5,11,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,5,5,11,11,1,4]) (hi3_excluded_158 (highThreePredecessorRows 1))

#print axioms hi3_path_642

private theorem hi3_path_645 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,5,11,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,5,5,11,11,1,9]) (hi3_excluded_159 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,5,5,11,11,1,9]) (hi3_excluded_159 (highThreePredecessorRows 1))

#print axioms hi3_path_645

private theorem hi3_path_646 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,11,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5,5,11,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_642
  · exact hi3_path_645

#print axioms hi3_path_646

private theorem hi3_path_647 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,5,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_646
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,11,11]) (hi3_empty_816 [])

#print axioms hi3_path_647

private theorem hi3_path_650 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,5,5,11,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,16,5,5,11,15,11,4]) (hi3_excluded_160 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,5,5,11,15,11,9]) (hi3_excluded_162 (highThreePredecessorRows 1))

#print axioms hi3_path_650

private theorem hi3_path_653 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,5,11,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,5,11,15,11,8]) (hi3_excluded_161 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,5,11,15,11,8]) (hi3_excluded_161 (highThreePredecessorRows 1))

#print axioms hi3_path_653

private theorem hi3_path_654 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,5,5,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,5,5,11,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_650
  · exact hi3_path_653

#print axioms hi3_path_654

private theorem hi3_path_657 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,5,11,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,5,11,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,5,11,15,15,18]) (hi3_excluded_163 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,5,11,15,15,18]) (hi3_excluded_163 (highThreePredecessorRows 1))

#print axioms hi3_path_657

private theorem hi3_path_658 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,5,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,5,5,11,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,5,5,11,15,15]) (hi3_empty_817 [])
  · exact hi3_path_657

#print axioms hi3_path_658

private theorem hi3_path_659 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,5,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_654
  · exact hi3_path_658

#print axioms hi3_path_659

private theorem hi3_path_660 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 0 1
      (hi3_outer_pred 1 [5,16,5,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 0 1
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,5]) hi3_step_431 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_647
  · exact hi3_path_659

#print axioms hi3_path_660

private theorem hi3_path_663 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,5,16,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,5,5,16,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,5,5,16,1,1,9]) (hi3_excluded_165 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,16,5,5,16,1,1,14]) (hi3_excluded_164 (highThreePredecessorRows 1))

#print axioms hi3_path_663

private theorem hi3_path_664 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_663
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,5,16,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_664

private theorem hi3_path_667 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,5,5,16,1,6,9]) (hi3_excluded_166 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,5,5,16,1,6,9]) (hi3_excluded_166 (highThreePredecessorRows 1))

#print axioms hi3_path_667

private theorem hi3_path_668 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,5,16,1,6]) (hi3_empty_819 [])
  · exact hi3_path_667

#print axioms hi3_path_668

private theorem hi3_path_669 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_664
  · exact hi3_path_668

#print axioms hi3_path_669

private theorem hi3_path_671 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,5,5,16,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,5,5,16,5,11,14]) (hi3_excluded_167 (highThreePredecessorRows 1))

#print axioms hi3_path_671

private theorem hi3_path_674 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,5,16,5,11,18]) (hi3_excluded_168 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,5,16,5,11,18]) (hi3_excluded_168 (highThreePredecessorRows 1))

#print axioms hi3_path_674

private theorem hi3_path_675 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,5,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_671
  · exact hi3_path_674

#print axioms hi3_path_675

private theorem hi3_path_678 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,5,16,5,16,8]) (hi3_excluded_169 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,5,16,5,16,8]) (hi3_excluded_169 (highThreePredecessorRows 1))

#print axioms hi3_path_678

private theorem hi3_path_679 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,5,16,5,16]) (hi3_empty_820 [])
  · exact hi3_path_678

#print axioms hi3_path_679

private theorem hi3_path_680 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,5,5,16]) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_675
  · exact hi3_path_679

#print axioms hi3_path_680

private theorem hi3_path_681 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 1 [5,16,5,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 1 2
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,5]) hi3_step_432 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_669
  · exact hi3_path_680

#print axioms hi3_path_681

private theorem hi3_path_682 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 1 [5,16,5]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,5]) hi3_step_452 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_660
  · exact hi3_path_681

#print axioms hi3_path_682

private theorem hi3_path_683 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 1 0 1 3
    [(5,0,0),(5,0,1)] (hi3_outer_pred 1 [5,16]) hi3_step_450 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_640
  · exact hi3_path_682

#print axioms hi3_path_683

private theorem hi3_path_684 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5]) := by
  refine prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_598
  · exact hi3_path_683

#print axioms hi3_path_684

private theorem hi3_path_685 :
    PrefixPortCover [10,6,5,4,5,6,6,12] [] 1 0 0 1 8
      (hi3_outer_pred 1 []) := by
  refine prefix_cons_cover_of_edges 10 [6,5,4,5,6,6,12] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 []) hi3_step_440 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_513
  · exact hi3_path_684

#print axioms hi3_path_685

/-- Two finite checks, indexed by the actual reflected phase28 image port.
No source suffix or terminal is replaced by an unconstrained surrogate. -/
theorem phase26_phase28_high_three_prefix_check
    (s : Nat) (hs : s≤1) :
    ((prefixPreimages highThreeTargetPrefix [] 1 0 0 s (7+s)).filter
      phase26PrefixPossible).all
        (fun ys => decide (ys∈highThreePredecessorRows s))=true := by
  have hCases : s=0 ∨ s=1 := by omega
  rcases hCases with rfl | rfl
  · exact hi3_filter_check_of_ports highThreeTargetPrefix [] 1 0 0 0 7
      (highThreePredecessorRows 0) phase26PrefixPossible hi3_path_342
  · exact hi3_filter_check_of_ports highThreeTargetPrefix [] 1 0 0 1 8
      (highThreePredecessorRows 1) phase26PrefixPossible hi3_path_685

/-- The same complete intermediate word T is used in both maps.
The result keeps both original maps and records the actual image port
together with its eleven necessary eight-cell prefixes. -/
theorem complete_phase26_phase28_high_three_prefix_rows
    (X T R : List Nat)
    (hX : bounded X) (hT : bounded T)
    (hGX : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hGT : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hXr : exitCarry X.reverse 0=0)
    (hTr : exitCarry T.reverse 1=0)
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16])
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10]) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16]) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10]) ∧
    ((exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=0 ∧
      T.take 8∈highThreePredecessorsLow) ∨
     (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 ∧
      T.take 8∈highThreePredecessorsHigh)) := by
  have hTlength : highThreeTargetPrefix.length≤T.length := by
    have he := congrArg List.length h28
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,highThreeTargetPrefix,
      List.length_cons,List.length_nil] at he ⊢
    omega
  have hLengths : X.length=T.length := by
    have he := congrArg List.length h26
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hTakeLength : (T.take 8).length≤X.length := by
    have he := congrArg List.length (List.take_append_drop 8 T)
    simp only [List.length_append] at he
    omega
  have h26cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T.take 8++(T.drop 8++[16]) := by
    rw [h26,←List.append_assoc,List.take_append_drop]
  have h26cover := prefix_preimages_cover
    X [] (T.take 8) (T.drop 8++[16]) 0 0 0 0 0 8
    hX hGX (by decide) (by decide) (by decide) (by decide)
    hTakeLength ⟨X,by simp only [List.nil_append]⟩ h26cut
  have h26port :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0≤1 :=
    exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0
      (by decide) (fun a ha => hGX a (List.mem_reverse.mp ha))
  have h26cases :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=0 ∨
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1 := by
    omega
  have hPossible :
      prefixPreimages (T.take 8) [] 0 0 0 0 0≠[] ∨
      prefixPreimages (T.take 8) [] 0 0 0 1 0≠[] := by
    rcases h26cases with h0 | h1
    · left
      intro he
      simpa only [hXr,h0,he,List.not_mem_nil] using h26cover
    · right
      intro he
      simpa only [hXr,h1,he,List.not_mem_nil] using h26cover
  have h28port :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1≤1 :=
    exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1
      (by decide) (fun a ha => hGT a (List.mem_reverse.mp ha))
  have h28cover := prefix_preimages_cover
    T [] highThreeTargetPrefix (R++[10]) 1 1 0 1
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4
    hT hGT (by decide) (by decide) (by decide) (by decide)
    hTlength ⟨T,by simp only [List.nil_append]⟩
    (by simpa only [List.append_assoc] using h28)
  have hInput :
      T.take 8∈prefixPreimages highThreeTargetPrefix [] 1 0 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) := by
    simpa only [hTr,highThreeTargetPrefix,
      List.length_cons,List.length_nil] using h28cover
  have hFilter :
      T.take 8∈
        (prefixPreimages highThreeTargetPrefix [] 1 0 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)
          (7+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)).filter
          phase26PrefixPossible := by
    exact List.mem_filter.mpr ⟨hInput,decide_eq_true hPossible⟩
  have hRows :
      T.take 8∈highThreePredecessorRows
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) :=
    of_decide_eq_true ((List.all_eq_true.mp
      (phase26_phase28_high_three_prefix_check _ h28port)) _ hFilter)
  refine ⟨h26,h28,?_⟩
  have hCases :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=0 ∨
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 := by
    omega
  rcases hCases with h0 | h1
  · exact Or.inl ⟨h0,by simpa only [h0,highThreePredecessorRows] using hRows⟩
  · exact Or.inr ⟨h1,by simpa only [h1,highThreePredecessorRows] using hRows⟩

#print axioms phase26_phase28_high_three_prefix_check
#print axioms complete_phase26_phase28_high_three_prefix_rows
end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
