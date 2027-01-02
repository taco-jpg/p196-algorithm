import P196.VerticalStack.PrebadgeCausalSupport

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/- Fixed original witnesses only. The source supplies one initialized
representative and a different same-profile candidate's genuine two-scan
causal witness. It does not assert high closure, a low exit, or P196. -/

def commonPrefix : List Nat := [3,11,3,1,11,30,21,1,2,2,15,0,1,0,43,3,38,2]

def commonContext : List Nat := [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]

def leftStem : List Nat := [15,1,0,32,3,27,2,4,0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1]

def rightStem : List Nat := [4,1,1,34,0,30,2,23,3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1]

def initialGrowths : List Nat := [0,1,0,1,0,0,1,1,1,0,0,0,1,0,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0]

def initialCodes : List Nat := [1,40,1,27,1,0,32,14,24,0,1,1,25,0,0,0,41,1,40,1,27,0,0,41,1,40,1,27,0,0,41,1,40,0,37,1,0,28,0,35,0,1,0,35,1,0,0,26,0,1,27,0,0,41,1,29,1,27,0,1,31,1,31,1,31,0,41,1,29,1,27,1]

def deadPrefix : List Nat := [3,11,3,1,11,30,21,1,2,2,15,0,1,0,43,3,38,2,15]

def middleCodes : List Nat := [11,39,3,0,0,29,1,3,0,28,2,34,0,13,1,1,34,0,4,0,29,3,24,0,0,19,2,18,3,11,1,2,14,2,1,35,0,29,2,1,3,15,0,2,1,0,43,3,35,1,28,0,3,24,0,38,3,6,3,9,2,18,3,6,2]

def targetCodes : List Nat := [3,0,0,12,3,3,1,5,0,27,0,23,3,2,24,0,6,0,8,3,6,0,1,27,1,32,3,10,2,1,39,0,1,34,0,6,0,3,3,37,0,1,3,0,32,3,32,3,5,1,3,12,0,43,3,23,3,6,0,40,3,15,0]

def leftRest : List Nat := leftStem ++ commonContext

def rightRest : List Nat := rightStem ++ commonContext

def leftCodes : List Nat := commonPrefix ++ leftRest

def rightCodes : List Nat := commonPrefix ++ rightRest

def leftPorts : List State := leftCodes.map portCode

def rightPorts : List State := rightCodes.map portCode

def middlePorts : List State := middleCodes.map portCode

def targetPorts : List State := targetCodes.map portCode

def initialPorts : List State := initialCodes.map portCode

private theorem initial_growth_bounded (g : Nat) (hg : g ∈ initialGrowths) : g ≤ 1 := by
  simp only [initialGrowths,List.mem_cons,List.mem_singleton] at hg
  omega

theorem initial_stack : initStack (initialGrowths.map initial) := by
  intro p hp
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
  exact ⟨g,initial_growth_bounded g hg,rfl⟩

theorem initial_column : Column (initialGrowths.map initial) 7 initialPorts 9 := by
  exact (Column.cons (by decide : Transition (initial 0) 7 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 15 (portCode 40))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 13 (portCode 27))
      (Column.cons (by decide : Transition (initial 0) 4 (portCode 1))
      (Column.cons (by decide : Transition (initial 0) 9 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 18 (portCode 32))
      (Column.cons (by decide : Transition (initial 1) 9 (portCode 14))
      (Column.cons (by decide : Transition (initial 1) 10 (portCode 24))
      (Column.cons (by decide : Transition (initial 0) 1 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 2 (portCode 1))
      (Column.cons (by decide : Transition (initial 0) 5 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 11 (portCode 25))
      (Column.cons (by decide : Transition (initial 0) 2 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 4 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 16 (portCode 41))
      (Column.cons (by decide : Transition (initial 0) 7 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 15 (portCode 40))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 13 (portCode 27))
      (Column.cons (by decide : Transition (initial 0) 4 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 16 (portCode 41))
      (Column.cons (by decide : Transition (initial 0) 7 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 15 (portCode 40))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 13 (portCode 27))
      (Column.cons (by decide : Transition (initial 0) 4 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 16 (portCode 41))
      (Column.cons (by decide : Transition (initial 0) 7 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 15 (portCode 40))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 12 (portCode 37))
      (Column.cons (by decide : Transition (initial 0) 3 (portCode 1))
      (Column.cons (by decide : Transition (initial 0) 7 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 14 (portCode 28))
      (Column.cons (by decide : Transition (initial 0) 5 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 10 (portCode 35))
      (Column.cons (by decide : Transition (initial 0) 1 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 2 (portCode 1))
      (Column.cons (by decide : Transition (initial 0) 5 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 10 (portCode 35))
      (Column.cons (by decide : Transition (initial 0) 1 (portCode 1))
      (Column.cons (by decide : Transition (initial 0) 3 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 12 (portCode 26))
      (Column.cons (by decide : Transition (initial 0) 3 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 13 (portCode 27))
      (Column.cons (by decide : Transition (initial 0) 4 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 16 (portCode 41))
      (Column.cons (by decide : Transition (initial 0) 7 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 15 (portCode 29))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 13 (portCode 27))
      (Column.cons (by decide : Transition (initial 0) 4 (portCode 0))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 17 (portCode 31))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 17 (portCode 31))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 17 (portCode 31))
      (Column.cons (by decide : Transition (initial 0) 8 (portCode 0))
      (Column.cons (by decide : Transition (initial 1) 16 (portCode 41))
      (Column.cons (by decide : Transition (initial 0) 7 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 15 (portCode 29))
      (Column.cons (by decide : Transition (initial 0) 6 (portCode 1))
      (Column.cons (by decide : Transition (initial 1) 13 (portCode 27))
      (Column.cons (by decide : Transition (initial 0) 4 (portCode 1))
      (Column.nil 9)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem initial_first_scan : Scan (.center (some 18)) initialPorts (.pair 2) leftPorts := by
  exact (Scan.terminal (by decide : Terminal (portCode 1) (some 18))
      (Scan.terminal (by decide : Terminal (portCode 40) (some 16))
      (Scan.pair (by decide : Transition (portCode 1) 13 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 27) 7 (portCode 11))
      (Scan.pair (by decide : Transition (portCode 1) 11 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 0) 3 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 32) 7 (portCode 11))
      (Scan.pair (by decide : Transition (portCode 14) 16 (portCode 30))
      (Scan.pair (by decide : Transition (portCode 24) 6 (portCode 21))
      (Scan.pair (by decide : Transition (portCode 0) 7 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 1) 15 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 1) 10 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 25) 0 (portCode 15))
      (Scan.pair (by decide : Transition (portCode 0) 2 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 0) 4 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 0) 9 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 41) 18 (portCode 43))
      (Scan.pair (by decide : Transition (portCode 1) 16 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 40) 13 (portCode 38))
      (Scan.pair (by decide : Transition (portCode 1) 10 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 27) 0 (portCode 15))
      (Scan.pair (by decide : Transition (portCode 0) 4 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 0) 9 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 41) 18 (portCode 32))
      (Scan.pair (by decide : Transition (portCode 1) 16 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 40) 13 (portCode 27))
      (Scan.pair (by decide : Transition (portCode 1) 10 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 27) 0 (portCode 4))
      (Scan.pair (by decide : Transition (portCode 0) 4 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 0) 8 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 41) 17 (portCode 42))
      (Scan.pair (by decide : Transition (portCode 1) 15 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 40) 11 (portCode 36))
      (Scan.pair (by decide : Transition (portCode 0) 8 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 37) 16 (portCode 41))
      (Scan.pair (by decide : Transition (portCode 1) 10 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 0) 1 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 28) 2 (portCode 17))
      (Scan.pair (by decide : Transition (portCode 0) 7 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 35) 15 (portCode 29))
      (Scan.pair (by decide : Transition (portCode 0) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 1) 14 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 0) 9 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 35) 18 (portCode 43))
      (Scan.pair (by decide : Transition (portCode 1) 10 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 0) 0 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 0) 0 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 26) 1 (portCode 16))
      (Scan.pair (by decide : Transition (portCode 0) 4 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 1) 9 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 27) 9 (portCode 33))
      (Scan.pair (by decide : Transition (portCode 0) 3 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 0) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 41) 14 (portCode 39))
      (Scan.pair (by decide : Transition (portCode 1) 12 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 29) 5 (portCode 20))
      (Scan.pair (by decide : Transition (portCode 1) 11 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 27) 2 (portCode 17))
      (Scan.pair (by decide : Transition (portCode 0) 6 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 1) 12 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 31) 5 (portCode 20))
      (Scan.pair (by decide : Transition (portCode 1) 13 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 31) 6 (portCode 21))
      (Scan.pair (by decide : Transition (portCode 1) 14 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 31) 9 (portCode 33))
      (Scan.pair (by decide : Transition (portCode 0) 7 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 41) 15 (portCode 29))
      (Scan.pair (by decide : Transition (portCode 1) 13 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 29) 7 (portCode 11))
      (Scan.pair (by decide : Transition (portCode 1) 13 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 27) 7 (portCode 11))
      (Scan.pair (by decide : Transition (portCode 1) 11 (portCode 2))
      (Scan.nil (Signal.pair 2))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem initialized_representative :
    ∃ ini ps, initStack ini ∧ Column ini 7 ps 9 ∧
      Scan (.center (some 18)) ps (.pair 2) leftPorts :=
  ⟨_,_,initial_stack,initial_column,initial_first_scan⟩

private theorem left_row_0 : Row (portCode 3) [] none [] none := by
  exact (Row.done (by decide : Terminal (portCode 3) none))

private theorem left_row_1 : Row (portCode 11) [] none [] (some 14) := by
  exact (Row.done (by decide : Terminal (portCode 11) none))

private theorem left_row_2 : Row (portCode 3) [] (some 14) [] (some 10) := by
  exact (Row.done (by decide : Terminal (portCode 3) (some 14)))

private theorem left_row_3 : Row (portCode 1) [] (some 10) [] (some 0) := by
  exact (Row.done (by decide : Terminal (portCode 1) (some 10)))

private theorem left_row_4 : Row (portCode 11) [] (some 0) [7] none := by
  exact (Row.done (by decide : Terminal (portCode 11) (some 0)))

private theorem left_row_5 : Row (portCode 30) [7] none [14] (some 14) := by
  exact (Row.cons (by decide : Transition (portCode 30) 7 (portCode 11))
      (Row.done (by decide : Terminal (portCode 11) none)))

private theorem left_row_6 : Row (portCode 21) [14] (some 14) [11,10] none := by
  exact (Row.cons (by decide : Transition (portCode 21) 14 (portCode 39))
      (Row.done (by decide : Terminal (portCode 39) (some 14))))

private theorem left_row_7 : Row (portCode 1) [11,10] none [3,2] none := by
  exact (Row.cons (by decide : Transition (portCode 1) 11 (portCode 3))
      (Row.cons (by decide : Transition (portCode 3) 10 (portCode 3))
      (Row.done (by decide : Terminal (portCode 3) none))))

private theorem left_row_8 : Row (portCode 2) [3,2] none [7,4] none := by
  exact (Row.cons (by decide : Transition (portCode 2) 3 (portCode 0))
      (Row.cons (by decide : Transition (portCode 0) 2 (portCode 0))
      (Row.done (by decide : Terminal (portCode 0) none))))

private theorem left_row_9 : Row (portCode 2) [7,4] none [15,8] none := by
  exact (Row.cons (by decide : Transition (portCode 2) 7 (portCode 0))
      (Row.cons (by decide : Transition (portCode 0) 4 (portCode 0))
      (Row.done (by decide : Terminal (portCode 0) none))))

private theorem left_row_10 : Row (portCode 15) [15,8] none [6,14] (some 16) := by
  exact (Row.cons (by decide : Transition (portCode 15) 15 (portCode 29))
      (Row.cons (by decide : Transition (portCode 29) 8 (portCode 12))
      (Row.done (by decide : Terminal (portCode 12) none))))

private theorem left_row_11 : Row (portCode 0) [6,14] (some 16) [13,9] (some 14) := by
  exact (Row.cons (by decide : Transition (portCode 0) 6 (portCode 1))
      (Row.cons (by decide : Transition (portCode 1) 14 (portCode 3))
      (Row.done (by decide : Terminal (portCode 3) (some 16)))))

private theorem left_row_12 : Row (portCode 1) [13,9] (some 14) [7,0] (some 10) := by
  exact (Row.cons (by decide : Transition (portCode 1) 13 (portCode 3))
      (Row.cons (by decide : Transition (portCode 3) 9 (portCode 3))
      (Row.done (by decide : Terminal (portCode 3) (some 14)))))

private theorem left_row_13 : Row (portCode 0) [7,0] (some 10) [14,1] (some 0) := by
  exact (Row.cons (by decide : Transition (portCode 0) 7 (portCode 0))
      (Row.cons (by decide : Transition (portCode 0) 0 (portCode 1))
      (Row.done (by decide : Terminal (portCode 1) (some 10)))))

private theorem left_row_14 : Row (portCode 43) [14,1] (some 0) [14,6,1] none := by
  exact (Row.cons (by decide : Transition (portCode 43) 14 (portCode 28))
      (Row.cons (by decide : Transition (portCode 28) 1 (portCode 5))
      (Row.done (by decide : Terminal (portCode 5) (some 0)))))

private theorem left_row_15 : Row (portCode 3) [14,6,1] none [9,13,2] none := by
  exact (Row.cons (by decide : Transition (portCode 3) 14 (portCode 2))
      (Row.cons (by decide : Transition (portCode 2) 6 (portCode 0))
      (Row.cons (by decide : Transition (portCode 0) 1 (portCode 0))
      (Row.done (by decide : Terminal (portCode 0) none)))))

private theorem left_row_16 : Row (portCode 38) [9,13,2] none [4,4,6] (some 4) := by
  exact (Row.cons (by decide : Transition (portCode 38) 9 (portCode 34))
      (Row.cons (by decide : Transition (portCode 34) 13 (portCode 27))
      (Row.cons (by decide : Transition (portCode 27) 2 (portCode 6))
      (Row.done (by decide : Terminal (portCode 6) none)))))

private theorem left_row_17 : Row (portCode 2) [4,4,6] (some 4) [9,8,12] (some 8) := by
  exact (Row.cons (by decide : Transition (portCode 2) 4 (portCode 0))
      (Row.cons (by decide : Transition (portCode 0) 4 (portCode 0))
      (Row.cons (by decide : Transition (portCode 0) 6 (portCode 0))
      (Row.done (by decide : Terminal (portCode 0) (some 4))))))

private theorem incompatible_row : Row (portCode 5) [9,8,12] (some 8) [10,17,11,11] none := by
  exact (Row.cons (by decide : Transition (portCode 5) 9 (portCode 13))
      (Row.cons (by decide : Transition (portCode 13) 8 (portCode 23))
      (Row.cons (by decide : Transition (portCode 23) 12 (portCode 26))
      (Row.done (by decide : Terminal (portCode 26) (some 8))))))

private theorem strip_four {p : State} {ps : List State} {xs ys : List Nat}
    {c d : Option Nat} {v : CausalView}
    (hr : Row p xs c ys d)
    (ht : CausalTrace 4 (p::ps) (.full xs c) v) :
    CausalTrace 4 ps (causalView 4 ys d) v := by
  cases ht with
  | cons hs ht =>
    cases hs with
    | full hr' =>
      obtain ⟨rfl,rfl⟩ := row_output_unique hr' hr
      exact ht

theorem dead_prefix_excludes (rest : List State) (v : CausalView) :
    ¬ CausalTrace 4 (deadPrefix.map portCode ++ rest) (.full [] none) v := by
  intro h
  have h1 := strip_four left_row_0 h
  have h2 := strip_four left_row_1 h1
  have h3 := strip_four left_row_2 h2
  have h4 := strip_four left_row_3 h3
  have h5 := strip_four left_row_4 h4
  have h6 := strip_four left_row_5 h5
  have h7 := strip_four left_row_6 h6
  have h8 := strip_four left_row_7 h7
  have h9 := strip_four left_row_8 h8
  have h10 := strip_four left_row_9 h9
  have h11 := strip_four left_row_10 h10
  have h12 := strip_four left_row_11 h11
  have h13 := strip_four left_row_12 h12
  have h14 := strip_four left_row_13 h13
  have h15 := strip_four left_row_14 h14
  have h16 := strip_four left_row_15 h15
  have h17 := strip_four left_row_16 h16
  have h18 := strip_four left_row_17 h17
  cases h18 with
  | cons hs ht =>
    cases hs with
    | full hr =>
      have hh := row_high_unique hr incompatible_row (by rfl)
      change (1 : Nat) = 0 at hh
      omega

theorem left_no_depth_four (v : CausalView) :
    ¬ CausalTrace 4 leftPorts (.full [] none) v := by
  intro h
  have he : leftPorts = deadPrefix.map portCode ++ (leftCodes.drop 19).map portCode := by rfl
  exact dead_prefix_excludes _ v (he ▸ h)

theorem right_first_scan : Scan (.center none) rightPorts (.pair 9) middlePorts := by
  exact (Scan.terminal (by decide : Terminal (portCode 3) none)
      (Scan.terminal (by decide : Terminal (portCode 11) none)
      (Scan.terminal (by decide : Terminal (portCode 3) (some 14))
      (Scan.terminal (by decide : Terminal (portCode 1) (some 10))
      (Scan.terminal (by decide : Terminal (portCode 11) (some 0))
      (Scan.pair (by decide : Transition (portCode 30) 7 (portCode 11))
      (Scan.pair (by decide : Transition (portCode 21) 14 (portCode 39))
      (Scan.pair (by decide : Transition (portCode 1) 11 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 2) 3 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 2) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 15) 15 (portCode 29))
      (Scan.pair (by decide : Transition (portCode 0) 6 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 1) 13 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 0) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 43) 14 (portCode 28))
      (Scan.pair (by decide : Transition (portCode 3) 14 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 38) 9 (portCode 34))
      (Scan.pair (by decide : Transition (portCode 2) 4 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 4) 9 (portCode 13))
      (Scan.pair (by decide : Transition (portCode 1) 9 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 1) 9 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 34) 9 (portCode 34))
      (Scan.pair (by decide : Transition (portCode 0) 0 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 30) 0 (portCode 4))
      (Scan.pair (by decide : Transition (portCode 2) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 23) 15 (portCode 29))
      (Scan.pair (by decide : Transition (portCode 3) 14 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 34) 10 (portCode 24))
      (Scan.pair (by decide : Transition (portCode 0) 1 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 0) 2 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 30) 4 (portCode 19))
      (Scan.pair (by decide : Transition (portCode 3) 11 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 33) 3 (portCode 18))
      (Scan.pair (by decide : Transition (portCode 1) 13 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 25) 7 (portCode 11))
      (Scan.pair (by decide : Transition (portCode 1) 9 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 2) 9 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 17) 9 (portCode 14))
      (Scan.pair (by decide : Transition (portCode 1) 12 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 2) 4 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 21) 10 (portCode 35))
      (Scan.pair (by decide : Transition (portCode 2) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 23) 15 (portCode 29))
      (Scan.pair (by decide : Transition (portCode 3) 14 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 1) 9 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 3) 9 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 8) 0 (portCode 15))
      (Scan.pair (by decide : Transition (portCode 2) 4 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 2) 9 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 1) 9 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 0) 9 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 39) 18 (portCode 43))
      (Scan.pair (by decide : Transition (portCode 3) 14 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 20) 10 (portCode 35))
      (Scan.pair (by decide : Transition (portCode 2) 6 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 17) 14 (portCode 28))
      (Scan.pair (by decide : Transition (portCode 0) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 3) 14 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 20) 10 (portCode 24))
      (Scan.pair (by decide : Transition (portCode 2) 6 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 21) 13 (portCode 38))
      (Scan.pair (by decide : Transition (portCode 3) 10 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 33) 2 (portCode 6))
      (Scan.pair (by decide : Transition (portCode 1) 12 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 29) 5 (portCode 9))
      (Scan.pair (by decide : Transition (portCode 3) 11 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 11) 3 (portCode 18))
      (Scan.pair (by decide : Transition (portCode 3) 10 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 11) 2 (portCode 6))
      (Scan.pair (by decide : Transition (portCode 2) 9 (portCode 2))
      (Scan.nil (Signal.pair 9))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem right_second_scan : Scan (.center none) middlePorts (.pair 5) targetPorts := by
  exact (Scan.terminal (by decide : Terminal (portCode 11) none)
      (Scan.terminal (by decide : Terminal (portCode 39) (some 14))
      (Scan.pair (by decide : Transition (portCode 3) 10 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 0) 2 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 0) 4 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 29) 8 (portCode 12))
      (Scan.pair (by decide : Transition (portCode 1) 14 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 3) 9 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 0) 0 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 28) 1 (portCode 5))
      (Scan.pair (by decide : Transition (portCode 2) 6 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 34) 13 (portCode 27))
      (Scan.pair (by decide : Transition (portCode 0) 4 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 13) 8 (portCode 23))
      (Scan.pair (by decide : Transition (portCode 1) 17 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 1) 15 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 34) 10 (portCode 24))
      (Scan.pair (by decide : Transition (portCode 0) 1 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 4) 2 (portCode 6))
      (Scan.pair (by decide : Transition (portCode 0) 2 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 29) 4 (portCode 8))
      (Scan.pair (by decide : Transition (portCode 3) 10 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 24) 2 (portCode 6))
      (Scan.pair (by decide : Transition (portCode 0) 3 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 0) 6 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 19) 13 (portCode 27))
      (Scan.pair (by decide : Transition (portCode 2) 8 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 18) 18 (portCode 32))
      (Scan.pair (by decide : Transition (portCode 3) 12 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 11) 6 (portCode 10))
      (Scan.pair (by decide : Transition (portCode 1) 13 (portCode 2))
      (Scan.pair (by decide : Transition (portCode 2) 6 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 14) 14 (portCode 39))
      (Scan.pair (by decide : Transition (portCode 2) 4 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 1) 9 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 35) 9 (portCode 34))
      (Scan.pair (by decide : Transition (portCode 0) 1 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 29) 2 (portCode 6))
      (Scan.pair (by decide : Transition (portCode 2) 8 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 1) 17 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 3) 15 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 15) 12 (portCode 37))
      (Scan.pair (by decide : Transition (portCode 0) 3 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 2) 6 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 1) 14 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 0) 9 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 43) 18 (portCode 32))
      (Scan.pair (by decide : Transition (portCode 3) 18 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 35) 18 (portCode 32))
      (Scan.pair (by decide : Transition (portCode 1) 10 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 28) 1 (portCode 5))
      (Scan.pair (by decide : Transition (portCode 0) 6 (portCode 1))
      (Scan.pair (by decide : Transition (portCode 3) 13 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 24) 8 (portCode 12))
      (Scan.pair (by decide : Transition (portCode 0) 9 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 38) 18 (portCode 43))
      (Scan.pair (by decide : Transition (portCode 3) 13 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 6) 8 (portCode 23))
      (Scan.pair (by decide : Transition (portCode 3) 10 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 9) 2 (portCode 6))
      (Scan.pair (by decide : Transition (portCode 2) 7 (portCode 0))
      (Scan.pair (by decide : Transition (portCode 18) 15 (portCode 40))
      (Scan.pair (by decide : Transition (portCode 3) 9 (portCode 3))
      (Scan.pair (by decide : Transition (portCode 6) 0 (portCode 15))
      (Scan.pair (by decide : Transition (portCode 2) 2 (portCode 0))
      (Scan.nil (Signal.pair 5)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem target_step_0 : CausalStep 2 (portCode 3) (.full [] none) (.full [] none) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 3) none)))

private theorem target_step_1 : CausalStep 2 (portCode 0) (.full [] none) (.full [] none) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 0) none)))

private theorem target_step_2 : CausalStep 2 (portCode 0) (.full [] none) (.full [] none) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 0) none)))

private theorem target_step_3 : CausalStep 2 (portCode 12) (.full [] none) (.full [] (some 16)) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 12) none)))

private theorem target_step_4 : CausalStep 2 (portCode 3) (.full [] (some 16)) (.full [] (some 14)) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 3) (some 16))))

private theorem target_step_5 : CausalStep 2 (portCode 3) (.full [] (some 14)) (.full [] (some 10)) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 3) (some 14))))

private theorem target_step_6 : CausalStep 2 (portCode 1) (.full [] (some 10)) (.full [] (some 0)) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 1) (some 10))))

private theorem target_step_7 : CausalStep 2 (portCode 5) (.full [] (some 0)) (.full [1] none) := by
  exact (CausalStep.full (Row.done (by decide : Terminal (portCode 5) (some 0))))

private theorem target_step_8 : CausalStep 2 (portCode 0) (.full [1] none) (.full [2] none) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 0) 1 (portCode 0))
      (Row.done (by decide : Terminal (portCode 0) none))))

private theorem target_step_9 : CausalStep 2 (portCode 27) (.full [2] none) (.full [6] (some 4)) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 27) 2 (portCode 6))
      (Row.done (by decide : Terminal (portCode 6) none))))

private theorem target_step_10 : CausalStep 2 (portCode 0) (.full [6] (some 4)) (.full [12] (some 8)) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 0) 6 (portCode 0))
      (Row.done (by decide : Terminal (portCode 0) (some 4)))))

private theorem target_step_11 : CausalStep 2 (portCode 23) (.full [12] (some 8)) (.full [11,11] none) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 23) 12 (portCode 26))
      (Row.done (by decide : Terminal (portCode 26) (some 8)))))

private theorem target_step_12 : CausalStep 2 (portCode 3) (.full [11,11] none) (.full [4,4] none) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 3) 11 (portCode 3))
      (Row.cons (by decide : Transition (portCode 3) 11 (portCode 3))
      (Row.done (by decide : Terminal (portCode 3) none)))))

private theorem target_step_13 : CausalStep 2 (portCode 2) (.full [4,4] none) (.full [9,8] none) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 2) 4 (portCode 0))
      (Row.cons (by decide : Transition (portCode 0) 4 (portCode 0))
      (Row.done (by decide : Terminal (portCode 0) none)))))

private theorem target_step_14 : CausalStep 2 (portCode 24) (.full [9,8] none) (.full [0,18] (some 16)) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 24) 9 (portCode 33))
      (Row.cons (by decide : Transition (portCode 33) 8 (portCode 12))
      (Row.done (by decide : Terminal (portCode 12) none)))))

private theorem target_step_15 : CausalStep 2 (portCode 0) (.full [0,18] (some 16)) (.full [1,17] (some 14)) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 0) 0 (portCode 1))
      (Row.cons (by decide : Transition (portCode 1) 18 (portCode 3))
      (Row.done (by decide : Terminal (portCode 3) (some 16))))))

private theorem target_step_16 : CausalStep 2 (portCode 6) (.full [1,17] (some 14)) (.truncated [3,9]) := by
  exact (CausalStep.full (Row.cons (by decide : Transition (portCode 6) 1 (portCode 16))
      (Row.cons (by decide : Transition (portCode 16) 17 (portCode 42))
      (Row.done (by decide : Terminal (portCode 42) (some 14))))))

private theorem target_step_17 : CausalStep 2 (portCode 0) (.truncated [3,9]) (.truncated [7,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 3 (portCode 1))
      (PairPrefix.cons (by decide : Transition (portCode 1) 9 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_18 : CausalStep 2 (portCode 8) (.truncated [7,9]) (.truncated [11,16]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 8) 7 (portCode 11))
      (PairPrefix.cons (by decide : Transition (portCode 11) 9 (portCode 13))
      (PairPrefix.nil (portCode 13)))))

private theorem target_step_19 : CausalStep 2 (portCode 3) (.truncated [11,16]) (.truncated [4,14]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 11 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 16 (portCode 3))
      (PairPrefix.nil (portCode 3)))))

private theorem target_step_20 : CausalStep 2 (portCode 6) (.truncated [4,14]) (.truncated [6,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 6) 4 (portCode 19))
      (PairPrefix.cons (by decide : Transition (portCode 19) 14 (portCode 28))
      (PairPrefix.nil (portCode 28)))))

private theorem target_step_21 : CausalStep 2 (portCode 0) (.truncated [6,9]) (.truncated [13,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 6 (portCode 1))
      (PairPrefix.cons (by decide : Transition (portCode 1) 9 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_22 : CausalStep 2 (portCode 1) (.truncated [13,9]) (.truncated [6,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 1) 13 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 9 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_23 : CausalStep 2 (portCode 27) (.truncated [6,9]) (.truncated [10,15]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 27) 6 (portCode 10))
      (PairPrefix.cons (by decide : Transition (portCode 10) 9 (portCode 13))
      (PairPrefix.nil (portCode 13)))))

private theorem target_step_24 : CausalStep 2 (portCode 1) (.truncated [10,15]) (.truncated [1,11]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 1) 10 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 15 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_25 : CausalStep 2 (portCode 32) (.truncated [1,11]) (.truncated [10,3]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 32) 1 (portCode 16))
      (PairPrefix.cons (by decide : Transition (portCode 16) 11 (portCode 25))
      (PairPrefix.nil (portCode 25)))))

private theorem target_step_26 : CausalStep 2 (portCode 3) (.truncated [10,3]) (.truncated [1,8]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 10 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 3 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_27 : CausalStep 2 (portCode 10) (.truncated [1,8]) (.truncated [7,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 10) 1 (portCode 5))
      (PairPrefix.cons (by decide : Transition (portCode 5) 8 (portCode 12))
      (PairPrefix.nil (portCode 12)))))

private theorem target_step_28 : CausalStep 2 (portCode 2) (.truncated [7,9]) (.truncated [16,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 2) 7 (portCode 1))
      (PairPrefix.cons (by decide : Transition (portCode 1) 9 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_29 : CausalStep 2 (portCode 1) (.truncated [16,9]) (.truncated [12,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 1) 16 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 9 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_30 : CausalStep 2 (portCode 39) (.truncated [12,9]) (.truncated [8,2]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 39) 12 (portCode 26))
      (PairPrefix.cons (by decide : Transition (portCode 26) 9 (portCode 33))
      (PairPrefix.nil (portCode 33)))))

private theorem target_step_31 : CausalStep 2 (portCode 0) (.truncated [8,2]) (.truncated [16,4]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 8 (portCode 0))
      (PairPrefix.cons (by decide : Transition (portCode 0) 2 (portCode 0))
      (PairPrefix.nil (portCode 0)))))

private theorem target_step_32 : CausalStep 2 (portCode 1) (.truncated [16,4]) (.truncated [12,10]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 1) 16 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 4 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_33 : CausalStep 2 (portCode 34) (.truncated [12,10]) (.truncated [3,4]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 34) 12 (portCode 37))
      (PairPrefix.cons (by decide : Transition (portCode 37) 10 (portCode 24))
      (PairPrefix.nil (portCode 24)))))

private theorem target_step_34 : CausalStep 2 (portCode 0) (.truncated [3,4]) (.truncated [6,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 3 (portCode 0))
      (PairPrefix.cons (by decide : Transition (portCode 0) 4 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_35 : CausalStep 2 (portCode 6) (.truncated [6,9]) (.truncated [8,15]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 6) 6 (portCode 10))
      (PairPrefix.cons (by decide : Transition (portCode 10) 9 (portCode 13))
      (PairPrefix.nil (portCode 13)))))

private theorem target_step_36 : CausalStep 2 (portCode 0) (.truncated [8,15]) (.truncated [17,10]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 8 (portCode 1))
      (PairPrefix.cons (by decide : Transition (portCode 1) 15 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_37 : CausalStep 2 (portCode 3) (.truncated [17,10]) (.truncated [16,2]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 17 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 10 (portCode 3))
      (PairPrefix.nil (portCode 3)))))

private theorem target_step_38 : CausalStep 2 (portCode 3) (.truncated [16,2]) (.truncated [13,6]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 16 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 2 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_39 : CausalStep 2 (portCode 37) (.truncated [13,6]) (.truncated [7,10]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 37) 13 (portCode 27))
      (PairPrefix.cons (by decide : Transition (portCode 27) 6 (portCode 10))
      (PairPrefix.nil (portCode 10)))))

private theorem target_step_40 : CausalStep 2 (portCode 0) (.truncated [7,10]) (.truncated [15,0]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 7 (portCode 1))
      (PairPrefix.cons (by decide : Transition (portCode 1) 10 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_41 : CausalStep 2 (portCode 1) (.truncated [15,0]) (.truncated [10,1]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 1) 15 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 0 (portCode 0))
      (PairPrefix.nil (portCode 0)))))

private theorem target_step_42 : CausalStep 2 (portCode 3) (.truncated [10,1]) (.truncated [1,4]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 10 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 1 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_43 : CausalStep 2 (portCode 0) (.truncated [1,4]) (.truncated [2,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 1 (portCode 0))
      (PairPrefix.cons (by decide : Transition (portCode 0) 4 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_44 : CausalStep 2 (portCode 32) (.truncated [2,9]) (.truncated [11,12]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 32) 2 (portCode 17))
      (PairPrefix.cons (by decide : Transition (portCode 17) 9 (portCode 14))
      (PairPrefix.nil (portCode 14)))))

private theorem target_step_45 : CausalStep 2 (portCode 3) (.truncated [11,12]) (.truncated [4,6]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 11 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 12 (portCode 3))
      (PairPrefix.nil (portCode 3)))))

private theorem target_step_46 : CausalStep 2 (portCode 32) (.truncated [4,6]) (.truncated [13,10]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 32) 4 (portCode 8))
      (PairPrefix.cons (by decide : Transition (portCode 8) 6 (portCode 10))
      (PairPrefix.nil (portCode 10)))))

private theorem target_step_47 : CausalStep 2 (portCode 3) (.truncated [13,10]) (.truncated [8,1]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 13 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 10 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_48 : CausalStep 2 (portCode 5) (.truncated [8,1]) (.truncated [9,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 5) 8 (portCode 12))
      (PairPrefix.cons (by decide : Transition (portCode 12) 1 (portCode 5))
      (PairPrefix.nil (portCode 5)))))

private theorem target_step_49 : CausalStep 2 (portCode 1) (.truncated [9,9]) (.truncated [9,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 1) 9 (portCode 1))
      (PairPrefix.cons (by decide : Transition (portCode 1) 9 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_50 : CausalStep 2 (portCode 3) (.truncated [9,9]) (.truncated [0,0]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 9 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 9 (portCode 3))
      (PairPrefix.nil (portCode 3)))))

private theorem target_step_51 : CausalStep 2 (portCode 12) (.truncated [0,0]) (.truncated [8,0]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 12) 0 (portCode 4))
      (PairPrefix.cons (by decide : Transition (portCode 4) 0 (portCode 4))
      (PairPrefix.nil (portCode 4)))))

private theorem target_step_52 : CausalStep 2 (portCode 0) (.truncated [8,0]) (.truncated [16,1]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 8 (portCode 0))
      (PairPrefix.cons (by decide : Transition (portCode 0) 0 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_53 : CausalStep 2 (portCode 43) (.truncated [16,1]) (.truncated [16,8]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 43) 16 (portCode 30))
      (PairPrefix.cons (by decide : Transition (portCode 30) 1 (portCode 5))
      (PairPrefix.nil (portCode 5)))))

private theorem target_step_54 : CausalStep 2 (portCode 3) (.truncated [16,8]) (.truncated [13,18]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 16 (portCode 2))
      (PairPrefix.cons (by decide : Transition (portCode 2) 8 (portCode 1))
      (PairPrefix.nil (portCode 1)))))

private theorem target_step_55 : CausalStep 2 (portCode 23) (.truncated [13,18]) (.truncated [12,13]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 23) 13 (portCode 38))
      (PairPrefix.cons (by decide : Transition (portCode 38) 18 (portCode 32))
      (PairPrefix.nil (portCode 32)))))

private theorem target_step_56 : CausalStep 2 (portCode 3) (.truncated [12,13]) (.truncated [6,7]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 12 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 13 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_57 : CausalStep 2 (portCode 6) (.truncated [6,7]) (.truncated [8,13]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 6) 6 (portCode 10))
      (PairPrefix.cons (by decide : Transition (portCode 10) 7 (portCode 11))
      (PairPrefix.nil (portCode 11)))))

private theorem target_step_58 : CausalStep 2 (portCode 0) (.truncated [8,13]) (.truncated [17,6]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 8 (portCode 1))
      (PairPrefix.cons (by decide : Transition (portCode 1) 13 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_59 : CausalStep 2 (portCode 40) (.truncated [17,6]) (.truncated [14,14]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 40) 17 (portCode 31))
      (PairPrefix.cons (by decide : Transition (portCode 31) 6 (portCode 10))
      (PairPrefix.nil (portCode 10)))))

private theorem target_step_60 : CausalStep 2 (portCode 3) (.truncated [14,14]) (.truncated [10,9]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 3) 14 (portCode 3))
      (PairPrefix.cons (by decide : Transition (portCode 3) 14 (portCode 2))
      (PairPrefix.nil (portCode 2)))))

private theorem target_step_61 : CausalStep 2 (portCode 15) (.truncated [10,9]) (.truncated [1,0]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 15) 10 (portCode 24))
      (PairPrefix.cons (by decide : Transition (portCode 24) 9 (portCode 33))
      (PairPrefix.nil (portCode 33)))))

private theorem target_step_62 : CausalStep 2 (portCode 0) (.truncated [1,0]) (.truncated [2,0]) := by
  exact (CausalStep.truncated (PairPrefix.cons (by decide : Transition (portCode 0) 1 (portCode 0))
      (PairPrefix.cons (by decide : Transition (portCode 0) 0 (portCode 0))
      (PairPrefix.nil (portCode 0)))))

theorem right_target_depth_two :
    CausalTrace 2 targetPorts (.full [] none) (.truncated [2,0]) := by
  exact (CausalTrace.cons target_step_0
      (CausalTrace.cons target_step_1
      (CausalTrace.cons target_step_2
      (CausalTrace.cons target_step_3
      (CausalTrace.cons target_step_4
      (CausalTrace.cons target_step_5
      (CausalTrace.cons target_step_6
      (CausalTrace.cons target_step_7
      (CausalTrace.cons target_step_8
      (CausalTrace.cons target_step_9
      (CausalTrace.cons target_step_10
      (CausalTrace.cons target_step_11
      (CausalTrace.cons target_step_12
      (CausalTrace.cons target_step_13
      (CausalTrace.cons target_step_14
      (CausalTrace.cons target_step_15
      (CausalTrace.cons target_step_16
      (CausalTrace.cons target_step_17
      (CausalTrace.cons target_step_18
      (CausalTrace.cons target_step_19
      (CausalTrace.cons target_step_20
      (CausalTrace.cons target_step_21
      (CausalTrace.cons target_step_22
      (CausalTrace.cons target_step_23
      (CausalTrace.cons target_step_24
      (CausalTrace.cons target_step_25
      (CausalTrace.cons target_step_26
      (CausalTrace.cons target_step_27
      (CausalTrace.cons target_step_28
      (CausalTrace.cons target_step_29
      (CausalTrace.cons target_step_30
      (CausalTrace.cons target_step_31
      (CausalTrace.cons target_step_32
      (CausalTrace.cons target_step_33
      (CausalTrace.cons target_step_34
      (CausalTrace.cons target_step_35
      (CausalTrace.cons target_step_36
      (CausalTrace.cons target_step_37
      (CausalTrace.cons target_step_38
      (CausalTrace.cons target_step_39
      (CausalTrace.cons target_step_40
      (CausalTrace.cons target_step_41
      (CausalTrace.cons target_step_42
      (CausalTrace.cons target_step_43
      (CausalTrace.cons target_step_44
      (CausalTrace.cons target_step_45
      (CausalTrace.cons target_step_46
      (CausalTrace.cons target_step_47
      (CausalTrace.cons target_step_48
      (CausalTrace.cons target_step_49
      (CausalTrace.cons target_step_50
      (CausalTrace.cons target_step_51
      (CausalTrace.cons target_step_52
      (CausalTrace.cons target_step_53
      (CausalTrace.cons target_step_54
      (CausalTrace.cons target_step_55
      (CausalTrace.cons target_step_56
      (CausalTrace.cons target_step_57
      (CausalTrace.cons target_step_58
      (CausalTrace.cons target_step_59
      (CausalTrace.cons target_step_60
      (CausalTrace.cons target_step_61
      (CausalTrace.cons target_step_62
      (CausalTrace.nil (.truncated [2,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem right_depth_four :
    CausalTrace 4 rightPorts (.full [] none) (.truncated [9,5,2,0]) := by
  have h3 := scan_center_lift_causal (k := 2) right_second_scan right_target_depth_two
  have h4 := scan_center_lift_causal (k := 3) right_first_scan h3
  simpa only [prependView] using h4

theorem right_input_depth_two :
    CausalTrace 2 rightPorts (.full [] none) (.truncated [9,5]) := by
  have h := shrink_causal_trace (by decide : 2 ≤ 4) right_depth_four
  simpa [shrinkView,causalView] using h

theorem left_has_no_same_macro {rs ts : List State} {a b : Nat} {v : CausalView}
    (h1 : Scan (.center none) leftPorts (.pair a) rs)
    (h2 : Scan (.center none) rs (.pair b) ts)
    (h3 : CausalTrace 2 ts (.full [] none) v) : False := by
  have h4 := scan_center_lift_causal (k := 3) h1
    (scan_center_lift_causal (k := 2) h2 h3)
  exact left_no_depth_four _ h4

theorem concrete_high_budget :
    leftCodes.length = 70 ∧ rightCodes.length = 70 ∧
    (leftPorts.map State.overflow).sum = 28 ∧
    (rightPorts.map State.overflow).sum = 28 ∧
    (targetPorts.map State.overflow).sum = 24 := by decide

theorem low_suffix_digits :
    (∀ x ∈ ([9,5] : List Nat), x ≤ 9) ∧
    (∀ x ∈ ([2,0] : List Nat), x ≤ 9) := by
  constructor <;> intro x hx <;> simp only [List.mem_cons,List.mem_singleton] at hx <;> omega

#print axioms initialized_representative
#print axioms dead_prefix_excludes
#print axioms left_no_depth_four
#print axioms right_first_scan
#print axioms right_second_scan
#print axioms right_target_depth_two
#print axioms right_depth_four
#print axioms right_input_depth_two
#print axioms left_has_no_same_macro
#print axioms concrete_high_budget
#print axioms low_suffix_digits

end Fusion196.VerticalStack.PrebadgeMacroCorrelation
