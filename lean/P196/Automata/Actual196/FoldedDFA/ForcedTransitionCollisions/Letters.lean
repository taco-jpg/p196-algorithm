import P196.Automata.Actual196.FoldedDFA.ForcedTransitionCollisions.NoReturn

/-! Concrete return obstructions for letters zero through seventeen.
    The variable number of repetitions is quantified in NoReturn. -/
namespace Fusion196.Loops
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def case0 : Trial := ⟨[15],[],some 16,2,1,
    [(⟨1,⟨1,0,0,0,true⟩,⟨1,0,1,1,true⟩,[0,0,0],[1],[0]⟩,⟨[6,6,0],0,[0,7],none⟩)]⟩
theorem legal0 : valid 0 case0 = true := by decide +kernel

def case1 : Trial := ⟨[15],[],some 16,2,1,
    [(⟨1,⟨1,0,0,1,true⟩,⟨1,0,1,2,true⟩,[0,0,0],[1],[2]⟩,⟨[6,7,2],2,[2,8],none⟩)]⟩
theorem legal1 : valid 1 case1 = true := by decide +kernel

def case2 : Trial := ⟨[15],[],some 16,2,1,
    [(⟨1,⟨1,0,0,2,true⟩,⟨1,0,1,3,true⟩,[0,0,0],[1],[4]⟩,⟨[6,8,4],4,[4,9],none⟩)]⟩
theorem legal2 : valid 2 case2 = true := by decide +kernel

def case3 : Trial := ⟨[4,11],[],some 14,2,1,
    [(⟨0,⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,[1,0,0,0],[1],[7]⟩,⟨[9,2,7,6],6,[7],some 8⟩)]⟩
theorem legal3 : valid 3 case3 = true := by decide +kernel

def case4 : Trial := ⟨[4,11],[],some 14,2,1,
    [(⟨0,⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,[1,0,0,0],[1],[9]⟩,⟨[9,2,9,8],8,[9],some 8⟩)]⟩
theorem legal4 : valid 4 case4 = true := by decide +kernel

def case5 : Trial := ⟨[7],[],some 18,2,2,
    [(⟨0,⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,[0,0,0],[0,1],[10,11]⟩,⟨[14,10,10],10,[10,11],some 16⟩),
     (⟨1,⟨1,1,1,1,true⟩,⟨1,1,1,2,true⟩,[1,1,1],[1,1],[2,3]⟩,⟨[5,6,2],2,[2,3,9],none⟩)]⟩
theorem legal5 : valid 5 case5 = true := by decide +kernel

def case6 : Trial := ⟨[13,7],[],none,2,1,
    [(⟨1,⟨1,0,0,6,true⟩,⟨1,0,0,6,true⟩,[0,0,0,0],[0],[12]⟩,⟨[4,11,13,12],12,[12],some 12⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,1,1,1],[1],[6]⟩,⟨[9,3,8,6],6,[6],some 6⟩)]⟩
theorem legal6 : valid 6 case6 = true := by decide +kernel

def case7 : Trial := ⟨[6,13],[],none,3,1,
    [(⟨0,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,[1,0,0,0,0],[0],[14]⟩,⟨[13,6,15,14,14],14,[14],none⟩),
     (⟨1,⟨1,1,1,5,true⟩,⟨1,1,1,5,true⟩,[0,1,1,1,1],[1],[10]⟩,⟨[4,10,12,11,10],10,[10],some 10⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,1,1,1,1],[1],[2]⟩,⟨[9,1,6,4,2],2,[2],some 2⟩)]⟩
theorem legal7 : valid 7 case7 = true := by decide +kernel

def case8 : Trial := ⟨[7],[],some 18,3,2,
    [(⟨0,⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,[0,0,0,0],[0,1],[16,17]⟩,⟨[14,16,16,16],16,[16,17],some 16⟩),
     (⟨1,⟨1,1,1,7,true⟩,⟨1,1,1,8,true⟩,[1,1,1,1],[1,1],[14,15]⟩,⟨[5,12,14,14],14,[14,15,15],none⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,1,1,1],[1,1,1],[10,12,12]⟩,⟨[11,5,10,10],10,[10,12,12],none⟩),
     (⟨1,⟨1,1,1,1,true⟩,⟨1,1,1,3,true⟩,[0,1,1,1],[1,1,1],[2,4,6]⟩,⟨[2,7,6,2],2,[2,4,6],some 6⟩)]⟩
theorem legal8 : valid 8 case8 = true := by decide +kernel

def case9 : Trial := ⟨[15],[],some 16,2,1,
    [(⟨1,⟨1,1,1,0,true⟩,⟨1,1,1,0,true⟩,[1,1,1],[1],[0]⟩,⟨[6,6,0],0,[0,7],none⟩)]⟩
theorem legal9 : valid 9 case9 = true := by decide +kernel

def case10 : Trial := ⟨[15],[],some 16,2,1,
    [(⟨1,⟨1,1,1,1,true⟩,⟨1,1,1,1,true⟩,[1,1,1],[1],[2]⟩,⟨[6,7,2],2,[2,8],none⟩)]⟩
theorem legal10 : valid 10 case10 = true := by decide +kernel

def case11 : Trial := ⟨[15],[],some 16,2,1,
    [(⟨1,⟨1,1,1,2,true⟩,⟨1,1,1,2,true⟩,[1,1,1],[1],[4]⟩,⟨[6,8,4],4,[4,9],none⟩)]⟩
theorem legal11 : valid 11 case11 = true := by decide +kernel

def case12 : Trial := ⟨[],[4,11],some 14,2,1,
    [(⟨1,⟨1,1,1,3,true⟩,⟨1,1,1,2,true⟩,[1,1],[0,1,1],[6,7,6]⟩,⟨[3,6],6,[6,7,6,7],none⟩)]⟩
theorem legal12 : valid 12 case12 = true := by decide +kernel

def case13 : Trial := ⟨[],[4,11],some 14,2,1,
    [(⟨1,⟨1,1,1,4,true⟩,⟨1,1,1,2,true⟩,[1,1],[0,1,1],[8,8,6]⟩,⟨[4,8],8,[8,8,6,7],none⟩)]⟩
theorem legal13 : valid 13 case13 = true := by decide +kernel

def case14 : Trial := ⟨[13,7],[],none,2,1,
    [(⟨1,⟨1,1,1,5,true⟩,⟨1,1,1,5,true⟩,[0,1,1,1],[1],[10]⟩,⟨[4,11,12,10],10,[10],some 10⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,1,1,1],[1],[2]⟩,⟨[9,3,6,2],2,[2],some 2⟩)]⟩
theorem legal14 : valid 14 case14 = true := by decide +kernel

def case15 : Trial := ⟨[13,7],[],none,2,1,
    [(⟨1,⟨1,1,1,6,true⟩,⟨1,1,1,6,true⟩,[0,1,1,1],[1],[12]⟩,⟨[4,11,13,12],12,[12],some 12⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,1,1,1],[1],[6]⟩,⟨[9,3,8,6],6,[6],some 6⟩)]⟩
theorem legal15 : valid 15 case15 = true := by decide +kernel

def case16 : Trial := ⟨[6,13],[],none,2,1,
    [(⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,1,1,1],[1],[14]⟩,⟨[13,7,14,14],14,[14],none⟩),
     (⟨1,⟨1,1,1,5,true⟩,⟨1,1,1,5,true⟩,[0,1,1,1],[1],[10]⟩,⟨[4,11,12,10],10,[10],some 10⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,1,1,1],[1],[2]⟩,⟨[9,3,6,2],2,[2],some 2⟩)]⟩
theorem legal16 : valid 16 case16 = true := by decide +kernel

def case17 : Trial := ⟨[1,7,11,10],[],none,3,1,
    [(⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[0,1,1,1,1,1,1],[1],[16]⟩,⟨[2,15,3,2,16,16,16],16,[16],none⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,0,0,1,1,1,1],[1],[14]⟩,⟨[5,10,7,5,13,14,14],14,[14],none⟩),
     (⟨0,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,[1,0,0,1,1,1,1],[1],[10]⟩,⟨[11,0,15,11,7,10,10],10,[10],none⟩),
     (⟨1,⟨1,1,1,1,true⟩,⟨1,1,1,1,true⟩,[0,1,1,0,1,1,1],[1],[2]⟩,⟨[2,2,6,8,9,8,2],2,[2],some 2⟩)]⟩
theorem legal17 : valid 17 case17 = true := by decide +kernel

/-- Every letter from 0 through 17 must merge two distinct states.
    No assertion about the letter 18 or the existence of a certificate. -/
theorem forced_collisions {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (x : Nat) (hx : x < 18) :
    ¬ injectiveLetter B.toDFA x := by
  by_cases h0 : x = 0
  · subst x
    exact noninjective pass case0 legal0
  by_cases h1 : x = 1
  · subst x
    exact noninjective pass case1 legal1
  by_cases h2 : x = 2
  · subst x
    exact noninjective pass case2 legal2
  by_cases h3 : x = 3
  · subst x
    exact noninjective pass case3 legal3
  by_cases h4 : x = 4
  · subst x
    exact noninjective pass case4 legal4
  by_cases h5 : x = 5
  · subst x
    exact noninjective pass case5 legal5
  by_cases h6 : x = 6
  · subst x
    exact noninjective pass case6 legal6
  by_cases h7 : x = 7
  · subst x
    exact noninjective pass case7 legal7
  by_cases h8 : x = 8
  · subst x
    exact noninjective pass case8 legal8
  by_cases h9 : x = 9
  · subst x
    exact noninjective pass case9 legal9
  by_cases h10 : x = 10
  · subst x
    exact noninjective pass case10 legal10
  by_cases h11 : x = 11
  · subst x
    exact noninjective pass case11 legal11
  by_cases h12 : x = 12
  · subst x
    exact noninjective pass case12 legal12
  by_cases h13 : x = 13
  · subst x
    exact noninjective pass case13 legal13
  by_cases h14 : x = 14
  · subst x
    exact noninjective pass case14 legal14
  by_cases h15 : x = 15
  · subst x
    exact noninjective pass case15 legal15
  by_cases h16 : x = 16
  · subst x
    exact noninjective pass case16 legal16
  by_cases h17 : x = 17
  · subst x
    exact noninjective pass case17 legal17
  omega

#print axioms forced_collisions
end Fusion196.Loops
