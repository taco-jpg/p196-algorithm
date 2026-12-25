import P196Research82.BWideCFourUniformGrammarResidue

/-! SOURCE_ONLY_UNCOMPILED full intended-type audit; no execution receipt. -/
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow DecimalMass DecimalUnboundedMass
open P196Research13.BMiddleActual
open P196Research82.BWideCFourGrammarTerminal
open P196Research82.BWideCFourUniformGrammarResidue
set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.fullNames true

example (L m : Nat) (f g : Nat → Nat)
    (w : List Nat) (hL : L = 2*(m+4)+4)
    (hw : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (hp : wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w)
    (hmod : wordSum f L % 9 = 2)
    (hcases : (carry (columnSum f L) (m+4) = 0 ∧
        carry (columnSum f L) (m+4+4) = 0 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
      (carry (columnSum f L) (m+4) = 1 ∧
        carry (columnSum f L) (m+4+4) = 1 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) :
    ∃ p : List Nat, p.length = m ∧
      ((w = p ++ [17,2] ∧ carry (columnSum f L) (m+4) = 0 ∧
        carry (columnSum f L) (m+4+4) = 0 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
       (w = p ++ [7,12] ∧ carry (columnSum f L) (m+4) = 1 ∧
        carry (columnSum f L) (m+4+4) = 1 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) :=
  P196Research82.BWideCFourUniformGrammarResidue.uniform_correlated_row_partition L m f g w hL hw hp hmod hcases

#print axioms P196Research82.BWideCFourUniformGrammarResidue.uniform_correlated_row_partition

example
    (t L m : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (hL : L = 2*(m+4)+4) :
    ∃ h : MiddleHistory t m 4 d,
      wordPrefix (fun i => columnSum h.source L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → h.source (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t ∧
      ∃ (f g : Nat → Nat) (w : List Nat),
        Canonical (orbit 196 (t-2)) f L ∧
        Canonical (orbit 196 (t-3)) g L ∧
        carry (columnSum f L) L = 0 ∧ carry (columnSum g L) L = 0 ∧
        w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11 ∧
        wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w ∧
        wordPrefix (columnSum f L) 3 = [2,17,14] ∧
        wordPrefix (columnSum g L) 3 = [1,8,17] ∧
        (∀ i, i < L → output (columnSum f L) i = h.source i) ∧
        (∀ i, i < L → output (columnSum g L) i = f i) ∧
        (∀ i, i < L → nextColumns (columnSum f L) L i = columnSum h.source L i) ∧
        (∀ i, i < L → nextColumns (columnSum g L) L i = columnSum f L i) ∧
        ((carry (columnSum f L) (m+4) = 0 ∧
          carry (columnSum f L) (m+4+4) = 0 ∧
          wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
          (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
           wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
         (carry (columnSum f L) (m+4) = 1 ∧
          carry (columnSum f L) (m+4+4) = 1 ∧
          wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
          (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) ∧
        ∃ p : List Nat, p.length = m ∧
      ((w = p ++ [17,2] ∧ carry (columnSum f L) (m+4) = 0 ∧
        carry (columnSum f L) (m+4+4) = 0 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
       (w = p ++ [7,12] ∧ carry (columnSum f L) (m+4) = 1 ∧
        carry (columnSum f L) (m+4+4) = 1 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) :=
  P196Research82.BWideCFourUniformGrammarResidue.actual_cfour_grammar_terminal_refinement t L m d ht hm hcan hgrowth hfirst hpal hp hL

#print axioms P196Research82.BWideCFourUniformGrammarResidue.actual_cfour_grammar_terminal_refinement

example
    (t L : Nat) (f : Nat → Nat)
    (ht : 2 ≤ t)
    (hf : Canonical (orbit 196 (t-2)) f L)
    (hres : orbit 196 t % 9 = 8) :
    wordSum f L % 9 = 2 :=
  P196Research82.BWideCFourUniformGrammarResidue.actual_two_predecessor_wordSum_mod9 t L f ht hf hres

#print axioms P196Research82.BWideCFourUniformGrammarResidue.actual_two_predecessor_wordSum_mod9
