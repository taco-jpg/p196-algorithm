import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q00
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q01
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q02
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q03
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q04
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q05
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q06
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q07
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q08
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q09
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q10
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q11
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q12
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q13
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q14
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q15
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q16
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q17
import P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q18
namespace N76RightPrefixFour.LocalCut
open N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem cover000 : ∀ (a b q : Fin 19),
    smallCode 0 a b q/2=0 → (a.val,b.val,q.val)∈triples000 := by
  have hh : ∀ (q : Fin 19) (a b : Fin 19),
      smallCode 0 a b q/2=0 → (a.val,b.val,q.val)∈triples000 :=
    (Fin.cases cover000_q00 (Fin.cases cover000_q01 (Fin.cases cover000_q02 (Fin.cases cover000_q03 (Fin.cases cover000_q04 (Fin.cases cover000_q05 (Fin.cases cover000_q06 (Fin.cases cover000_q07 (Fin.cases cover000_q08 (Fin.cases cover000_q09 (Fin.cases cover000_q10 (Fin.cases cover000_q11 (Fin.cases cover000_q12 (Fin.cases cover000_q13 (Fin.cases cover000_q14 (Fin.cases cover000_q15 (Fin.cases cover000_q16 (Fin.cases cover000_q17 (Fin.cases cover000_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))
  intro a b q
  exact hh q a b

#print axioms cover000

end N76RightPrefixFour.LocalCut
