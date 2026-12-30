import P196.UniformCapGluing.RightPrefixThreeRowReflection
import P196.UniformCapGluing.RightPrefixThreeMovingHead
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q00To00
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q01To01
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q02To02
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q03To03
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q04To04
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q05To05
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q06To06
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q07To07
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q08To08
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q09To09
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q10To10
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q11To11
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q12To12
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q13To13
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q14To14
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q15To15
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q16To16
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q17To17
import P196.UniformCapGluing.RightPrefixThreeCheck098A14Q18To18
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem valid098_a14 : ∀ (q b e : Fin 19) (beta : Fin 2),
    smallKindStepB (kinds.getD 98 default) 14 b q e beta = true :=
  (Fin.cases valid098_a14_q00 (Fin.cases valid098_a14_q01 (Fin.cases valid098_a14_q02 (Fin.cases valid098_a14_q03 (Fin.cases valid098_a14_q04 (Fin.cases valid098_a14_q05 (Fin.cases valid098_a14_q06 (Fin.cases valid098_a14_q07 (Fin.cases valid098_a14_q08 (Fin.cases valid098_a14_q09 (Fin.cases valid098_a14_q10 (Fin.cases valid098_a14_q11 (Fin.cases valid098_a14_q12 (Fin.cases valid098_a14_q13 (Fin.cases valid098_a14_q14 (Fin.cases valid098_a14_q15 (Fin.cases valid098_a14_q16 (Fin.cases valid098_a14_q17 (Fin.cases valid098_a14_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

#print axioms valid098_a14
end N76RightPrefixThree.Table
