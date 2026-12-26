import P196.UniformCapGluing.RightPrefixThreeRowReflection
import P196.UniformCapGluing.RightPrefixThreeMovingHead
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q00To00
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q01To01
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q02To02
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q03To03
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q04To04
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q05To05
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q06To06
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q07To07
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q08To08
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q09To09
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q10To10
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q11To11
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q12To12
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q13To13
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q14To14
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q15To15
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q16To16
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q17To17
import P196.UniformCapGluing.RightPrefixThreeCheck098A05Q18To18
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem valid098_a05 : ∀ (q b e : Fin 19) (beta : Fin 2),
    smallKindStepB (kinds.getD 98 default) 5 b q e beta = true :=
  (Fin.cases valid098_a05_q00 (Fin.cases valid098_a05_q01 (Fin.cases valid098_a05_q02 (Fin.cases valid098_a05_q03 (Fin.cases valid098_a05_q04 (Fin.cases valid098_a05_q05 (Fin.cases valid098_a05_q06 (Fin.cases valid098_a05_q07 (Fin.cases valid098_a05_q08 (Fin.cases valid098_a05_q09 (Fin.cases valid098_a05_q10 (Fin.cases valid098_a05_q11 (Fin.cases valid098_a05_q12 (Fin.cases valid098_a05_q13 (Fin.cases valid098_a05_q14 (Fin.cases valid098_a05_q15 (Fin.cases valid098_a05_q16 (Fin.cases valid098_a05_q17 (Fin.cases valid098_a05_q18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

#print axioms valid098_a05
end N76RightPrefixThree.Table
