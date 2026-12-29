import HCGraphHChecks1
import HCGraphHChecks2
import HCGraphHChecks3
import HCGraphHChecks4
import HCGraphHChecks5
import HCGraphHChecks6
import HCGraphHChecks7
import HCGraphHChecks8
import HCGraphHChecks9
import HCGraphHChecks10
import HCGraphHChecks11
import HCGraphHChecks12
import HCGraphHChecks13
import HCGraphHChecks14
import HCGraphHChecks15
import HCGraphHChecks16
import HCGraphHChecks17
import HCGraphHChecks18
import HCGraphHChecks19
import HCGraphHChecks20
import HCGraphHChecks21
import HCGraphHChecks22
import HCGraphHChecks23
import HCGraphHChecks24
import HCGraphHChecks25
import HCGraphHChecks26
import HCGraphHChecks27
import HCGraphHChecks28
import HCGraphHChecks29
import HCGraphHChecks30
import HCGraphHChecks31
import HCGraphHChecks32
import HCGraphHChecks33
import HCGraphHChecks34
import HCGraphHChecks35
import HCGraphHChecks36
import HCGraphHChecks37
import HCGraphHChecks38
import HCGraphHChecks39
import HCGraphHChecks40
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check : ∀ (i : Fin HCGraphHCount), hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  intro i
  have hbound : i.val<1873 := i.isLt
  by_cases hh0 : i.val<48
  · exact hcGraphH_range0 i (by omega) (by omega)
  ·
    by_cases hh48 : i.val<96
    · exact hcGraphH_range48 i (by omega) (by omega)
    ·
      by_cases hh96 : i.val<144
      · exact hcGraphH_range96 i (by omega) (by omega)
      ·
        by_cases hh144 : i.val<192
        · exact hcGraphH_range144 i (by omega) (by omega)
        ·
          by_cases hh192 : i.val<240
          · exact hcGraphH_range192 i (by omega) (by omega)
          ·
            by_cases hh240 : i.val<288
            · exact hcGraphH_range240 i (by omega) (by omega)
            ·
              by_cases hh288 : i.val<336
              · exact hcGraphH_range288 i (by omega) (by omega)
              ·
                by_cases hh336 : i.val<384
                · exact hcGraphH_range336 i (by omega) (by omega)
                ·
                  by_cases hh384 : i.val<432
                  · exact hcGraphH_range384 i (by omega) (by omega)
                  ·
                    by_cases hh432 : i.val<480
                    · exact hcGraphH_range432 i (by omega) (by omega)
                    ·
                      by_cases hh480 : i.val<528
                      · exact hcGraphH_range480 i (by omega) (by omega)
                      ·
                        by_cases hh528 : i.val<576
                        · exact hcGraphH_range528 i (by omega) (by omega)
                        ·
                          by_cases hh576 : i.val<624
                          · exact hcGraphH_range576 i (by omega) (by omega)
                          ·
                            by_cases hh624 : i.val<672
                            · exact hcGraphH_range624 i (by omega) (by omega)
                            ·
                              by_cases hh672 : i.val<720
                              · exact hcGraphH_range672 i (by omega) (by omega)
                              ·
                                by_cases hh720 : i.val<768
                                · exact hcGraphH_range720 i (by omega) (by omega)
                                ·
                                  by_cases hh768 : i.val<816
                                  · exact hcGraphH_range768 i (by omega) (by omega)
                                  ·
                                    by_cases hh816 : i.val<864
                                    · exact hcGraphH_range816 i (by omega) (by omega)
                                    ·
                                      by_cases hh864 : i.val<912
                                      · exact hcGraphH_range864 i (by omega) (by omega)
                                      ·
                                        by_cases hh912 : i.val<960
                                        · exact hcGraphH_range912 i (by omega) (by omega)
                                        ·
                                          by_cases hh960 : i.val<1008
                                          · exact hcGraphH_range960 i (by omega) (by omega)
                                          ·
                                            by_cases hh1008 : i.val<1056
                                            · exact hcGraphH_range1008 i (by omega) (by omega)
                                            ·
                                              by_cases hh1056 : i.val<1104
                                              · exact hcGraphH_range1056 i (by omega) (by omega)
                                              ·
                                                by_cases hh1104 : i.val<1152
                                                · exact hcGraphH_range1104 i (by omega) (by omega)
                                                ·
                                                  by_cases hh1152 : i.val<1200
                                                  · exact hcGraphH_range1152 i (by omega) (by omega)
                                                  ·
                                                    by_cases hh1200 : i.val<1248
                                                    · exact hcGraphH_range1200 i (by omega) (by omega)
                                                    ·
                                                      by_cases hh1248 : i.val<1296
                                                      · exact hcGraphH_range1248 i (by omega) (by omega)
                                                      ·
                                                        by_cases hh1296 : i.val<1344
                                                        · exact hcGraphH_range1296 i (by omega) (by omega)
                                                        ·
                                                          by_cases hh1344 : i.val<1392
                                                          · exact hcGraphH_range1344 i (by omega) (by omega)
                                                          ·
                                                            by_cases hh1392 : i.val<1440
                                                            · exact hcGraphH_range1392 i (by omega) (by omega)
                                                            ·
                                                              by_cases hh1440 : i.val<1488
                                                              · exact hcGraphH_range1440 i (by omega) (by omega)
                                                              ·
                                                                by_cases hh1488 : i.val<1536
                                                                · exact hcGraphH_range1488 i (by omega) (by omega)
                                                                ·
                                                                  by_cases hh1536 : i.val<1584
                                                                  · exact hcGraphH_range1536 i (by omega) (by omega)
                                                                  ·
                                                                    by_cases hh1584 : i.val<1632
                                                                    · exact hcGraphH_range1584 i (by omega) (by omega)
                                                                    ·
                                                                      by_cases hh1632 : i.val<1680
                                                                      · exact hcGraphH_range1632 i (by omega) (by omega)
                                                                      ·
                                                                        by_cases hh1680 : i.val<1728
                                                                        · exact hcGraphH_range1680 i (by omega) (by omega)
                                                                        ·
                                                                          by_cases hh1728 : i.val<1776
                                                                          · exact hcGraphH_range1728 i (by omega) (by omega)
                                                                          ·
                                                                            by_cases hh1776 : i.val<1824
                                                                            · exact hcGraphH_range1776 i (by omega) (by omega)
                                                                            ·
                                                                              by_cases hh1824 : i.val<1872
                                                                              · exact hcGraphH_range1824 i (by omega) (by omega)
                                                                              ·
                                                                                exact hcGraphH_range1872 i (by omega) (by omega)
#print axioms hcGraphH_check
def hcGraphHCert : MixedGraphCert hcProfile fullProfile HCGraphHCount where
  pos := by decide
  node := hcGraphHNode
  parent := hcGraphHParent
  mark := hcGraphHMarked
  pred := hcGraphHPred
  origin := hcGraphH_origin
  reach i := (hcGraphH_check i).1
  cofinal i := by
    intro hm
    have hp := (hcGraphH_check i).2.1 hm
    refine ⟨hp.1,?_⟩
    rcases hp.2 with ⟨he,hne⟩|ha
    · rcases (hcGraphH_check i).1 with hz|⟨_,ha⟩
      · exact False.elim (hne hz)
      · rw [he]
        exact ha
    · exact ha

/-- Exact assigned bit at a selected source node: one physical mixed link
    to a coarse target with rank strictly below BOTH source projections. -/
theorem hcGraphH_mask_sound (i : Fin HCGraphHCount) (z : Fin 11)
    (hb : (hcGraphHMask i).testBit z.val=true) :
    ∃ b, CofinalBetween hcProfile fullProfile ((hcGraphHNode i).2.1,z) b ∧
      hcRankH b<hcMinRank ((hcGraphHNode i).2.1,z) := by
  rcases (hcGraphH_check i).2.2 with h0|⟨hm,hall⟩
  · rw [h0] at hb; simp at hb
  · have hz := (List.all_eq_true.mp hall) z (List.mem_ofFn.mpr ⟨_,rfl⟩)
    rw [if_pos hb] at hz
    obtain ⟨r,hr,hl⟩ := List.any_eq_true.mp hz
    unfold hcGraphHLowerRow at hl
    split at hl
    next hs =>
      have hc := mixed_cert_cofinal hcProfile fullProfile hcGraphHCert i hm
      exact ⟨_,mixed_cofinal_terminal hcProfile fullProfile (hcGraphHNode i) hc z r hr hs,of_decide_eq_true hl⟩
    next _ => contradiction
#print axioms hcGraphH_mask_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
