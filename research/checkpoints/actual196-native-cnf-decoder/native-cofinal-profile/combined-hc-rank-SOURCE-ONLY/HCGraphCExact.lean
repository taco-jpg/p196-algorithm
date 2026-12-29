import HCGraphCChecks1
import HCGraphCChecks2
import HCGraphCChecks3
import HCGraphCChecks4
import HCGraphCChecks5
import HCGraphCChecks6
import HCGraphCChecks7
import HCGraphCChecks8
import HCGraphCChecks9
import HCGraphCChecks10
import HCGraphCChecks11
import HCGraphCChecks12
import HCGraphCChecks13
import HCGraphCChecks14
import HCGraphCChecks15
import HCGraphCChecks16
import HCGraphCChecks17
import HCGraphCChecks18
import HCGraphCChecks19
import HCGraphCChecks20
import HCGraphCChecks21
import HCGraphCChecks22
import HCGraphCChecks23
import HCGraphCChecks24
import HCGraphCChecks25
import HCGraphCChecks26
import HCGraphCChecks27
import HCGraphCChecks28
import HCGraphCChecks29
import HCGraphCChecks30
import HCGraphCChecks31
import HCGraphCChecks32
import HCGraphCChecks33
import HCGraphCChecks34
import HCGraphCChecks35
import HCGraphCChecks36
import HCGraphCChecks37
import HCGraphCChecks38
import HCGraphCChecks39
import HCGraphCChecks40
import HCGraphCChecks41
import HCGraphCChecks42
import HCGraphCChecks43
import HCGraphCChecks44
import HCGraphCChecks45
import HCGraphCChecks46
import HCGraphCChecks47
import HCGraphCChecks48
import HCGraphCChecks49
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check : ∀ (i : Fin HCGraphCCount), hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  intro i
  have hbound : i.val<2331 := i.isLt
  by_cases hh0 : i.val<48
  · exact hcGraphC_range0 i (by omega) (by omega)
  ·
    by_cases hh48 : i.val<96
    · exact hcGraphC_range48 i (by omega) (by omega)
    ·
      by_cases hh96 : i.val<144
      · exact hcGraphC_range96 i (by omega) (by omega)
      ·
        by_cases hh144 : i.val<192
        · exact hcGraphC_range144 i (by omega) (by omega)
        ·
          by_cases hh192 : i.val<240
          · exact hcGraphC_range192 i (by omega) (by omega)
          ·
            by_cases hh240 : i.val<288
            · exact hcGraphC_range240 i (by omega) (by omega)
            ·
              by_cases hh288 : i.val<336
              · exact hcGraphC_range288 i (by omega) (by omega)
              ·
                by_cases hh336 : i.val<384
                · exact hcGraphC_range336 i (by omega) (by omega)
                ·
                  by_cases hh384 : i.val<432
                  · exact hcGraphC_range384 i (by omega) (by omega)
                  ·
                    by_cases hh432 : i.val<480
                    · exact hcGraphC_range432 i (by omega) (by omega)
                    ·
                      by_cases hh480 : i.val<528
                      · exact hcGraphC_range480 i (by omega) (by omega)
                      ·
                        by_cases hh528 : i.val<576
                        · exact hcGraphC_range528 i (by omega) (by omega)
                        ·
                          by_cases hh576 : i.val<624
                          · exact hcGraphC_range576 i (by omega) (by omega)
                          ·
                            by_cases hh624 : i.val<672
                            · exact hcGraphC_range624 i (by omega) (by omega)
                            ·
                              by_cases hh672 : i.val<720
                              · exact hcGraphC_range672 i (by omega) (by omega)
                              ·
                                by_cases hh720 : i.val<768
                                · exact hcGraphC_range720 i (by omega) (by omega)
                                ·
                                  by_cases hh768 : i.val<816
                                  · exact hcGraphC_range768 i (by omega) (by omega)
                                  ·
                                    by_cases hh816 : i.val<864
                                    · exact hcGraphC_range816 i (by omega) (by omega)
                                    ·
                                      by_cases hh864 : i.val<912
                                      · exact hcGraphC_range864 i (by omega) (by omega)
                                      ·
                                        by_cases hh912 : i.val<960
                                        · exact hcGraphC_range912 i (by omega) (by omega)
                                        ·
                                          by_cases hh960 : i.val<1008
                                          · exact hcGraphC_range960 i (by omega) (by omega)
                                          ·
                                            by_cases hh1008 : i.val<1056
                                            · exact hcGraphC_range1008 i (by omega) (by omega)
                                            ·
                                              by_cases hh1056 : i.val<1104
                                              · exact hcGraphC_range1056 i (by omega) (by omega)
                                              ·
                                                by_cases hh1104 : i.val<1152
                                                · exact hcGraphC_range1104 i (by omega) (by omega)
                                                ·
                                                  by_cases hh1152 : i.val<1200
                                                  · exact hcGraphC_range1152 i (by omega) (by omega)
                                                  ·
                                                    by_cases hh1200 : i.val<1248
                                                    · exact hcGraphC_range1200 i (by omega) (by omega)
                                                    ·
                                                      by_cases hh1248 : i.val<1296
                                                      · exact hcGraphC_range1248 i (by omega) (by omega)
                                                      ·
                                                        by_cases hh1296 : i.val<1344
                                                        · exact hcGraphC_range1296 i (by omega) (by omega)
                                                        ·
                                                          by_cases hh1344 : i.val<1392
                                                          · exact hcGraphC_range1344 i (by omega) (by omega)
                                                          ·
                                                            by_cases hh1392 : i.val<1440
                                                            · exact hcGraphC_range1392 i (by omega) (by omega)
                                                            ·
                                                              by_cases hh1440 : i.val<1488
                                                              · exact hcGraphC_range1440 i (by omega) (by omega)
                                                              ·
                                                                by_cases hh1488 : i.val<1536
                                                                · exact hcGraphC_range1488 i (by omega) (by omega)
                                                                ·
                                                                  by_cases hh1536 : i.val<1584
                                                                  · exact hcGraphC_range1536 i (by omega) (by omega)
                                                                  ·
                                                                    by_cases hh1584 : i.val<1632
                                                                    · exact hcGraphC_range1584 i (by omega) (by omega)
                                                                    ·
                                                                      by_cases hh1632 : i.val<1680
                                                                      · exact hcGraphC_range1632 i (by omega) (by omega)
                                                                      ·
                                                                        by_cases hh1680 : i.val<1728
                                                                        · exact hcGraphC_range1680 i (by omega) (by omega)
                                                                        ·
                                                                          by_cases hh1728 : i.val<1776
                                                                          · exact hcGraphC_range1728 i (by omega) (by omega)
                                                                          ·
                                                                            by_cases hh1776 : i.val<1824
                                                                            · exact hcGraphC_range1776 i (by omega) (by omega)
                                                                            ·
                                                                              by_cases hh1824 : i.val<1872
                                                                              · exact hcGraphC_range1824 i (by omega) (by omega)
                                                                              ·
                                                                                by_cases hh1872 : i.val<1920
                                                                                · exact hcGraphC_range1872 i (by omega) (by omega)
                                                                                ·
                                                                                  by_cases hh1920 : i.val<1968
                                                                                  · exact hcGraphC_range1920 i (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases hh1968 : i.val<2016
                                                                                    · exact hcGraphC_range1968 i (by omega) (by omega)
                                                                                    ·
                                                                                      by_cases hh2016 : i.val<2064
                                                                                      · exact hcGraphC_range2016 i (by omega) (by omega)
                                                                                      ·
                                                                                        by_cases hh2064 : i.val<2112
                                                                                        · exact hcGraphC_range2064 i (by omega) (by omega)
                                                                                        ·
                                                                                          by_cases hh2112 : i.val<2160
                                                                                          · exact hcGraphC_range2112 i (by omega) (by omega)
                                                                                          ·
                                                                                            by_cases hh2160 : i.val<2208
                                                                                            · exact hcGraphC_range2160 i (by omega) (by omega)
                                                                                            ·
                                                                                              by_cases hh2208 : i.val<2256
                                                                                              · exact hcGraphC_range2208 i (by omega) (by omega)
                                                                                              ·
                                                                                                by_cases hh2256 : i.val<2304
                                                                                                · exact hcGraphC_range2256 i (by omega) (by omega)
                                                                                                ·
                                                                                                  exact hcGraphC_range2304 i (by omega) (by omega)
#print axioms hcGraphC_check
def hcGraphCCert : MixedGraphCert hcProfile center2Profile HCGraphCCount where
  pos := by decide
  node := hcGraphCNode
  parent := hcGraphCParent
  mark := hcGraphCMarked
  pred := hcGraphCPred
  origin := hcGraphC_origin
  reach i := (hcGraphC_check i).1
  cofinal i := by
    intro hm
    have hp := (hcGraphC_check i).2.1 hm
    refine ⟨hp.1,?_⟩
    rcases hp.2 with ⟨he,hne⟩|ha
    · rcases (hcGraphC_check i).1 with hz|⟨_,ha⟩
      · exact False.elim (hne hz)
      · rw [he]
        exact ha
    · exact ha

/-- Exact assigned bit at a selected source node: one physical mixed link
    to a coarse target with rank strictly below BOTH source projections. -/
theorem hcGraphC_mask_sound (i : Fin HCGraphCCount) (z : Fin 11)
    (hb : (hcGraphCMask i).testBit z.val=true) :
    ∃ b, CofinalBetween hcProfile center2Profile ((hcGraphCNode i).2.1,z) b ∧
      hcRankC b<hcMinRank ((hcGraphCNode i).2.1,z) := by
  rcases (hcGraphC_check i).2.2 with h0|⟨hm,hall⟩
  · rw [h0] at hb; simp at hb
  · have hz := (List.all_eq_true.mp hall) z (List.mem_ofFn.mpr ⟨_,rfl⟩)
    rw [if_pos hb] at hz
    obtain ⟨r,hr,hl⟩ := List.any_eq_true.mp hz
    unfold hcGraphCLowerRow at hl
    split at hl
    next hs =>
      have hc := mixed_cert_cofinal hcProfile center2Profile hcGraphCCert i hm
      exact ⟨_,mixed_cofinal_terminal hcProfile center2Profile (hcGraphCNode i) hc z r hr hs,of_decide_eq_true hl⟩
    next _ => contradiction
#print axioms hcGraphC_mask_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
