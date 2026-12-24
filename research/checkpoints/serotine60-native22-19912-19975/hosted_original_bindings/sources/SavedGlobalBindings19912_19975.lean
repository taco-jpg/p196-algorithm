import P196.FoldedDFAMonitor.Native22Refutation.SavedTraceAssembly
import P196.FoldedDFAMonitor.Native22Refutation.SavedInitialBindings19912_19975
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19912_19919
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19920_19927
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19928_19935
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19936_19943
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19944_19951
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19952_19959
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19960_19967
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransports19968_19975
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19963
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19950

/-! SOURCE-ONLY DRAFT.
Exact original location, action, clause, and ordered-hint bindings for64 saved actions.
Every final local UNSAT consequence reuses its imported local proof.
No generic prior-hint proof, full-sequence refutation, or P196 verdict is supplied.
No new compilation or acceptance is asserted. -/
namespace Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Original action19912: learned ordinal449, full trace position898. -/
theorem traceLocation19912_binding :
    SavedTraceAccess.learnedLocation ⟨449, by decide⟩ = (⟨898, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19912_binding :
    traceBlock003[130]? = some (.addRup 19912 #[-4034, 10891] #[272, 9582, 9594, 10606, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 20, 15, 10635, 10636, 11467]) := by
  rfl

theorem learnedAction19912_binding :
    SavedTraceAccess.learnedAction ⟨449, by decide⟩ = .addRup 19912 #[-4034, 10891] #[272, 9582, 9594, 10606, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 20, 15, 10635, 10636, 11467] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19912_binding]
  change (traceBlock003[130]?).getD (.del #[]) = _
  rw [traceAction19912_binding] <;> rfl

theorem learnedHints19912_binding :
    SavedTraceAccess.learnedHints ⟨449, by decide⟩ = #[272, 9582, 9594, 10606, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 20, 15, 10635, 10636, 11467] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19912_binding] <;> rfl

theorem learnedClause19912_binding :
    SavedTraceAccess.learnedClause ⟨449, by decide⟩ = RupComposition.SavedStep19912Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19912_binding] <;> rfl

theorem mappedHints19912_binding :
    (SavedTraceAssembly.savedHintIndices ⟨449, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19912Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨449, by decide⟩ = [271, 9581, 9593, 10605, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 1707, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 19, 14, 10634, 10635, 11466] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19912_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨449, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9581, SavedTraceAssembly.savedClause 9593, SavedTraceAssembly.savedClause 10605, SavedTraceAssembly.savedClause 476, SavedTraceAssembly.savedClause 477, SavedTraceAssembly.savedClause 478, SavedTraceAssembly.savedClause 479, SavedTraceAssembly.savedClause 480, SavedTraceAssembly.savedClause 481, SavedTraceAssembly.savedClause 482, SavedTraceAssembly.savedClause 483, SavedTraceAssembly.savedClause 484, SavedTraceAssembly.savedClause 485, SavedTraceAssembly.savedClause 486, SavedTraceAssembly.savedClause 487, SavedTraceAssembly.savedClause 488, SavedTraceAssembly.savedClause 489, SavedTraceAssembly.savedClause 490, SavedTraceAssembly.savedClause 491, SavedTraceAssembly.savedClause 492, SavedTraceAssembly.savedClause 493, SavedTraceAssembly.savedClause 494, SavedTraceAssembly.savedClause 495, SavedTraceAssembly.savedClause 496, SavedTraceAssembly.savedClause 1707, SavedTraceAssembly.savedClause 1708, SavedTraceAssembly.savedClause 1709, SavedTraceAssembly.savedClause 1710, SavedTraceAssembly.savedClause 1711, SavedTraceAssembly.savedClause 1712, SavedTraceAssembly.savedClause 1713, SavedTraceAssembly.savedClause 1714, SavedTraceAssembly.savedClause 1715, SavedTraceAssembly.savedClause 1716, SavedTraceAssembly.savedClause 1717, SavedTraceAssembly.savedClause 1718, SavedTraceAssembly.savedClause 1719, SavedTraceAssembly.savedClause 1720, SavedTraceAssembly.savedClause 1721, SavedTraceAssembly.savedClause 1722, SavedTraceAssembly.savedClause 1723, SavedTraceAssembly.savedClause 1724, SavedTraceAssembly.savedClause 1725, SavedTraceAssembly.savedClause 1726, SavedTraceAssembly.savedClause 1727, SavedTraceAssembly.savedClause 497, SavedTraceAssembly.savedClause 498, SavedTraceAssembly.savedClause 499, SavedTraceAssembly.savedClause 500, SavedTraceAssembly.savedClause 501, SavedTraceAssembly.savedClause 502, SavedTraceAssembly.savedClause 503, SavedTraceAssembly.savedClause 504, SavedTraceAssembly.savedClause 505, SavedTraceAssembly.savedClause 506, SavedTraceAssembly.savedClause 507, SavedTraceAssembly.savedClause 508, SavedTraceAssembly.savedClause 509, SavedTraceAssembly.savedClause 510, SavedTraceAssembly.savedClause 511, SavedTraceAssembly.savedClause 512, SavedTraceAssembly.savedClause 513, SavedTraceAssembly.savedClause 514, SavedTraceAssembly.savedClause 515, SavedTraceAssembly.savedClause 516, SavedTraceAssembly.savedClause 517, SavedTraceAssembly.savedClause 1728, SavedTraceAssembly.savedClause 1729, SavedTraceAssembly.savedClause 1730, SavedTraceAssembly.savedClause 1731, SavedTraceAssembly.savedClause 1732, SavedTraceAssembly.savedClause 1733, SavedTraceAssembly.savedClause 1734, SavedTraceAssembly.savedClause 1735, SavedTraceAssembly.savedClause 1736, SavedTraceAssembly.savedClause 1737, SavedTraceAssembly.savedClause 1738, SavedTraceAssembly.savedClause 1739, SavedTraceAssembly.savedClause 1740, SavedTraceAssembly.savedClause 1741, SavedTraceAssembly.savedClause 1742, SavedTraceAssembly.savedClause 1743, SavedTraceAssembly.savedClause 1744, SavedTraceAssembly.savedClause 1745, SavedTraceAssembly.savedClause 1746, SavedTraceAssembly.savedClause 1747, SavedTraceAssembly.savedClause 1748, SavedTraceAssembly.savedClause 19, SavedTraceAssembly.savedClause 14, SavedTraceAssembly.savedClause 10634, SavedTraceAssembly.savedClause 10635, SavedTraceAssembly.savedClause 11466] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19912Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9581, by decide⟩, SavedInitialBindings19912_19975.hint9582_binding, SavedTraceAssembly.savedClause_initial ⟨9593, by decide⟩, SavedInitialBindings19912_19975.hint9594_binding, SavedTraceAssembly.savedClause_initial ⟨10605, by decide⟩, SavedInitialBindings19912_19975.hint10606_binding, SavedTraceAssembly.savedClause_initial ⟨476, by decide⟩, SavedInitialBindings19912_19975.hint477_binding, SavedTraceAssembly.savedClause_initial ⟨477, by decide⟩, SavedInitialBindings19912_19975.hint478_binding, SavedTraceAssembly.savedClause_initial ⟨478, by decide⟩, SavedInitialBindings19912_19975.hint479_binding, SavedTraceAssembly.savedClause_initial ⟨479, by decide⟩, SavedInitialBindings19912_19975.hint480_binding, SavedTraceAssembly.savedClause_initial ⟨480, by decide⟩, SavedInitialBindings19912_19975.hint481_binding, SavedTraceAssembly.savedClause_initial ⟨481, by decide⟩, SavedInitialBindings19912_19975.hint482_binding, SavedTraceAssembly.savedClause_initial ⟨482, by decide⟩, SavedInitialBindings19912_19975.hint483_binding, SavedTraceAssembly.savedClause_initial ⟨483, by decide⟩, SavedInitialBindings19912_19975.hint484_binding, SavedTraceAssembly.savedClause_initial ⟨484, by decide⟩, SavedInitialBindings19912_19975.hint485_binding, SavedTraceAssembly.savedClause_initial ⟨485, by decide⟩, SavedInitialBindings19912_19975.hint486_binding, SavedTraceAssembly.savedClause_initial ⟨486, by decide⟩, SavedInitialBindings19912_19975.hint487_binding, SavedTraceAssembly.savedClause_initial ⟨487, by decide⟩, SavedInitialBindings19912_19975.hint488_binding, SavedTraceAssembly.savedClause_initial ⟨488, by decide⟩, SavedInitialBindings19912_19975.hint489_binding, SavedTraceAssembly.savedClause_initial ⟨489, by decide⟩, SavedInitialBindings19912_19975.hint490_binding, SavedTraceAssembly.savedClause_initial ⟨490, by decide⟩, SavedInitialBindings19912_19975.hint491_binding, SavedTraceAssembly.savedClause_initial ⟨491, by decide⟩, SavedInitialBindings19912_19975.hint492_binding, SavedTraceAssembly.savedClause_initial ⟨492, by decide⟩, SavedInitialBindings19912_19975.hint493_binding, SavedTraceAssembly.savedClause_initial ⟨493, by decide⟩, SavedInitialBindings19912_19975.hint494_binding, SavedTraceAssembly.savedClause_initial ⟨494, by decide⟩, SavedInitialBindings19912_19975.hint495_binding, SavedTraceAssembly.savedClause_initial ⟨495, by decide⟩, SavedInitialBindings19912_19975.hint496_binding, SavedTraceAssembly.savedClause_initial ⟨496, by decide⟩, SavedInitialBindings19912_19975.hint497_binding, SavedTraceAssembly.savedClause_initial ⟨1707, by decide⟩, SavedInitialBindings19912_19975.hint1708_binding, SavedTraceAssembly.savedClause_initial ⟨1708, by decide⟩, SavedInitialBindings19912_19975.hint1709_binding, SavedTraceAssembly.savedClause_initial ⟨1709, by decide⟩, SavedInitialBindings19912_19975.hint1710_binding, SavedTraceAssembly.savedClause_initial ⟨1710, by decide⟩, SavedInitialBindings19912_19975.hint1711_binding, SavedTraceAssembly.savedClause_initial ⟨1711, by decide⟩, SavedInitialBindings19912_19975.hint1712_binding, SavedTraceAssembly.savedClause_initial ⟨1712, by decide⟩, SavedInitialBindings19912_19975.hint1713_binding, SavedTraceAssembly.savedClause_initial ⟨1713, by decide⟩, SavedInitialBindings19912_19975.hint1714_binding, SavedTraceAssembly.savedClause_initial ⟨1714, by decide⟩, SavedInitialBindings19912_19975.hint1715_binding, SavedTraceAssembly.savedClause_initial ⟨1715, by decide⟩, SavedInitialBindings19912_19975.hint1716_binding, SavedTraceAssembly.savedClause_initial ⟨1716, by decide⟩, SavedInitialBindings19912_19975.hint1717_binding, SavedTraceAssembly.savedClause_initial ⟨1717, by decide⟩, SavedInitialBindings19912_19975.hint1718_binding, SavedTraceAssembly.savedClause_initial ⟨1718, by decide⟩, SavedInitialBindings19912_19975.hint1719_binding, SavedTraceAssembly.savedClause_initial ⟨1719, by decide⟩, SavedInitialBindings19912_19975.hint1720_binding, SavedTraceAssembly.savedClause_initial ⟨1720, by decide⟩, SavedInitialBindings19912_19975.hint1721_binding, SavedTraceAssembly.savedClause_initial ⟨1721, by decide⟩, SavedInitialBindings19912_19975.hint1722_binding, SavedTraceAssembly.savedClause_initial ⟨1722, by decide⟩, SavedInitialBindings19912_19975.hint1723_binding, SavedTraceAssembly.savedClause_initial ⟨1723, by decide⟩, SavedInitialBindings19912_19975.hint1724_binding, SavedTraceAssembly.savedClause_initial ⟨1724, by decide⟩, SavedInitialBindings19912_19975.hint1725_binding, SavedTraceAssembly.savedClause_initial ⟨1725, by decide⟩, SavedInitialBindings19912_19975.hint1726_binding, SavedTraceAssembly.savedClause_initial ⟨1726, by decide⟩, SavedInitialBindings19912_19975.hint1727_binding, SavedTraceAssembly.savedClause_initial ⟨1727, by decide⟩, SavedInitialBindings19912_19975.hint1728_binding, SavedTraceAssembly.savedClause_initial ⟨497, by decide⟩, SavedInitialBindings19912_19975.hint498_binding, SavedTraceAssembly.savedClause_initial ⟨498, by decide⟩, SavedInitialBindings19912_19975.hint499_binding, SavedTraceAssembly.savedClause_initial ⟨499, by decide⟩, SavedInitialBindings19912_19975.hint500_binding, SavedTraceAssembly.savedClause_initial ⟨500, by decide⟩, SavedInitialBindings19912_19975.hint501_binding, SavedTraceAssembly.savedClause_initial ⟨501, by decide⟩, SavedInitialBindings19912_19975.hint502_binding, SavedTraceAssembly.savedClause_initial ⟨502, by decide⟩, SavedInitialBindings19912_19975.hint503_binding, SavedTraceAssembly.savedClause_initial ⟨503, by decide⟩, SavedInitialBindings19912_19975.hint504_binding, SavedTraceAssembly.savedClause_initial ⟨504, by decide⟩, SavedInitialBindings19912_19975.hint505_binding, SavedTraceAssembly.savedClause_initial ⟨505, by decide⟩, SavedInitialBindings19912_19975.hint506_binding, SavedTraceAssembly.savedClause_initial ⟨506, by decide⟩, SavedInitialBindings19912_19975.hint507_binding, SavedTraceAssembly.savedClause_initial ⟨507, by decide⟩, SavedInitialBindings19912_19975.hint508_binding, SavedTraceAssembly.savedClause_initial ⟨508, by decide⟩, SavedInitialBindings19912_19975.hint509_binding, SavedTraceAssembly.savedClause_initial ⟨509, by decide⟩, SavedInitialBindings19912_19975.hint510_binding, SavedTraceAssembly.savedClause_initial ⟨510, by decide⟩, SavedInitialBindings19912_19975.hint511_binding, SavedTraceAssembly.savedClause_initial ⟨511, by decide⟩, SavedInitialBindings19912_19975.hint512_binding, SavedTraceAssembly.savedClause_initial ⟨512, by decide⟩, SavedInitialBindings19912_19975.hint513_binding, SavedTraceAssembly.savedClause_initial ⟨513, by decide⟩, SavedInitialBindings19912_19975.hint514_binding, SavedTraceAssembly.savedClause_initial ⟨514, by decide⟩, SavedInitialBindings19912_19975.hint515_binding, SavedTraceAssembly.savedClause_initial ⟨515, by decide⟩, SavedInitialBindings19912_19975.hint516_binding, SavedTraceAssembly.savedClause_initial ⟨516, by decide⟩, SavedInitialBindings19912_19975.hint517_binding, SavedTraceAssembly.savedClause_initial ⟨517, by decide⟩, SavedInitialBindings19912_19975.hint518_binding, SavedTraceAssembly.savedClause_initial ⟨1728, by decide⟩, SavedInitialBindings19912_19975.hint1729_binding, SavedTraceAssembly.savedClause_initial ⟨1729, by decide⟩, SavedInitialBindings19912_19975.hint1730_binding, SavedTraceAssembly.savedClause_initial ⟨1730, by decide⟩, SavedInitialBindings19912_19975.hint1731_binding, SavedTraceAssembly.savedClause_initial ⟨1731, by decide⟩, SavedInitialBindings19912_19975.hint1732_binding, SavedTraceAssembly.savedClause_initial ⟨1732, by decide⟩, SavedInitialBindings19912_19975.hint1733_binding, SavedTraceAssembly.savedClause_initial ⟨1733, by decide⟩, SavedInitialBindings19912_19975.hint1734_binding, SavedTraceAssembly.savedClause_initial ⟨1734, by decide⟩, SavedInitialBindings19912_19975.hint1735_binding, SavedTraceAssembly.savedClause_initial ⟨1735, by decide⟩, SavedInitialBindings19912_19975.hint1736_binding, SavedTraceAssembly.savedClause_initial ⟨1736, by decide⟩, SavedInitialBindings19912_19975.hint1737_binding, SavedTraceAssembly.savedClause_initial ⟨1737, by decide⟩, SavedInitialBindings19912_19975.hint1738_binding, SavedTraceAssembly.savedClause_initial ⟨1738, by decide⟩, SavedInitialBindings19912_19975.hint1739_binding, SavedTraceAssembly.savedClause_initial ⟨1739, by decide⟩, SavedInitialBindings19912_19975.hint1740_binding, SavedTraceAssembly.savedClause_initial ⟨1740, by decide⟩, SavedInitialBindings19912_19975.hint1741_binding, SavedTraceAssembly.savedClause_initial ⟨1741, by decide⟩, SavedInitialBindings19912_19975.hint1742_binding, SavedTraceAssembly.savedClause_initial ⟨1742, by decide⟩, SavedInitialBindings19912_19975.hint1743_binding, SavedTraceAssembly.savedClause_initial ⟨1743, by decide⟩, SavedInitialBindings19912_19975.hint1744_binding, SavedTraceAssembly.savedClause_initial ⟨1744, by decide⟩, SavedInitialBindings19912_19975.hint1745_binding, SavedTraceAssembly.savedClause_initial ⟨1745, by decide⟩, SavedInitialBindings19912_19975.hint1746_binding, SavedTraceAssembly.savedClause_initial ⟨1746, by decide⟩, SavedInitialBindings19912_19975.hint1747_binding, SavedTraceAssembly.savedClause_initial ⟨1747, by decide⟩, SavedInitialBindings19912_19975.hint1748_binding, SavedTraceAssembly.savedClause_initial ⟨1748, by decide⟩, SavedInitialBindings19912_19975.hint1749_binding, SavedTraceAssembly.savedClause_initial ⟨19, by decide⟩, SavedInitialBindings19912_19975.hint20_binding, SavedTraceAssembly.savedClause_initial ⟨14, by decide⟩, SavedInitialBindings19912_19975.hint15_binding, SavedTraceAssembly.savedClause_initial ⟨10634, by decide⟩, SavedInitialBindings19912_19975.hint10635_binding, SavedTraceAssembly.savedClause_initial ⟨10635, by decide⟩, SavedInitialBindings19912_19975.hint10636_binding, SavedTraceAssembly.savedClause_initial ⟨11466, by decide⟩, SavedInitialBindings19912_19975.hint11467_binding] <;> rfl

theorem localFormula19912_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨449, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨449, by decide⟩)) = RupComposition.SavedStep19912Direct.localFormula := by
  rw [mappedHints19912_binding, learnedClause19912_binding]
  rfl

theorem savedLocal19912_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨449, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨449, by decide⟩)) := by
  rw [localFormula19912_binding]
  exact RupComposition.SavedStep19912Direct.saved_local_unsat

/-- Original action19913: learned ordinal450, full trace position900. -/
theorem traceLocation19913_binding :
    SavedTraceAccess.learnedLocation ⟨450, by decide⟩ = (⟨900, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19913_binding :
    traceBlock003[132]? = some (.addRup 19913 #[-10315, 10913] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11854]) := by
  rfl

theorem learnedAction19913_binding :
    SavedTraceAccess.learnedAction ⟨450, by decide⟩ = .addRup 19913 #[-10315, 10913] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11854] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19913_binding]
  change (traceBlock003[132]?).getD (.del #[]) = _
  rw [traceAction19913_binding] <;> rfl

theorem learnedHints19913_binding :
    SavedTraceAccess.learnedHints ⟨450, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11854] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19913_binding] <;> rfl

theorem learnedClause19913_binding :
    SavedTraceAccess.learnedClause ⟨450, by decide⟩ = RupComposition.SavedStep19913Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19913_binding] <;> rfl

theorem mappedHints19913_binding :
    (SavedTraceAssembly.savedHintIndices ⟨450, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19913Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨450, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 11853] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19913_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨450, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 11853] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19913Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨11853, by decide⟩, SavedInitialBindings19912_19975.hint11854_binding] <;> rfl

theorem localFormula19913_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨450, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨450, by decide⟩)) = RupComposition.SavedStep19913Direct.localFormula := by
  rw [mappedHints19913_binding, learnedClause19913_binding]
  rfl

theorem savedLocal19913_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨450, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨450, by decide⟩)) := by
  rw [localFormula19913_binding]
  exact RupComposition.SavedStep19913Direct.saved_local_unsat

/-- Original action19914: learned ordinal451, full trace position902. -/
theorem traceLocation19914_binding :
    SavedTraceAccess.learnedLocation ⟨451, by decide⟩ = (⟨902, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19914_binding :
    traceBlock003[134]? = some (.addRup 19914 #[-10316, 10914] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11855]) := by
  rfl

theorem learnedAction19914_binding :
    SavedTraceAccess.learnedAction ⟨451, by decide⟩ = .addRup 19914 #[-10316, 10914] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11855] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19914_binding]
  change (traceBlock003[134]?).getD (.del #[]) = _
  rw [traceAction19914_binding] <;> rfl

theorem learnedHints19914_binding :
    SavedTraceAccess.learnedHints ⟨451, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11855] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19914_binding] <;> rfl

theorem learnedClause19914_binding :
    SavedTraceAccess.learnedClause ⟨451, by decide⟩ = RupComposition.SavedStep19914Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19914_binding] <;> rfl

theorem mappedHints19914_binding :
    (SavedTraceAssembly.savedHintIndices ⟨451, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19914Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨451, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 11854] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19914_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨451, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 11854] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19914Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨11854, by decide⟩, SavedInitialBindings19912_19975.hint11855_binding] <;> rfl

theorem localFormula19914_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨451, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨451, by decide⟩)) = RupComposition.SavedStep19914Direct.localFormula := by
  rw [mappedHints19914_binding, learnedClause19914_binding]
  rfl

theorem savedLocal19914_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨451, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨451, by decide⟩)) := by
  rw [localFormula19914_binding]
  exact RupComposition.SavedStep19914Direct.saved_local_unsat

/-- Original action19915: learned ordinal452, full trace position904. -/
theorem traceLocation19915_binding :
    SavedTraceAccess.learnedLocation ⟨452, by decide⟩ = (⟨904, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19915_binding :
    traceBlock003[136]? = some (.addRup 19915 #[-10317, 10915] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11856]) := by
  rfl

theorem learnedAction19915_binding :
    SavedTraceAccess.learnedAction ⟨452, by decide⟩ = .addRup 19915 #[-10317, 10915] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11856] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19915_binding]
  change (traceBlock003[136]?).getD (.del #[]) = _
  rw [traceAction19915_binding] <;> rfl

theorem learnedHints19915_binding :
    SavedTraceAccess.learnedHints ⟨452, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11856] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19915_binding] <;> rfl

theorem learnedClause19915_binding :
    SavedTraceAccess.learnedClause ⟨452, by decide⟩ = RupComposition.SavedStep19915Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19915_binding] <;> rfl

theorem mappedHints19915_binding :
    (SavedTraceAssembly.savedHintIndices ⟨452, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19915Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨452, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 11855] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19915_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨452, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 11855] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19915Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨11855, by decide⟩, SavedInitialBindings19912_19975.hint11856_binding] <;> rfl

theorem localFormula19915_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨452, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨452, by decide⟩)) = RupComposition.SavedStep19915Direct.localFormula := by
  rw [mappedHints19915_binding, learnedClause19915_binding]
  rfl

theorem savedLocal19915_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨452, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨452, by decide⟩)) := by
  rw [localFormula19915_binding]
  exact RupComposition.SavedStep19915Direct.saved_local_unsat

/-- Original action19916: learned ordinal453, full trace position906. -/
theorem traceLocation19916_binding :
    SavedTraceAccess.learnedLocation ⟨453, by decide⟩ = (⟨906, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19916_binding :
    traceBlock003[138]? = some (.addRup 19916 #[-10318, 10916] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11857]) := by
  rfl

theorem learnedAction19916_binding :
    SavedTraceAccess.learnedAction ⟨453, by decide⟩ = .addRup 19916 #[-10318, 10916] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11857] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19916_binding]
  change (traceBlock003[138]?).getD (.del #[]) = _
  rw [traceAction19916_binding] <;> rfl

theorem learnedHints19916_binding :
    SavedTraceAccess.learnedHints ⟨453, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11857] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19916_binding] <;> rfl

theorem learnedClause19916_binding :
    SavedTraceAccess.learnedClause ⟨453, by decide⟩ = RupComposition.SavedStep19916Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19916_binding] <;> rfl

theorem mappedHints19916_binding :
    (SavedTraceAssembly.savedHintIndices ⟨453, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19916Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨453, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 11856] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19916_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨453, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 11856] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19916Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨11856, by decide⟩, SavedInitialBindings19912_19975.hint11857_binding] <;> rfl

theorem localFormula19916_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨453, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨453, by decide⟩)) = RupComposition.SavedStep19916Direct.localFormula := by
  rw [mappedHints19916_binding, learnedClause19916_binding]
  rfl

theorem savedLocal19916_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨453, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨453, by decide⟩)) := by
  rw [localFormula19916_binding]
  exact RupComposition.SavedStep19916Direct.saved_local_unsat

/-- Original action19917: learned ordinal454, full trace position908. -/
theorem traceLocation19917_binding :
    SavedTraceAccess.learnedLocation ⟨454, by decide⟩ = (⟨908, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19917_binding :
    traceBlock003[140]? = some (.addRup 19917 #[-11248, 11117] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12058]) := by
  rfl

theorem learnedAction19917_binding :
    SavedTraceAccess.learnedAction ⟨454, by decide⟩ = .addRup 19917 #[-11248, 11117] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12058] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19917_binding]
  change (traceBlock003[140]?).getD (.del #[]) = _
  rw [traceAction19917_binding] <;> rfl

theorem learnedHints19917_binding :
    SavedTraceAccess.learnedHints ⟨454, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12058] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19917_binding] <;> rfl

theorem learnedClause19917_binding :
    SavedTraceAccess.learnedClause ⟨454, by decide⟩ = RupComposition.SavedStep19917Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19917_binding] <;> rfl

theorem mappedHints19917_binding :
    (SavedTraceAssembly.savedHintIndices ⟨454, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19917Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨454, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12057] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19917_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨454, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12057] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19917Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12057, by decide⟩, SavedInitialBindings19912_19975.hint12058_binding] <;> rfl

theorem localFormula19917_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨454, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨454, by decide⟩)) = RupComposition.SavedStep19917Direct.localFormula := by
  rw [mappedHints19917_binding, learnedClause19917_binding]
  rfl

theorem savedLocal19917_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨454, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨454, by decide⟩)) := by
  rw [localFormula19917_binding]
  exact RupComposition.SavedStep19917Direct.saved_local_unsat

/-- Original action19918: learned ordinal455, full trace position910. -/
theorem traceLocation19918_binding :
    SavedTraceAccess.learnedLocation ⟨455, by decide⟩ = (⟨910, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19918_binding :
    traceBlock003[142]? = some (.addRup 19918 #[-11252, 11119] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12060]) := by
  rfl

theorem learnedAction19918_binding :
    SavedTraceAccess.learnedAction ⟨455, by decide⟩ = .addRup 19918 #[-11252, 11119] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12060] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19918_binding]
  change (traceBlock003[142]?).getD (.del #[]) = _
  rw [traceAction19918_binding] <;> rfl

theorem learnedHints19918_binding :
    SavedTraceAccess.learnedHints ⟨455, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12060] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19918_binding] <;> rfl

theorem learnedClause19918_binding :
    SavedTraceAccess.learnedClause ⟨455, by decide⟩ = RupComposition.SavedStep19918Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19918_binding] <;> rfl

theorem mappedHints19918_binding :
    (SavedTraceAssembly.savedHintIndices ⟨455, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19918Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨455, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12059] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19918_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨455, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12059] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19918Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12059, by decide⟩, SavedInitialBindings19912_19975.hint12060_binding] <;> rfl

theorem localFormula19918_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨455, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨455, by decide⟩)) = RupComposition.SavedStep19918Direct.localFormula := by
  rw [mappedHints19918_binding, learnedClause19918_binding]
  rfl

theorem savedLocal19918_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨455, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨455, by decide⟩)) := by
  rw [localFormula19918_binding]
  exact RupComposition.SavedStep19918Direct.saved_local_unsat

/-- Original action19919: learned ordinal456, full trace position912. -/
theorem traceLocation19919_binding :
    SavedTraceAccess.learnedLocation ⟨456, by decide⟩ = (⟨912, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19919_binding :
    traceBlock003[144]? = some (.addRup 19919 #[-11253, 11120] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12061]) := by
  rfl

theorem learnedAction19919_binding :
    SavedTraceAccess.learnedAction ⟨456, by decide⟩ = .addRup 19919 #[-11253, 11120] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12061] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19919_binding]
  change (traceBlock003[144]?).getD (.del #[]) = _
  rw [traceAction19919_binding] <;> rfl

theorem learnedHints19919_binding :
    SavedTraceAccess.learnedHints ⟨456, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12061] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19919_binding] <;> rfl

theorem learnedClause19919_binding :
    SavedTraceAccess.learnedClause ⟨456, by decide⟩ = RupComposition.SavedStep19919Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19919_binding] <;> rfl

theorem mappedHints19919_binding :
    (SavedTraceAssembly.savedHintIndices ⟨456, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19919Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨456, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12060] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19919_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨456, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12060] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19919Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12060, by decide⟩, SavedInitialBindings19912_19975.hint12061_binding] <;> rfl

theorem localFormula19919_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨456, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨456, by decide⟩)) = RupComposition.SavedStep19919Direct.localFormula := by
  rw [mappedHints19919_binding, learnedClause19919_binding]
  rfl

theorem savedLocal19919_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨456, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨456, by decide⟩)) := by
  rw [localFormula19919_binding]
  exact RupComposition.SavedStep19919Direct.saved_local_unsat

/-- Original action19920: learned ordinal457, full trace position914. -/
theorem traceLocation19920_binding :
    SavedTraceAccess.learnedLocation ⟨457, by decide⟩ = (⟨914, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19920_binding :
    traceBlock003[146]? = some (.addRup 19920 #[-11249, 11121] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12062]) := by
  rfl

theorem learnedAction19920_binding :
    SavedTraceAccess.learnedAction ⟨457, by decide⟩ = .addRup 19920 #[-11249, 11121] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12062] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19920_binding]
  change (traceBlock003[146]?).getD (.del #[]) = _
  rw [traceAction19920_binding] <;> rfl

theorem learnedHints19920_binding :
    SavedTraceAccess.learnedHints ⟨457, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12062] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19920_binding] <;> rfl

theorem learnedClause19920_binding :
    SavedTraceAccess.learnedClause ⟨457, by decide⟩ = RupComposition.SavedStep19920Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19920_binding] <;> rfl

theorem mappedHints19920_binding :
    (SavedTraceAssembly.savedHintIndices ⟨457, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19920Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨457, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12061] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19920_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨457, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12061] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19920Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12061, by decide⟩, SavedInitialBindings19912_19975.hint12062_binding] <;> rfl

theorem localFormula19920_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨457, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨457, by decide⟩)) = RupComposition.SavedStep19920Direct.localFormula := by
  rw [mappedHints19920_binding, learnedClause19920_binding]
  rfl

theorem savedLocal19920_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨457, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨457, by decide⟩)) := by
  rw [localFormula19920_binding]
  exact RupComposition.SavedStep19920Direct.saved_local_unsat

/-- Original action19921: learned ordinal458, full trace position916. -/
theorem traceLocation19921_binding :
    SavedTraceAccess.learnedLocation ⟨458, by decide⟩ = (⟨916, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19921_binding :
    traceBlock003[148]? = some (.addRup 19921 #[-11250, 11122] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12063]) := by
  rfl

theorem learnedAction19921_binding :
    SavedTraceAccess.learnedAction ⟨458, by decide⟩ = .addRup 19921 #[-11250, 11122] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12063] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19921_binding]
  change (traceBlock003[148]?).getD (.del #[]) = _
  rw [traceAction19921_binding] <;> rfl

theorem learnedHints19921_binding :
    SavedTraceAccess.learnedHints ⟨458, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12063] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19921_binding] <;> rfl

theorem learnedClause19921_binding :
    SavedTraceAccess.learnedClause ⟨458, by decide⟩ = RupComposition.SavedStep19921Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19921_binding] <;> rfl

theorem mappedHints19921_binding :
    (SavedTraceAssembly.savedHintIndices ⟨458, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19921Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨458, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12062] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19921_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨458, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12062] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19921Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12062, by decide⟩, SavedInitialBindings19912_19975.hint12063_binding] <;> rfl

theorem localFormula19921_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨458, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨458, by decide⟩)) = RupComposition.SavedStep19921Direct.localFormula := by
  rw [mappedHints19921_binding, learnedClause19921_binding]
  rfl

theorem savedLocal19921_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨458, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨458, by decide⟩)) := by
  rw [localFormula19921_binding]
  exact RupComposition.SavedStep19921Direct.saved_local_unsat

/-- Original action19922: learned ordinal459, full trace position918. -/
theorem traceLocation19922_binding :
    SavedTraceAccess.learnedLocation ⟨459, by decide⟩ = (⟨918, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19922_binding :
    traceBlock003[150]? = some (.addRup 19922 #[-11157, 11258] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12132]) := by
  rfl

theorem learnedAction19922_binding :
    SavedTraceAccess.learnedAction ⟨459, by decide⟩ = .addRup 19922 #[-11157, 11258] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12132] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19922_binding]
  change (traceBlock003[150]?).getD (.del #[]) = _
  rw [traceAction19922_binding] <;> rfl

theorem learnedHints19922_binding :
    SavedTraceAccess.learnedHints ⟨459, by decide⟩ = #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12132] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19922_binding] <;> rfl

theorem learnedClause19922_binding :
    SavedTraceAccess.learnedClause ⟨459, by decide⟩ = RupComposition.SavedStep19922Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19922_binding] <;> rfl

theorem mappedHints19922_binding :
    (SavedTraceAssembly.savedHintIndices ⟨459, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19922Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨459, by decide⟩ = [9576, 9594, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 28, 12131] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19922_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨459, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9576, SavedTraceAssembly.savedClause 9594, SavedTraceAssembly.savedClause 1154, SavedTraceAssembly.savedClause 1155, SavedTraceAssembly.savedClause 1156, SavedTraceAssembly.savedClause 1157, SavedTraceAssembly.savedClause 1158, SavedTraceAssembly.savedClause 1159, SavedTraceAssembly.savedClause 1160, SavedTraceAssembly.savedClause 1161, SavedTraceAssembly.savedClause 1162, SavedTraceAssembly.savedClause 1163, SavedTraceAssembly.savedClause 1164, SavedTraceAssembly.savedClause 1165, SavedTraceAssembly.savedClause 1166, SavedTraceAssembly.savedClause 1167, SavedTraceAssembly.savedClause 1168, SavedTraceAssembly.savedClause 1169, SavedTraceAssembly.savedClause 1170, SavedTraceAssembly.savedClause 1171, SavedTraceAssembly.savedClause 1172, SavedTraceAssembly.savedClause 1173, SavedTraceAssembly.savedClause 1174, SavedTraceAssembly.savedClause 1175, SavedTraceAssembly.savedClause 1176, SavedTraceAssembly.savedClause 1177, SavedTraceAssembly.savedClause 1178, SavedTraceAssembly.savedClause 1179, SavedTraceAssembly.savedClause 1180, SavedTraceAssembly.savedClause 1181, SavedTraceAssembly.savedClause 1182, SavedTraceAssembly.savedClause 1183, SavedTraceAssembly.savedClause 1184, SavedTraceAssembly.savedClause 1185, SavedTraceAssembly.savedClause 1186, SavedTraceAssembly.savedClause 1187, SavedTraceAssembly.savedClause 1188, SavedTraceAssembly.savedClause 1189, SavedTraceAssembly.savedClause 1190, SavedTraceAssembly.savedClause 1191, SavedTraceAssembly.savedClause 1192, SavedTraceAssembly.savedClause 1193, SavedTraceAssembly.savedClause 1194, SavedTraceAssembly.savedClause 1195, SavedTraceAssembly.savedClause 28, SavedTraceAssembly.savedClause 12131] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19922Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9576, by decide⟩, SavedInitialBindings19912_19975.hint9577_binding, SavedTraceAssembly.savedClause_initial ⟨9594, by decide⟩, SavedInitialBindings19912_19975.hint9595_binding, SavedTraceAssembly.savedClause_initial ⟨1154, by decide⟩, SavedInitialBindings19912_19975.hint1155_binding, SavedTraceAssembly.savedClause_initial ⟨1155, by decide⟩, SavedInitialBindings19912_19975.hint1156_binding, SavedTraceAssembly.savedClause_initial ⟨1156, by decide⟩, SavedInitialBindings19912_19975.hint1157_binding, SavedTraceAssembly.savedClause_initial ⟨1157, by decide⟩, SavedInitialBindings19912_19975.hint1158_binding, SavedTraceAssembly.savedClause_initial ⟨1158, by decide⟩, SavedInitialBindings19912_19975.hint1159_binding, SavedTraceAssembly.savedClause_initial ⟨1159, by decide⟩, SavedInitialBindings19912_19975.hint1160_binding, SavedTraceAssembly.savedClause_initial ⟨1160, by decide⟩, SavedInitialBindings19912_19975.hint1161_binding, SavedTraceAssembly.savedClause_initial ⟨1161, by decide⟩, SavedInitialBindings19912_19975.hint1162_binding, SavedTraceAssembly.savedClause_initial ⟨1162, by decide⟩, SavedInitialBindings19912_19975.hint1163_binding, SavedTraceAssembly.savedClause_initial ⟨1163, by decide⟩, SavedInitialBindings19912_19975.hint1164_binding, SavedTraceAssembly.savedClause_initial ⟨1164, by decide⟩, SavedInitialBindings19912_19975.hint1165_binding, SavedTraceAssembly.savedClause_initial ⟨1165, by decide⟩, SavedInitialBindings19912_19975.hint1166_binding, SavedTraceAssembly.savedClause_initial ⟨1166, by decide⟩, SavedInitialBindings19912_19975.hint1167_binding, SavedTraceAssembly.savedClause_initial ⟨1167, by decide⟩, SavedInitialBindings19912_19975.hint1168_binding, SavedTraceAssembly.savedClause_initial ⟨1168, by decide⟩, SavedInitialBindings19912_19975.hint1169_binding, SavedTraceAssembly.savedClause_initial ⟨1169, by decide⟩, SavedInitialBindings19912_19975.hint1170_binding, SavedTraceAssembly.savedClause_initial ⟨1170, by decide⟩, SavedInitialBindings19912_19975.hint1171_binding, SavedTraceAssembly.savedClause_initial ⟨1171, by decide⟩, SavedInitialBindings19912_19975.hint1172_binding, SavedTraceAssembly.savedClause_initial ⟨1172, by decide⟩, SavedInitialBindings19912_19975.hint1173_binding, SavedTraceAssembly.savedClause_initial ⟨1173, by decide⟩, SavedInitialBindings19912_19975.hint1174_binding, SavedTraceAssembly.savedClause_initial ⟨1174, by decide⟩, SavedInitialBindings19912_19975.hint1175_binding, SavedTraceAssembly.savedClause_initial ⟨1175, by decide⟩, SavedInitialBindings19912_19975.hint1176_binding, SavedTraceAssembly.savedClause_initial ⟨1176, by decide⟩, SavedInitialBindings19912_19975.hint1177_binding, SavedTraceAssembly.savedClause_initial ⟨1177, by decide⟩, SavedInitialBindings19912_19975.hint1178_binding, SavedTraceAssembly.savedClause_initial ⟨1178, by decide⟩, SavedInitialBindings19912_19975.hint1179_binding, SavedTraceAssembly.savedClause_initial ⟨1179, by decide⟩, SavedInitialBindings19912_19975.hint1180_binding, SavedTraceAssembly.savedClause_initial ⟨1180, by decide⟩, SavedInitialBindings19912_19975.hint1181_binding, SavedTraceAssembly.savedClause_initial ⟨1181, by decide⟩, SavedInitialBindings19912_19975.hint1182_binding, SavedTraceAssembly.savedClause_initial ⟨1182, by decide⟩, SavedInitialBindings19912_19975.hint1183_binding, SavedTraceAssembly.savedClause_initial ⟨1183, by decide⟩, SavedInitialBindings19912_19975.hint1184_binding, SavedTraceAssembly.savedClause_initial ⟨1184, by decide⟩, SavedInitialBindings19912_19975.hint1185_binding, SavedTraceAssembly.savedClause_initial ⟨1185, by decide⟩, SavedInitialBindings19912_19975.hint1186_binding, SavedTraceAssembly.savedClause_initial ⟨1186, by decide⟩, SavedInitialBindings19912_19975.hint1187_binding, SavedTraceAssembly.savedClause_initial ⟨1187, by decide⟩, SavedInitialBindings19912_19975.hint1188_binding, SavedTraceAssembly.savedClause_initial ⟨1188, by decide⟩, SavedInitialBindings19912_19975.hint1189_binding, SavedTraceAssembly.savedClause_initial ⟨1189, by decide⟩, SavedInitialBindings19912_19975.hint1190_binding, SavedTraceAssembly.savedClause_initial ⟨1190, by decide⟩, SavedInitialBindings19912_19975.hint1191_binding, SavedTraceAssembly.savedClause_initial ⟨1191, by decide⟩, SavedInitialBindings19912_19975.hint1192_binding, SavedTraceAssembly.savedClause_initial ⟨1192, by decide⟩, SavedInitialBindings19912_19975.hint1193_binding, SavedTraceAssembly.savedClause_initial ⟨1193, by decide⟩, SavedInitialBindings19912_19975.hint1194_binding, SavedTraceAssembly.savedClause_initial ⟨1194, by decide⟩, SavedInitialBindings19912_19975.hint1195_binding, SavedTraceAssembly.savedClause_initial ⟨1195, by decide⟩, SavedInitialBindings19912_19975.hint1196_binding, SavedTraceAssembly.savedClause_initial ⟨28, by decide⟩, SavedInitialBindings19912_19975.hint29_binding, SavedTraceAssembly.savedClause_initial ⟨12131, by decide⟩, SavedInitialBindings19912_19975.hint12132_binding] <;> rfl

theorem localFormula19922_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨459, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨459, by decide⟩)) = RupComposition.SavedStep19922Direct.localFormula := by
  rw [mappedHints19922_binding, learnedClause19922_binding]
  rfl

theorem savedLocal19922_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨459, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨459, by decide⟩)) := by
  rw [localFormula19922_binding]
  exact RupComposition.SavedStep19922Direct.saved_local_unsat

/-- Original action19923: learned ordinal460, full trace position920. -/
theorem traceLocation19923_binding :
    SavedTraceAccess.learnedLocation ⟨460, by decide⟩ = (⟨920, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19923_binding :
    traceBlock003[152]? = some (.addRup 19923 #[-11158, 11259] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12133]) := by
  rfl

theorem learnedAction19923_binding :
    SavedTraceAccess.learnedAction ⟨460, by decide⟩ = .addRup 19923 #[-11158, 11259] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12133] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19923_binding]
  change (traceBlock003[152]?).getD (.del #[]) = _
  rw [traceAction19923_binding] <;> rfl

theorem learnedHints19923_binding :
    SavedTraceAccess.learnedHints ⟨460, by decide⟩ = #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12133] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19923_binding] <;> rfl

theorem learnedClause19923_binding :
    SavedTraceAccess.learnedClause ⟨460, by decide⟩ = RupComposition.SavedStep19923Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19923_binding] <;> rfl

theorem mappedHints19923_binding :
    (SavedTraceAssembly.savedHintIndices ⟨460, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19923Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨460, by decide⟩ = [9576, 9594, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 28, 12132] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19923_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨460, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9576, SavedTraceAssembly.savedClause 9594, SavedTraceAssembly.savedClause 1154, SavedTraceAssembly.savedClause 1155, SavedTraceAssembly.savedClause 1156, SavedTraceAssembly.savedClause 1157, SavedTraceAssembly.savedClause 1158, SavedTraceAssembly.savedClause 1159, SavedTraceAssembly.savedClause 1160, SavedTraceAssembly.savedClause 1161, SavedTraceAssembly.savedClause 1162, SavedTraceAssembly.savedClause 1163, SavedTraceAssembly.savedClause 1164, SavedTraceAssembly.savedClause 1165, SavedTraceAssembly.savedClause 1166, SavedTraceAssembly.savedClause 1167, SavedTraceAssembly.savedClause 1168, SavedTraceAssembly.savedClause 1169, SavedTraceAssembly.savedClause 1170, SavedTraceAssembly.savedClause 1171, SavedTraceAssembly.savedClause 1172, SavedTraceAssembly.savedClause 1173, SavedTraceAssembly.savedClause 1174, SavedTraceAssembly.savedClause 1175, SavedTraceAssembly.savedClause 1176, SavedTraceAssembly.savedClause 1177, SavedTraceAssembly.savedClause 1178, SavedTraceAssembly.savedClause 1179, SavedTraceAssembly.savedClause 1180, SavedTraceAssembly.savedClause 1181, SavedTraceAssembly.savedClause 1182, SavedTraceAssembly.savedClause 1183, SavedTraceAssembly.savedClause 1184, SavedTraceAssembly.savedClause 1185, SavedTraceAssembly.savedClause 1186, SavedTraceAssembly.savedClause 1187, SavedTraceAssembly.savedClause 1188, SavedTraceAssembly.savedClause 1189, SavedTraceAssembly.savedClause 1190, SavedTraceAssembly.savedClause 1191, SavedTraceAssembly.savedClause 1192, SavedTraceAssembly.savedClause 1193, SavedTraceAssembly.savedClause 1194, SavedTraceAssembly.savedClause 1195, SavedTraceAssembly.savedClause 28, SavedTraceAssembly.savedClause 12132] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19923Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9576, by decide⟩, SavedInitialBindings19912_19975.hint9577_binding, SavedTraceAssembly.savedClause_initial ⟨9594, by decide⟩, SavedInitialBindings19912_19975.hint9595_binding, SavedTraceAssembly.savedClause_initial ⟨1154, by decide⟩, SavedInitialBindings19912_19975.hint1155_binding, SavedTraceAssembly.savedClause_initial ⟨1155, by decide⟩, SavedInitialBindings19912_19975.hint1156_binding, SavedTraceAssembly.savedClause_initial ⟨1156, by decide⟩, SavedInitialBindings19912_19975.hint1157_binding, SavedTraceAssembly.savedClause_initial ⟨1157, by decide⟩, SavedInitialBindings19912_19975.hint1158_binding, SavedTraceAssembly.savedClause_initial ⟨1158, by decide⟩, SavedInitialBindings19912_19975.hint1159_binding, SavedTraceAssembly.savedClause_initial ⟨1159, by decide⟩, SavedInitialBindings19912_19975.hint1160_binding, SavedTraceAssembly.savedClause_initial ⟨1160, by decide⟩, SavedInitialBindings19912_19975.hint1161_binding, SavedTraceAssembly.savedClause_initial ⟨1161, by decide⟩, SavedInitialBindings19912_19975.hint1162_binding, SavedTraceAssembly.savedClause_initial ⟨1162, by decide⟩, SavedInitialBindings19912_19975.hint1163_binding, SavedTraceAssembly.savedClause_initial ⟨1163, by decide⟩, SavedInitialBindings19912_19975.hint1164_binding, SavedTraceAssembly.savedClause_initial ⟨1164, by decide⟩, SavedInitialBindings19912_19975.hint1165_binding, SavedTraceAssembly.savedClause_initial ⟨1165, by decide⟩, SavedInitialBindings19912_19975.hint1166_binding, SavedTraceAssembly.savedClause_initial ⟨1166, by decide⟩, SavedInitialBindings19912_19975.hint1167_binding, SavedTraceAssembly.savedClause_initial ⟨1167, by decide⟩, SavedInitialBindings19912_19975.hint1168_binding, SavedTraceAssembly.savedClause_initial ⟨1168, by decide⟩, SavedInitialBindings19912_19975.hint1169_binding, SavedTraceAssembly.savedClause_initial ⟨1169, by decide⟩, SavedInitialBindings19912_19975.hint1170_binding, SavedTraceAssembly.savedClause_initial ⟨1170, by decide⟩, SavedInitialBindings19912_19975.hint1171_binding, SavedTraceAssembly.savedClause_initial ⟨1171, by decide⟩, SavedInitialBindings19912_19975.hint1172_binding, SavedTraceAssembly.savedClause_initial ⟨1172, by decide⟩, SavedInitialBindings19912_19975.hint1173_binding, SavedTraceAssembly.savedClause_initial ⟨1173, by decide⟩, SavedInitialBindings19912_19975.hint1174_binding, SavedTraceAssembly.savedClause_initial ⟨1174, by decide⟩, SavedInitialBindings19912_19975.hint1175_binding, SavedTraceAssembly.savedClause_initial ⟨1175, by decide⟩, SavedInitialBindings19912_19975.hint1176_binding, SavedTraceAssembly.savedClause_initial ⟨1176, by decide⟩, SavedInitialBindings19912_19975.hint1177_binding, SavedTraceAssembly.savedClause_initial ⟨1177, by decide⟩, SavedInitialBindings19912_19975.hint1178_binding, SavedTraceAssembly.savedClause_initial ⟨1178, by decide⟩, SavedInitialBindings19912_19975.hint1179_binding, SavedTraceAssembly.savedClause_initial ⟨1179, by decide⟩, SavedInitialBindings19912_19975.hint1180_binding, SavedTraceAssembly.savedClause_initial ⟨1180, by decide⟩, SavedInitialBindings19912_19975.hint1181_binding, SavedTraceAssembly.savedClause_initial ⟨1181, by decide⟩, SavedInitialBindings19912_19975.hint1182_binding, SavedTraceAssembly.savedClause_initial ⟨1182, by decide⟩, SavedInitialBindings19912_19975.hint1183_binding, SavedTraceAssembly.savedClause_initial ⟨1183, by decide⟩, SavedInitialBindings19912_19975.hint1184_binding, SavedTraceAssembly.savedClause_initial ⟨1184, by decide⟩, SavedInitialBindings19912_19975.hint1185_binding, SavedTraceAssembly.savedClause_initial ⟨1185, by decide⟩, SavedInitialBindings19912_19975.hint1186_binding, SavedTraceAssembly.savedClause_initial ⟨1186, by decide⟩, SavedInitialBindings19912_19975.hint1187_binding, SavedTraceAssembly.savedClause_initial ⟨1187, by decide⟩, SavedInitialBindings19912_19975.hint1188_binding, SavedTraceAssembly.savedClause_initial ⟨1188, by decide⟩, SavedInitialBindings19912_19975.hint1189_binding, SavedTraceAssembly.savedClause_initial ⟨1189, by decide⟩, SavedInitialBindings19912_19975.hint1190_binding, SavedTraceAssembly.savedClause_initial ⟨1190, by decide⟩, SavedInitialBindings19912_19975.hint1191_binding, SavedTraceAssembly.savedClause_initial ⟨1191, by decide⟩, SavedInitialBindings19912_19975.hint1192_binding, SavedTraceAssembly.savedClause_initial ⟨1192, by decide⟩, SavedInitialBindings19912_19975.hint1193_binding, SavedTraceAssembly.savedClause_initial ⟨1193, by decide⟩, SavedInitialBindings19912_19975.hint1194_binding, SavedTraceAssembly.savedClause_initial ⟨1194, by decide⟩, SavedInitialBindings19912_19975.hint1195_binding, SavedTraceAssembly.savedClause_initial ⟨1195, by decide⟩, SavedInitialBindings19912_19975.hint1196_binding, SavedTraceAssembly.savedClause_initial ⟨28, by decide⟩, SavedInitialBindings19912_19975.hint29_binding, SavedTraceAssembly.savedClause_initial ⟨12132, by decide⟩, SavedInitialBindings19912_19975.hint12133_binding] <;> rfl

theorem localFormula19923_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨460, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨460, by decide⟩)) = RupComposition.SavedStep19923Direct.localFormula := by
  rw [mappedHints19923_binding, learnedClause19923_binding]
  rfl

theorem savedLocal19923_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨460, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨460, by decide⟩)) := by
  rw [localFormula19923_binding]
  exact RupComposition.SavedStep19923Direct.saved_local_unsat

/-- Original action19924: learned ordinal461, full trace position922. -/
theorem traceLocation19924_binding :
    SavedTraceAccess.learnedLocation ⟨461, by decide⟩ = (⟨922, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19924_binding :
    traceBlock003[154]? = some (.addRup 19924 #[-11159, 11260] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12134]) := by
  rfl

theorem learnedAction19924_binding :
    SavedTraceAccess.learnedAction ⟨461, by decide⟩ = .addRup 19924 #[-11159, 11260] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12134] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19924_binding]
  change (traceBlock003[154]?).getD (.del #[]) = _
  rw [traceAction19924_binding] <;> rfl

theorem learnedHints19924_binding :
    SavedTraceAccess.learnedHints ⟨461, by decide⟩ = #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12134] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19924_binding] <;> rfl

theorem learnedClause19924_binding :
    SavedTraceAccess.learnedClause ⟨461, by decide⟩ = RupComposition.SavedStep19924Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19924_binding] <;> rfl

theorem mappedHints19924_binding :
    (SavedTraceAssembly.savedHintIndices ⟨461, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19924Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨461, by decide⟩ = [9576, 9594, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 28, 12133] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19924_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨461, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9576, SavedTraceAssembly.savedClause 9594, SavedTraceAssembly.savedClause 1154, SavedTraceAssembly.savedClause 1155, SavedTraceAssembly.savedClause 1156, SavedTraceAssembly.savedClause 1157, SavedTraceAssembly.savedClause 1158, SavedTraceAssembly.savedClause 1159, SavedTraceAssembly.savedClause 1160, SavedTraceAssembly.savedClause 1161, SavedTraceAssembly.savedClause 1162, SavedTraceAssembly.savedClause 1163, SavedTraceAssembly.savedClause 1164, SavedTraceAssembly.savedClause 1165, SavedTraceAssembly.savedClause 1166, SavedTraceAssembly.savedClause 1167, SavedTraceAssembly.savedClause 1168, SavedTraceAssembly.savedClause 1169, SavedTraceAssembly.savedClause 1170, SavedTraceAssembly.savedClause 1171, SavedTraceAssembly.savedClause 1172, SavedTraceAssembly.savedClause 1173, SavedTraceAssembly.savedClause 1174, SavedTraceAssembly.savedClause 1175, SavedTraceAssembly.savedClause 1176, SavedTraceAssembly.savedClause 1177, SavedTraceAssembly.savedClause 1178, SavedTraceAssembly.savedClause 1179, SavedTraceAssembly.savedClause 1180, SavedTraceAssembly.savedClause 1181, SavedTraceAssembly.savedClause 1182, SavedTraceAssembly.savedClause 1183, SavedTraceAssembly.savedClause 1184, SavedTraceAssembly.savedClause 1185, SavedTraceAssembly.savedClause 1186, SavedTraceAssembly.savedClause 1187, SavedTraceAssembly.savedClause 1188, SavedTraceAssembly.savedClause 1189, SavedTraceAssembly.savedClause 1190, SavedTraceAssembly.savedClause 1191, SavedTraceAssembly.savedClause 1192, SavedTraceAssembly.savedClause 1193, SavedTraceAssembly.savedClause 1194, SavedTraceAssembly.savedClause 1195, SavedTraceAssembly.savedClause 28, SavedTraceAssembly.savedClause 12133] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19924Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9576, by decide⟩, SavedInitialBindings19912_19975.hint9577_binding, SavedTraceAssembly.savedClause_initial ⟨9594, by decide⟩, SavedInitialBindings19912_19975.hint9595_binding, SavedTraceAssembly.savedClause_initial ⟨1154, by decide⟩, SavedInitialBindings19912_19975.hint1155_binding, SavedTraceAssembly.savedClause_initial ⟨1155, by decide⟩, SavedInitialBindings19912_19975.hint1156_binding, SavedTraceAssembly.savedClause_initial ⟨1156, by decide⟩, SavedInitialBindings19912_19975.hint1157_binding, SavedTraceAssembly.savedClause_initial ⟨1157, by decide⟩, SavedInitialBindings19912_19975.hint1158_binding, SavedTraceAssembly.savedClause_initial ⟨1158, by decide⟩, SavedInitialBindings19912_19975.hint1159_binding, SavedTraceAssembly.savedClause_initial ⟨1159, by decide⟩, SavedInitialBindings19912_19975.hint1160_binding, SavedTraceAssembly.savedClause_initial ⟨1160, by decide⟩, SavedInitialBindings19912_19975.hint1161_binding, SavedTraceAssembly.savedClause_initial ⟨1161, by decide⟩, SavedInitialBindings19912_19975.hint1162_binding, SavedTraceAssembly.savedClause_initial ⟨1162, by decide⟩, SavedInitialBindings19912_19975.hint1163_binding, SavedTraceAssembly.savedClause_initial ⟨1163, by decide⟩, SavedInitialBindings19912_19975.hint1164_binding, SavedTraceAssembly.savedClause_initial ⟨1164, by decide⟩, SavedInitialBindings19912_19975.hint1165_binding, SavedTraceAssembly.savedClause_initial ⟨1165, by decide⟩, SavedInitialBindings19912_19975.hint1166_binding, SavedTraceAssembly.savedClause_initial ⟨1166, by decide⟩, SavedInitialBindings19912_19975.hint1167_binding, SavedTraceAssembly.savedClause_initial ⟨1167, by decide⟩, SavedInitialBindings19912_19975.hint1168_binding, SavedTraceAssembly.savedClause_initial ⟨1168, by decide⟩, SavedInitialBindings19912_19975.hint1169_binding, SavedTraceAssembly.savedClause_initial ⟨1169, by decide⟩, SavedInitialBindings19912_19975.hint1170_binding, SavedTraceAssembly.savedClause_initial ⟨1170, by decide⟩, SavedInitialBindings19912_19975.hint1171_binding, SavedTraceAssembly.savedClause_initial ⟨1171, by decide⟩, SavedInitialBindings19912_19975.hint1172_binding, SavedTraceAssembly.savedClause_initial ⟨1172, by decide⟩, SavedInitialBindings19912_19975.hint1173_binding, SavedTraceAssembly.savedClause_initial ⟨1173, by decide⟩, SavedInitialBindings19912_19975.hint1174_binding, SavedTraceAssembly.savedClause_initial ⟨1174, by decide⟩, SavedInitialBindings19912_19975.hint1175_binding, SavedTraceAssembly.savedClause_initial ⟨1175, by decide⟩, SavedInitialBindings19912_19975.hint1176_binding, SavedTraceAssembly.savedClause_initial ⟨1176, by decide⟩, SavedInitialBindings19912_19975.hint1177_binding, SavedTraceAssembly.savedClause_initial ⟨1177, by decide⟩, SavedInitialBindings19912_19975.hint1178_binding, SavedTraceAssembly.savedClause_initial ⟨1178, by decide⟩, SavedInitialBindings19912_19975.hint1179_binding, SavedTraceAssembly.savedClause_initial ⟨1179, by decide⟩, SavedInitialBindings19912_19975.hint1180_binding, SavedTraceAssembly.savedClause_initial ⟨1180, by decide⟩, SavedInitialBindings19912_19975.hint1181_binding, SavedTraceAssembly.savedClause_initial ⟨1181, by decide⟩, SavedInitialBindings19912_19975.hint1182_binding, SavedTraceAssembly.savedClause_initial ⟨1182, by decide⟩, SavedInitialBindings19912_19975.hint1183_binding, SavedTraceAssembly.savedClause_initial ⟨1183, by decide⟩, SavedInitialBindings19912_19975.hint1184_binding, SavedTraceAssembly.savedClause_initial ⟨1184, by decide⟩, SavedInitialBindings19912_19975.hint1185_binding, SavedTraceAssembly.savedClause_initial ⟨1185, by decide⟩, SavedInitialBindings19912_19975.hint1186_binding, SavedTraceAssembly.savedClause_initial ⟨1186, by decide⟩, SavedInitialBindings19912_19975.hint1187_binding, SavedTraceAssembly.savedClause_initial ⟨1187, by decide⟩, SavedInitialBindings19912_19975.hint1188_binding, SavedTraceAssembly.savedClause_initial ⟨1188, by decide⟩, SavedInitialBindings19912_19975.hint1189_binding, SavedTraceAssembly.savedClause_initial ⟨1189, by decide⟩, SavedInitialBindings19912_19975.hint1190_binding, SavedTraceAssembly.savedClause_initial ⟨1190, by decide⟩, SavedInitialBindings19912_19975.hint1191_binding, SavedTraceAssembly.savedClause_initial ⟨1191, by decide⟩, SavedInitialBindings19912_19975.hint1192_binding, SavedTraceAssembly.savedClause_initial ⟨1192, by decide⟩, SavedInitialBindings19912_19975.hint1193_binding, SavedTraceAssembly.savedClause_initial ⟨1193, by decide⟩, SavedInitialBindings19912_19975.hint1194_binding, SavedTraceAssembly.savedClause_initial ⟨1194, by decide⟩, SavedInitialBindings19912_19975.hint1195_binding, SavedTraceAssembly.savedClause_initial ⟨1195, by decide⟩, SavedInitialBindings19912_19975.hint1196_binding, SavedTraceAssembly.savedClause_initial ⟨28, by decide⟩, SavedInitialBindings19912_19975.hint29_binding, SavedTraceAssembly.savedClause_initial ⟨12133, by decide⟩, SavedInitialBindings19912_19975.hint12134_binding] <;> rfl

theorem localFormula19924_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨461, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨461, by decide⟩)) = RupComposition.SavedStep19924Direct.localFormula := by
  rw [mappedHints19924_binding, learnedClause19924_binding]
  rfl

theorem savedLocal19924_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨461, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨461, by decide⟩)) := by
  rw [localFormula19924_binding]
  exact RupComposition.SavedStep19924Direct.saved_local_unsat

/-- Original action19925: learned ordinal462, full trace position924. -/
theorem traceLocation19925_binding :
    SavedTraceAccess.learnedLocation ⟨462, by decide⟩ = (⟨924, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19925_binding :
    traceBlock003[156]? = some (.addRup 19925 #[-11160, 11261] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12135]) := by
  rfl

theorem learnedAction19925_binding :
    SavedTraceAccess.learnedAction ⟨462, by decide⟩ = .addRup 19925 #[-11160, 11261] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12135] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19925_binding]
  change (traceBlock003[156]?).getD (.del #[]) = _
  rw [traceAction19925_binding] <;> rfl

theorem learnedHints19925_binding :
    SavedTraceAccess.learnedHints ⟨462, by decide⟩ = #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12135] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19925_binding] <;> rfl

theorem learnedClause19925_binding :
    SavedTraceAccess.learnedClause ⟨462, by decide⟩ = RupComposition.SavedStep19925Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19925_binding] <;> rfl

theorem mappedHints19925_binding :
    (SavedTraceAssembly.savedHintIndices ⟨462, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19925Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨462, by decide⟩ = [9576, 9594, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 28, 12134] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19925_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨462, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9576, SavedTraceAssembly.savedClause 9594, SavedTraceAssembly.savedClause 1154, SavedTraceAssembly.savedClause 1155, SavedTraceAssembly.savedClause 1156, SavedTraceAssembly.savedClause 1157, SavedTraceAssembly.savedClause 1158, SavedTraceAssembly.savedClause 1159, SavedTraceAssembly.savedClause 1160, SavedTraceAssembly.savedClause 1161, SavedTraceAssembly.savedClause 1162, SavedTraceAssembly.savedClause 1163, SavedTraceAssembly.savedClause 1164, SavedTraceAssembly.savedClause 1165, SavedTraceAssembly.savedClause 1166, SavedTraceAssembly.savedClause 1167, SavedTraceAssembly.savedClause 1168, SavedTraceAssembly.savedClause 1169, SavedTraceAssembly.savedClause 1170, SavedTraceAssembly.savedClause 1171, SavedTraceAssembly.savedClause 1172, SavedTraceAssembly.savedClause 1173, SavedTraceAssembly.savedClause 1174, SavedTraceAssembly.savedClause 1175, SavedTraceAssembly.savedClause 1176, SavedTraceAssembly.savedClause 1177, SavedTraceAssembly.savedClause 1178, SavedTraceAssembly.savedClause 1179, SavedTraceAssembly.savedClause 1180, SavedTraceAssembly.savedClause 1181, SavedTraceAssembly.savedClause 1182, SavedTraceAssembly.savedClause 1183, SavedTraceAssembly.savedClause 1184, SavedTraceAssembly.savedClause 1185, SavedTraceAssembly.savedClause 1186, SavedTraceAssembly.savedClause 1187, SavedTraceAssembly.savedClause 1188, SavedTraceAssembly.savedClause 1189, SavedTraceAssembly.savedClause 1190, SavedTraceAssembly.savedClause 1191, SavedTraceAssembly.savedClause 1192, SavedTraceAssembly.savedClause 1193, SavedTraceAssembly.savedClause 1194, SavedTraceAssembly.savedClause 1195, SavedTraceAssembly.savedClause 28, SavedTraceAssembly.savedClause 12134] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19925Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9576, by decide⟩, SavedInitialBindings19912_19975.hint9577_binding, SavedTraceAssembly.savedClause_initial ⟨9594, by decide⟩, SavedInitialBindings19912_19975.hint9595_binding, SavedTraceAssembly.savedClause_initial ⟨1154, by decide⟩, SavedInitialBindings19912_19975.hint1155_binding, SavedTraceAssembly.savedClause_initial ⟨1155, by decide⟩, SavedInitialBindings19912_19975.hint1156_binding, SavedTraceAssembly.savedClause_initial ⟨1156, by decide⟩, SavedInitialBindings19912_19975.hint1157_binding, SavedTraceAssembly.savedClause_initial ⟨1157, by decide⟩, SavedInitialBindings19912_19975.hint1158_binding, SavedTraceAssembly.savedClause_initial ⟨1158, by decide⟩, SavedInitialBindings19912_19975.hint1159_binding, SavedTraceAssembly.savedClause_initial ⟨1159, by decide⟩, SavedInitialBindings19912_19975.hint1160_binding, SavedTraceAssembly.savedClause_initial ⟨1160, by decide⟩, SavedInitialBindings19912_19975.hint1161_binding, SavedTraceAssembly.savedClause_initial ⟨1161, by decide⟩, SavedInitialBindings19912_19975.hint1162_binding, SavedTraceAssembly.savedClause_initial ⟨1162, by decide⟩, SavedInitialBindings19912_19975.hint1163_binding, SavedTraceAssembly.savedClause_initial ⟨1163, by decide⟩, SavedInitialBindings19912_19975.hint1164_binding, SavedTraceAssembly.savedClause_initial ⟨1164, by decide⟩, SavedInitialBindings19912_19975.hint1165_binding, SavedTraceAssembly.savedClause_initial ⟨1165, by decide⟩, SavedInitialBindings19912_19975.hint1166_binding, SavedTraceAssembly.savedClause_initial ⟨1166, by decide⟩, SavedInitialBindings19912_19975.hint1167_binding, SavedTraceAssembly.savedClause_initial ⟨1167, by decide⟩, SavedInitialBindings19912_19975.hint1168_binding, SavedTraceAssembly.savedClause_initial ⟨1168, by decide⟩, SavedInitialBindings19912_19975.hint1169_binding, SavedTraceAssembly.savedClause_initial ⟨1169, by decide⟩, SavedInitialBindings19912_19975.hint1170_binding, SavedTraceAssembly.savedClause_initial ⟨1170, by decide⟩, SavedInitialBindings19912_19975.hint1171_binding, SavedTraceAssembly.savedClause_initial ⟨1171, by decide⟩, SavedInitialBindings19912_19975.hint1172_binding, SavedTraceAssembly.savedClause_initial ⟨1172, by decide⟩, SavedInitialBindings19912_19975.hint1173_binding, SavedTraceAssembly.savedClause_initial ⟨1173, by decide⟩, SavedInitialBindings19912_19975.hint1174_binding, SavedTraceAssembly.savedClause_initial ⟨1174, by decide⟩, SavedInitialBindings19912_19975.hint1175_binding, SavedTraceAssembly.savedClause_initial ⟨1175, by decide⟩, SavedInitialBindings19912_19975.hint1176_binding, SavedTraceAssembly.savedClause_initial ⟨1176, by decide⟩, SavedInitialBindings19912_19975.hint1177_binding, SavedTraceAssembly.savedClause_initial ⟨1177, by decide⟩, SavedInitialBindings19912_19975.hint1178_binding, SavedTraceAssembly.savedClause_initial ⟨1178, by decide⟩, SavedInitialBindings19912_19975.hint1179_binding, SavedTraceAssembly.savedClause_initial ⟨1179, by decide⟩, SavedInitialBindings19912_19975.hint1180_binding, SavedTraceAssembly.savedClause_initial ⟨1180, by decide⟩, SavedInitialBindings19912_19975.hint1181_binding, SavedTraceAssembly.savedClause_initial ⟨1181, by decide⟩, SavedInitialBindings19912_19975.hint1182_binding, SavedTraceAssembly.savedClause_initial ⟨1182, by decide⟩, SavedInitialBindings19912_19975.hint1183_binding, SavedTraceAssembly.savedClause_initial ⟨1183, by decide⟩, SavedInitialBindings19912_19975.hint1184_binding, SavedTraceAssembly.savedClause_initial ⟨1184, by decide⟩, SavedInitialBindings19912_19975.hint1185_binding, SavedTraceAssembly.savedClause_initial ⟨1185, by decide⟩, SavedInitialBindings19912_19975.hint1186_binding, SavedTraceAssembly.savedClause_initial ⟨1186, by decide⟩, SavedInitialBindings19912_19975.hint1187_binding, SavedTraceAssembly.savedClause_initial ⟨1187, by decide⟩, SavedInitialBindings19912_19975.hint1188_binding, SavedTraceAssembly.savedClause_initial ⟨1188, by decide⟩, SavedInitialBindings19912_19975.hint1189_binding, SavedTraceAssembly.savedClause_initial ⟨1189, by decide⟩, SavedInitialBindings19912_19975.hint1190_binding, SavedTraceAssembly.savedClause_initial ⟨1190, by decide⟩, SavedInitialBindings19912_19975.hint1191_binding, SavedTraceAssembly.savedClause_initial ⟨1191, by decide⟩, SavedInitialBindings19912_19975.hint1192_binding, SavedTraceAssembly.savedClause_initial ⟨1192, by decide⟩, SavedInitialBindings19912_19975.hint1193_binding, SavedTraceAssembly.savedClause_initial ⟨1193, by decide⟩, SavedInitialBindings19912_19975.hint1194_binding, SavedTraceAssembly.savedClause_initial ⟨1194, by decide⟩, SavedInitialBindings19912_19975.hint1195_binding, SavedTraceAssembly.savedClause_initial ⟨1195, by decide⟩, SavedInitialBindings19912_19975.hint1196_binding, SavedTraceAssembly.savedClause_initial ⟨28, by decide⟩, SavedInitialBindings19912_19975.hint29_binding, SavedTraceAssembly.savedClause_initial ⟨12134, by decide⟩, SavedInitialBindings19912_19975.hint12135_binding] <;> rfl

theorem localFormula19925_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨462, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨462, by decide⟩)) = RupComposition.SavedStep19925Direct.localFormula := by
  rw [mappedHints19925_binding, learnedClause19925_binding]
  rfl

theorem savedLocal19925_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨462, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨462, by decide⟩)) := by
  rw [localFormula19925_binding]
  exact RupComposition.SavedStep19925Direct.saved_local_unsat

/-- Original action19926: learned ordinal463, full trace position926. -/
theorem traceLocation19926_binding :
    SavedTraceAccess.learnedLocation ⟨463, by decide⟩ = (⟨926, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19926_binding :
    traceBlock003[158]? = some (.addRup 19926 #[-11161, 11262] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12136]) := by
  rfl

theorem learnedAction19926_binding :
    SavedTraceAccess.learnedAction ⟨463, by decide⟩ = .addRup 19926 #[-11161, 11262] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12136] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19926_binding]
  change (traceBlock003[158]?).getD (.del #[]) = _
  rw [traceAction19926_binding] <;> rfl

theorem learnedHints19926_binding :
    SavedTraceAccess.learnedHints ⟨463, by decide⟩ = #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12136] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19926_binding] <;> rfl

theorem learnedClause19926_binding :
    SavedTraceAccess.learnedClause ⟨463, by decide⟩ = RupComposition.SavedStep19926Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19926_binding] <;> rfl

theorem mappedHints19926_binding :
    (SavedTraceAssembly.savedHintIndices ⟨463, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19926Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨463, by decide⟩ = [9576, 9594, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 28, 12135] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19926_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨463, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9576, SavedTraceAssembly.savedClause 9594, SavedTraceAssembly.savedClause 1154, SavedTraceAssembly.savedClause 1155, SavedTraceAssembly.savedClause 1156, SavedTraceAssembly.savedClause 1157, SavedTraceAssembly.savedClause 1158, SavedTraceAssembly.savedClause 1159, SavedTraceAssembly.savedClause 1160, SavedTraceAssembly.savedClause 1161, SavedTraceAssembly.savedClause 1162, SavedTraceAssembly.savedClause 1163, SavedTraceAssembly.savedClause 1164, SavedTraceAssembly.savedClause 1165, SavedTraceAssembly.savedClause 1166, SavedTraceAssembly.savedClause 1167, SavedTraceAssembly.savedClause 1168, SavedTraceAssembly.savedClause 1169, SavedTraceAssembly.savedClause 1170, SavedTraceAssembly.savedClause 1171, SavedTraceAssembly.savedClause 1172, SavedTraceAssembly.savedClause 1173, SavedTraceAssembly.savedClause 1174, SavedTraceAssembly.savedClause 1175, SavedTraceAssembly.savedClause 1176, SavedTraceAssembly.savedClause 1177, SavedTraceAssembly.savedClause 1178, SavedTraceAssembly.savedClause 1179, SavedTraceAssembly.savedClause 1180, SavedTraceAssembly.savedClause 1181, SavedTraceAssembly.savedClause 1182, SavedTraceAssembly.savedClause 1183, SavedTraceAssembly.savedClause 1184, SavedTraceAssembly.savedClause 1185, SavedTraceAssembly.savedClause 1186, SavedTraceAssembly.savedClause 1187, SavedTraceAssembly.savedClause 1188, SavedTraceAssembly.savedClause 1189, SavedTraceAssembly.savedClause 1190, SavedTraceAssembly.savedClause 1191, SavedTraceAssembly.savedClause 1192, SavedTraceAssembly.savedClause 1193, SavedTraceAssembly.savedClause 1194, SavedTraceAssembly.savedClause 1195, SavedTraceAssembly.savedClause 28, SavedTraceAssembly.savedClause 12135] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19926Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9576, by decide⟩, SavedInitialBindings19912_19975.hint9577_binding, SavedTraceAssembly.savedClause_initial ⟨9594, by decide⟩, SavedInitialBindings19912_19975.hint9595_binding, SavedTraceAssembly.savedClause_initial ⟨1154, by decide⟩, SavedInitialBindings19912_19975.hint1155_binding, SavedTraceAssembly.savedClause_initial ⟨1155, by decide⟩, SavedInitialBindings19912_19975.hint1156_binding, SavedTraceAssembly.savedClause_initial ⟨1156, by decide⟩, SavedInitialBindings19912_19975.hint1157_binding, SavedTraceAssembly.savedClause_initial ⟨1157, by decide⟩, SavedInitialBindings19912_19975.hint1158_binding, SavedTraceAssembly.savedClause_initial ⟨1158, by decide⟩, SavedInitialBindings19912_19975.hint1159_binding, SavedTraceAssembly.savedClause_initial ⟨1159, by decide⟩, SavedInitialBindings19912_19975.hint1160_binding, SavedTraceAssembly.savedClause_initial ⟨1160, by decide⟩, SavedInitialBindings19912_19975.hint1161_binding, SavedTraceAssembly.savedClause_initial ⟨1161, by decide⟩, SavedInitialBindings19912_19975.hint1162_binding, SavedTraceAssembly.savedClause_initial ⟨1162, by decide⟩, SavedInitialBindings19912_19975.hint1163_binding, SavedTraceAssembly.savedClause_initial ⟨1163, by decide⟩, SavedInitialBindings19912_19975.hint1164_binding, SavedTraceAssembly.savedClause_initial ⟨1164, by decide⟩, SavedInitialBindings19912_19975.hint1165_binding, SavedTraceAssembly.savedClause_initial ⟨1165, by decide⟩, SavedInitialBindings19912_19975.hint1166_binding, SavedTraceAssembly.savedClause_initial ⟨1166, by decide⟩, SavedInitialBindings19912_19975.hint1167_binding, SavedTraceAssembly.savedClause_initial ⟨1167, by decide⟩, SavedInitialBindings19912_19975.hint1168_binding, SavedTraceAssembly.savedClause_initial ⟨1168, by decide⟩, SavedInitialBindings19912_19975.hint1169_binding, SavedTraceAssembly.savedClause_initial ⟨1169, by decide⟩, SavedInitialBindings19912_19975.hint1170_binding, SavedTraceAssembly.savedClause_initial ⟨1170, by decide⟩, SavedInitialBindings19912_19975.hint1171_binding, SavedTraceAssembly.savedClause_initial ⟨1171, by decide⟩, SavedInitialBindings19912_19975.hint1172_binding, SavedTraceAssembly.savedClause_initial ⟨1172, by decide⟩, SavedInitialBindings19912_19975.hint1173_binding, SavedTraceAssembly.savedClause_initial ⟨1173, by decide⟩, SavedInitialBindings19912_19975.hint1174_binding, SavedTraceAssembly.savedClause_initial ⟨1174, by decide⟩, SavedInitialBindings19912_19975.hint1175_binding, SavedTraceAssembly.savedClause_initial ⟨1175, by decide⟩, SavedInitialBindings19912_19975.hint1176_binding, SavedTraceAssembly.savedClause_initial ⟨1176, by decide⟩, SavedInitialBindings19912_19975.hint1177_binding, SavedTraceAssembly.savedClause_initial ⟨1177, by decide⟩, SavedInitialBindings19912_19975.hint1178_binding, SavedTraceAssembly.savedClause_initial ⟨1178, by decide⟩, SavedInitialBindings19912_19975.hint1179_binding, SavedTraceAssembly.savedClause_initial ⟨1179, by decide⟩, SavedInitialBindings19912_19975.hint1180_binding, SavedTraceAssembly.savedClause_initial ⟨1180, by decide⟩, SavedInitialBindings19912_19975.hint1181_binding, SavedTraceAssembly.savedClause_initial ⟨1181, by decide⟩, SavedInitialBindings19912_19975.hint1182_binding, SavedTraceAssembly.savedClause_initial ⟨1182, by decide⟩, SavedInitialBindings19912_19975.hint1183_binding, SavedTraceAssembly.savedClause_initial ⟨1183, by decide⟩, SavedInitialBindings19912_19975.hint1184_binding, SavedTraceAssembly.savedClause_initial ⟨1184, by decide⟩, SavedInitialBindings19912_19975.hint1185_binding, SavedTraceAssembly.savedClause_initial ⟨1185, by decide⟩, SavedInitialBindings19912_19975.hint1186_binding, SavedTraceAssembly.savedClause_initial ⟨1186, by decide⟩, SavedInitialBindings19912_19975.hint1187_binding, SavedTraceAssembly.savedClause_initial ⟨1187, by decide⟩, SavedInitialBindings19912_19975.hint1188_binding, SavedTraceAssembly.savedClause_initial ⟨1188, by decide⟩, SavedInitialBindings19912_19975.hint1189_binding, SavedTraceAssembly.savedClause_initial ⟨1189, by decide⟩, SavedInitialBindings19912_19975.hint1190_binding, SavedTraceAssembly.savedClause_initial ⟨1190, by decide⟩, SavedInitialBindings19912_19975.hint1191_binding, SavedTraceAssembly.savedClause_initial ⟨1191, by decide⟩, SavedInitialBindings19912_19975.hint1192_binding, SavedTraceAssembly.savedClause_initial ⟨1192, by decide⟩, SavedInitialBindings19912_19975.hint1193_binding, SavedTraceAssembly.savedClause_initial ⟨1193, by decide⟩, SavedInitialBindings19912_19975.hint1194_binding, SavedTraceAssembly.savedClause_initial ⟨1194, by decide⟩, SavedInitialBindings19912_19975.hint1195_binding, SavedTraceAssembly.savedClause_initial ⟨1195, by decide⟩, SavedInitialBindings19912_19975.hint1196_binding, SavedTraceAssembly.savedClause_initial ⟨28, by decide⟩, SavedInitialBindings19912_19975.hint29_binding, SavedTraceAssembly.savedClause_initial ⟨12135, by decide⟩, SavedInitialBindings19912_19975.hint12136_binding] <;> rfl

theorem localFormula19926_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨463, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨463, by decide⟩)) = RupComposition.SavedStep19926Direct.localFormula := by
  rw [mappedHints19926_binding, learnedClause19926_binding]
  rfl

theorem savedLocal19926_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨463, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨463, by decide⟩)) := by
  rw [localFormula19926_binding]
  exact RupComposition.SavedStep19926Direct.saved_local_unsat

/-- Original action19927: learned ordinal464, full trace position928. -/
theorem traceLocation19927_binding :
    SavedTraceAccess.learnedLocation ⟨464, by decide⟩ = (⟨928, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19927_binding :
    traceBlock003[160]? = some (.addRup 19927 #[-11162, 11263] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12137]) := by
  rfl

theorem learnedAction19927_binding :
    SavedTraceAccess.learnedAction ⟨464, by decide⟩ = .addRup 19927 #[-11162, 11263] #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12137] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19927_binding]
  change (traceBlock003[160]?).getD (.del #[]) = _
  rw [traceAction19927_binding] <;> rfl

theorem learnedHints19927_binding :
    SavedTraceAccess.learnedHints ⟨464, by decide⟩ = #[9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12137] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19927_binding] <;> rfl

theorem learnedClause19927_binding :
    SavedTraceAccess.learnedClause ⟨464, by decide⟩ = RupComposition.SavedStep19927Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19927_binding] <;> rfl

theorem mappedHints19927_binding :
    (SavedTraceAssembly.savedHintIndices ⟨464, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19927Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨464, by decide⟩ = [9576, 9594, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 28, 12136] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19927_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨464, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9576, SavedTraceAssembly.savedClause 9594, SavedTraceAssembly.savedClause 1154, SavedTraceAssembly.savedClause 1155, SavedTraceAssembly.savedClause 1156, SavedTraceAssembly.savedClause 1157, SavedTraceAssembly.savedClause 1158, SavedTraceAssembly.savedClause 1159, SavedTraceAssembly.savedClause 1160, SavedTraceAssembly.savedClause 1161, SavedTraceAssembly.savedClause 1162, SavedTraceAssembly.savedClause 1163, SavedTraceAssembly.savedClause 1164, SavedTraceAssembly.savedClause 1165, SavedTraceAssembly.savedClause 1166, SavedTraceAssembly.savedClause 1167, SavedTraceAssembly.savedClause 1168, SavedTraceAssembly.savedClause 1169, SavedTraceAssembly.savedClause 1170, SavedTraceAssembly.savedClause 1171, SavedTraceAssembly.savedClause 1172, SavedTraceAssembly.savedClause 1173, SavedTraceAssembly.savedClause 1174, SavedTraceAssembly.savedClause 1175, SavedTraceAssembly.savedClause 1176, SavedTraceAssembly.savedClause 1177, SavedTraceAssembly.savedClause 1178, SavedTraceAssembly.savedClause 1179, SavedTraceAssembly.savedClause 1180, SavedTraceAssembly.savedClause 1181, SavedTraceAssembly.savedClause 1182, SavedTraceAssembly.savedClause 1183, SavedTraceAssembly.savedClause 1184, SavedTraceAssembly.savedClause 1185, SavedTraceAssembly.savedClause 1186, SavedTraceAssembly.savedClause 1187, SavedTraceAssembly.savedClause 1188, SavedTraceAssembly.savedClause 1189, SavedTraceAssembly.savedClause 1190, SavedTraceAssembly.savedClause 1191, SavedTraceAssembly.savedClause 1192, SavedTraceAssembly.savedClause 1193, SavedTraceAssembly.savedClause 1194, SavedTraceAssembly.savedClause 1195, SavedTraceAssembly.savedClause 28, SavedTraceAssembly.savedClause 12136] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19927Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9576, by decide⟩, SavedInitialBindings19912_19975.hint9577_binding, SavedTraceAssembly.savedClause_initial ⟨9594, by decide⟩, SavedInitialBindings19912_19975.hint9595_binding, SavedTraceAssembly.savedClause_initial ⟨1154, by decide⟩, SavedInitialBindings19912_19975.hint1155_binding, SavedTraceAssembly.savedClause_initial ⟨1155, by decide⟩, SavedInitialBindings19912_19975.hint1156_binding, SavedTraceAssembly.savedClause_initial ⟨1156, by decide⟩, SavedInitialBindings19912_19975.hint1157_binding, SavedTraceAssembly.savedClause_initial ⟨1157, by decide⟩, SavedInitialBindings19912_19975.hint1158_binding, SavedTraceAssembly.savedClause_initial ⟨1158, by decide⟩, SavedInitialBindings19912_19975.hint1159_binding, SavedTraceAssembly.savedClause_initial ⟨1159, by decide⟩, SavedInitialBindings19912_19975.hint1160_binding, SavedTraceAssembly.savedClause_initial ⟨1160, by decide⟩, SavedInitialBindings19912_19975.hint1161_binding, SavedTraceAssembly.savedClause_initial ⟨1161, by decide⟩, SavedInitialBindings19912_19975.hint1162_binding, SavedTraceAssembly.savedClause_initial ⟨1162, by decide⟩, SavedInitialBindings19912_19975.hint1163_binding, SavedTraceAssembly.savedClause_initial ⟨1163, by decide⟩, SavedInitialBindings19912_19975.hint1164_binding, SavedTraceAssembly.savedClause_initial ⟨1164, by decide⟩, SavedInitialBindings19912_19975.hint1165_binding, SavedTraceAssembly.savedClause_initial ⟨1165, by decide⟩, SavedInitialBindings19912_19975.hint1166_binding, SavedTraceAssembly.savedClause_initial ⟨1166, by decide⟩, SavedInitialBindings19912_19975.hint1167_binding, SavedTraceAssembly.savedClause_initial ⟨1167, by decide⟩, SavedInitialBindings19912_19975.hint1168_binding, SavedTraceAssembly.savedClause_initial ⟨1168, by decide⟩, SavedInitialBindings19912_19975.hint1169_binding, SavedTraceAssembly.savedClause_initial ⟨1169, by decide⟩, SavedInitialBindings19912_19975.hint1170_binding, SavedTraceAssembly.savedClause_initial ⟨1170, by decide⟩, SavedInitialBindings19912_19975.hint1171_binding, SavedTraceAssembly.savedClause_initial ⟨1171, by decide⟩, SavedInitialBindings19912_19975.hint1172_binding, SavedTraceAssembly.savedClause_initial ⟨1172, by decide⟩, SavedInitialBindings19912_19975.hint1173_binding, SavedTraceAssembly.savedClause_initial ⟨1173, by decide⟩, SavedInitialBindings19912_19975.hint1174_binding, SavedTraceAssembly.savedClause_initial ⟨1174, by decide⟩, SavedInitialBindings19912_19975.hint1175_binding, SavedTraceAssembly.savedClause_initial ⟨1175, by decide⟩, SavedInitialBindings19912_19975.hint1176_binding, SavedTraceAssembly.savedClause_initial ⟨1176, by decide⟩, SavedInitialBindings19912_19975.hint1177_binding, SavedTraceAssembly.savedClause_initial ⟨1177, by decide⟩, SavedInitialBindings19912_19975.hint1178_binding, SavedTraceAssembly.savedClause_initial ⟨1178, by decide⟩, SavedInitialBindings19912_19975.hint1179_binding, SavedTraceAssembly.savedClause_initial ⟨1179, by decide⟩, SavedInitialBindings19912_19975.hint1180_binding, SavedTraceAssembly.savedClause_initial ⟨1180, by decide⟩, SavedInitialBindings19912_19975.hint1181_binding, SavedTraceAssembly.savedClause_initial ⟨1181, by decide⟩, SavedInitialBindings19912_19975.hint1182_binding, SavedTraceAssembly.savedClause_initial ⟨1182, by decide⟩, SavedInitialBindings19912_19975.hint1183_binding, SavedTraceAssembly.savedClause_initial ⟨1183, by decide⟩, SavedInitialBindings19912_19975.hint1184_binding, SavedTraceAssembly.savedClause_initial ⟨1184, by decide⟩, SavedInitialBindings19912_19975.hint1185_binding, SavedTraceAssembly.savedClause_initial ⟨1185, by decide⟩, SavedInitialBindings19912_19975.hint1186_binding, SavedTraceAssembly.savedClause_initial ⟨1186, by decide⟩, SavedInitialBindings19912_19975.hint1187_binding, SavedTraceAssembly.savedClause_initial ⟨1187, by decide⟩, SavedInitialBindings19912_19975.hint1188_binding, SavedTraceAssembly.savedClause_initial ⟨1188, by decide⟩, SavedInitialBindings19912_19975.hint1189_binding, SavedTraceAssembly.savedClause_initial ⟨1189, by decide⟩, SavedInitialBindings19912_19975.hint1190_binding, SavedTraceAssembly.savedClause_initial ⟨1190, by decide⟩, SavedInitialBindings19912_19975.hint1191_binding, SavedTraceAssembly.savedClause_initial ⟨1191, by decide⟩, SavedInitialBindings19912_19975.hint1192_binding, SavedTraceAssembly.savedClause_initial ⟨1192, by decide⟩, SavedInitialBindings19912_19975.hint1193_binding, SavedTraceAssembly.savedClause_initial ⟨1193, by decide⟩, SavedInitialBindings19912_19975.hint1194_binding, SavedTraceAssembly.savedClause_initial ⟨1194, by decide⟩, SavedInitialBindings19912_19975.hint1195_binding, SavedTraceAssembly.savedClause_initial ⟨1195, by decide⟩, SavedInitialBindings19912_19975.hint1196_binding, SavedTraceAssembly.savedClause_initial ⟨28, by decide⟩, SavedInitialBindings19912_19975.hint29_binding, SavedTraceAssembly.savedClause_initial ⟨12136, by decide⟩, SavedInitialBindings19912_19975.hint12137_binding] <;> rfl

theorem localFormula19927_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨464, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨464, by decide⟩)) = RupComposition.SavedStep19927Direct.localFormula := by
  rw [mappedHints19927_binding, learnedClause19927_binding]
  rfl

theorem savedLocal19927_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨464, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨464, by decide⟩)) := by
  rw [localFormula19927_binding]
  exact RupComposition.SavedStep19927Direct.saved_local_unsat

/-- Original action19928: learned ordinal465, full trace position930. -/
theorem traceLocation19928_binding :
    SavedTraceAccess.learnedLocation ⟨465, by decide⟩ = (⟨930, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19928_binding :
    traceBlock003[162]? = some (.addRup 19928 #[-11264, 11054] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12222]) := by
  rfl

theorem learnedAction19928_binding :
    SavedTraceAccess.learnedAction ⟨465, by decide⟩ = .addRup 19928 #[-11264, 11054] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12222] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19928_binding]
  change (traceBlock003[162]?).getD (.del #[]) = _
  rw [traceAction19928_binding] <;> rfl

theorem learnedHints19928_binding :
    SavedTraceAccess.learnedHints ⟨465, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12222] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19928_binding] <;> rfl

theorem learnedClause19928_binding :
    SavedTraceAccess.learnedClause ⟨465, by decide⟩ = RupComposition.SavedStep19928Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19928_binding] <;> rfl

theorem mappedHints19928_binding :
    (SavedTraceAssembly.savedHintIndices ⟨465, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19928Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨465, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12221] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19928_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨465, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12221] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19928Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12221, by decide⟩, SavedInitialBindings19912_19975.hint12222_binding] <;> rfl

theorem localFormula19928_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨465, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨465, by decide⟩)) = RupComposition.SavedStep19928Direct.localFormula := by
  rw [mappedHints19928_binding, learnedClause19928_binding]
  rfl

theorem savedLocal19928_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨465, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨465, by decide⟩)) := by
  rw [localFormula19928_binding]
  exact RupComposition.SavedStep19928Direct.saved_local_unsat

/-- Original action19929: learned ordinal466, full trace position932. -/
theorem traceLocation19929_binding :
    SavedTraceAccess.learnedLocation ⟨466, by decide⟩ = (⟨932, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19929_binding :
    traceBlock003[164]? = some (.addRup 19929 #[-11266, 11088] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12228]) := by
  rfl

theorem learnedAction19929_binding :
    SavedTraceAccess.learnedAction ⟨466, by decide⟩ = .addRup 19929 #[-11266, 11088] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12228] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19929_binding]
  change (traceBlock003[164]?).getD (.del #[]) = _
  rw [traceAction19929_binding] <;> rfl

theorem learnedHints19929_binding :
    SavedTraceAccess.learnedHints ⟨466, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12228] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19929_binding] <;> rfl

theorem learnedClause19929_binding :
    SavedTraceAccess.learnedClause ⟨466, by decide⟩ = RupComposition.SavedStep19929Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19929_binding] <;> rfl

theorem mappedHints19929_binding :
    (SavedTraceAssembly.savedHintIndices ⟨466, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19929Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨466, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12227] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19929_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨466, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12227] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19929Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12227, by decide⟩, SavedInitialBindings19912_19975.hint12228_binding] <;> rfl

theorem localFormula19929_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨466, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨466, by decide⟩)) = RupComposition.SavedStep19929Direct.localFormula := by
  rw [mappedHints19929_binding, learnedClause19929_binding]
  rfl

theorem savedLocal19929_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨466, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨466, by decide⟩)) := by
  rw [localFormula19929_binding]
  exact RupComposition.SavedStep19929Direct.saved_local_unsat

/-- Original action19930: learned ordinal467, full trace position934. -/
theorem traceLocation19930_binding :
    SavedTraceAccess.learnedLocation ⟨467, by decide⟩ = (⟨934, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19930_binding :
    traceBlock003[166]? = some (.addRup 19930 #[-11267, 11103] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12229]) := by
  rfl

theorem learnedAction19930_binding :
    SavedTraceAccess.learnedAction ⟨467, by decide⟩ = .addRup 19930 #[-11267, 11103] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12229] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19930_binding]
  change (traceBlock003[166]?).getD (.del #[]) = _
  rw [traceAction19930_binding] <;> rfl

theorem learnedHints19930_binding :
    SavedTraceAccess.learnedHints ⟨467, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12229] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19930_binding] <;> rfl

theorem learnedClause19930_binding :
    SavedTraceAccess.learnedClause ⟨467, by decide⟩ = RupComposition.SavedStep19930Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19930_binding] <;> rfl

theorem mappedHints19930_binding :
    (SavedTraceAssembly.savedHintIndices ⟨467, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19930Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨467, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 12228] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19930_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨467, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 12228] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19930Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨12228, by decide⟩, SavedInitialBindings19912_19975.hint12229_binding] <;> rfl

theorem localFormula19930_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨467, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨467, by decide⟩)) = RupComposition.SavedStep19930Direct.localFormula := by
  rw [mappedHints19930_binding, learnedClause19930_binding]
  rfl

theorem savedLocal19930_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨467, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨467, by decide⟩)) := by
  rw [localFormula19930_binding]
  exact RupComposition.SavedStep19930Direct.saved_local_unsat

/-- Original action19931: learned ordinal468, full trace position936. -/
theorem traceLocation19931_binding :
    SavedTraceAccess.learnedLocation ⟨468, by decide⟩ = (⟨936, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19931_binding :
    traceBlock003[168]? = some (.addRup 19931 #[-11306, 11486] #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 12513]) := by
  rfl

theorem learnedAction19931_binding :
    SavedTraceAccess.learnedAction ⟨468, by decide⟩ = .addRup 19931 #[-11306, 11486] #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 12513] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19931_binding]
  change (traceBlock003[168]?).getD (.del #[]) = _
  rw [traceAction19931_binding] <;> rfl

theorem learnedHints19931_binding :
    SavedTraceAccess.learnedHints ⟨468, by decide⟩ = #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 12513] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19931_binding] <;> rfl

theorem learnedClause19931_binding :
    SavedTraceAccess.learnedClause ⟨468, by decide⟩ = RupComposition.SavedStep19931Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19931_binding] <;> rfl

theorem mappedHints19931_binding :
    (SavedTraceAssembly.savedHintIndices ⟨468, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19931Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨468, by decide⟩ = [271, 9590, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 0, 12512] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19931_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨468, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 316, SavedTraceAssembly.savedClause 317, SavedTraceAssembly.savedClause 318, SavedTraceAssembly.savedClause 319, SavedTraceAssembly.savedClause 320, SavedTraceAssembly.savedClause 321, SavedTraceAssembly.savedClause 322, SavedTraceAssembly.savedClause 323, SavedTraceAssembly.savedClause 324, SavedTraceAssembly.savedClause 325, SavedTraceAssembly.savedClause 326, SavedTraceAssembly.savedClause 327, SavedTraceAssembly.savedClause 328, SavedTraceAssembly.savedClause 329, SavedTraceAssembly.savedClause 330, SavedTraceAssembly.savedClause 331, SavedTraceAssembly.savedClause 332, SavedTraceAssembly.savedClause 333, SavedTraceAssembly.savedClause 334, SavedTraceAssembly.savedClause 335, SavedTraceAssembly.savedClause 336, SavedTraceAssembly.savedClause 337, SavedTraceAssembly.savedClause 338, SavedTraceAssembly.savedClause 339, SavedTraceAssembly.savedClause 340, SavedTraceAssembly.savedClause 341, SavedTraceAssembly.savedClause 342, SavedTraceAssembly.savedClause 343, SavedTraceAssembly.savedClause 344, SavedTraceAssembly.savedClause 345, SavedTraceAssembly.savedClause 346, SavedTraceAssembly.savedClause 347, SavedTraceAssembly.savedClause 348, SavedTraceAssembly.savedClause 349, SavedTraceAssembly.savedClause 350, SavedTraceAssembly.savedClause 351, SavedTraceAssembly.savedClause 352, SavedTraceAssembly.savedClause 353, SavedTraceAssembly.savedClause 354, SavedTraceAssembly.savedClause 355, SavedTraceAssembly.savedClause 356, SavedTraceAssembly.savedClause 357, SavedTraceAssembly.savedClause 0, SavedTraceAssembly.savedClause 12512] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19931Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨316, by decide⟩, SavedInitialBindings19912_19975.hint317_binding, SavedTraceAssembly.savedClause_initial ⟨317, by decide⟩, SavedInitialBindings19912_19975.hint318_binding, SavedTraceAssembly.savedClause_initial ⟨318, by decide⟩, SavedInitialBindings19912_19975.hint319_binding, SavedTraceAssembly.savedClause_initial ⟨319, by decide⟩, SavedInitialBindings19912_19975.hint320_binding, SavedTraceAssembly.savedClause_initial ⟨320, by decide⟩, SavedInitialBindings19912_19975.hint321_binding, SavedTraceAssembly.savedClause_initial ⟨321, by decide⟩, SavedInitialBindings19912_19975.hint322_binding, SavedTraceAssembly.savedClause_initial ⟨322, by decide⟩, SavedInitialBindings19912_19975.hint323_binding, SavedTraceAssembly.savedClause_initial ⟨323, by decide⟩, SavedInitialBindings19912_19975.hint324_binding, SavedTraceAssembly.savedClause_initial ⟨324, by decide⟩, SavedInitialBindings19912_19975.hint325_binding, SavedTraceAssembly.savedClause_initial ⟨325, by decide⟩, SavedInitialBindings19912_19975.hint326_binding, SavedTraceAssembly.savedClause_initial ⟨326, by decide⟩, SavedInitialBindings19912_19975.hint327_binding, SavedTraceAssembly.savedClause_initial ⟨327, by decide⟩, SavedInitialBindings19912_19975.hint328_binding, SavedTraceAssembly.savedClause_initial ⟨328, by decide⟩, SavedInitialBindings19912_19975.hint329_binding, SavedTraceAssembly.savedClause_initial ⟨329, by decide⟩, SavedInitialBindings19912_19975.hint330_binding, SavedTraceAssembly.savedClause_initial ⟨330, by decide⟩, SavedInitialBindings19912_19975.hint331_binding, SavedTraceAssembly.savedClause_initial ⟨331, by decide⟩, SavedInitialBindings19912_19975.hint332_binding, SavedTraceAssembly.savedClause_initial ⟨332, by decide⟩, SavedInitialBindings19912_19975.hint333_binding, SavedTraceAssembly.savedClause_initial ⟨333, by decide⟩, SavedInitialBindings19912_19975.hint334_binding, SavedTraceAssembly.savedClause_initial ⟨334, by decide⟩, SavedInitialBindings19912_19975.hint335_binding, SavedTraceAssembly.savedClause_initial ⟨335, by decide⟩, SavedInitialBindings19912_19975.hint336_binding, SavedTraceAssembly.savedClause_initial ⟨336, by decide⟩, SavedInitialBindings19912_19975.hint337_binding, SavedTraceAssembly.savedClause_initial ⟨337, by decide⟩, SavedInitialBindings19912_19975.hint338_binding, SavedTraceAssembly.savedClause_initial ⟨338, by decide⟩, SavedInitialBindings19912_19975.hint339_binding, SavedTraceAssembly.savedClause_initial ⟨339, by decide⟩, SavedInitialBindings19912_19975.hint340_binding, SavedTraceAssembly.savedClause_initial ⟨340, by decide⟩, SavedInitialBindings19912_19975.hint341_binding, SavedTraceAssembly.savedClause_initial ⟨341, by decide⟩, SavedInitialBindings19912_19975.hint342_binding, SavedTraceAssembly.savedClause_initial ⟨342, by decide⟩, SavedInitialBindings19912_19975.hint343_binding, SavedTraceAssembly.savedClause_initial ⟨343, by decide⟩, SavedInitialBindings19912_19975.hint344_binding, SavedTraceAssembly.savedClause_initial ⟨344, by decide⟩, SavedInitialBindings19912_19975.hint345_binding, SavedTraceAssembly.savedClause_initial ⟨345, by decide⟩, SavedInitialBindings19912_19975.hint346_binding, SavedTraceAssembly.savedClause_initial ⟨346, by decide⟩, SavedInitialBindings19912_19975.hint347_binding, SavedTraceAssembly.savedClause_initial ⟨347, by decide⟩, SavedInitialBindings19912_19975.hint348_binding, SavedTraceAssembly.savedClause_initial ⟨348, by decide⟩, SavedInitialBindings19912_19975.hint349_binding, SavedTraceAssembly.savedClause_initial ⟨349, by decide⟩, SavedInitialBindings19912_19975.hint350_binding, SavedTraceAssembly.savedClause_initial ⟨350, by decide⟩, SavedInitialBindings19912_19975.hint351_binding, SavedTraceAssembly.savedClause_initial ⟨351, by decide⟩, SavedInitialBindings19912_19975.hint352_binding, SavedTraceAssembly.savedClause_initial ⟨352, by decide⟩, SavedInitialBindings19912_19975.hint353_binding, SavedTraceAssembly.savedClause_initial ⟨353, by decide⟩, SavedInitialBindings19912_19975.hint354_binding, SavedTraceAssembly.savedClause_initial ⟨354, by decide⟩, SavedInitialBindings19912_19975.hint355_binding, SavedTraceAssembly.savedClause_initial ⟨355, by decide⟩, SavedInitialBindings19912_19975.hint356_binding, SavedTraceAssembly.savedClause_initial ⟨356, by decide⟩, SavedInitialBindings19912_19975.hint357_binding, SavedTraceAssembly.savedClause_initial ⟨357, by decide⟩, SavedInitialBindings19912_19975.hint358_binding, SavedTraceAssembly.savedClause_initial ⟨0, by decide⟩, SavedInitialBindings19912_19975.hint1_binding, SavedTraceAssembly.savedClause_initial ⟨12512, by decide⟩, SavedInitialBindings19912_19975.hint12513_binding] <;> rfl

theorem localFormula19931_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨468, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨468, by decide⟩)) = RupComposition.SavedStep19931Direct.localFormula := by
  rw [mappedHints19931_binding, learnedClause19931_binding]
  rfl

theorem savedLocal19931_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨468, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨468, by decide⟩)) := by
  rw [localFormula19931_binding]
  exact RupComposition.SavedStep19931Direct.saved_local_unsat

/-- Original action19932: learned ordinal469, full trace position938. -/
theorem traceLocation19932_binding :
    SavedTraceAccess.learnedLocation ⟨469, by decide⟩ = (⟨938, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19932_binding :
    traceBlock003[170]? = some (.addRup 19932 #[-11308, 11644] #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13085]) := by
  rfl

theorem learnedAction19932_binding :
    SavedTraceAccess.learnedAction ⟨469, by decide⟩ = .addRup 19932 #[-11308, 11644] #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13085] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19932_binding]
  change (traceBlock003[170]?).getD (.del #[]) = _
  rw [traceAction19932_binding] <;> rfl

theorem learnedHints19932_binding :
    SavedTraceAccess.learnedHints ⟨469, by decide⟩ = #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13085] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19932_binding] <;> rfl

theorem learnedClause19932_binding :
    SavedTraceAccess.learnedClause ⟨469, by decide⟩ = RupComposition.SavedStep19932Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19932_binding] <;> rfl

theorem mappedHints19932_binding :
    (SavedTraceAssembly.savedHintIndices ⟨469, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19932Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨469, by decide⟩ = [271, 9590, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 0, 13084] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19932_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨469, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 316, SavedTraceAssembly.savedClause 317, SavedTraceAssembly.savedClause 318, SavedTraceAssembly.savedClause 319, SavedTraceAssembly.savedClause 320, SavedTraceAssembly.savedClause 321, SavedTraceAssembly.savedClause 322, SavedTraceAssembly.savedClause 323, SavedTraceAssembly.savedClause 324, SavedTraceAssembly.savedClause 325, SavedTraceAssembly.savedClause 326, SavedTraceAssembly.savedClause 327, SavedTraceAssembly.savedClause 328, SavedTraceAssembly.savedClause 329, SavedTraceAssembly.savedClause 330, SavedTraceAssembly.savedClause 331, SavedTraceAssembly.savedClause 332, SavedTraceAssembly.savedClause 333, SavedTraceAssembly.savedClause 334, SavedTraceAssembly.savedClause 335, SavedTraceAssembly.savedClause 336, SavedTraceAssembly.savedClause 337, SavedTraceAssembly.savedClause 338, SavedTraceAssembly.savedClause 339, SavedTraceAssembly.savedClause 340, SavedTraceAssembly.savedClause 341, SavedTraceAssembly.savedClause 342, SavedTraceAssembly.savedClause 343, SavedTraceAssembly.savedClause 344, SavedTraceAssembly.savedClause 345, SavedTraceAssembly.savedClause 346, SavedTraceAssembly.savedClause 347, SavedTraceAssembly.savedClause 348, SavedTraceAssembly.savedClause 349, SavedTraceAssembly.savedClause 350, SavedTraceAssembly.savedClause 351, SavedTraceAssembly.savedClause 352, SavedTraceAssembly.savedClause 353, SavedTraceAssembly.savedClause 354, SavedTraceAssembly.savedClause 355, SavedTraceAssembly.savedClause 356, SavedTraceAssembly.savedClause 357, SavedTraceAssembly.savedClause 0, SavedTraceAssembly.savedClause 13084] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19932Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨316, by decide⟩, SavedInitialBindings19912_19975.hint317_binding, SavedTraceAssembly.savedClause_initial ⟨317, by decide⟩, SavedInitialBindings19912_19975.hint318_binding, SavedTraceAssembly.savedClause_initial ⟨318, by decide⟩, SavedInitialBindings19912_19975.hint319_binding, SavedTraceAssembly.savedClause_initial ⟨319, by decide⟩, SavedInitialBindings19912_19975.hint320_binding, SavedTraceAssembly.savedClause_initial ⟨320, by decide⟩, SavedInitialBindings19912_19975.hint321_binding, SavedTraceAssembly.savedClause_initial ⟨321, by decide⟩, SavedInitialBindings19912_19975.hint322_binding, SavedTraceAssembly.savedClause_initial ⟨322, by decide⟩, SavedInitialBindings19912_19975.hint323_binding, SavedTraceAssembly.savedClause_initial ⟨323, by decide⟩, SavedInitialBindings19912_19975.hint324_binding, SavedTraceAssembly.savedClause_initial ⟨324, by decide⟩, SavedInitialBindings19912_19975.hint325_binding, SavedTraceAssembly.savedClause_initial ⟨325, by decide⟩, SavedInitialBindings19912_19975.hint326_binding, SavedTraceAssembly.savedClause_initial ⟨326, by decide⟩, SavedInitialBindings19912_19975.hint327_binding, SavedTraceAssembly.savedClause_initial ⟨327, by decide⟩, SavedInitialBindings19912_19975.hint328_binding, SavedTraceAssembly.savedClause_initial ⟨328, by decide⟩, SavedInitialBindings19912_19975.hint329_binding, SavedTraceAssembly.savedClause_initial ⟨329, by decide⟩, SavedInitialBindings19912_19975.hint330_binding, SavedTraceAssembly.savedClause_initial ⟨330, by decide⟩, SavedInitialBindings19912_19975.hint331_binding, SavedTraceAssembly.savedClause_initial ⟨331, by decide⟩, SavedInitialBindings19912_19975.hint332_binding, SavedTraceAssembly.savedClause_initial ⟨332, by decide⟩, SavedInitialBindings19912_19975.hint333_binding, SavedTraceAssembly.savedClause_initial ⟨333, by decide⟩, SavedInitialBindings19912_19975.hint334_binding, SavedTraceAssembly.savedClause_initial ⟨334, by decide⟩, SavedInitialBindings19912_19975.hint335_binding, SavedTraceAssembly.savedClause_initial ⟨335, by decide⟩, SavedInitialBindings19912_19975.hint336_binding, SavedTraceAssembly.savedClause_initial ⟨336, by decide⟩, SavedInitialBindings19912_19975.hint337_binding, SavedTraceAssembly.savedClause_initial ⟨337, by decide⟩, SavedInitialBindings19912_19975.hint338_binding, SavedTraceAssembly.savedClause_initial ⟨338, by decide⟩, SavedInitialBindings19912_19975.hint339_binding, SavedTraceAssembly.savedClause_initial ⟨339, by decide⟩, SavedInitialBindings19912_19975.hint340_binding, SavedTraceAssembly.savedClause_initial ⟨340, by decide⟩, SavedInitialBindings19912_19975.hint341_binding, SavedTraceAssembly.savedClause_initial ⟨341, by decide⟩, SavedInitialBindings19912_19975.hint342_binding, SavedTraceAssembly.savedClause_initial ⟨342, by decide⟩, SavedInitialBindings19912_19975.hint343_binding, SavedTraceAssembly.savedClause_initial ⟨343, by decide⟩, SavedInitialBindings19912_19975.hint344_binding, SavedTraceAssembly.savedClause_initial ⟨344, by decide⟩, SavedInitialBindings19912_19975.hint345_binding, SavedTraceAssembly.savedClause_initial ⟨345, by decide⟩, SavedInitialBindings19912_19975.hint346_binding, SavedTraceAssembly.savedClause_initial ⟨346, by decide⟩, SavedInitialBindings19912_19975.hint347_binding, SavedTraceAssembly.savedClause_initial ⟨347, by decide⟩, SavedInitialBindings19912_19975.hint348_binding, SavedTraceAssembly.savedClause_initial ⟨348, by decide⟩, SavedInitialBindings19912_19975.hint349_binding, SavedTraceAssembly.savedClause_initial ⟨349, by decide⟩, SavedInitialBindings19912_19975.hint350_binding, SavedTraceAssembly.savedClause_initial ⟨350, by decide⟩, SavedInitialBindings19912_19975.hint351_binding, SavedTraceAssembly.savedClause_initial ⟨351, by decide⟩, SavedInitialBindings19912_19975.hint352_binding, SavedTraceAssembly.savedClause_initial ⟨352, by decide⟩, SavedInitialBindings19912_19975.hint353_binding, SavedTraceAssembly.savedClause_initial ⟨353, by decide⟩, SavedInitialBindings19912_19975.hint354_binding, SavedTraceAssembly.savedClause_initial ⟨354, by decide⟩, SavedInitialBindings19912_19975.hint355_binding, SavedTraceAssembly.savedClause_initial ⟨355, by decide⟩, SavedInitialBindings19912_19975.hint356_binding, SavedTraceAssembly.savedClause_initial ⟨356, by decide⟩, SavedInitialBindings19912_19975.hint357_binding, SavedTraceAssembly.savedClause_initial ⟨357, by decide⟩, SavedInitialBindings19912_19975.hint358_binding, SavedTraceAssembly.savedClause_initial ⟨0, by decide⟩, SavedInitialBindings19912_19975.hint1_binding, SavedTraceAssembly.savedClause_initial ⟨13084, by decide⟩, SavedInitialBindings19912_19975.hint13085_binding] <;> rfl

theorem localFormula19932_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨469, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨469, by decide⟩)) = RupComposition.SavedStep19932Direct.localFormula := by
  rw [mappedHints19932_binding, learnedClause19932_binding]
  rfl

theorem savedLocal19932_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨469, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨469, by decide⟩)) := by
  rw [localFormula19932_binding]
  exact RupComposition.SavedStep19932Direct.saved_local_unsat

/-- Original action19933: learned ordinal470, full trace position940. -/
theorem traceLocation19933_binding :
    SavedTraceAccess.learnedLocation ⟨470, by decide⟩ = (⟨940, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19933_binding :
    traceBlock003[172]? = some (.addRup 19933 #[-11309, 11666] #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13251]) := by
  rfl

theorem learnedAction19933_binding :
    SavedTraceAccess.learnedAction ⟨470, by decide⟩ = .addRup 19933 #[-11309, 11666] #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13251] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19933_binding]
  change (traceBlock003[172]?).getD (.del #[]) = _
  rw [traceAction19933_binding] <;> rfl

theorem learnedHints19933_binding :
    SavedTraceAccess.learnedHints ⟨470, by decide⟩ = #[272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13251] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19933_binding] <;> rfl

theorem learnedClause19933_binding :
    SavedTraceAccess.learnedClause ⟨470, by decide⟩ = RupComposition.SavedStep19933Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19933_binding] <;> rfl

theorem mappedHints19933_binding :
    (SavedTraceAssembly.savedHintIndices ⟨470, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19933Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨470, by decide⟩ = [271, 9590, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 0, 13250] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19933_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨470, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 316, SavedTraceAssembly.savedClause 317, SavedTraceAssembly.savedClause 318, SavedTraceAssembly.savedClause 319, SavedTraceAssembly.savedClause 320, SavedTraceAssembly.savedClause 321, SavedTraceAssembly.savedClause 322, SavedTraceAssembly.savedClause 323, SavedTraceAssembly.savedClause 324, SavedTraceAssembly.savedClause 325, SavedTraceAssembly.savedClause 326, SavedTraceAssembly.savedClause 327, SavedTraceAssembly.savedClause 328, SavedTraceAssembly.savedClause 329, SavedTraceAssembly.savedClause 330, SavedTraceAssembly.savedClause 331, SavedTraceAssembly.savedClause 332, SavedTraceAssembly.savedClause 333, SavedTraceAssembly.savedClause 334, SavedTraceAssembly.savedClause 335, SavedTraceAssembly.savedClause 336, SavedTraceAssembly.savedClause 337, SavedTraceAssembly.savedClause 338, SavedTraceAssembly.savedClause 339, SavedTraceAssembly.savedClause 340, SavedTraceAssembly.savedClause 341, SavedTraceAssembly.savedClause 342, SavedTraceAssembly.savedClause 343, SavedTraceAssembly.savedClause 344, SavedTraceAssembly.savedClause 345, SavedTraceAssembly.savedClause 346, SavedTraceAssembly.savedClause 347, SavedTraceAssembly.savedClause 348, SavedTraceAssembly.savedClause 349, SavedTraceAssembly.savedClause 350, SavedTraceAssembly.savedClause 351, SavedTraceAssembly.savedClause 352, SavedTraceAssembly.savedClause 353, SavedTraceAssembly.savedClause 354, SavedTraceAssembly.savedClause 355, SavedTraceAssembly.savedClause 356, SavedTraceAssembly.savedClause 357, SavedTraceAssembly.savedClause 0, SavedTraceAssembly.savedClause 13250] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19933Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨316, by decide⟩, SavedInitialBindings19912_19975.hint317_binding, SavedTraceAssembly.savedClause_initial ⟨317, by decide⟩, SavedInitialBindings19912_19975.hint318_binding, SavedTraceAssembly.savedClause_initial ⟨318, by decide⟩, SavedInitialBindings19912_19975.hint319_binding, SavedTraceAssembly.savedClause_initial ⟨319, by decide⟩, SavedInitialBindings19912_19975.hint320_binding, SavedTraceAssembly.savedClause_initial ⟨320, by decide⟩, SavedInitialBindings19912_19975.hint321_binding, SavedTraceAssembly.savedClause_initial ⟨321, by decide⟩, SavedInitialBindings19912_19975.hint322_binding, SavedTraceAssembly.savedClause_initial ⟨322, by decide⟩, SavedInitialBindings19912_19975.hint323_binding, SavedTraceAssembly.savedClause_initial ⟨323, by decide⟩, SavedInitialBindings19912_19975.hint324_binding, SavedTraceAssembly.savedClause_initial ⟨324, by decide⟩, SavedInitialBindings19912_19975.hint325_binding, SavedTraceAssembly.savedClause_initial ⟨325, by decide⟩, SavedInitialBindings19912_19975.hint326_binding, SavedTraceAssembly.savedClause_initial ⟨326, by decide⟩, SavedInitialBindings19912_19975.hint327_binding, SavedTraceAssembly.savedClause_initial ⟨327, by decide⟩, SavedInitialBindings19912_19975.hint328_binding, SavedTraceAssembly.savedClause_initial ⟨328, by decide⟩, SavedInitialBindings19912_19975.hint329_binding, SavedTraceAssembly.savedClause_initial ⟨329, by decide⟩, SavedInitialBindings19912_19975.hint330_binding, SavedTraceAssembly.savedClause_initial ⟨330, by decide⟩, SavedInitialBindings19912_19975.hint331_binding, SavedTraceAssembly.savedClause_initial ⟨331, by decide⟩, SavedInitialBindings19912_19975.hint332_binding, SavedTraceAssembly.savedClause_initial ⟨332, by decide⟩, SavedInitialBindings19912_19975.hint333_binding, SavedTraceAssembly.savedClause_initial ⟨333, by decide⟩, SavedInitialBindings19912_19975.hint334_binding, SavedTraceAssembly.savedClause_initial ⟨334, by decide⟩, SavedInitialBindings19912_19975.hint335_binding, SavedTraceAssembly.savedClause_initial ⟨335, by decide⟩, SavedInitialBindings19912_19975.hint336_binding, SavedTraceAssembly.savedClause_initial ⟨336, by decide⟩, SavedInitialBindings19912_19975.hint337_binding, SavedTraceAssembly.savedClause_initial ⟨337, by decide⟩, SavedInitialBindings19912_19975.hint338_binding, SavedTraceAssembly.savedClause_initial ⟨338, by decide⟩, SavedInitialBindings19912_19975.hint339_binding, SavedTraceAssembly.savedClause_initial ⟨339, by decide⟩, SavedInitialBindings19912_19975.hint340_binding, SavedTraceAssembly.savedClause_initial ⟨340, by decide⟩, SavedInitialBindings19912_19975.hint341_binding, SavedTraceAssembly.savedClause_initial ⟨341, by decide⟩, SavedInitialBindings19912_19975.hint342_binding, SavedTraceAssembly.savedClause_initial ⟨342, by decide⟩, SavedInitialBindings19912_19975.hint343_binding, SavedTraceAssembly.savedClause_initial ⟨343, by decide⟩, SavedInitialBindings19912_19975.hint344_binding, SavedTraceAssembly.savedClause_initial ⟨344, by decide⟩, SavedInitialBindings19912_19975.hint345_binding, SavedTraceAssembly.savedClause_initial ⟨345, by decide⟩, SavedInitialBindings19912_19975.hint346_binding, SavedTraceAssembly.savedClause_initial ⟨346, by decide⟩, SavedInitialBindings19912_19975.hint347_binding, SavedTraceAssembly.savedClause_initial ⟨347, by decide⟩, SavedInitialBindings19912_19975.hint348_binding, SavedTraceAssembly.savedClause_initial ⟨348, by decide⟩, SavedInitialBindings19912_19975.hint349_binding, SavedTraceAssembly.savedClause_initial ⟨349, by decide⟩, SavedInitialBindings19912_19975.hint350_binding, SavedTraceAssembly.savedClause_initial ⟨350, by decide⟩, SavedInitialBindings19912_19975.hint351_binding, SavedTraceAssembly.savedClause_initial ⟨351, by decide⟩, SavedInitialBindings19912_19975.hint352_binding, SavedTraceAssembly.savedClause_initial ⟨352, by decide⟩, SavedInitialBindings19912_19975.hint353_binding, SavedTraceAssembly.savedClause_initial ⟨353, by decide⟩, SavedInitialBindings19912_19975.hint354_binding, SavedTraceAssembly.savedClause_initial ⟨354, by decide⟩, SavedInitialBindings19912_19975.hint355_binding, SavedTraceAssembly.savedClause_initial ⟨355, by decide⟩, SavedInitialBindings19912_19975.hint356_binding, SavedTraceAssembly.savedClause_initial ⟨356, by decide⟩, SavedInitialBindings19912_19975.hint357_binding, SavedTraceAssembly.savedClause_initial ⟨357, by decide⟩, SavedInitialBindings19912_19975.hint358_binding, SavedTraceAssembly.savedClause_initial ⟨0, by decide⟩, SavedInitialBindings19912_19975.hint1_binding, SavedTraceAssembly.savedClause_initial ⟨13250, by decide⟩, SavedInitialBindings19912_19975.hint13251_binding] <;> rfl

theorem localFormula19933_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨470, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨470, by decide⟩)) = RupComposition.SavedStep19933Direct.localFormula := by
  rw [mappedHints19933_binding, learnedClause19933_binding]
  rfl

theorem savedLocal19933_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨470, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨470, by decide⟩)) := by
  rw [localFormula19933_binding]
  exact RupComposition.SavedStep19933Direct.saved_local_unsat

/-- Original action19934: learned ordinal471, full trace position942. -/
theorem traceLocation19934_binding :
    SavedTraceAccess.learnedLocation ⟨471, by decide⟩ = (⟨942, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19934_binding :
    traceBlock003[174]? = some (.addRup 19934 #[-10392, 11673] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13305]) := by
  rfl

theorem learnedAction19934_binding :
    SavedTraceAccess.learnedAction ⟨471, by decide⟩ = .addRup 19934 #[-10392, 11673] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13305] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19934_binding]
  change (traceBlock003[174]?).getD (.del #[]) = _
  rw [traceAction19934_binding] <;> rfl

theorem learnedHints19934_binding :
    SavedTraceAccess.learnedHints ⟨471, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13305] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19934_binding] <;> rfl

theorem learnedClause19934_binding :
    SavedTraceAccess.learnedClause ⟨471, by decide⟩ = RupComposition.SavedStep19934Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19934_binding] <;> rfl

theorem mappedHints19934_binding :
    (SavedTraceAssembly.savedHintIndices ⟨471, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19934Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨471, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13304] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19934_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨471, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13304] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19934Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13304, by decide⟩, SavedInitialBindings19912_19975.hint13305_binding] <;> rfl

theorem localFormula19934_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨471, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨471, by decide⟩)) = RupComposition.SavedStep19934Direct.localFormula := by
  rw [mappedHints19934_binding, learnedClause19934_binding]
  rfl

theorem savedLocal19934_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨471, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨471, by decide⟩)) := by
  rw [localFormula19934_binding]
  exact RupComposition.SavedStep19934Direct.saved_local_unsat

/-- Original action19935: learned ordinal472, full trace position944. -/
theorem traceLocation19935_binding :
    SavedTraceAccess.learnedLocation ⟨472, by decide⟩ = (⟨944, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19935_binding :
    traceBlock003[176]? = some (.addRup 19935 #[-10393, 11674] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13306]) := by
  rfl

theorem learnedAction19935_binding :
    SavedTraceAccess.learnedAction ⟨472, by decide⟩ = .addRup 19935 #[-10393, 11674] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13306] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19935_binding]
  change (traceBlock003[176]?).getD (.del #[]) = _
  rw [traceAction19935_binding] <;> rfl

theorem learnedHints19935_binding :
    SavedTraceAccess.learnedHints ⟨472, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13306] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19935_binding] <;> rfl

theorem learnedClause19935_binding :
    SavedTraceAccess.learnedClause ⟨472, by decide⟩ = RupComposition.SavedStep19935Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19935_binding] <;> rfl

theorem mappedHints19935_binding :
    (SavedTraceAssembly.savedHintIndices ⟨472, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19935Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨472, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13305] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19935_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨472, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13305] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19935Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13305, by decide⟩, SavedInitialBindings19912_19975.hint13306_binding] <;> rfl

theorem localFormula19935_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨472, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨472, by decide⟩)) = RupComposition.SavedStep19935Direct.localFormula := by
  rw [mappedHints19935_binding, learnedClause19935_binding]
  rfl

theorem savedLocal19935_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨472, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨472, by decide⟩)) := by
  rw [localFormula19935_binding]
  exact RupComposition.SavedStep19935Direct.saved_local_unsat

/-- Original action19936: learned ordinal473, full trace position946. -/
theorem traceLocation19936_binding :
    SavedTraceAccess.learnedLocation ⟨473, by decide⟩ = (⟨946, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19936_binding :
    traceBlock003[178]? = some (.addRup 19936 #[-10394, 11678] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13307]) := by
  rfl

theorem learnedAction19936_binding :
    SavedTraceAccess.learnedAction ⟨473, by decide⟩ = .addRup 19936 #[-10394, 11678] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13307] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19936_binding]
  change (traceBlock003[178]?).getD (.del #[]) = _
  rw [traceAction19936_binding] <;> rfl

theorem learnedHints19936_binding :
    SavedTraceAccess.learnedHints ⟨473, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13307] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19936_binding] <;> rfl

theorem learnedClause19936_binding :
    SavedTraceAccess.learnedClause ⟨473, by decide⟩ = RupComposition.SavedStep19936Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19936_binding] <;> rfl

theorem mappedHints19936_binding :
    (SavedTraceAssembly.savedHintIndices ⟨473, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19936Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨473, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13306] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19936_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨473, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13306] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19936Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13306, by decide⟩, SavedInitialBindings19912_19975.hint13307_binding] <;> rfl

theorem localFormula19936_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨473, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨473, by decide⟩)) = RupComposition.SavedStep19936Direct.localFormula := by
  rw [mappedHints19936_binding, learnedClause19936_binding]
  rfl

theorem savedLocal19936_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨473, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨473, by decide⟩)) := by
  rw [localFormula19936_binding]
  exact RupComposition.SavedStep19936Direct.saved_local_unsat

/-- Original action19937: learned ordinal474, full trace position948. -/
theorem traceLocation19937_binding :
    SavedTraceAccess.learnedLocation ⟨474, by decide⟩ = (⟨948, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19937_binding :
    traceBlock003[180]? = some (.addRup 19937 #[-10395, 11679] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13308]) := by
  rfl

theorem learnedAction19937_binding :
    SavedTraceAccess.learnedAction ⟨474, by decide⟩ = .addRup 19937 #[-10395, 11679] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13308] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19937_binding]
  change (traceBlock003[180]?).getD (.del #[]) = _
  rw [traceAction19937_binding] <;> rfl

theorem learnedHints19937_binding :
    SavedTraceAccess.learnedHints ⟨474, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13308] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19937_binding] <;> rfl

theorem learnedClause19937_binding :
    SavedTraceAccess.learnedClause ⟨474, by decide⟩ = RupComposition.SavedStep19937Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19937_binding] <;> rfl

theorem mappedHints19937_binding :
    (SavedTraceAssembly.savedHintIndices ⟨474, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19937Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨474, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13307] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19937_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨474, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13307] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19937Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13307, by decide⟩, SavedInitialBindings19912_19975.hint13308_binding] <;> rfl

theorem localFormula19937_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨474, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨474, by decide⟩)) = RupComposition.SavedStep19937Direct.localFormula := by
  rw [mappedHints19937_binding, learnedClause19937_binding]
  rfl

theorem savedLocal19937_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨474, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨474, by decide⟩)) := by
  rw [localFormula19937_binding]
  exact RupComposition.SavedStep19937Direct.saved_local_unsat

/-- Original action19938: learned ordinal475, full trace position950. -/
theorem traceLocation19938_binding :
    SavedTraceAccess.learnedLocation ⟨475, by decide⟩ = (⟨950, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19938_binding :
    traceBlock003[182]? = some (.addRup 19938 #[-10396, 11680] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13309]) := by
  rfl

theorem learnedAction19938_binding :
    SavedTraceAccess.learnedAction ⟨475, by decide⟩ = .addRup 19938 #[-10396, 11680] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13309] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19938_binding]
  change (traceBlock003[182]?).getD (.del #[]) = _
  rw [traceAction19938_binding] <;> rfl

theorem learnedHints19938_binding :
    SavedTraceAccess.learnedHints ⟨475, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13309] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19938_binding] <;> rfl

theorem learnedClause19938_binding :
    SavedTraceAccess.learnedClause ⟨475, by decide⟩ = RupComposition.SavedStep19938Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19938_binding] <;> rfl

theorem mappedHints19938_binding :
    (SavedTraceAssembly.savedHintIndices ⟨475, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19938Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨475, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13308] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19938_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨475, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13308] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19938Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13308, by decide⟩, SavedInitialBindings19912_19975.hint13309_binding] <;> rfl

theorem localFormula19938_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨475, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨475, by decide⟩)) = RupComposition.SavedStep19938Direct.localFormula := by
  rw [mappedHints19938_binding, learnedClause19938_binding]
  rfl

theorem savedLocal19938_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨475, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨475, by decide⟩)) := by
  rw [localFormula19938_binding]
  exact RupComposition.SavedStep19938Direct.saved_local_unsat

/-- Original action19939: learned ordinal476, full trace position952. -/
theorem traceLocation19939_binding :
    SavedTraceAccess.learnedLocation ⟨476, by decide⟩ = (⟨952, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19939_binding :
    traceBlock003[184]? = some (.addRup 19939 #[-10397, 11681] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13310]) := by
  rfl

theorem learnedAction19939_binding :
    SavedTraceAccess.learnedAction ⟨476, by decide⟩ = .addRup 19939 #[-10397, 11681] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13310] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19939_binding]
  change (traceBlock003[184]?).getD (.del #[]) = _
  rw [traceAction19939_binding] <;> rfl

theorem learnedHints19939_binding :
    SavedTraceAccess.learnedHints ⟨476, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13310] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19939_binding] <;> rfl

theorem learnedClause19939_binding :
    SavedTraceAccess.learnedClause ⟨476, by decide⟩ = RupComposition.SavedStep19939Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19939_binding] <;> rfl

theorem mappedHints19939_binding :
    (SavedTraceAssembly.savedHintIndices ⟨476, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19939Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨476, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13309] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19939_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨476, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13309] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19939Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13309, by decide⟩, SavedInitialBindings19912_19975.hint13310_binding] <;> rfl

theorem localFormula19939_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨476, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨476, by decide⟩)) = RupComposition.SavedStep19939Direct.localFormula := by
  rw [mappedHints19939_binding, learnedClause19939_binding]
  rfl

theorem savedLocal19939_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨476, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨476, by decide⟩)) := by
  rw [localFormula19939_binding]
  exact RupComposition.SavedStep19939Direct.saved_local_unsat

/-- Original action19940: learned ordinal477, full trace position954. -/
theorem traceLocation19940_binding :
    SavedTraceAccess.learnedLocation ⟨477, by decide⟩ = (⟨954, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19940_binding :
    traceBlock003[186]? = some (.addRup 19940 #[-10398, 11683] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13311]) := by
  rfl

theorem learnedAction19940_binding :
    SavedTraceAccess.learnedAction ⟨477, by decide⟩ = .addRup 19940 #[-10398, 11683] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13311] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19940_binding]
  change (traceBlock003[186]?).getD (.del #[]) = _
  rw [traceAction19940_binding] <;> rfl

theorem learnedHints19940_binding :
    SavedTraceAccess.learnedHints ⟨477, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13311] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19940_binding] <;> rfl

theorem learnedClause19940_binding :
    SavedTraceAccess.learnedClause ⟨477, by decide⟩ = RupComposition.SavedStep19940Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19940_binding] <;> rfl

theorem mappedHints19940_binding :
    (SavedTraceAssembly.savedHintIndices ⟨477, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19940Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨477, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13310] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19940_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨477, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13310] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19940Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13310, by decide⟩, SavedInitialBindings19912_19975.hint13311_binding] <;> rfl

theorem localFormula19940_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨477, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨477, by decide⟩)) = RupComposition.SavedStep19940Direct.localFormula := by
  rw [mappedHints19940_binding, learnedClause19940_binding]
  rfl

theorem savedLocal19940_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨477, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨477, by decide⟩)) := by
  rw [localFormula19940_binding]
  exact RupComposition.SavedStep19940Direct.saved_local_unsat

/-- Original action19941: learned ordinal478, full trace position956. -/
theorem traceLocation19941_binding :
    SavedTraceAccess.learnedLocation ⟨478, by decide⟩ = (⟨956, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19941_binding :
    traceBlock003[188]? = some (.addRup 19941 #[-10399, 11684] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13312]) := by
  rfl

theorem learnedAction19941_binding :
    SavedTraceAccess.learnedAction ⟨478, by decide⟩ = .addRup 19941 #[-10399, 11684] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13312] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19941_binding]
  change (traceBlock003[188]?).getD (.del #[]) = _
  rw [traceAction19941_binding] <;> rfl

theorem learnedHints19941_binding :
    SavedTraceAccess.learnedHints ⟨478, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13312] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19941_binding] <;> rfl

theorem learnedClause19941_binding :
    SavedTraceAccess.learnedClause ⟨478, by decide⟩ = RupComposition.SavedStep19941Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19941_binding] <;> rfl

theorem mappedHints19941_binding :
    (SavedTraceAssembly.savedHintIndices ⟨478, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19941Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨478, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13311] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19941_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨478, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13311] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19941Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13311, by decide⟩, SavedInitialBindings19912_19975.hint13312_binding] <;> rfl

theorem localFormula19941_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨478, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨478, by decide⟩)) = RupComposition.SavedStep19941Direct.localFormula := by
  rw [mappedHints19941_binding, learnedClause19941_binding]
  rfl

theorem savedLocal19941_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨478, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨478, by decide⟩)) := by
  rw [localFormula19941_binding]
  exact RupComposition.SavedStep19941Direct.saved_local_unsat

/-- Original action19942: learned ordinal479, full trace position958. -/
theorem traceLocation19942_binding :
    SavedTraceAccess.learnedLocation ⟨479, by decide⟩ = (⟨958, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19942_binding :
    traceBlock003[190]? = some (.addRup 19942 #[-10400, 11685] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13313]) := by
  rfl

theorem learnedAction19942_binding :
    SavedTraceAccess.learnedAction ⟨479, by decide⟩ = .addRup 19942 #[-10400, 11685] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13313] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19942_binding]
  change (traceBlock003[190]?).getD (.del #[]) = _
  rw [traceAction19942_binding] <;> rfl

theorem learnedHints19942_binding :
    SavedTraceAccess.learnedHints ⟨479, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13313] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19942_binding] <;> rfl

theorem learnedClause19942_binding :
    SavedTraceAccess.learnedClause ⟨479, by decide⟩ = RupComposition.SavedStep19942Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19942_binding] <;> rfl

theorem mappedHints19942_binding :
    (SavedTraceAssembly.savedHintIndices ⟨479, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19942Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨479, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13312] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19942_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨479, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13312] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19942Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13312, by decide⟩, SavedInitialBindings19912_19975.hint13313_binding] <;> rfl

theorem localFormula19942_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨479, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨479, by decide⟩)) = RupComposition.SavedStep19942Direct.localFormula := by
  rw [mappedHints19942_binding, learnedClause19942_binding]
  rfl

theorem savedLocal19942_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨479, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨479, by decide⟩)) := by
  rw [localFormula19942_binding]
  exact RupComposition.SavedStep19942Direct.saved_local_unsat

/-- Original action19943: learned ordinal480, full trace position960. -/
theorem traceLocation19943_binding :
    SavedTraceAccess.learnedLocation ⟨480, by decide⟩ = (⟨960, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19943_binding :
    traceBlock003[192]? = some (.addRup 19943 #[-10401, 11686] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13314]) := by
  rfl

theorem learnedAction19943_binding :
    SavedTraceAccess.learnedAction ⟨480, by decide⟩ = .addRup 19943 #[-10401, 11686] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13314] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19943_binding]
  change (traceBlock003[192]?).getD (.del #[]) = _
  rw [traceAction19943_binding] <;> rfl

theorem learnedHints19943_binding :
    SavedTraceAccess.learnedHints ⟨480, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13314] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19943_binding] <;> rfl

theorem learnedClause19943_binding :
    SavedTraceAccess.learnedClause ⟨480, by decide⟩ = RupComposition.SavedStep19943Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19943_binding] <;> rfl

theorem mappedHints19943_binding :
    (SavedTraceAssembly.savedHintIndices ⟨480, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19943Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨480, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13313] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19943_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨480, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13313] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19943Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13313, by decide⟩, SavedInitialBindings19912_19975.hint13314_binding] <;> rfl

theorem localFormula19943_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨480, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨480, by decide⟩)) = RupComposition.SavedStep19943Direct.localFormula := by
  rw [mappedHints19943_binding, learnedClause19943_binding]
  rfl

theorem savedLocal19943_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨480, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨480, by decide⟩)) := by
  rw [localFormula19943_binding]
  exact RupComposition.SavedStep19943Direct.saved_local_unsat

/-- Original action19944: learned ordinal481, full trace position962. -/
theorem traceLocation19944_binding :
    SavedTraceAccess.learnedLocation ⟨481, by decide⟩ = (⟨962, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19944_binding :
    traceBlock003[194]? = some (.addRup 19944 #[-10402, 11687] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13315]) := by
  rfl

theorem learnedAction19944_binding :
    SavedTraceAccess.learnedAction ⟨481, by decide⟩ = .addRup 19944 #[-10402, 11687] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13315] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19944_binding]
  change (traceBlock003[194]?).getD (.del #[]) = _
  rw [traceAction19944_binding] <;> rfl

theorem learnedHints19944_binding :
    SavedTraceAccess.learnedHints ⟨481, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13315] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19944_binding] <;> rfl

theorem learnedClause19944_binding :
    SavedTraceAccess.learnedClause ⟨481, by decide⟩ = RupComposition.SavedStep19944Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19944_binding] <;> rfl

theorem mappedHints19944_binding :
    (SavedTraceAssembly.savedHintIndices ⟨481, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19944Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨481, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13314] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19944_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨481, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13314] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19944Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13314, by decide⟩, SavedInitialBindings19912_19975.hint13315_binding] <;> rfl

theorem localFormula19944_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨481, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨481, by decide⟩)) = RupComposition.SavedStep19944Direct.localFormula := by
  rw [mappedHints19944_binding, learnedClause19944_binding]
  rfl

theorem savedLocal19944_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨481, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨481, by decide⟩)) := by
  rw [localFormula19944_binding]
  exact RupComposition.SavedStep19944Direct.saved_local_unsat

/-- Original action19945: learned ordinal482, full trace position964. -/
theorem traceLocation19945_binding :
    SavedTraceAccess.learnedLocation ⟨482, by decide⟩ = (⟨964, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19945_binding :
    traceBlock003[196]? = some (.addRup 19945 #[-10403, 11689] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13316]) := by
  rfl

theorem learnedAction19945_binding :
    SavedTraceAccess.learnedAction ⟨482, by decide⟩ = .addRup 19945 #[-10403, 11689] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13316] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19945_binding]
  change (traceBlock003[196]?).getD (.del #[]) = _
  rw [traceAction19945_binding] <;> rfl

theorem learnedHints19945_binding :
    SavedTraceAccess.learnedHints ⟨482, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13316] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19945_binding] <;> rfl

theorem learnedClause19945_binding :
    SavedTraceAccess.learnedClause ⟨482, by decide⟩ = RupComposition.SavedStep19945Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19945_binding] <;> rfl

theorem mappedHints19945_binding :
    (SavedTraceAssembly.savedHintIndices ⟨482, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19945Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨482, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13315] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19945_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨482, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13315] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19945Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13315, by decide⟩, SavedInitialBindings19912_19975.hint13316_binding] <;> rfl

theorem localFormula19945_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨482, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨482, by decide⟩)) = RupComposition.SavedStep19945Direct.localFormula := by
  rw [mappedHints19945_binding, learnedClause19945_binding]
  rfl

theorem savedLocal19945_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨482, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨482, by decide⟩)) := by
  rw [localFormula19945_binding]
  exact RupComposition.SavedStep19945Direct.saved_local_unsat

/-- Original action19946: learned ordinal483, full trace position966. -/
theorem traceLocation19946_binding :
    SavedTraceAccess.learnedLocation ⟨483, by decide⟩ = (⟨966, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19946_binding :
    traceBlock003[198]? = some (.addRup 19946 #[-10404, 11690] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13317]) := by
  rfl

theorem learnedAction19946_binding :
    SavedTraceAccess.learnedAction ⟨483, by decide⟩ = .addRup 19946 #[-10404, 11690] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13317] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19946_binding]
  change (traceBlock003[198]?).getD (.del #[]) = _
  rw [traceAction19946_binding] <;> rfl

theorem learnedHints19946_binding :
    SavedTraceAccess.learnedHints ⟨483, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13317] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19946_binding] <;> rfl

theorem learnedClause19946_binding :
    SavedTraceAccess.learnedClause ⟨483, by decide⟩ = RupComposition.SavedStep19946Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19946_binding] <;> rfl

theorem mappedHints19946_binding :
    (SavedTraceAssembly.savedHintIndices ⟨483, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19946Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨483, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13316] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19946_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨483, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13316] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19946Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13316, by decide⟩, SavedInitialBindings19912_19975.hint13317_binding] <;> rfl

theorem localFormula19946_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨483, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨483, by decide⟩)) = RupComposition.SavedStep19946Direct.localFormula := by
  rw [mappedHints19946_binding, learnedClause19946_binding]
  rfl

theorem savedLocal19946_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨483, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨483, by decide⟩)) := by
  rw [localFormula19946_binding]
  exact RupComposition.SavedStep19946Direct.saved_local_unsat

/-- Original action19947: learned ordinal484, full trace position968. -/
theorem traceLocation19947_binding :
    SavedTraceAccess.learnedLocation ⟨484, by decide⟩ = (⟨968, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19947_binding :
    traceBlock003[200]? = some (.addRup 19947 #[-10405, 11691] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13318]) := by
  rfl

theorem learnedAction19947_binding :
    SavedTraceAccess.learnedAction ⟨484, by decide⟩ = .addRup 19947 #[-10405, 11691] #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13318] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19947_binding]
  change (traceBlock003[200]?).getD (.del #[]) = _
  rw [traceAction19947_binding] <;> rfl

theorem learnedHints19947_binding :
    SavedTraceAccess.learnedHints ⟨484, by decide⟩ = #[9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13318] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19947_binding] <;> rfl

theorem learnedClause19947_binding :
    SavedTraceAccess.learnedClause ⟨484, by decide⟩ = RupComposition.SavedStep19947Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19947_binding] <;> rfl

theorem mappedHints19947_binding :
    (SavedTraceAssembly.savedHintIndices ⟨484, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19947Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨484, by decide⟩ = [9578, 9579, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 71, 13317] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19947_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨484, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9578, SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 400, SavedTraceAssembly.savedClause 401, SavedTraceAssembly.savedClause 402, SavedTraceAssembly.savedClause 403, SavedTraceAssembly.savedClause 404, SavedTraceAssembly.savedClause 405, SavedTraceAssembly.savedClause 406, SavedTraceAssembly.savedClause 407, SavedTraceAssembly.savedClause 408, SavedTraceAssembly.savedClause 409, SavedTraceAssembly.savedClause 410, SavedTraceAssembly.savedClause 411, SavedTraceAssembly.savedClause 412, SavedTraceAssembly.savedClause 413, SavedTraceAssembly.savedClause 414, SavedTraceAssembly.savedClause 415, SavedTraceAssembly.savedClause 416, SavedTraceAssembly.savedClause 417, SavedTraceAssembly.savedClause 418, SavedTraceAssembly.savedClause 419, SavedTraceAssembly.savedClause 420, SavedTraceAssembly.savedClause 421, SavedTraceAssembly.savedClause 422, SavedTraceAssembly.savedClause 423, SavedTraceAssembly.savedClause 424, SavedTraceAssembly.savedClause 425, SavedTraceAssembly.savedClause 426, SavedTraceAssembly.savedClause 427, SavedTraceAssembly.savedClause 428, SavedTraceAssembly.savedClause 429, SavedTraceAssembly.savedClause 430, SavedTraceAssembly.savedClause 431, SavedTraceAssembly.savedClause 432, SavedTraceAssembly.savedClause 433, SavedTraceAssembly.savedClause 434, SavedTraceAssembly.savedClause 435, SavedTraceAssembly.savedClause 436, SavedTraceAssembly.savedClause 437, SavedTraceAssembly.savedClause 438, SavedTraceAssembly.savedClause 439, SavedTraceAssembly.savedClause 440, SavedTraceAssembly.savedClause 441, SavedTraceAssembly.savedClause 71, SavedTraceAssembly.savedClause 13317] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19947Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9578, by decide⟩, SavedInitialBindings19912_19975.hint9579_binding, SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨400, by decide⟩, SavedInitialBindings19912_19975.hint401_binding, SavedTraceAssembly.savedClause_initial ⟨401, by decide⟩, SavedInitialBindings19912_19975.hint402_binding, SavedTraceAssembly.savedClause_initial ⟨402, by decide⟩, SavedInitialBindings19912_19975.hint403_binding, SavedTraceAssembly.savedClause_initial ⟨403, by decide⟩, SavedInitialBindings19912_19975.hint404_binding, SavedTraceAssembly.savedClause_initial ⟨404, by decide⟩, SavedInitialBindings19912_19975.hint405_binding, SavedTraceAssembly.savedClause_initial ⟨405, by decide⟩, SavedInitialBindings19912_19975.hint406_binding, SavedTraceAssembly.savedClause_initial ⟨406, by decide⟩, SavedInitialBindings19912_19975.hint407_binding, SavedTraceAssembly.savedClause_initial ⟨407, by decide⟩, SavedInitialBindings19912_19975.hint408_binding, SavedTraceAssembly.savedClause_initial ⟨408, by decide⟩, SavedInitialBindings19912_19975.hint409_binding, SavedTraceAssembly.savedClause_initial ⟨409, by decide⟩, SavedInitialBindings19912_19975.hint410_binding, SavedTraceAssembly.savedClause_initial ⟨410, by decide⟩, SavedInitialBindings19912_19975.hint411_binding, SavedTraceAssembly.savedClause_initial ⟨411, by decide⟩, SavedInitialBindings19912_19975.hint412_binding, SavedTraceAssembly.savedClause_initial ⟨412, by decide⟩, SavedInitialBindings19912_19975.hint413_binding, SavedTraceAssembly.savedClause_initial ⟨413, by decide⟩, SavedInitialBindings19912_19975.hint414_binding, SavedTraceAssembly.savedClause_initial ⟨414, by decide⟩, SavedInitialBindings19912_19975.hint415_binding, SavedTraceAssembly.savedClause_initial ⟨415, by decide⟩, SavedInitialBindings19912_19975.hint416_binding, SavedTraceAssembly.savedClause_initial ⟨416, by decide⟩, SavedInitialBindings19912_19975.hint417_binding, SavedTraceAssembly.savedClause_initial ⟨417, by decide⟩, SavedInitialBindings19912_19975.hint418_binding, SavedTraceAssembly.savedClause_initial ⟨418, by decide⟩, SavedInitialBindings19912_19975.hint419_binding, SavedTraceAssembly.savedClause_initial ⟨419, by decide⟩, SavedInitialBindings19912_19975.hint420_binding, SavedTraceAssembly.savedClause_initial ⟨420, by decide⟩, SavedInitialBindings19912_19975.hint421_binding, SavedTraceAssembly.savedClause_initial ⟨421, by decide⟩, SavedInitialBindings19912_19975.hint422_binding, SavedTraceAssembly.savedClause_initial ⟨422, by decide⟩, SavedInitialBindings19912_19975.hint423_binding, SavedTraceAssembly.savedClause_initial ⟨423, by decide⟩, SavedInitialBindings19912_19975.hint424_binding, SavedTraceAssembly.savedClause_initial ⟨424, by decide⟩, SavedInitialBindings19912_19975.hint425_binding, SavedTraceAssembly.savedClause_initial ⟨425, by decide⟩, SavedInitialBindings19912_19975.hint426_binding, SavedTraceAssembly.savedClause_initial ⟨426, by decide⟩, SavedInitialBindings19912_19975.hint427_binding, SavedTraceAssembly.savedClause_initial ⟨427, by decide⟩, SavedInitialBindings19912_19975.hint428_binding, SavedTraceAssembly.savedClause_initial ⟨428, by decide⟩, SavedInitialBindings19912_19975.hint429_binding, SavedTraceAssembly.savedClause_initial ⟨429, by decide⟩, SavedInitialBindings19912_19975.hint430_binding, SavedTraceAssembly.savedClause_initial ⟨430, by decide⟩, SavedInitialBindings19912_19975.hint431_binding, SavedTraceAssembly.savedClause_initial ⟨431, by decide⟩, SavedInitialBindings19912_19975.hint432_binding, SavedTraceAssembly.savedClause_initial ⟨432, by decide⟩, SavedInitialBindings19912_19975.hint433_binding, SavedTraceAssembly.savedClause_initial ⟨433, by decide⟩, SavedInitialBindings19912_19975.hint434_binding, SavedTraceAssembly.savedClause_initial ⟨434, by decide⟩, SavedInitialBindings19912_19975.hint435_binding, SavedTraceAssembly.savedClause_initial ⟨435, by decide⟩, SavedInitialBindings19912_19975.hint436_binding, SavedTraceAssembly.savedClause_initial ⟨436, by decide⟩, SavedInitialBindings19912_19975.hint437_binding, SavedTraceAssembly.savedClause_initial ⟨437, by decide⟩, SavedInitialBindings19912_19975.hint438_binding, SavedTraceAssembly.savedClause_initial ⟨438, by decide⟩, SavedInitialBindings19912_19975.hint439_binding, SavedTraceAssembly.savedClause_initial ⟨439, by decide⟩, SavedInitialBindings19912_19975.hint440_binding, SavedTraceAssembly.savedClause_initial ⟨440, by decide⟩, SavedInitialBindings19912_19975.hint441_binding, SavedTraceAssembly.savedClause_initial ⟨441, by decide⟩, SavedInitialBindings19912_19975.hint442_binding, SavedTraceAssembly.savedClause_initial ⟨71, by decide⟩, SavedInitialBindings19912_19975.hint72_binding, SavedTraceAssembly.savedClause_initial ⟨13317, by decide⟩, SavedInitialBindings19912_19975.hint13318_binding] <;> rfl

theorem localFormula19947_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨484, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨484, by decide⟩)) = RupComposition.SavedStep19947Direct.localFormula := by
  rw [mappedHints19947_binding, learnedClause19947_binding]
  rfl

theorem savedLocal19947_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨484, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨484, by decide⟩)) := by
  rw [localFormula19947_binding]
  exact RupComposition.SavedStep19947Direct.saved_local_unsat

/-- Original action19948: learned ordinal485, full trace position970. -/
theorem traceLocation19948_binding :
    SavedTraceAccess.learnedLocation ⟨485, by decide⟩ = (⟨970, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19948_binding :
    traceBlock003[202]? = some (.addRup 19948 #[-2636, 11682] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13322]) := by
  rfl

theorem learnedAction19948_binding :
    SavedTraceAccess.learnedAction ⟨485, by decide⟩ = .addRup 19948 #[-2636, 11682] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13322] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19948_binding]
  change (traceBlock003[202]?).getD (.del #[]) = _
  rw [traceAction19948_binding] <;> rfl

theorem learnedHints19948_binding :
    SavedTraceAccess.learnedHints ⟨485, by decide⟩ = #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13322] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19948_binding] <;> rfl

theorem learnedClause19948_binding :
    SavedTraceAccess.learnedClause ⟨485, by decide⟩ = RupComposition.SavedStep19948Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19948_binding] <;> rfl

theorem mappedHints19948_binding :
    (SavedTraceAssembly.savedHintIndices ⟨485, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19948Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨485, by decide⟩ = [271, 9584, 9586, 10605, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 18, 13, 10632, 10633, 13321] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19948_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨485, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9584, SavedTraceAssembly.savedClause 9586, SavedTraceAssembly.savedClause 10605, SavedTraceAssembly.savedClause 2162, SavedTraceAssembly.savedClause 2163, SavedTraceAssembly.savedClause 2164, SavedTraceAssembly.savedClause 2165, SavedTraceAssembly.savedClause 2166, SavedTraceAssembly.savedClause 2167, SavedTraceAssembly.savedClause 2168, SavedTraceAssembly.savedClause 2169, SavedTraceAssembly.savedClause 2170, SavedTraceAssembly.savedClause 2171, SavedTraceAssembly.savedClause 2172, SavedTraceAssembly.savedClause 2173, SavedTraceAssembly.savedClause 2174, SavedTraceAssembly.savedClause 2175, SavedTraceAssembly.savedClause 2176, SavedTraceAssembly.savedClause 2177, SavedTraceAssembly.savedClause 2178, SavedTraceAssembly.savedClause 2179, SavedTraceAssembly.savedClause 2180, SavedTraceAssembly.savedClause 2181, SavedTraceAssembly.savedClause 2182, SavedTraceAssembly.savedClause 1557, SavedTraceAssembly.savedClause 1558, SavedTraceAssembly.savedClause 1559, SavedTraceAssembly.savedClause 1560, SavedTraceAssembly.savedClause 1561, SavedTraceAssembly.savedClause 1562, SavedTraceAssembly.savedClause 1563, SavedTraceAssembly.savedClause 1564, SavedTraceAssembly.savedClause 1565, SavedTraceAssembly.savedClause 1566, SavedTraceAssembly.savedClause 1567, SavedTraceAssembly.savedClause 1568, SavedTraceAssembly.savedClause 1569, SavedTraceAssembly.savedClause 1570, SavedTraceAssembly.savedClause 1571, SavedTraceAssembly.savedClause 1572, SavedTraceAssembly.savedClause 1573, SavedTraceAssembly.savedClause 1574, SavedTraceAssembly.savedClause 1575, SavedTraceAssembly.savedClause 1576, SavedTraceAssembly.savedClause 1577, SavedTraceAssembly.savedClause 2183, SavedTraceAssembly.savedClause 2184, SavedTraceAssembly.savedClause 2185, SavedTraceAssembly.savedClause 2186, SavedTraceAssembly.savedClause 2187, SavedTraceAssembly.savedClause 2188, SavedTraceAssembly.savedClause 2189, SavedTraceAssembly.savedClause 2190, SavedTraceAssembly.savedClause 2191, SavedTraceAssembly.savedClause 2192, SavedTraceAssembly.savedClause 2193, SavedTraceAssembly.savedClause 2194, SavedTraceAssembly.savedClause 2195, SavedTraceAssembly.savedClause 2196, SavedTraceAssembly.savedClause 2197, SavedTraceAssembly.savedClause 2198, SavedTraceAssembly.savedClause 2199, SavedTraceAssembly.savedClause 2200, SavedTraceAssembly.savedClause 2201, SavedTraceAssembly.savedClause 2202, SavedTraceAssembly.savedClause 2203, SavedTraceAssembly.savedClause 1578, SavedTraceAssembly.savedClause 1579, SavedTraceAssembly.savedClause 1580, SavedTraceAssembly.savedClause 1581, SavedTraceAssembly.savedClause 1582, SavedTraceAssembly.savedClause 1583, SavedTraceAssembly.savedClause 1584, SavedTraceAssembly.savedClause 1585, SavedTraceAssembly.savedClause 1586, SavedTraceAssembly.savedClause 1587, SavedTraceAssembly.savedClause 1588, SavedTraceAssembly.savedClause 1589, SavedTraceAssembly.savedClause 1590, SavedTraceAssembly.savedClause 1591, SavedTraceAssembly.savedClause 1592, SavedTraceAssembly.savedClause 1593, SavedTraceAssembly.savedClause 1594, SavedTraceAssembly.savedClause 1595, SavedTraceAssembly.savedClause 1596, SavedTraceAssembly.savedClause 1597, SavedTraceAssembly.savedClause 1598, SavedTraceAssembly.savedClause 18, SavedTraceAssembly.savedClause 13, SavedTraceAssembly.savedClause 10632, SavedTraceAssembly.savedClause 10633, SavedTraceAssembly.savedClause 13321] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19948Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9584, by decide⟩, SavedInitialBindings19912_19975.hint9585_binding, SavedTraceAssembly.savedClause_initial ⟨9586, by decide⟩, SavedInitialBindings19912_19975.hint9587_binding, SavedTraceAssembly.savedClause_initial ⟨10605, by decide⟩, SavedInitialBindings19912_19975.hint10606_binding, SavedTraceAssembly.savedClause_initial ⟨2162, by decide⟩, SavedInitialBindings19912_19975.hint2163_binding, SavedTraceAssembly.savedClause_initial ⟨2163, by decide⟩, SavedInitialBindings19912_19975.hint2164_binding, SavedTraceAssembly.savedClause_initial ⟨2164, by decide⟩, SavedInitialBindings19912_19975.hint2165_binding, SavedTraceAssembly.savedClause_initial ⟨2165, by decide⟩, SavedInitialBindings19912_19975.hint2166_binding, SavedTraceAssembly.savedClause_initial ⟨2166, by decide⟩, SavedInitialBindings19912_19975.hint2167_binding, SavedTraceAssembly.savedClause_initial ⟨2167, by decide⟩, SavedInitialBindings19912_19975.hint2168_binding, SavedTraceAssembly.savedClause_initial ⟨2168, by decide⟩, SavedInitialBindings19912_19975.hint2169_binding, SavedTraceAssembly.savedClause_initial ⟨2169, by decide⟩, SavedInitialBindings19912_19975.hint2170_binding, SavedTraceAssembly.savedClause_initial ⟨2170, by decide⟩, SavedInitialBindings19912_19975.hint2171_binding, SavedTraceAssembly.savedClause_initial ⟨2171, by decide⟩, SavedInitialBindings19912_19975.hint2172_binding, SavedTraceAssembly.savedClause_initial ⟨2172, by decide⟩, SavedInitialBindings19912_19975.hint2173_binding, SavedTraceAssembly.savedClause_initial ⟨2173, by decide⟩, SavedInitialBindings19912_19975.hint2174_binding, SavedTraceAssembly.savedClause_initial ⟨2174, by decide⟩, SavedInitialBindings19912_19975.hint2175_binding, SavedTraceAssembly.savedClause_initial ⟨2175, by decide⟩, SavedInitialBindings19912_19975.hint2176_binding, SavedTraceAssembly.savedClause_initial ⟨2176, by decide⟩, SavedInitialBindings19912_19975.hint2177_binding, SavedTraceAssembly.savedClause_initial ⟨2177, by decide⟩, SavedInitialBindings19912_19975.hint2178_binding, SavedTraceAssembly.savedClause_initial ⟨2178, by decide⟩, SavedInitialBindings19912_19975.hint2179_binding, SavedTraceAssembly.savedClause_initial ⟨2179, by decide⟩, SavedInitialBindings19912_19975.hint2180_binding, SavedTraceAssembly.savedClause_initial ⟨2180, by decide⟩, SavedInitialBindings19912_19975.hint2181_binding, SavedTraceAssembly.savedClause_initial ⟨2181, by decide⟩, SavedInitialBindings19912_19975.hint2182_binding, SavedTraceAssembly.savedClause_initial ⟨2182, by decide⟩, SavedInitialBindings19912_19975.hint2183_binding, SavedTraceAssembly.savedClause_initial ⟨1557, by decide⟩, SavedInitialBindings19912_19975.hint1558_binding, SavedTraceAssembly.savedClause_initial ⟨1558, by decide⟩, SavedInitialBindings19912_19975.hint1559_binding, SavedTraceAssembly.savedClause_initial ⟨1559, by decide⟩, SavedInitialBindings19912_19975.hint1560_binding, SavedTraceAssembly.savedClause_initial ⟨1560, by decide⟩, SavedInitialBindings19912_19975.hint1561_binding, SavedTraceAssembly.savedClause_initial ⟨1561, by decide⟩, SavedInitialBindings19912_19975.hint1562_binding, SavedTraceAssembly.savedClause_initial ⟨1562, by decide⟩, SavedInitialBindings19912_19975.hint1563_binding, SavedTraceAssembly.savedClause_initial ⟨1563, by decide⟩, SavedInitialBindings19912_19975.hint1564_binding, SavedTraceAssembly.savedClause_initial ⟨1564, by decide⟩, SavedInitialBindings19912_19975.hint1565_binding, SavedTraceAssembly.savedClause_initial ⟨1565, by decide⟩, SavedInitialBindings19912_19975.hint1566_binding, SavedTraceAssembly.savedClause_initial ⟨1566, by decide⟩, SavedInitialBindings19912_19975.hint1567_binding, SavedTraceAssembly.savedClause_initial ⟨1567, by decide⟩, SavedInitialBindings19912_19975.hint1568_binding, SavedTraceAssembly.savedClause_initial ⟨1568, by decide⟩, SavedInitialBindings19912_19975.hint1569_binding, SavedTraceAssembly.savedClause_initial ⟨1569, by decide⟩, SavedInitialBindings19912_19975.hint1570_binding, SavedTraceAssembly.savedClause_initial ⟨1570, by decide⟩, SavedInitialBindings19912_19975.hint1571_binding, SavedTraceAssembly.savedClause_initial ⟨1571, by decide⟩, SavedInitialBindings19912_19975.hint1572_binding, SavedTraceAssembly.savedClause_initial ⟨1572, by decide⟩, SavedInitialBindings19912_19975.hint1573_binding, SavedTraceAssembly.savedClause_initial ⟨1573, by decide⟩, SavedInitialBindings19912_19975.hint1574_binding, SavedTraceAssembly.savedClause_initial ⟨1574, by decide⟩, SavedInitialBindings19912_19975.hint1575_binding, SavedTraceAssembly.savedClause_initial ⟨1575, by decide⟩, SavedInitialBindings19912_19975.hint1576_binding, SavedTraceAssembly.savedClause_initial ⟨1576, by decide⟩, SavedInitialBindings19912_19975.hint1577_binding, SavedTraceAssembly.savedClause_initial ⟨1577, by decide⟩, SavedInitialBindings19912_19975.hint1578_binding, SavedTraceAssembly.savedClause_initial ⟨2183, by decide⟩, SavedInitialBindings19912_19975.hint2184_binding, SavedTraceAssembly.savedClause_initial ⟨2184, by decide⟩, SavedInitialBindings19912_19975.hint2185_binding, SavedTraceAssembly.savedClause_initial ⟨2185, by decide⟩, SavedInitialBindings19912_19975.hint2186_binding, SavedTraceAssembly.savedClause_initial ⟨2186, by decide⟩, SavedInitialBindings19912_19975.hint2187_binding, SavedTraceAssembly.savedClause_initial ⟨2187, by decide⟩, SavedInitialBindings19912_19975.hint2188_binding, SavedTraceAssembly.savedClause_initial ⟨2188, by decide⟩, SavedInitialBindings19912_19975.hint2189_binding, SavedTraceAssembly.savedClause_initial ⟨2189, by decide⟩, SavedInitialBindings19912_19975.hint2190_binding, SavedTraceAssembly.savedClause_initial ⟨2190, by decide⟩, SavedInitialBindings19912_19975.hint2191_binding, SavedTraceAssembly.savedClause_initial ⟨2191, by decide⟩, SavedInitialBindings19912_19975.hint2192_binding, SavedTraceAssembly.savedClause_initial ⟨2192, by decide⟩, SavedInitialBindings19912_19975.hint2193_binding, SavedTraceAssembly.savedClause_initial ⟨2193, by decide⟩, SavedInitialBindings19912_19975.hint2194_binding, SavedTraceAssembly.savedClause_initial ⟨2194, by decide⟩, SavedInitialBindings19912_19975.hint2195_binding, SavedTraceAssembly.savedClause_initial ⟨2195, by decide⟩, SavedInitialBindings19912_19975.hint2196_binding, SavedTraceAssembly.savedClause_initial ⟨2196, by decide⟩, SavedInitialBindings19912_19975.hint2197_binding, SavedTraceAssembly.savedClause_initial ⟨2197, by decide⟩, SavedInitialBindings19912_19975.hint2198_binding, SavedTraceAssembly.savedClause_initial ⟨2198, by decide⟩, SavedInitialBindings19912_19975.hint2199_binding, SavedTraceAssembly.savedClause_initial ⟨2199, by decide⟩, SavedInitialBindings19912_19975.hint2200_binding, SavedTraceAssembly.savedClause_initial ⟨2200, by decide⟩, SavedInitialBindings19912_19975.hint2201_binding, SavedTraceAssembly.savedClause_initial ⟨2201, by decide⟩, SavedInitialBindings19912_19975.hint2202_binding, SavedTraceAssembly.savedClause_initial ⟨2202, by decide⟩, SavedInitialBindings19912_19975.hint2203_binding, SavedTraceAssembly.savedClause_initial ⟨2203, by decide⟩, SavedInitialBindings19912_19975.hint2204_binding, SavedTraceAssembly.savedClause_initial ⟨1578, by decide⟩, SavedInitialBindings19912_19975.hint1579_binding, SavedTraceAssembly.savedClause_initial ⟨1579, by decide⟩, SavedInitialBindings19912_19975.hint1580_binding, SavedTraceAssembly.savedClause_initial ⟨1580, by decide⟩, SavedInitialBindings19912_19975.hint1581_binding, SavedTraceAssembly.savedClause_initial ⟨1581, by decide⟩, SavedInitialBindings19912_19975.hint1582_binding, SavedTraceAssembly.savedClause_initial ⟨1582, by decide⟩, SavedInitialBindings19912_19975.hint1583_binding, SavedTraceAssembly.savedClause_initial ⟨1583, by decide⟩, SavedInitialBindings19912_19975.hint1584_binding, SavedTraceAssembly.savedClause_initial ⟨1584, by decide⟩, SavedInitialBindings19912_19975.hint1585_binding, SavedTraceAssembly.savedClause_initial ⟨1585, by decide⟩, SavedInitialBindings19912_19975.hint1586_binding, SavedTraceAssembly.savedClause_initial ⟨1586, by decide⟩, SavedInitialBindings19912_19975.hint1587_binding, SavedTraceAssembly.savedClause_initial ⟨1587, by decide⟩, SavedInitialBindings19912_19975.hint1588_binding, SavedTraceAssembly.savedClause_initial ⟨1588, by decide⟩, SavedInitialBindings19912_19975.hint1589_binding, SavedTraceAssembly.savedClause_initial ⟨1589, by decide⟩, SavedInitialBindings19912_19975.hint1590_binding, SavedTraceAssembly.savedClause_initial ⟨1590, by decide⟩, SavedInitialBindings19912_19975.hint1591_binding, SavedTraceAssembly.savedClause_initial ⟨1591, by decide⟩, SavedInitialBindings19912_19975.hint1592_binding, SavedTraceAssembly.savedClause_initial ⟨1592, by decide⟩, SavedInitialBindings19912_19975.hint1593_binding, SavedTraceAssembly.savedClause_initial ⟨1593, by decide⟩, SavedInitialBindings19912_19975.hint1594_binding, SavedTraceAssembly.savedClause_initial ⟨1594, by decide⟩, SavedInitialBindings19912_19975.hint1595_binding, SavedTraceAssembly.savedClause_initial ⟨1595, by decide⟩, SavedInitialBindings19912_19975.hint1596_binding, SavedTraceAssembly.savedClause_initial ⟨1596, by decide⟩, SavedInitialBindings19912_19975.hint1597_binding, SavedTraceAssembly.savedClause_initial ⟨1597, by decide⟩, SavedInitialBindings19912_19975.hint1598_binding, SavedTraceAssembly.savedClause_initial ⟨1598, by decide⟩, SavedInitialBindings19912_19975.hint1599_binding, SavedTraceAssembly.savedClause_initial ⟨18, by decide⟩, SavedInitialBindings19912_19975.hint19_binding, SavedTraceAssembly.savedClause_initial ⟨13, by decide⟩, SavedInitialBindings19912_19975.hint14_binding, SavedTraceAssembly.savedClause_initial ⟨10632, by decide⟩, SavedInitialBindings19912_19975.hint10633_binding, SavedTraceAssembly.savedClause_initial ⟨10633, by decide⟩, SavedInitialBindings19912_19975.hint10634_binding, SavedTraceAssembly.savedClause_initial ⟨13321, by decide⟩, SavedInitialBindings19912_19975.hint13322_binding] <;> rfl

theorem localFormula19948_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨485, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨485, by decide⟩)) = RupComposition.SavedStep19948Direct.localFormula := by
  rw [mappedHints19948_binding, learnedClause19948_binding]
  rfl

theorem savedLocal19948_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨485, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨485, by decide⟩)) := by
  rw [localFormula19948_binding]
  exact RupComposition.SavedStep19948Direct.saved_local_unsat

/-- Original action19949: learned ordinal486, full trace position972. -/
theorem traceLocation19949_binding :
    SavedTraceAccess.learnedLocation ⟨486, by decide⟩ = (⟨972, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19949_binding :
    traceBlock003[204]? = some (.addRup 19949 #[-11673, 11502] #[9577, 9578, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 36, 13344]) := by
  rfl

theorem learnedAction19949_binding :
    SavedTraceAccess.learnedAction ⟨486, by decide⟩ = .addRup 19949 #[-11673, 11502] #[9577, 9578, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 36, 13344] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19949_binding]
  change (traceBlock003[204]?).getD (.del #[]) = _
  rw [traceAction19949_binding] <;> rfl

theorem learnedHints19949_binding :
    SavedTraceAccess.learnedHints ⟨486, by decide⟩ = #[9577, 9578, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 36, 13344] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19949_binding] <;> rfl

theorem learnedClause19949_binding :
    SavedTraceAccess.learnedClause ⟨486, by decide⟩ = RupComposition.SavedStep19949Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19949_binding] <;> rfl

theorem mappedHints19949_binding :
    (SavedTraceAssembly.savedHintIndices ⟨486, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19949Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨486, by decide⟩ = [9576, 9577, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 35, 13343] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19949_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨486, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9576, SavedTraceAssembly.savedClause 9577, SavedTraceAssembly.savedClause 1112, SavedTraceAssembly.savedClause 1113, SavedTraceAssembly.savedClause 1114, SavedTraceAssembly.savedClause 1115, SavedTraceAssembly.savedClause 1116, SavedTraceAssembly.savedClause 1117, SavedTraceAssembly.savedClause 1118, SavedTraceAssembly.savedClause 1119, SavedTraceAssembly.savedClause 1120, SavedTraceAssembly.savedClause 1121, SavedTraceAssembly.savedClause 1122, SavedTraceAssembly.savedClause 1123, SavedTraceAssembly.savedClause 1124, SavedTraceAssembly.savedClause 1125, SavedTraceAssembly.savedClause 1126, SavedTraceAssembly.savedClause 1127, SavedTraceAssembly.savedClause 1128, SavedTraceAssembly.savedClause 1129, SavedTraceAssembly.savedClause 1130, SavedTraceAssembly.savedClause 1131, SavedTraceAssembly.savedClause 1132, SavedTraceAssembly.savedClause 1133, SavedTraceAssembly.savedClause 1134, SavedTraceAssembly.savedClause 1135, SavedTraceAssembly.savedClause 1136, SavedTraceAssembly.savedClause 1137, SavedTraceAssembly.savedClause 1138, SavedTraceAssembly.savedClause 1139, SavedTraceAssembly.savedClause 1140, SavedTraceAssembly.savedClause 1141, SavedTraceAssembly.savedClause 1142, SavedTraceAssembly.savedClause 1143, SavedTraceAssembly.savedClause 1144, SavedTraceAssembly.savedClause 1145, SavedTraceAssembly.savedClause 1146, SavedTraceAssembly.savedClause 1147, SavedTraceAssembly.savedClause 1148, SavedTraceAssembly.savedClause 1149, SavedTraceAssembly.savedClause 1150, SavedTraceAssembly.savedClause 1151, SavedTraceAssembly.savedClause 1152, SavedTraceAssembly.savedClause 1153, SavedTraceAssembly.savedClause 35, SavedTraceAssembly.savedClause 13343] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19949Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9576, by decide⟩, SavedInitialBindings19912_19975.hint9577_binding, SavedTraceAssembly.savedClause_initial ⟨9577, by decide⟩, SavedInitialBindings19912_19975.hint9578_binding, SavedTraceAssembly.savedClause_initial ⟨1112, by decide⟩, SavedInitialBindings19912_19975.hint1113_binding, SavedTraceAssembly.savedClause_initial ⟨1113, by decide⟩, SavedInitialBindings19912_19975.hint1114_binding, SavedTraceAssembly.savedClause_initial ⟨1114, by decide⟩, SavedInitialBindings19912_19975.hint1115_binding, SavedTraceAssembly.savedClause_initial ⟨1115, by decide⟩, SavedInitialBindings19912_19975.hint1116_binding, SavedTraceAssembly.savedClause_initial ⟨1116, by decide⟩, SavedInitialBindings19912_19975.hint1117_binding, SavedTraceAssembly.savedClause_initial ⟨1117, by decide⟩, SavedInitialBindings19912_19975.hint1118_binding, SavedTraceAssembly.savedClause_initial ⟨1118, by decide⟩, SavedInitialBindings19912_19975.hint1119_binding, SavedTraceAssembly.savedClause_initial ⟨1119, by decide⟩, SavedInitialBindings19912_19975.hint1120_binding, SavedTraceAssembly.savedClause_initial ⟨1120, by decide⟩, SavedInitialBindings19912_19975.hint1121_binding, SavedTraceAssembly.savedClause_initial ⟨1121, by decide⟩, SavedInitialBindings19912_19975.hint1122_binding, SavedTraceAssembly.savedClause_initial ⟨1122, by decide⟩, SavedInitialBindings19912_19975.hint1123_binding, SavedTraceAssembly.savedClause_initial ⟨1123, by decide⟩, SavedInitialBindings19912_19975.hint1124_binding, SavedTraceAssembly.savedClause_initial ⟨1124, by decide⟩, SavedInitialBindings19912_19975.hint1125_binding, SavedTraceAssembly.savedClause_initial ⟨1125, by decide⟩, SavedInitialBindings19912_19975.hint1126_binding, SavedTraceAssembly.savedClause_initial ⟨1126, by decide⟩, SavedInitialBindings19912_19975.hint1127_binding, SavedTraceAssembly.savedClause_initial ⟨1127, by decide⟩, SavedInitialBindings19912_19975.hint1128_binding, SavedTraceAssembly.savedClause_initial ⟨1128, by decide⟩, SavedInitialBindings19912_19975.hint1129_binding, SavedTraceAssembly.savedClause_initial ⟨1129, by decide⟩, SavedInitialBindings19912_19975.hint1130_binding, SavedTraceAssembly.savedClause_initial ⟨1130, by decide⟩, SavedInitialBindings19912_19975.hint1131_binding, SavedTraceAssembly.savedClause_initial ⟨1131, by decide⟩, SavedInitialBindings19912_19975.hint1132_binding, SavedTraceAssembly.savedClause_initial ⟨1132, by decide⟩, SavedInitialBindings19912_19975.hint1133_binding, SavedTraceAssembly.savedClause_initial ⟨1133, by decide⟩, SavedInitialBindings19912_19975.hint1134_binding, SavedTraceAssembly.savedClause_initial ⟨1134, by decide⟩, SavedInitialBindings19912_19975.hint1135_binding, SavedTraceAssembly.savedClause_initial ⟨1135, by decide⟩, SavedInitialBindings19912_19975.hint1136_binding, SavedTraceAssembly.savedClause_initial ⟨1136, by decide⟩, SavedInitialBindings19912_19975.hint1137_binding, SavedTraceAssembly.savedClause_initial ⟨1137, by decide⟩, SavedInitialBindings19912_19975.hint1138_binding, SavedTraceAssembly.savedClause_initial ⟨1138, by decide⟩, SavedInitialBindings19912_19975.hint1139_binding, SavedTraceAssembly.savedClause_initial ⟨1139, by decide⟩, SavedInitialBindings19912_19975.hint1140_binding, SavedTraceAssembly.savedClause_initial ⟨1140, by decide⟩, SavedInitialBindings19912_19975.hint1141_binding, SavedTraceAssembly.savedClause_initial ⟨1141, by decide⟩, SavedInitialBindings19912_19975.hint1142_binding, SavedTraceAssembly.savedClause_initial ⟨1142, by decide⟩, SavedInitialBindings19912_19975.hint1143_binding, SavedTraceAssembly.savedClause_initial ⟨1143, by decide⟩, SavedInitialBindings19912_19975.hint1144_binding, SavedTraceAssembly.savedClause_initial ⟨1144, by decide⟩, SavedInitialBindings19912_19975.hint1145_binding, SavedTraceAssembly.savedClause_initial ⟨1145, by decide⟩, SavedInitialBindings19912_19975.hint1146_binding, SavedTraceAssembly.savedClause_initial ⟨1146, by decide⟩, SavedInitialBindings19912_19975.hint1147_binding, SavedTraceAssembly.savedClause_initial ⟨1147, by decide⟩, SavedInitialBindings19912_19975.hint1148_binding, SavedTraceAssembly.savedClause_initial ⟨1148, by decide⟩, SavedInitialBindings19912_19975.hint1149_binding, SavedTraceAssembly.savedClause_initial ⟨1149, by decide⟩, SavedInitialBindings19912_19975.hint1150_binding, SavedTraceAssembly.savedClause_initial ⟨1150, by decide⟩, SavedInitialBindings19912_19975.hint1151_binding, SavedTraceAssembly.savedClause_initial ⟨1151, by decide⟩, SavedInitialBindings19912_19975.hint1152_binding, SavedTraceAssembly.savedClause_initial ⟨1152, by decide⟩, SavedInitialBindings19912_19975.hint1153_binding, SavedTraceAssembly.savedClause_initial ⟨1153, by decide⟩, SavedInitialBindings19912_19975.hint1154_binding, SavedTraceAssembly.savedClause_initial ⟨35, by decide⟩, SavedInitialBindings19912_19975.hint36_binding, SavedTraceAssembly.savedClause_initial ⟨13343, by decide⟩, SavedInitialBindings19912_19975.hint13344_binding] <;> rfl

theorem localFormula19949_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨486, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨486, by decide⟩)) = RupComposition.SavedStep19949Direct.localFormula := by
  rw [mappedHints19949_binding, learnedClause19949_binding]
  rfl

theorem savedLocal19949_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨486, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨486, by decide⟩)) := by
  rw [localFormula19949_binding]
  exact RupComposition.SavedStep19949Direct.saved_local_unsat

/-- Original action19950: learned ordinal487, full trace position974. -/
theorem traceLocation19950_binding :
    SavedTraceAccess.learnedLocation ⟨487, by decide⟩ = (⟨974, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19950_binding :
    traceBlock003[206]? = some (.addRup 19950 #[-11681, 11509] #[272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13404]) := by
  rfl

theorem learnedAction19950_binding :
    SavedTraceAccess.learnedAction ⟨487, by decide⟩ = .addRup 19950 #[-11681, 11509] #[272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13404] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19950_binding]
  change (traceBlock003[206]?).getD (.del #[]) = _
  rw [traceAction19950_binding] <;> rfl

theorem learnedHints19950_binding :
    SavedTraceAccess.learnedHints ⟨487, by decide⟩ = #[272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13404] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19950_binding] <;> rfl

theorem learnedClause19950_binding :
    SavedTraceAccess.learnedClause ⟨487, by decide⟩ = RupComposition.SavedStep19950Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19950_binding] <;> rfl

theorem mappedHints19950_binding :
    (SavedTraceAssembly.savedHintIndices ⟨487, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19950Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨487, by decide⟩ = [271, 2323, 2333, 9583, 9584, 2332, 2321, 2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2320, 2308, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 115, 13403] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19950_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨487, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 2323, SavedTraceAssembly.savedClause 2333, SavedTraceAssembly.savedClause 9583, SavedTraceAssembly.savedClause 9584, SavedTraceAssembly.savedClause 2332, SavedTraceAssembly.savedClause 2321, SavedTraceAssembly.savedClause 2280, SavedTraceAssembly.savedClause 2281, SavedTraceAssembly.savedClause 2282, SavedTraceAssembly.savedClause 2283, SavedTraceAssembly.savedClause 2284, SavedTraceAssembly.savedClause 2285, SavedTraceAssembly.savedClause 2286, SavedTraceAssembly.savedClause 2287, SavedTraceAssembly.savedClause 2288, SavedTraceAssembly.savedClause 2289, SavedTraceAssembly.savedClause 2290, SavedTraceAssembly.savedClause 2291, SavedTraceAssembly.savedClause 2292, SavedTraceAssembly.savedClause 2293, SavedTraceAssembly.savedClause 2294, SavedTraceAssembly.savedClause 2295, SavedTraceAssembly.savedClause 2296, SavedTraceAssembly.savedClause 2297, SavedTraceAssembly.savedClause 2298, SavedTraceAssembly.savedClause 2299, SavedTraceAssembly.savedClause 2300, SavedTraceAssembly.savedClause 2301, SavedTraceAssembly.savedClause 2302, SavedTraceAssembly.savedClause 2303, SavedTraceAssembly.savedClause 2304, SavedTraceAssembly.savedClause 2305, SavedTraceAssembly.savedClause 2306, SavedTraceAssembly.savedClause 2307, SavedTraceAssembly.savedClause 2320, SavedTraceAssembly.savedClause 2308, SavedTraceAssembly.savedClause 2309, SavedTraceAssembly.savedClause 2310, SavedTraceAssembly.savedClause 2311, SavedTraceAssembly.savedClause 2312, SavedTraceAssembly.savedClause 2313, SavedTraceAssembly.savedClause 2314, SavedTraceAssembly.savedClause 2315, SavedTraceAssembly.savedClause 2316, SavedTraceAssembly.savedClause 2317, SavedTraceAssembly.savedClause 2318, SavedTraceAssembly.savedClause 2319, SavedTraceAssembly.savedClause 115, SavedTraceAssembly.savedClause 13403] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19950Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨2323, by decide⟩, SavedInitialBindings19912_19975.hint2324_binding, SavedTraceAssembly.savedClause_initial ⟨2333, by decide⟩, SavedInitialBindings19912_19975.hint2334_binding, SavedTraceAssembly.savedClause_initial ⟨9583, by decide⟩, SavedInitialBindings19912_19975.hint9584_binding, SavedTraceAssembly.savedClause_initial ⟨9584, by decide⟩, SavedInitialBindings19912_19975.hint9585_binding, SavedTraceAssembly.savedClause_initial ⟨2332, by decide⟩, SavedInitialBindings19912_19975.hint2333_binding, SavedTraceAssembly.savedClause_initial ⟨2321, by decide⟩, SavedInitialBindings19912_19975.hint2322_binding, SavedTraceAssembly.savedClause_initial ⟨2280, by decide⟩, SavedInitialBindings19912_19975.hint2281_binding, SavedTraceAssembly.savedClause_initial ⟨2281, by decide⟩, SavedInitialBindings19912_19975.hint2282_binding, SavedTraceAssembly.savedClause_initial ⟨2282, by decide⟩, SavedInitialBindings19912_19975.hint2283_binding, SavedTraceAssembly.savedClause_initial ⟨2283, by decide⟩, SavedInitialBindings19912_19975.hint2284_binding, SavedTraceAssembly.savedClause_initial ⟨2284, by decide⟩, SavedInitialBindings19912_19975.hint2285_binding, SavedTraceAssembly.savedClause_initial ⟨2285, by decide⟩, SavedInitialBindings19912_19975.hint2286_binding, SavedTraceAssembly.savedClause_initial ⟨2286, by decide⟩, SavedInitialBindings19912_19975.hint2287_binding, SavedTraceAssembly.savedClause_initial ⟨2287, by decide⟩, SavedInitialBindings19912_19975.hint2288_binding, SavedTraceAssembly.savedClause_initial ⟨2288, by decide⟩, SavedInitialBindings19912_19975.hint2289_binding, SavedTraceAssembly.savedClause_initial ⟨2289, by decide⟩, SavedInitialBindings19912_19975.hint2290_binding, SavedTraceAssembly.savedClause_initial ⟨2290, by decide⟩, SavedInitialBindings19912_19975.hint2291_binding, SavedTraceAssembly.savedClause_initial ⟨2291, by decide⟩, SavedInitialBindings19912_19975.hint2292_binding, SavedTraceAssembly.savedClause_initial ⟨2292, by decide⟩, SavedInitialBindings19912_19975.hint2293_binding, SavedTraceAssembly.savedClause_initial ⟨2293, by decide⟩, SavedInitialBindings19912_19975.hint2294_binding, SavedTraceAssembly.savedClause_initial ⟨2294, by decide⟩, SavedInitialBindings19912_19975.hint2295_binding, SavedTraceAssembly.savedClause_initial ⟨2295, by decide⟩, SavedInitialBindings19912_19975.hint2296_binding, SavedTraceAssembly.savedClause_initial ⟨2296, by decide⟩, SavedInitialBindings19912_19975.hint2297_binding, SavedTraceAssembly.savedClause_initial ⟨2297, by decide⟩, SavedInitialBindings19912_19975.hint2298_binding, SavedTraceAssembly.savedClause_initial ⟨2298, by decide⟩, SavedInitialBindings19912_19975.hint2299_binding, SavedTraceAssembly.savedClause_initial ⟨2299, by decide⟩, SavedInitialBindings19912_19975.hint2300_binding, SavedTraceAssembly.savedClause_initial ⟨2300, by decide⟩, SavedInitialBindings19912_19975.hint2301_binding, SavedTraceAssembly.savedClause_initial ⟨2301, by decide⟩, SavedInitialBindings19912_19975.hint2302_binding, SavedTraceAssembly.savedClause_initial ⟨2302, by decide⟩, SavedInitialBindings19912_19975.hint2303_binding, SavedTraceAssembly.savedClause_initial ⟨2303, by decide⟩, SavedInitialBindings19912_19975.hint2304_binding, SavedTraceAssembly.savedClause_initial ⟨2304, by decide⟩, SavedInitialBindings19912_19975.hint2305_binding, SavedTraceAssembly.savedClause_initial ⟨2305, by decide⟩, SavedInitialBindings19912_19975.hint2306_binding, SavedTraceAssembly.savedClause_initial ⟨2306, by decide⟩, SavedInitialBindings19912_19975.hint2307_binding, SavedTraceAssembly.savedClause_initial ⟨2307, by decide⟩, SavedInitialBindings19912_19975.hint2308_binding, SavedTraceAssembly.savedClause_initial ⟨2320, by decide⟩, SavedInitialBindings19912_19975.hint2321_binding, SavedTraceAssembly.savedClause_initial ⟨2308, by decide⟩, SavedInitialBindings19912_19975.hint2309_binding, SavedTraceAssembly.savedClause_initial ⟨2309, by decide⟩, SavedInitialBindings19912_19975.hint2310_binding, SavedTraceAssembly.savedClause_initial ⟨2310, by decide⟩, SavedInitialBindings19912_19975.hint2311_binding, SavedTraceAssembly.savedClause_initial ⟨2311, by decide⟩, SavedInitialBindings19912_19975.hint2312_binding, SavedTraceAssembly.savedClause_initial ⟨2312, by decide⟩, SavedInitialBindings19912_19975.hint2313_binding, SavedTraceAssembly.savedClause_initial ⟨2313, by decide⟩, SavedInitialBindings19912_19975.hint2314_binding, SavedTraceAssembly.savedClause_initial ⟨2314, by decide⟩, SavedInitialBindings19912_19975.hint2315_binding, SavedTraceAssembly.savedClause_initial ⟨2315, by decide⟩, SavedInitialBindings19912_19975.hint2316_binding, SavedTraceAssembly.savedClause_initial ⟨2316, by decide⟩, SavedInitialBindings19912_19975.hint2317_binding, SavedTraceAssembly.savedClause_initial ⟨2317, by decide⟩, SavedInitialBindings19912_19975.hint2318_binding, SavedTraceAssembly.savedClause_initial ⟨2318, by decide⟩, SavedInitialBindings19912_19975.hint2319_binding, SavedTraceAssembly.savedClause_initial ⟨2319, by decide⟩, SavedInitialBindings19912_19975.hint2320_binding, SavedTraceAssembly.savedClause_initial ⟨115, by decide⟩, SavedInitialBindings19912_19975.hint116_binding, SavedTraceAssembly.savedClause_initial ⟨13403, by decide⟩, SavedInitialBindings19912_19975.hint13404_binding] <;> rfl

theorem localFormula19950_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨487, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨487, by decide⟩)) = RupComposition.SavedStep19950Direct.localFormula := by
  rw [mappedHints19950_binding, learnedClause19950_binding]
  rfl

theorem savedLocal19950_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨487, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨487, by decide⟩)) := by
  rw [localFormula19950_binding]
  exact RupComposition.SavedStep19950Direct.saved_local_unsat

/-- Original action19951: learned ordinal488, full trace position976. -/
theorem traceLocation19951_binding :
    SavedTraceAccess.learnedLocation ⟨488, by decide⟩ = (⟨976, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19951_binding :
    traceBlock003[208]? = some (.addRup 19951 #[-11682, 11591] #[272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13515]) := by
  rfl

theorem learnedAction19951_binding :
    SavedTraceAccess.learnedAction ⟨488, by decide⟩ = .addRup 19951 #[-11682, 11591] #[272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13515] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19951_binding]
  change (traceBlock003[208]?).getD (.del #[]) = _
  rw [traceAction19951_binding] <;> rfl

theorem learnedHints19951_binding :
    SavedTraceAccess.learnedHints ⟨488, by decide⟩ = #[272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13515] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19951_binding] <;> rfl

theorem learnedClause19951_binding :
    SavedTraceAccess.learnedClause ⟨488, by decide⟩ = RupComposition.SavedStep19951Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19951_binding] <;> rfl

theorem mappedHints19951_binding :
    (SavedTraceAssembly.savedHintIndices ⟨488, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19951Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨488, by decide⟩ = [271, 2323, 2333, 9583, 9584, 2332, 2321, 2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2320, 2308, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 115, 13514] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19951_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨488, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 2323, SavedTraceAssembly.savedClause 2333, SavedTraceAssembly.savedClause 9583, SavedTraceAssembly.savedClause 9584, SavedTraceAssembly.savedClause 2332, SavedTraceAssembly.savedClause 2321, SavedTraceAssembly.savedClause 2280, SavedTraceAssembly.savedClause 2281, SavedTraceAssembly.savedClause 2282, SavedTraceAssembly.savedClause 2283, SavedTraceAssembly.savedClause 2284, SavedTraceAssembly.savedClause 2285, SavedTraceAssembly.savedClause 2286, SavedTraceAssembly.savedClause 2287, SavedTraceAssembly.savedClause 2288, SavedTraceAssembly.savedClause 2289, SavedTraceAssembly.savedClause 2290, SavedTraceAssembly.savedClause 2291, SavedTraceAssembly.savedClause 2292, SavedTraceAssembly.savedClause 2293, SavedTraceAssembly.savedClause 2294, SavedTraceAssembly.savedClause 2295, SavedTraceAssembly.savedClause 2296, SavedTraceAssembly.savedClause 2297, SavedTraceAssembly.savedClause 2298, SavedTraceAssembly.savedClause 2299, SavedTraceAssembly.savedClause 2300, SavedTraceAssembly.savedClause 2301, SavedTraceAssembly.savedClause 2302, SavedTraceAssembly.savedClause 2303, SavedTraceAssembly.savedClause 2304, SavedTraceAssembly.savedClause 2305, SavedTraceAssembly.savedClause 2306, SavedTraceAssembly.savedClause 2307, SavedTraceAssembly.savedClause 2320, SavedTraceAssembly.savedClause 2308, SavedTraceAssembly.savedClause 2309, SavedTraceAssembly.savedClause 2310, SavedTraceAssembly.savedClause 2311, SavedTraceAssembly.savedClause 2312, SavedTraceAssembly.savedClause 2313, SavedTraceAssembly.savedClause 2314, SavedTraceAssembly.savedClause 2315, SavedTraceAssembly.savedClause 2316, SavedTraceAssembly.savedClause 2317, SavedTraceAssembly.savedClause 2318, SavedTraceAssembly.savedClause 2319, SavedTraceAssembly.savedClause 115, SavedTraceAssembly.savedClause 13514] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19951Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨2323, by decide⟩, SavedInitialBindings19912_19975.hint2324_binding, SavedTraceAssembly.savedClause_initial ⟨2333, by decide⟩, SavedInitialBindings19912_19975.hint2334_binding, SavedTraceAssembly.savedClause_initial ⟨9583, by decide⟩, SavedInitialBindings19912_19975.hint9584_binding, SavedTraceAssembly.savedClause_initial ⟨9584, by decide⟩, SavedInitialBindings19912_19975.hint9585_binding, SavedTraceAssembly.savedClause_initial ⟨2332, by decide⟩, SavedInitialBindings19912_19975.hint2333_binding, SavedTraceAssembly.savedClause_initial ⟨2321, by decide⟩, SavedInitialBindings19912_19975.hint2322_binding, SavedTraceAssembly.savedClause_initial ⟨2280, by decide⟩, SavedInitialBindings19912_19975.hint2281_binding, SavedTraceAssembly.savedClause_initial ⟨2281, by decide⟩, SavedInitialBindings19912_19975.hint2282_binding, SavedTraceAssembly.savedClause_initial ⟨2282, by decide⟩, SavedInitialBindings19912_19975.hint2283_binding, SavedTraceAssembly.savedClause_initial ⟨2283, by decide⟩, SavedInitialBindings19912_19975.hint2284_binding, SavedTraceAssembly.savedClause_initial ⟨2284, by decide⟩, SavedInitialBindings19912_19975.hint2285_binding, SavedTraceAssembly.savedClause_initial ⟨2285, by decide⟩, SavedInitialBindings19912_19975.hint2286_binding, SavedTraceAssembly.savedClause_initial ⟨2286, by decide⟩, SavedInitialBindings19912_19975.hint2287_binding, SavedTraceAssembly.savedClause_initial ⟨2287, by decide⟩, SavedInitialBindings19912_19975.hint2288_binding, SavedTraceAssembly.savedClause_initial ⟨2288, by decide⟩, SavedInitialBindings19912_19975.hint2289_binding, SavedTraceAssembly.savedClause_initial ⟨2289, by decide⟩, SavedInitialBindings19912_19975.hint2290_binding, SavedTraceAssembly.savedClause_initial ⟨2290, by decide⟩, SavedInitialBindings19912_19975.hint2291_binding, SavedTraceAssembly.savedClause_initial ⟨2291, by decide⟩, SavedInitialBindings19912_19975.hint2292_binding, SavedTraceAssembly.savedClause_initial ⟨2292, by decide⟩, SavedInitialBindings19912_19975.hint2293_binding, SavedTraceAssembly.savedClause_initial ⟨2293, by decide⟩, SavedInitialBindings19912_19975.hint2294_binding, SavedTraceAssembly.savedClause_initial ⟨2294, by decide⟩, SavedInitialBindings19912_19975.hint2295_binding, SavedTraceAssembly.savedClause_initial ⟨2295, by decide⟩, SavedInitialBindings19912_19975.hint2296_binding, SavedTraceAssembly.savedClause_initial ⟨2296, by decide⟩, SavedInitialBindings19912_19975.hint2297_binding, SavedTraceAssembly.savedClause_initial ⟨2297, by decide⟩, SavedInitialBindings19912_19975.hint2298_binding, SavedTraceAssembly.savedClause_initial ⟨2298, by decide⟩, SavedInitialBindings19912_19975.hint2299_binding, SavedTraceAssembly.savedClause_initial ⟨2299, by decide⟩, SavedInitialBindings19912_19975.hint2300_binding, SavedTraceAssembly.savedClause_initial ⟨2300, by decide⟩, SavedInitialBindings19912_19975.hint2301_binding, SavedTraceAssembly.savedClause_initial ⟨2301, by decide⟩, SavedInitialBindings19912_19975.hint2302_binding, SavedTraceAssembly.savedClause_initial ⟨2302, by decide⟩, SavedInitialBindings19912_19975.hint2303_binding, SavedTraceAssembly.savedClause_initial ⟨2303, by decide⟩, SavedInitialBindings19912_19975.hint2304_binding, SavedTraceAssembly.savedClause_initial ⟨2304, by decide⟩, SavedInitialBindings19912_19975.hint2305_binding, SavedTraceAssembly.savedClause_initial ⟨2305, by decide⟩, SavedInitialBindings19912_19975.hint2306_binding, SavedTraceAssembly.savedClause_initial ⟨2306, by decide⟩, SavedInitialBindings19912_19975.hint2307_binding, SavedTraceAssembly.savedClause_initial ⟨2307, by decide⟩, SavedInitialBindings19912_19975.hint2308_binding, SavedTraceAssembly.savedClause_initial ⟨2320, by decide⟩, SavedInitialBindings19912_19975.hint2321_binding, SavedTraceAssembly.savedClause_initial ⟨2308, by decide⟩, SavedInitialBindings19912_19975.hint2309_binding, SavedTraceAssembly.savedClause_initial ⟨2309, by decide⟩, SavedInitialBindings19912_19975.hint2310_binding, SavedTraceAssembly.savedClause_initial ⟨2310, by decide⟩, SavedInitialBindings19912_19975.hint2311_binding, SavedTraceAssembly.savedClause_initial ⟨2311, by decide⟩, SavedInitialBindings19912_19975.hint2312_binding, SavedTraceAssembly.savedClause_initial ⟨2312, by decide⟩, SavedInitialBindings19912_19975.hint2313_binding, SavedTraceAssembly.savedClause_initial ⟨2313, by decide⟩, SavedInitialBindings19912_19975.hint2314_binding, SavedTraceAssembly.savedClause_initial ⟨2314, by decide⟩, SavedInitialBindings19912_19975.hint2315_binding, SavedTraceAssembly.savedClause_initial ⟨2315, by decide⟩, SavedInitialBindings19912_19975.hint2316_binding, SavedTraceAssembly.savedClause_initial ⟨2316, by decide⟩, SavedInitialBindings19912_19975.hint2317_binding, SavedTraceAssembly.savedClause_initial ⟨2317, by decide⟩, SavedInitialBindings19912_19975.hint2318_binding, SavedTraceAssembly.savedClause_initial ⟨2318, by decide⟩, SavedInitialBindings19912_19975.hint2319_binding, SavedTraceAssembly.savedClause_initial ⟨2319, by decide⟩, SavedInitialBindings19912_19975.hint2320_binding, SavedTraceAssembly.savedClause_initial ⟨115, by decide⟩, SavedInitialBindings19912_19975.hint116_binding, SavedTraceAssembly.savedClause_initial ⟨13514, by decide⟩, SavedInitialBindings19912_19975.hint13515_binding] <;> rfl

theorem localFormula19951_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨488, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨488, by decide⟩)) = RupComposition.SavedStep19951Direct.localFormula := by
  rw [mappedHints19951_binding, learnedClause19951_binding]
  rfl

theorem savedLocal19951_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨488, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨488, by decide⟩)) := by
  rw [localFormula19951_binding]
  exact RupComposition.SavedStep19951Direct.saved_local_unsat

/-- Original action19952: learned ordinal489, full trace position978. -/
theorem traceLocation19952_binding :
    SavedTraceAccess.learnedLocation ⟨489, by decide⟩ = (⟨978, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19952_binding :
    traceBlock003[210]? = some (.addRup 19952 #[-2645, 11700] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13571]) := by
  rfl

theorem learnedAction19952_binding :
    SavedTraceAccess.learnedAction ⟨489, by decide⟩ = .addRup 19952 #[-2645, 11700] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13571] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19952_binding]
  change (traceBlock003[210]?).getD (.del #[]) = _
  rw [traceAction19952_binding] <;> rfl

theorem learnedHints19952_binding :
    SavedTraceAccess.learnedHints ⟨489, by decide⟩ = #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13571] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19952_binding] <;> rfl

theorem learnedClause19952_binding :
    SavedTraceAccess.learnedClause ⟨489, by decide⟩ = RupComposition.SavedStep19952Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19952_binding] <;> rfl

theorem mappedHints19952_binding :
    (SavedTraceAssembly.savedHintIndices ⟨489, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19952Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨489, by decide⟩ = [271, 9584, 9586, 10605, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 18, 13, 10632, 10633, 13570] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19952_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨489, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9584, SavedTraceAssembly.savedClause 9586, SavedTraceAssembly.savedClause 10605, SavedTraceAssembly.savedClause 2162, SavedTraceAssembly.savedClause 2163, SavedTraceAssembly.savedClause 2164, SavedTraceAssembly.savedClause 2165, SavedTraceAssembly.savedClause 2166, SavedTraceAssembly.savedClause 2167, SavedTraceAssembly.savedClause 2168, SavedTraceAssembly.savedClause 2169, SavedTraceAssembly.savedClause 2170, SavedTraceAssembly.savedClause 2171, SavedTraceAssembly.savedClause 2172, SavedTraceAssembly.savedClause 2173, SavedTraceAssembly.savedClause 2174, SavedTraceAssembly.savedClause 2175, SavedTraceAssembly.savedClause 2176, SavedTraceAssembly.savedClause 2177, SavedTraceAssembly.savedClause 2178, SavedTraceAssembly.savedClause 2179, SavedTraceAssembly.savedClause 2180, SavedTraceAssembly.savedClause 2181, SavedTraceAssembly.savedClause 2182, SavedTraceAssembly.savedClause 1557, SavedTraceAssembly.savedClause 1558, SavedTraceAssembly.savedClause 1559, SavedTraceAssembly.savedClause 1560, SavedTraceAssembly.savedClause 1561, SavedTraceAssembly.savedClause 1562, SavedTraceAssembly.savedClause 1563, SavedTraceAssembly.savedClause 1564, SavedTraceAssembly.savedClause 1565, SavedTraceAssembly.savedClause 1566, SavedTraceAssembly.savedClause 1567, SavedTraceAssembly.savedClause 1568, SavedTraceAssembly.savedClause 1569, SavedTraceAssembly.savedClause 1570, SavedTraceAssembly.savedClause 1571, SavedTraceAssembly.savedClause 1572, SavedTraceAssembly.savedClause 1573, SavedTraceAssembly.savedClause 1574, SavedTraceAssembly.savedClause 1575, SavedTraceAssembly.savedClause 1576, SavedTraceAssembly.savedClause 1577, SavedTraceAssembly.savedClause 2183, SavedTraceAssembly.savedClause 2184, SavedTraceAssembly.savedClause 2185, SavedTraceAssembly.savedClause 2186, SavedTraceAssembly.savedClause 2187, SavedTraceAssembly.savedClause 2188, SavedTraceAssembly.savedClause 2189, SavedTraceAssembly.savedClause 2190, SavedTraceAssembly.savedClause 2191, SavedTraceAssembly.savedClause 2192, SavedTraceAssembly.savedClause 2193, SavedTraceAssembly.savedClause 2194, SavedTraceAssembly.savedClause 2195, SavedTraceAssembly.savedClause 2196, SavedTraceAssembly.savedClause 2197, SavedTraceAssembly.savedClause 2198, SavedTraceAssembly.savedClause 2199, SavedTraceAssembly.savedClause 2200, SavedTraceAssembly.savedClause 2201, SavedTraceAssembly.savedClause 2202, SavedTraceAssembly.savedClause 2203, SavedTraceAssembly.savedClause 1578, SavedTraceAssembly.savedClause 1579, SavedTraceAssembly.savedClause 1580, SavedTraceAssembly.savedClause 1581, SavedTraceAssembly.savedClause 1582, SavedTraceAssembly.savedClause 1583, SavedTraceAssembly.savedClause 1584, SavedTraceAssembly.savedClause 1585, SavedTraceAssembly.savedClause 1586, SavedTraceAssembly.savedClause 1587, SavedTraceAssembly.savedClause 1588, SavedTraceAssembly.savedClause 1589, SavedTraceAssembly.savedClause 1590, SavedTraceAssembly.savedClause 1591, SavedTraceAssembly.savedClause 1592, SavedTraceAssembly.savedClause 1593, SavedTraceAssembly.savedClause 1594, SavedTraceAssembly.savedClause 1595, SavedTraceAssembly.savedClause 1596, SavedTraceAssembly.savedClause 1597, SavedTraceAssembly.savedClause 1598, SavedTraceAssembly.savedClause 18, SavedTraceAssembly.savedClause 13, SavedTraceAssembly.savedClause 10632, SavedTraceAssembly.savedClause 10633, SavedTraceAssembly.savedClause 13570] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19952Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9584, by decide⟩, SavedInitialBindings19912_19975.hint9585_binding, SavedTraceAssembly.savedClause_initial ⟨9586, by decide⟩, SavedInitialBindings19912_19975.hint9587_binding, SavedTraceAssembly.savedClause_initial ⟨10605, by decide⟩, SavedInitialBindings19912_19975.hint10606_binding, SavedTraceAssembly.savedClause_initial ⟨2162, by decide⟩, SavedInitialBindings19912_19975.hint2163_binding, SavedTraceAssembly.savedClause_initial ⟨2163, by decide⟩, SavedInitialBindings19912_19975.hint2164_binding, SavedTraceAssembly.savedClause_initial ⟨2164, by decide⟩, SavedInitialBindings19912_19975.hint2165_binding, SavedTraceAssembly.savedClause_initial ⟨2165, by decide⟩, SavedInitialBindings19912_19975.hint2166_binding, SavedTraceAssembly.savedClause_initial ⟨2166, by decide⟩, SavedInitialBindings19912_19975.hint2167_binding, SavedTraceAssembly.savedClause_initial ⟨2167, by decide⟩, SavedInitialBindings19912_19975.hint2168_binding, SavedTraceAssembly.savedClause_initial ⟨2168, by decide⟩, SavedInitialBindings19912_19975.hint2169_binding, SavedTraceAssembly.savedClause_initial ⟨2169, by decide⟩, SavedInitialBindings19912_19975.hint2170_binding, SavedTraceAssembly.savedClause_initial ⟨2170, by decide⟩, SavedInitialBindings19912_19975.hint2171_binding, SavedTraceAssembly.savedClause_initial ⟨2171, by decide⟩, SavedInitialBindings19912_19975.hint2172_binding, SavedTraceAssembly.savedClause_initial ⟨2172, by decide⟩, SavedInitialBindings19912_19975.hint2173_binding, SavedTraceAssembly.savedClause_initial ⟨2173, by decide⟩, SavedInitialBindings19912_19975.hint2174_binding, SavedTraceAssembly.savedClause_initial ⟨2174, by decide⟩, SavedInitialBindings19912_19975.hint2175_binding, SavedTraceAssembly.savedClause_initial ⟨2175, by decide⟩, SavedInitialBindings19912_19975.hint2176_binding, SavedTraceAssembly.savedClause_initial ⟨2176, by decide⟩, SavedInitialBindings19912_19975.hint2177_binding, SavedTraceAssembly.savedClause_initial ⟨2177, by decide⟩, SavedInitialBindings19912_19975.hint2178_binding, SavedTraceAssembly.savedClause_initial ⟨2178, by decide⟩, SavedInitialBindings19912_19975.hint2179_binding, SavedTraceAssembly.savedClause_initial ⟨2179, by decide⟩, SavedInitialBindings19912_19975.hint2180_binding, SavedTraceAssembly.savedClause_initial ⟨2180, by decide⟩, SavedInitialBindings19912_19975.hint2181_binding, SavedTraceAssembly.savedClause_initial ⟨2181, by decide⟩, SavedInitialBindings19912_19975.hint2182_binding, SavedTraceAssembly.savedClause_initial ⟨2182, by decide⟩, SavedInitialBindings19912_19975.hint2183_binding, SavedTraceAssembly.savedClause_initial ⟨1557, by decide⟩, SavedInitialBindings19912_19975.hint1558_binding, SavedTraceAssembly.savedClause_initial ⟨1558, by decide⟩, SavedInitialBindings19912_19975.hint1559_binding, SavedTraceAssembly.savedClause_initial ⟨1559, by decide⟩, SavedInitialBindings19912_19975.hint1560_binding, SavedTraceAssembly.savedClause_initial ⟨1560, by decide⟩, SavedInitialBindings19912_19975.hint1561_binding, SavedTraceAssembly.savedClause_initial ⟨1561, by decide⟩, SavedInitialBindings19912_19975.hint1562_binding, SavedTraceAssembly.savedClause_initial ⟨1562, by decide⟩, SavedInitialBindings19912_19975.hint1563_binding, SavedTraceAssembly.savedClause_initial ⟨1563, by decide⟩, SavedInitialBindings19912_19975.hint1564_binding, SavedTraceAssembly.savedClause_initial ⟨1564, by decide⟩, SavedInitialBindings19912_19975.hint1565_binding, SavedTraceAssembly.savedClause_initial ⟨1565, by decide⟩, SavedInitialBindings19912_19975.hint1566_binding, SavedTraceAssembly.savedClause_initial ⟨1566, by decide⟩, SavedInitialBindings19912_19975.hint1567_binding, SavedTraceAssembly.savedClause_initial ⟨1567, by decide⟩, SavedInitialBindings19912_19975.hint1568_binding, SavedTraceAssembly.savedClause_initial ⟨1568, by decide⟩, SavedInitialBindings19912_19975.hint1569_binding, SavedTraceAssembly.savedClause_initial ⟨1569, by decide⟩, SavedInitialBindings19912_19975.hint1570_binding, SavedTraceAssembly.savedClause_initial ⟨1570, by decide⟩, SavedInitialBindings19912_19975.hint1571_binding, SavedTraceAssembly.savedClause_initial ⟨1571, by decide⟩, SavedInitialBindings19912_19975.hint1572_binding, SavedTraceAssembly.savedClause_initial ⟨1572, by decide⟩, SavedInitialBindings19912_19975.hint1573_binding, SavedTraceAssembly.savedClause_initial ⟨1573, by decide⟩, SavedInitialBindings19912_19975.hint1574_binding, SavedTraceAssembly.savedClause_initial ⟨1574, by decide⟩, SavedInitialBindings19912_19975.hint1575_binding, SavedTraceAssembly.savedClause_initial ⟨1575, by decide⟩, SavedInitialBindings19912_19975.hint1576_binding, SavedTraceAssembly.savedClause_initial ⟨1576, by decide⟩, SavedInitialBindings19912_19975.hint1577_binding, SavedTraceAssembly.savedClause_initial ⟨1577, by decide⟩, SavedInitialBindings19912_19975.hint1578_binding, SavedTraceAssembly.savedClause_initial ⟨2183, by decide⟩, SavedInitialBindings19912_19975.hint2184_binding, SavedTraceAssembly.savedClause_initial ⟨2184, by decide⟩, SavedInitialBindings19912_19975.hint2185_binding, SavedTraceAssembly.savedClause_initial ⟨2185, by decide⟩, SavedInitialBindings19912_19975.hint2186_binding, SavedTraceAssembly.savedClause_initial ⟨2186, by decide⟩, SavedInitialBindings19912_19975.hint2187_binding, SavedTraceAssembly.savedClause_initial ⟨2187, by decide⟩, SavedInitialBindings19912_19975.hint2188_binding, SavedTraceAssembly.savedClause_initial ⟨2188, by decide⟩, SavedInitialBindings19912_19975.hint2189_binding, SavedTraceAssembly.savedClause_initial ⟨2189, by decide⟩, SavedInitialBindings19912_19975.hint2190_binding, SavedTraceAssembly.savedClause_initial ⟨2190, by decide⟩, SavedInitialBindings19912_19975.hint2191_binding, SavedTraceAssembly.savedClause_initial ⟨2191, by decide⟩, SavedInitialBindings19912_19975.hint2192_binding, SavedTraceAssembly.savedClause_initial ⟨2192, by decide⟩, SavedInitialBindings19912_19975.hint2193_binding, SavedTraceAssembly.savedClause_initial ⟨2193, by decide⟩, SavedInitialBindings19912_19975.hint2194_binding, SavedTraceAssembly.savedClause_initial ⟨2194, by decide⟩, SavedInitialBindings19912_19975.hint2195_binding, SavedTraceAssembly.savedClause_initial ⟨2195, by decide⟩, SavedInitialBindings19912_19975.hint2196_binding, SavedTraceAssembly.savedClause_initial ⟨2196, by decide⟩, SavedInitialBindings19912_19975.hint2197_binding, SavedTraceAssembly.savedClause_initial ⟨2197, by decide⟩, SavedInitialBindings19912_19975.hint2198_binding, SavedTraceAssembly.savedClause_initial ⟨2198, by decide⟩, SavedInitialBindings19912_19975.hint2199_binding, SavedTraceAssembly.savedClause_initial ⟨2199, by decide⟩, SavedInitialBindings19912_19975.hint2200_binding, SavedTraceAssembly.savedClause_initial ⟨2200, by decide⟩, SavedInitialBindings19912_19975.hint2201_binding, SavedTraceAssembly.savedClause_initial ⟨2201, by decide⟩, SavedInitialBindings19912_19975.hint2202_binding, SavedTraceAssembly.savedClause_initial ⟨2202, by decide⟩, SavedInitialBindings19912_19975.hint2203_binding, SavedTraceAssembly.savedClause_initial ⟨2203, by decide⟩, SavedInitialBindings19912_19975.hint2204_binding, SavedTraceAssembly.savedClause_initial ⟨1578, by decide⟩, SavedInitialBindings19912_19975.hint1579_binding, SavedTraceAssembly.savedClause_initial ⟨1579, by decide⟩, SavedInitialBindings19912_19975.hint1580_binding, SavedTraceAssembly.savedClause_initial ⟨1580, by decide⟩, SavedInitialBindings19912_19975.hint1581_binding, SavedTraceAssembly.savedClause_initial ⟨1581, by decide⟩, SavedInitialBindings19912_19975.hint1582_binding, SavedTraceAssembly.savedClause_initial ⟨1582, by decide⟩, SavedInitialBindings19912_19975.hint1583_binding, SavedTraceAssembly.savedClause_initial ⟨1583, by decide⟩, SavedInitialBindings19912_19975.hint1584_binding, SavedTraceAssembly.savedClause_initial ⟨1584, by decide⟩, SavedInitialBindings19912_19975.hint1585_binding, SavedTraceAssembly.savedClause_initial ⟨1585, by decide⟩, SavedInitialBindings19912_19975.hint1586_binding, SavedTraceAssembly.savedClause_initial ⟨1586, by decide⟩, SavedInitialBindings19912_19975.hint1587_binding, SavedTraceAssembly.savedClause_initial ⟨1587, by decide⟩, SavedInitialBindings19912_19975.hint1588_binding, SavedTraceAssembly.savedClause_initial ⟨1588, by decide⟩, SavedInitialBindings19912_19975.hint1589_binding, SavedTraceAssembly.savedClause_initial ⟨1589, by decide⟩, SavedInitialBindings19912_19975.hint1590_binding, SavedTraceAssembly.savedClause_initial ⟨1590, by decide⟩, SavedInitialBindings19912_19975.hint1591_binding, SavedTraceAssembly.savedClause_initial ⟨1591, by decide⟩, SavedInitialBindings19912_19975.hint1592_binding, SavedTraceAssembly.savedClause_initial ⟨1592, by decide⟩, SavedInitialBindings19912_19975.hint1593_binding, SavedTraceAssembly.savedClause_initial ⟨1593, by decide⟩, SavedInitialBindings19912_19975.hint1594_binding, SavedTraceAssembly.savedClause_initial ⟨1594, by decide⟩, SavedInitialBindings19912_19975.hint1595_binding, SavedTraceAssembly.savedClause_initial ⟨1595, by decide⟩, SavedInitialBindings19912_19975.hint1596_binding, SavedTraceAssembly.savedClause_initial ⟨1596, by decide⟩, SavedInitialBindings19912_19975.hint1597_binding, SavedTraceAssembly.savedClause_initial ⟨1597, by decide⟩, SavedInitialBindings19912_19975.hint1598_binding, SavedTraceAssembly.savedClause_initial ⟨1598, by decide⟩, SavedInitialBindings19912_19975.hint1599_binding, SavedTraceAssembly.savedClause_initial ⟨18, by decide⟩, SavedInitialBindings19912_19975.hint19_binding, SavedTraceAssembly.savedClause_initial ⟨13, by decide⟩, SavedInitialBindings19912_19975.hint14_binding, SavedTraceAssembly.savedClause_initial ⟨10632, by decide⟩, SavedInitialBindings19912_19975.hint10633_binding, SavedTraceAssembly.savedClause_initial ⟨10633, by decide⟩, SavedInitialBindings19912_19975.hint10634_binding, SavedTraceAssembly.savedClause_initial ⟨13570, by decide⟩, SavedInitialBindings19912_19975.hint13571_binding] <;> rfl

theorem localFormula19952_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨489, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨489, by decide⟩)) = RupComposition.SavedStep19952Direct.localFormula := by
  rw [mappedHints19952_binding, learnedClause19952_binding]
  rfl

theorem savedLocal19952_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨489, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨489, by decide⟩)) := by
  rw [localFormula19952_binding]
  exact RupComposition.SavedStep19952Direct.saved_local_unsat

/-- Original action19953: learned ordinal490, full trace position980. -/
theorem traceLocation19953_binding :
    SavedTraceAccess.learnedLocation ⟨490, by decide⟩ = (⟨980, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19953_binding :
    traceBlock003[212]? = some (.addRup 19953 #[-2647, 11701] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13572]) := by
  rfl

theorem learnedAction19953_binding :
    SavedTraceAccess.learnedAction ⟨490, by decide⟩ = .addRup 19953 #[-2647, 11701] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13572] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19953_binding]
  change (traceBlock003[212]?).getD (.del #[]) = _
  rw [traceAction19953_binding] <;> rfl

theorem learnedHints19953_binding :
    SavedTraceAccess.learnedHints ⟨490, by decide⟩ = #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13572] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19953_binding] <;> rfl

theorem learnedClause19953_binding :
    SavedTraceAccess.learnedClause ⟨490, by decide⟩ = RupComposition.SavedStep19953Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19953_binding] <;> rfl

theorem mappedHints19953_binding :
    (SavedTraceAssembly.savedHintIndices ⟨490, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19953Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨490, by decide⟩ = [271, 9584, 9586, 10605, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 18, 13, 10632, 10633, 13571] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19953_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨490, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9584, SavedTraceAssembly.savedClause 9586, SavedTraceAssembly.savedClause 10605, SavedTraceAssembly.savedClause 2162, SavedTraceAssembly.savedClause 2163, SavedTraceAssembly.savedClause 2164, SavedTraceAssembly.savedClause 2165, SavedTraceAssembly.savedClause 2166, SavedTraceAssembly.savedClause 2167, SavedTraceAssembly.savedClause 2168, SavedTraceAssembly.savedClause 2169, SavedTraceAssembly.savedClause 2170, SavedTraceAssembly.savedClause 2171, SavedTraceAssembly.savedClause 2172, SavedTraceAssembly.savedClause 2173, SavedTraceAssembly.savedClause 2174, SavedTraceAssembly.savedClause 2175, SavedTraceAssembly.savedClause 2176, SavedTraceAssembly.savedClause 2177, SavedTraceAssembly.savedClause 2178, SavedTraceAssembly.savedClause 2179, SavedTraceAssembly.savedClause 2180, SavedTraceAssembly.savedClause 2181, SavedTraceAssembly.savedClause 2182, SavedTraceAssembly.savedClause 1557, SavedTraceAssembly.savedClause 1558, SavedTraceAssembly.savedClause 1559, SavedTraceAssembly.savedClause 1560, SavedTraceAssembly.savedClause 1561, SavedTraceAssembly.savedClause 1562, SavedTraceAssembly.savedClause 1563, SavedTraceAssembly.savedClause 1564, SavedTraceAssembly.savedClause 1565, SavedTraceAssembly.savedClause 1566, SavedTraceAssembly.savedClause 1567, SavedTraceAssembly.savedClause 1568, SavedTraceAssembly.savedClause 1569, SavedTraceAssembly.savedClause 1570, SavedTraceAssembly.savedClause 1571, SavedTraceAssembly.savedClause 1572, SavedTraceAssembly.savedClause 1573, SavedTraceAssembly.savedClause 1574, SavedTraceAssembly.savedClause 1575, SavedTraceAssembly.savedClause 1576, SavedTraceAssembly.savedClause 1577, SavedTraceAssembly.savedClause 2183, SavedTraceAssembly.savedClause 2184, SavedTraceAssembly.savedClause 2185, SavedTraceAssembly.savedClause 2186, SavedTraceAssembly.savedClause 2187, SavedTraceAssembly.savedClause 2188, SavedTraceAssembly.savedClause 2189, SavedTraceAssembly.savedClause 2190, SavedTraceAssembly.savedClause 2191, SavedTraceAssembly.savedClause 2192, SavedTraceAssembly.savedClause 2193, SavedTraceAssembly.savedClause 2194, SavedTraceAssembly.savedClause 2195, SavedTraceAssembly.savedClause 2196, SavedTraceAssembly.savedClause 2197, SavedTraceAssembly.savedClause 2198, SavedTraceAssembly.savedClause 2199, SavedTraceAssembly.savedClause 2200, SavedTraceAssembly.savedClause 2201, SavedTraceAssembly.savedClause 2202, SavedTraceAssembly.savedClause 2203, SavedTraceAssembly.savedClause 1578, SavedTraceAssembly.savedClause 1579, SavedTraceAssembly.savedClause 1580, SavedTraceAssembly.savedClause 1581, SavedTraceAssembly.savedClause 1582, SavedTraceAssembly.savedClause 1583, SavedTraceAssembly.savedClause 1584, SavedTraceAssembly.savedClause 1585, SavedTraceAssembly.savedClause 1586, SavedTraceAssembly.savedClause 1587, SavedTraceAssembly.savedClause 1588, SavedTraceAssembly.savedClause 1589, SavedTraceAssembly.savedClause 1590, SavedTraceAssembly.savedClause 1591, SavedTraceAssembly.savedClause 1592, SavedTraceAssembly.savedClause 1593, SavedTraceAssembly.savedClause 1594, SavedTraceAssembly.savedClause 1595, SavedTraceAssembly.savedClause 1596, SavedTraceAssembly.savedClause 1597, SavedTraceAssembly.savedClause 1598, SavedTraceAssembly.savedClause 18, SavedTraceAssembly.savedClause 13, SavedTraceAssembly.savedClause 10632, SavedTraceAssembly.savedClause 10633, SavedTraceAssembly.savedClause 13571] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19953Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9584, by decide⟩, SavedInitialBindings19912_19975.hint9585_binding, SavedTraceAssembly.savedClause_initial ⟨9586, by decide⟩, SavedInitialBindings19912_19975.hint9587_binding, SavedTraceAssembly.savedClause_initial ⟨10605, by decide⟩, SavedInitialBindings19912_19975.hint10606_binding, SavedTraceAssembly.savedClause_initial ⟨2162, by decide⟩, SavedInitialBindings19912_19975.hint2163_binding, SavedTraceAssembly.savedClause_initial ⟨2163, by decide⟩, SavedInitialBindings19912_19975.hint2164_binding, SavedTraceAssembly.savedClause_initial ⟨2164, by decide⟩, SavedInitialBindings19912_19975.hint2165_binding, SavedTraceAssembly.savedClause_initial ⟨2165, by decide⟩, SavedInitialBindings19912_19975.hint2166_binding, SavedTraceAssembly.savedClause_initial ⟨2166, by decide⟩, SavedInitialBindings19912_19975.hint2167_binding, SavedTraceAssembly.savedClause_initial ⟨2167, by decide⟩, SavedInitialBindings19912_19975.hint2168_binding, SavedTraceAssembly.savedClause_initial ⟨2168, by decide⟩, SavedInitialBindings19912_19975.hint2169_binding, SavedTraceAssembly.savedClause_initial ⟨2169, by decide⟩, SavedInitialBindings19912_19975.hint2170_binding, SavedTraceAssembly.savedClause_initial ⟨2170, by decide⟩, SavedInitialBindings19912_19975.hint2171_binding, SavedTraceAssembly.savedClause_initial ⟨2171, by decide⟩, SavedInitialBindings19912_19975.hint2172_binding, SavedTraceAssembly.savedClause_initial ⟨2172, by decide⟩, SavedInitialBindings19912_19975.hint2173_binding, SavedTraceAssembly.savedClause_initial ⟨2173, by decide⟩, SavedInitialBindings19912_19975.hint2174_binding, SavedTraceAssembly.savedClause_initial ⟨2174, by decide⟩, SavedInitialBindings19912_19975.hint2175_binding, SavedTraceAssembly.savedClause_initial ⟨2175, by decide⟩, SavedInitialBindings19912_19975.hint2176_binding, SavedTraceAssembly.savedClause_initial ⟨2176, by decide⟩, SavedInitialBindings19912_19975.hint2177_binding, SavedTraceAssembly.savedClause_initial ⟨2177, by decide⟩, SavedInitialBindings19912_19975.hint2178_binding, SavedTraceAssembly.savedClause_initial ⟨2178, by decide⟩, SavedInitialBindings19912_19975.hint2179_binding, SavedTraceAssembly.savedClause_initial ⟨2179, by decide⟩, SavedInitialBindings19912_19975.hint2180_binding, SavedTraceAssembly.savedClause_initial ⟨2180, by decide⟩, SavedInitialBindings19912_19975.hint2181_binding, SavedTraceAssembly.savedClause_initial ⟨2181, by decide⟩, SavedInitialBindings19912_19975.hint2182_binding, SavedTraceAssembly.savedClause_initial ⟨2182, by decide⟩, SavedInitialBindings19912_19975.hint2183_binding, SavedTraceAssembly.savedClause_initial ⟨1557, by decide⟩, SavedInitialBindings19912_19975.hint1558_binding, SavedTraceAssembly.savedClause_initial ⟨1558, by decide⟩, SavedInitialBindings19912_19975.hint1559_binding, SavedTraceAssembly.savedClause_initial ⟨1559, by decide⟩, SavedInitialBindings19912_19975.hint1560_binding, SavedTraceAssembly.savedClause_initial ⟨1560, by decide⟩, SavedInitialBindings19912_19975.hint1561_binding, SavedTraceAssembly.savedClause_initial ⟨1561, by decide⟩, SavedInitialBindings19912_19975.hint1562_binding, SavedTraceAssembly.savedClause_initial ⟨1562, by decide⟩, SavedInitialBindings19912_19975.hint1563_binding, SavedTraceAssembly.savedClause_initial ⟨1563, by decide⟩, SavedInitialBindings19912_19975.hint1564_binding, SavedTraceAssembly.savedClause_initial ⟨1564, by decide⟩, SavedInitialBindings19912_19975.hint1565_binding, SavedTraceAssembly.savedClause_initial ⟨1565, by decide⟩, SavedInitialBindings19912_19975.hint1566_binding, SavedTraceAssembly.savedClause_initial ⟨1566, by decide⟩, SavedInitialBindings19912_19975.hint1567_binding, SavedTraceAssembly.savedClause_initial ⟨1567, by decide⟩, SavedInitialBindings19912_19975.hint1568_binding, SavedTraceAssembly.savedClause_initial ⟨1568, by decide⟩, SavedInitialBindings19912_19975.hint1569_binding, SavedTraceAssembly.savedClause_initial ⟨1569, by decide⟩, SavedInitialBindings19912_19975.hint1570_binding, SavedTraceAssembly.savedClause_initial ⟨1570, by decide⟩, SavedInitialBindings19912_19975.hint1571_binding, SavedTraceAssembly.savedClause_initial ⟨1571, by decide⟩, SavedInitialBindings19912_19975.hint1572_binding, SavedTraceAssembly.savedClause_initial ⟨1572, by decide⟩, SavedInitialBindings19912_19975.hint1573_binding, SavedTraceAssembly.savedClause_initial ⟨1573, by decide⟩, SavedInitialBindings19912_19975.hint1574_binding, SavedTraceAssembly.savedClause_initial ⟨1574, by decide⟩, SavedInitialBindings19912_19975.hint1575_binding, SavedTraceAssembly.savedClause_initial ⟨1575, by decide⟩, SavedInitialBindings19912_19975.hint1576_binding, SavedTraceAssembly.savedClause_initial ⟨1576, by decide⟩, SavedInitialBindings19912_19975.hint1577_binding, SavedTraceAssembly.savedClause_initial ⟨1577, by decide⟩, SavedInitialBindings19912_19975.hint1578_binding, SavedTraceAssembly.savedClause_initial ⟨2183, by decide⟩, SavedInitialBindings19912_19975.hint2184_binding, SavedTraceAssembly.savedClause_initial ⟨2184, by decide⟩, SavedInitialBindings19912_19975.hint2185_binding, SavedTraceAssembly.savedClause_initial ⟨2185, by decide⟩, SavedInitialBindings19912_19975.hint2186_binding, SavedTraceAssembly.savedClause_initial ⟨2186, by decide⟩, SavedInitialBindings19912_19975.hint2187_binding, SavedTraceAssembly.savedClause_initial ⟨2187, by decide⟩, SavedInitialBindings19912_19975.hint2188_binding, SavedTraceAssembly.savedClause_initial ⟨2188, by decide⟩, SavedInitialBindings19912_19975.hint2189_binding, SavedTraceAssembly.savedClause_initial ⟨2189, by decide⟩, SavedInitialBindings19912_19975.hint2190_binding, SavedTraceAssembly.savedClause_initial ⟨2190, by decide⟩, SavedInitialBindings19912_19975.hint2191_binding, SavedTraceAssembly.savedClause_initial ⟨2191, by decide⟩, SavedInitialBindings19912_19975.hint2192_binding, SavedTraceAssembly.savedClause_initial ⟨2192, by decide⟩, SavedInitialBindings19912_19975.hint2193_binding, SavedTraceAssembly.savedClause_initial ⟨2193, by decide⟩, SavedInitialBindings19912_19975.hint2194_binding, SavedTraceAssembly.savedClause_initial ⟨2194, by decide⟩, SavedInitialBindings19912_19975.hint2195_binding, SavedTraceAssembly.savedClause_initial ⟨2195, by decide⟩, SavedInitialBindings19912_19975.hint2196_binding, SavedTraceAssembly.savedClause_initial ⟨2196, by decide⟩, SavedInitialBindings19912_19975.hint2197_binding, SavedTraceAssembly.savedClause_initial ⟨2197, by decide⟩, SavedInitialBindings19912_19975.hint2198_binding, SavedTraceAssembly.savedClause_initial ⟨2198, by decide⟩, SavedInitialBindings19912_19975.hint2199_binding, SavedTraceAssembly.savedClause_initial ⟨2199, by decide⟩, SavedInitialBindings19912_19975.hint2200_binding, SavedTraceAssembly.savedClause_initial ⟨2200, by decide⟩, SavedInitialBindings19912_19975.hint2201_binding, SavedTraceAssembly.savedClause_initial ⟨2201, by decide⟩, SavedInitialBindings19912_19975.hint2202_binding, SavedTraceAssembly.savedClause_initial ⟨2202, by decide⟩, SavedInitialBindings19912_19975.hint2203_binding, SavedTraceAssembly.savedClause_initial ⟨2203, by decide⟩, SavedInitialBindings19912_19975.hint2204_binding, SavedTraceAssembly.savedClause_initial ⟨1578, by decide⟩, SavedInitialBindings19912_19975.hint1579_binding, SavedTraceAssembly.savedClause_initial ⟨1579, by decide⟩, SavedInitialBindings19912_19975.hint1580_binding, SavedTraceAssembly.savedClause_initial ⟨1580, by decide⟩, SavedInitialBindings19912_19975.hint1581_binding, SavedTraceAssembly.savedClause_initial ⟨1581, by decide⟩, SavedInitialBindings19912_19975.hint1582_binding, SavedTraceAssembly.savedClause_initial ⟨1582, by decide⟩, SavedInitialBindings19912_19975.hint1583_binding, SavedTraceAssembly.savedClause_initial ⟨1583, by decide⟩, SavedInitialBindings19912_19975.hint1584_binding, SavedTraceAssembly.savedClause_initial ⟨1584, by decide⟩, SavedInitialBindings19912_19975.hint1585_binding, SavedTraceAssembly.savedClause_initial ⟨1585, by decide⟩, SavedInitialBindings19912_19975.hint1586_binding, SavedTraceAssembly.savedClause_initial ⟨1586, by decide⟩, SavedInitialBindings19912_19975.hint1587_binding, SavedTraceAssembly.savedClause_initial ⟨1587, by decide⟩, SavedInitialBindings19912_19975.hint1588_binding, SavedTraceAssembly.savedClause_initial ⟨1588, by decide⟩, SavedInitialBindings19912_19975.hint1589_binding, SavedTraceAssembly.savedClause_initial ⟨1589, by decide⟩, SavedInitialBindings19912_19975.hint1590_binding, SavedTraceAssembly.savedClause_initial ⟨1590, by decide⟩, SavedInitialBindings19912_19975.hint1591_binding, SavedTraceAssembly.savedClause_initial ⟨1591, by decide⟩, SavedInitialBindings19912_19975.hint1592_binding, SavedTraceAssembly.savedClause_initial ⟨1592, by decide⟩, SavedInitialBindings19912_19975.hint1593_binding, SavedTraceAssembly.savedClause_initial ⟨1593, by decide⟩, SavedInitialBindings19912_19975.hint1594_binding, SavedTraceAssembly.savedClause_initial ⟨1594, by decide⟩, SavedInitialBindings19912_19975.hint1595_binding, SavedTraceAssembly.savedClause_initial ⟨1595, by decide⟩, SavedInitialBindings19912_19975.hint1596_binding, SavedTraceAssembly.savedClause_initial ⟨1596, by decide⟩, SavedInitialBindings19912_19975.hint1597_binding, SavedTraceAssembly.savedClause_initial ⟨1597, by decide⟩, SavedInitialBindings19912_19975.hint1598_binding, SavedTraceAssembly.savedClause_initial ⟨1598, by decide⟩, SavedInitialBindings19912_19975.hint1599_binding, SavedTraceAssembly.savedClause_initial ⟨18, by decide⟩, SavedInitialBindings19912_19975.hint19_binding, SavedTraceAssembly.savedClause_initial ⟨13, by decide⟩, SavedInitialBindings19912_19975.hint14_binding, SavedTraceAssembly.savedClause_initial ⟨10632, by decide⟩, SavedInitialBindings19912_19975.hint10633_binding, SavedTraceAssembly.savedClause_initial ⟨10633, by decide⟩, SavedInitialBindings19912_19975.hint10634_binding, SavedTraceAssembly.savedClause_initial ⟨13571, by decide⟩, SavedInitialBindings19912_19975.hint13572_binding] <;> rfl

theorem localFormula19953_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨490, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨490, by decide⟩)) = RupComposition.SavedStep19953Direct.localFormula := by
  rw [mappedHints19953_binding, learnedClause19953_binding]
  rfl

theorem savedLocal19953_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨490, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨490, by decide⟩)) := by
  rw [localFormula19953_binding]
  exact RupComposition.SavedStep19953Direct.saved_local_unsat

/-- Original action19954: learned ordinal491, full trace position982. -/
theorem traceLocation19954_binding :
    SavedTraceAccess.learnedLocation ⟨491, by decide⟩ = (⟨982, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19954_binding :
    traceBlock003[214]? = some (.addRup 19954 #[-2663, 11702] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13573]) := by
  rfl

theorem learnedAction19954_binding :
    SavedTraceAccess.learnedAction ⟨491, by decide⟩ = .addRup 19954 #[-2663, 11702] #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13573] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19954_binding]
  change (traceBlock003[214]?).getD (.del #[]) = _
  rw [traceAction19954_binding] <;> rfl

theorem learnedHints19954_binding :
    SavedTraceAccess.learnedHints ⟨491, by decide⟩ = #[272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13573] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19954_binding] <;> rfl

theorem learnedClause19954_binding :
    SavedTraceAccess.learnedClause ⟨491, by decide⟩ = RupComposition.SavedStep19954Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19954_binding] <;> rfl

theorem mappedHints19954_binding :
    (SavedTraceAssembly.savedHintIndices ⟨491, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19954Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨491, by decide⟩ = [271, 9584, 9586, 10605, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 18, 13, 10632, 10633, 13572] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19954_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨491, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 9584, SavedTraceAssembly.savedClause 9586, SavedTraceAssembly.savedClause 10605, SavedTraceAssembly.savedClause 2162, SavedTraceAssembly.savedClause 2163, SavedTraceAssembly.savedClause 2164, SavedTraceAssembly.savedClause 2165, SavedTraceAssembly.savedClause 2166, SavedTraceAssembly.savedClause 2167, SavedTraceAssembly.savedClause 2168, SavedTraceAssembly.savedClause 2169, SavedTraceAssembly.savedClause 2170, SavedTraceAssembly.savedClause 2171, SavedTraceAssembly.savedClause 2172, SavedTraceAssembly.savedClause 2173, SavedTraceAssembly.savedClause 2174, SavedTraceAssembly.savedClause 2175, SavedTraceAssembly.savedClause 2176, SavedTraceAssembly.savedClause 2177, SavedTraceAssembly.savedClause 2178, SavedTraceAssembly.savedClause 2179, SavedTraceAssembly.savedClause 2180, SavedTraceAssembly.savedClause 2181, SavedTraceAssembly.savedClause 2182, SavedTraceAssembly.savedClause 1557, SavedTraceAssembly.savedClause 1558, SavedTraceAssembly.savedClause 1559, SavedTraceAssembly.savedClause 1560, SavedTraceAssembly.savedClause 1561, SavedTraceAssembly.savedClause 1562, SavedTraceAssembly.savedClause 1563, SavedTraceAssembly.savedClause 1564, SavedTraceAssembly.savedClause 1565, SavedTraceAssembly.savedClause 1566, SavedTraceAssembly.savedClause 1567, SavedTraceAssembly.savedClause 1568, SavedTraceAssembly.savedClause 1569, SavedTraceAssembly.savedClause 1570, SavedTraceAssembly.savedClause 1571, SavedTraceAssembly.savedClause 1572, SavedTraceAssembly.savedClause 1573, SavedTraceAssembly.savedClause 1574, SavedTraceAssembly.savedClause 1575, SavedTraceAssembly.savedClause 1576, SavedTraceAssembly.savedClause 1577, SavedTraceAssembly.savedClause 2183, SavedTraceAssembly.savedClause 2184, SavedTraceAssembly.savedClause 2185, SavedTraceAssembly.savedClause 2186, SavedTraceAssembly.savedClause 2187, SavedTraceAssembly.savedClause 2188, SavedTraceAssembly.savedClause 2189, SavedTraceAssembly.savedClause 2190, SavedTraceAssembly.savedClause 2191, SavedTraceAssembly.savedClause 2192, SavedTraceAssembly.savedClause 2193, SavedTraceAssembly.savedClause 2194, SavedTraceAssembly.savedClause 2195, SavedTraceAssembly.savedClause 2196, SavedTraceAssembly.savedClause 2197, SavedTraceAssembly.savedClause 2198, SavedTraceAssembly.savedClause 2199, SavedTraceAssembly.savedClause 2200, SavedTraceAssembly.savedClause 2201, SavedTraceAssembly.savedClause 2202, SavedTraceAssembly.savedClause 2203, SavedTraceAssembly.savedClause 1578, SavedTraceAssembly.savedClause 1579, SavedTraceAssembly.savedClause 1580, SavedTraceAssembly.savedClause 1581, SavedTraceAssembly.savedClause 1582, SavedTraceAssembly.savedClause 1583, SavedTraceAssembly.savedClause 1584, SavedTraceAssembly.savedClause 1585, SavedTraceAssembly.savedClause 1586, SavedTraceAssembly.savedClause 1587, SavedTraceAssembly.savedClause 1588, SavedTraceAssembly.savedClause 1589, SavedTraceAssembly.savedClause 1590, SavedTraceAssembly.savedClause 1591, SavedTraceAssembly.savedClause 1592, SavedTraceAssembly.savedClause 1593, SavedTraceAssembly.savedClause 1594, SavedTraceAssembly.savedClause 1595, SavedTraceAssembly.savedClause 1596, SavedTraceAssembly.savedClause 1597, SavedTraceAssembly.savedClause 1598, SavedTraceAssembly.savedClause 18, SavedTraceAssembly.savedClause 13, SavedTraceAssembly.savedClause 10632, SavedTraceAssembly.savedClause 10633, SavedTraceAssembly.savedClause 13572] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19954Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨9584, by decide⟩, SavedInitialBindings19912_19975.hint9585_binding, SavedTraceAssembly.savedClause_initial ⟨9586, by decide⟩, SavedInitialBindings19912_19975.hint9587_binding, SavedTraceAssembly.savedClause_initial ⟨10605, by decide⟩, SavedInitialBindings19912_19975.hint10606_binding, SavedTraceAssembly.savedClause_initial ⟨2162, by decide⟩, SavedInitialBindings19912_19975.hint2163_binding, SavedTraceAssembly.savedClause_initial ⟨2163, by decide⟩, SavedInitialBindings19912_19975.hint2164_binding, SavedTraceAssembly.savedClause_initial ⟨2164, by decide⟩, SavedInitialBindings19912_19975.hint2165_binding, SavedTraceAssembly.savedClause_initial ⟨2165, by decide⟩, SavedInitialBindings19912_19975.hint2166_binding, SavedTraceAssembly.savedClause_initial ⟨2166, by decide⟩, SavedInitialBindings19912_19975.hint2167_binding, SavedTraceAssembly.savedClause_initial ⟨2167, by decide⟩, SavedInitialBindings19912_19975.hint2168_binding, SavedTraceAssembly.savedClause_initial ⟨2168, by decide⟩, SavedInitialBindings19912_19975.hint2169_binding, SavedTraceAssembly.savedClause_initial ⟨2169, by decide⟩, SavedInitialBindings19912_19975.hint2170_binding, SavedTraceAssembly.savedClause_initial ⟨2170, by decide⟩, SavedInitialBindings19912_19975.hint2171_binding, SavedTraceAssembly.savedClause_initial ⟨2171, by decide⟩, SavedInitialBindings19912_19975.hint2172_binding, SavedTraceAssembly.savedClause_initial ⟨2172, by decide⟩, SavedInitialBindings19912_19975.hint2173_binding, SavedTraceAssembly.savedClause_initial ⟨2173, by decide⟩, SavedInitialBindings19912_19975.hint2174_binding, SavedTraceAssembly.savedClause_initial ⟨2174, by decide⟩, SavedInitialBindings19912_19975.hint2175_binding, SavedTraceAssembly.savedClause_initial ⟨2175, by decide⟩, SavedInitialBindings19912_19975.hint2176_binding, SavedTraceAssembly.savedClause_initial ⟨2176, by decide⟩, SavedInitialBindings19912_19975.hint2177_binding, SavedTraceAssembly.savedClause_initial ⟨2177, by decide⟩, SavedInitialBindings19912_19975.hint2178_binding, SavedTraceAssembly.savedClause_initial ⟨2178, by decide⟩, SavedInitialBindings19912_19975.hint2179_binding, SavedTraceAssembly.savedClause_initial ⟨2179, by decide⟩, SavedInitialBindings19912_19975.hint2180_binding, SavedTraceAssembly.savedClause_initial ⟨2180, by decide⟩, SavedInitialBindings19912_19975.hint2181_binding, SavedTraceAssembly.savedClause_initial ⟨2181, by decide⟩, SavedInitialBindings19912_19975.hint2182_binding, SavedTraceAssembly.savedClause_initial ⟨2182, by decide⟩, SavedInitialBindings19912_19975.hint2183_binding, SavedTraceAssembly.savedClause_initial ⟨1557, by decide⟩, SavedInitialBindings19912_19975.hint1558_binding, SavedTraceAssembly.savedClause_initial ⟨1558, by decide⟩, SavedInitialBindings19912_19975.hint1559_binding, SavedTraceAssembly.savedClause_initial ⟨1559, by decide⟩, SavedInitialBindings19912_19975.hint1560_binding, SavedTraceAssembly.savedClause_initial ⟨1560, by decide⟩, SavedInitialBindings19912_19975.hint1561_binding, SavedTraceAssembly.savedClause_initial ⟨1561, by decide⟩, SavedInitialBindings19912_19975.hint1562_binding, SavedTraceAssembly.savedClause_initial ⟨1562, by decide⟩, SavedInitialBindings19912_19975.hint1563_binding, SavedTraceAssembly.savedClause_initial ⟨1563, by decide⟩, SavedInitialBindings19912_19975.hint1564_binding, SavedTraceAssembly.savedClause_initial ⟨1564, by decide⟩, SavedInitialBindings19912_19975.hint1565_binding, SavedTraceAssembly.savedClause_initial ⟨1565, by decide⟩, SavedInitialBindings19912_19975.hint1566_binding, SavedTraceAssembly.savedClause_initial ⟨1566, by decide⟩, SavedInitialBindings19912_19975.hint1567_binding, SavedTraceAssembly.savedClause_initial ⟨1567, by decide⟩, SavedInitialBindings19912_19975.hint1568_binding, SavedTraceAssembly.savedClause_initial ⟨1568, by decide⟩, SavedInitialBindings19912_19975.hint1569_binding, SavedTraceAssembly.savedClause_initial ⟨1569, by decide⟩, SavedInitialBindings19912_19975.hint1570_binding, SavedTraceAssembly.savedClause_initial ⟨1570, by decide⟩, SavedInitialBindings19912_19975.hint1571_binding, SavedTraceAssembly.savedClause_initial ⟨1571, by decide⟩, SavedInitialBindings19912_19975.hint1572_binding, SavedTraceAssembly.savedClause_initial ⟨1572, by decide⟩, SavedInitialBindings19912_19975.hint1573_binding, SavedTraceAssembly.savedClause_initial ⟨1573, by decide⟩, SavedInitialBindings19912_19975.hint1574_binding, SavedTraceAssembly.savedClause_initial ⟨1574, by decide⟩, SavedInitialBindings19912_19975.hint1575_binding, SavedTraceAssembly.savedClause_initial ⟨1575, by decide⟩, SavedInitialBindings19912_19975.hint1576_binding, SavedTraceAssembly.savedClause_initial ⟨1576, by decide⟩, SavedInitialBindings19912_19975.hint1577_binding, SavedTraceAssembly.savedClause_initial ⟨1577, by decide⟩, SavedInitialBindings19912_19975.hint1578_binding, SavedTraceAssembly.savedClause_initial ⟨2183, by decide⟩, SavedInitialBindings19912_19975.hint2184_binding, SavedTraceAssembly.savedClause_initial ⟨2184, by decide⟩, SavedInitialBindings19912_19975.hint2185_binding, SavedTraceAssembly.savedClause_initial ⟨2185, by decide⟩, SavedInitialBindings19912_19975.hint2186_binding, SavedTraceAssembly.savedClause_initial ⟨2186, by decide⟩, SavedInitialBindings19912_19975.hint2187_binding, SavedTraceAssembly.savedClause_initial ⟨2187, by decide⟩, SavedInitialBindings19912_19975.hint2188_binding, SavedTraceAssembly.savedClause_initial ⟨2188, by decide⟩, SavedInitialBindings19912_19975.hint2189_binding, SavedTraceAssembly.savedClause_initial ⟨2189, by decide⟩, SavedInitialBindings19912_19975.hint2190_binding, SavedTraceAssembly.savedClause_initial ⟨2190, by decide⟩, SavedInitialBindings19912_19975.hint2191_binding, SavedTraceAssembly.savedClause_initial ⟨2191, by decide⟩, SavedInitialBindings19912_19975.hint2192_binding, SavedTraceAssembly.savedClause_initial ⟨2192, by decide⟩, SavedInitialBindings19912_19975.hint2193_binding, SavedTraceAssembly.savedClause_initial ⟨2193, by decide⟩, SavedInitialBindings19912_19975.hint2194_binding, SavedTraceAssembly.savedClause_initial ⟨2194, by decide⟩, SavedInitialBindings19912_19975.hint2195_binding, SavedTraceAssembly.savedClause_initial ⟨2195, by decide⟩, SavedInitialBindings19912_19975.hint2196_binding, SavedTraceAssembly.savedClause_initial ⟨2196, by decide⟩, SavedInitialBindings19912_19975.hint2197_binding, SavedTraceAssembly.savedClause_initial ⟨2197, by decide⟩, SavedInitialBindings19912_19975.hint2198_binding, SavedTraceAssembly.savedClause_initial ⟨2198, by decide⟩, SavedInitialBindings19912_19975.hint2199_binding, SavedTraceAssembly.savedClause_initial ⟨2199, by decide⟩, SavedInitialBindings19912_19975.hint2200_binding, SavedTraceAssembly.savedClause_initial ⟨2200, by decide⟩, SavedInitialBindings19912_19975.hint2201_binding, SavedTraceAssembly.savedClause_initial ⟨2201, by decide⟩, SavedInitialBindings19912_19975.hint2202_binding, SavedTraceAssembly.savedClause_initial ⟨2202, by decide⟩, SavedInitialBindings19912_19975.hint2203_binding, SavedTraceAssembly.savedClause_initial ⟨2203, by decide⟩, SavedInitialBindings19912_19975.hint2204_binding, SavedTraceAssembly.savedClause_initial ⟨1578, by decide⟩, SavedInitialBindings19912_19975.hint1579_binding, SavedTraceAssembly.savedClause_initial ⟨1579, by decide⟩, SavedInitialBindings19912_19975.hint1580_binding, SavedTraceAssembly.savedClause_initial ⟨1580, by decide⟩, SavedInitialBindings19912_19975.hint1581_binding, SavedTraceAssembly.savedClause_initial ⟨1581, by decide⟩, SavedInitialBindings19912_19975.hint1582_binding, SavedTraceAssembly.savedClause_initial ⟨1582, by decide⟩, SavedInitialBindings19912_19975.hint1583_binding, SavedTraceAssembly.savedClause_initial ⟨1583, by decide⟩, SavedInitialBindings19912_19975.hint1584_binding, SavedTraceAssembly.savedClause_initial ⟨1584, by decide⟩, SavedInitialBindings19912_19975.hint1585_binding, SavedTraceAssembly.savedClause_initial ⟨1585, by decide⟩, SavedInitialBindings19912_19975.hint1586_binding, SavedTraceAssembly.savedClause_initial ⟨1586, by decide⟩, SavedInitialBindings19912_19975.hint1587_binding, SavedTraceAssembly.savedClause_initial ⟨1587, by decide⟩, SavedInitialBindings19912_19975.hint1588_binding, SavedTraceAssembly.savedClause_initial ⟨1588, by decide⟩, SavedInitialBindings19912_19975.hint1589_binding, SavedTraceAssembly.savedClause_initial ⟨1589, by decide⟩, SavedInitialBindings19912_19975.hint1590_binding, SavedTraceAssembly.savedClause_initial ⟨1590, by decide⟩, SavedInitialBindings19912_19975.hint1591_binding, SavedTraceAssembly.savedClause_initial ⟨1591, by decide⟩, SavedInitialBindings19912_19975.hint1592_binding, SavedTraceAssembly.savedClause_initial ⟨1592, by decide⟩, SavedInitialBindings19912_19975.hint1593_binding, SavedTraceAssembly.savedClause_initial ⟨1593, by decide⟩, SavedInitialBindings19912_19975.hint1594_binding, SavedTraceAssembly.savedClause_initial ⟨1594, by decide⟩, SavedInitialBindings19912_19975.hint1595_binding, SavedTraceAssembly.savedClause_initial ⟨1595, by decide⟩, SavedInitialBindings19912_19975.hint1596_binding, SavedTraceAssembly.savedClause_initial ⟨1596, by decide⟩, SavedInitialBindings19912_19975.hint1597_binding, SavedTraceAssembly.savedClause_initial ⟨1597, by decide⟩, SavedInitialBindings19912_19975.hint1598_binding, SavedTraceAssembly.savedClause_initial ⟨1598, by decide⟩, SavedInitialBindings19912_19975.hint1599_binding, SavedTraceAssembly.savedClause_initial ⟨18, by decide⟩, SavedInitialBindings19912_19975.hint19_binding, SavedTraceAssembly.savedClause_initial ⟨13, by decide⟩, SavedInitialBindings19912_19975.hint14_binding, SavedTraceAssembly.savedClause_initial ⟨10632, by decide⟩, SavedInitialBindings19912_19975.hint10633_binding, SavedTraceAssembly.savedClause_initial ⟨10633, by decide⟩, SavedInitialBindings19912_19975.hint10634_binding, SavedTraceAssembly.savedClause_initial ⟨13572, by decide⟩, SavedInitialBindings19912_19975.hint13573_binding] <;> rfl

theorem localFormula19954_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨491, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨491, by decide⟩)) = RupComposition.SavedStep19954Direct.localFormula := by
  rw [mappedHints19954_binding, learnedClause19954_binding]
  rfl

theorem savedLocal19954_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨491, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨491, by decide⟩)) := by
  rw [localFormula19954_binding]
  exact RupComposition.SavedStep19954Direct.saved_local_unsat

/-- Original action19955: learned ordinal492, full trace position984. -/
theorem traceLocation19955_binding :
    SavedTraceAccess.learnedLocation ⟨492, by decide⟩ = (⟨984, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19955_binding :
    traceBlock003[216]? = some (.addRup 19955 #[-11696, 11382] #[9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 13636]) := by
  rfl

theorem learnedAction19955_binding :
    SavedTraceAccess.learnedAction ⟨492, by decide⟩ = .addRup 19955 #[-11696, 11382] #[9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 13636] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19955_binding]
  change (traceBlock003[216]?).getD (.del #[]) = _
  rw [traceAction19955_binding] <;> rfl

theorem learnedHints19955_binding :
    SavedTraceAccess.learnedHints ⟨492, by decide⟩ = #[9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 13636] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19955_binding] <;> rfl

theorem learnedClause19955_binding :
    SavedTraceAccess.learnedClause ⟨492, by decide⟩ = RupComposition.SavedStep19955Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19955_binding] <;> rfl

theorem mappedHints19955_binding :
    (SavedTraceAssembly.savedHintIndices ⟨492, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19955Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨492, by decide⟩ = [9580, 9581, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 572, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 94, 13635] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19955_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨492, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9581, SavedTraceAssembly.savedClause 531, SavedTraceAssembly.savedClause 532, SavedTraceAssembly.savedClause 533, SavedTraceAssembly.savedClause 534, SavedTraceAssembly.savedClause 535, SavedTraceAssembly.savedClause 536, SavedTraceAssembly.savedClause 537, SavedTraceAssembly.savedClause 538, SavedTraceAssembly.savedClause 539, SavedTraceAssembly.savedClause 540, SavedTraceAssembly.savedClause 541, SavedTraceAssembly.savedClause 542, SavedTraceAssembly.savedClause 543, SavedTraceAssembly.savedClause 544, SavedTraceAssembly.savedClause 545, SavedTraceAssembly.savedClause 546, SavedTraceAssembly.savedClause 547, SavedTraceAssembly.savedClause 548, SavedTraceAssembly.savedClause 549, SavedTraceAssembly.savedClause 550, SavedTraceAssembly.savedClause 551, SavedTraceAssembly.savedClause 552, SavedTraceAssembly.savedClause 553, SavedTraceAssembly.savedClause 554, SavedTraceAssembly.savedClause 555, SavedTraceAssembly.savedClause 556, SavedTraceAssembly.savedClause 572, SavedTraceAssembly.savedClause 557, SavedTraceAssembly.savedClause 558, SavedTraceAssembly.savedClause 559, SavedTraceAssembly.savedClause 560, SavedTraceAssembly.savedClause 561, SavedTraceAssembly.savedClause 562, SavedTraceAssembly.savedClause 563, SavedTraceAssembly.savedClause 564, SavedTraceAssembly.savedClause 565, SavedTraceAssembly.savedClause 566, SavedTraceAssembly.savedClause 567, SavedTraceAssembly.savedClause 568, SavedTraceAssembly.savedClause 569, SavedTraceAssembly.savedClause 570, SavedTraceAssembly.savedClause 571, SavedTraceAssembly.savedClause 94, SavedTraceAssembly.savedClause 13635] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19955Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9581, by decide⟩, SavedInitialBindings19912_19975.hint9582_binding, SavedTraceAssembly.savedClause_initial ⟨531, by decide⟩, SavedInitialBindings19912_19975.hint532_binding, SavedTraceAssembly.savedClause_initial ⟨532, by decide⟩, SavedInitialBindings19912_19975.hint533_binding, SavedTraceAssembly.savedClause_initial ⟨533, by decide⟩, SavedInitialBindings19912_19975.hint534_binding, SavedTraceAssembly.savedClause_initial ⟨534, by decide⟩, SavedInitialBindings19912_19975.hint535_binding, SavedTraceAssembly.savedClause_initial ⟨535, by decide⟩, SavedInitialBindings19912_19975.hint536_binding, SavedTraceAssembly.savedClause_initial ⟨536, by decide⟩, SavedInitialBindings19912_19975.hint537_binding, SavedTraceAssembly.savedClause_initial ⟨537, by decide⟩, SavedInitialBindings19912_19975.hint538_binding, SavedTraceAssembly.savedClause_initial ⟨538, by decide⟩, SavedInitialBindings19912_19975.hint539_binding, SavedTraceAssembly.savedClause_initial ⟨539, by decide⟩, SavedInitialBindings19912_19975.hint540_binding, SavedTraceAssembly.savedClause_initial ⟨540, by decide⟩, SavedInitialBindings19912_19975.hint541_binding, SavedTraceAssembly.savedClause_initial ⟨541, by decide⟩, SavedInitialBindings19912_19975.hint542_binding, SavedTraceAssembly.savedClause_initial ⟨542, by decide⟩, SavedInitialBindings19912_19975.hint543_binding, SavedTraceAssembly.savedClause_initial ⟨543, by decide⟩, SavedInitialBindings19912_19975.hint544_binding, SavedTraceAssembly.savedClause_initial ⟨544, by decide⟩, SavedInitialBindings19912_19975.hint545_binding, SavedTraceAssembly.savedClause_initial ⟨545, by decide⟩, SavedInitialBindings19912_19975.hint546_binding, SavedTraceAssembly.savedClause_initial ⟨546, by decide⟩, SavedInitialBindings19912_19975.hint547_binding, SavedTraceAssembly.savedClause_initial ⟨547, by decide⟩, SavedInitialBindings19912_19975.hint548_binding, SavedTraceAssembly.savedClause_initial ⟨548, by decide⟩, SavedInitialBindings19912_19975.hint549_binding, SavedTraceAssembly.savedClause_initial ⟨549, by decide⟩, SavedInitialBindings19912_19975.hint550_binding, SavedTraceAssembly.savedClause_initial ⟨550, by decide⟩, SavedInitialBindings19912_19975.hint551_binding, SavedTraceAssembly.savedClause_initial ⟨551, by decide⟩, SavedInitialBindings19912_19975.hint552_binding, SavedTraceAssembly.savedClause_initial ⟨552, by decide⟩, SavedInitialBindings19912_19975.hint553_binding, SavedTraceAssembly.savedClause_initial ⟨553, by decide⟩, SavedInitialBindings19912_19975.hint554_binding, SavedTraceAssembly.savedClause_initial ⟨554, by decide⟩, SavedInitialBindings19912_19975.hint555_binding, SavedTraceAssembly.savedClause_initial ⟨555, by decide⟩, SavedInitialBindings19912_19975.hint556_binding, SavedTraceAssembly.savedClause_initial ⟨556, by decide⟩, SavedInitialBindings19912_19975.hint557_binding, SavedTraceAssembly.savedClause_initial ⟨572, by decide⟩, SavedInitialBindings19912_19975.hint573_binding, SavedTraceAssembly.savedClause_initial ⟨557, by decide⟩, SavedInitialBindings19912_19975.hint558_binding, SavedTraceAssembly.savedClause_initial ⟨558, by decide⟩, SavedInitialBindings19912_19975.hint559_binding, SavedTraceAssembly.savedClause_initial ⟨559, by decide⟩, SavedInitialBindings19912_19975.hint560_binding, SavedTraceAssembly.savedClause_initial ⟨560, by decide⟩, SavedInitialBindings19912_19975.hint561_binding, SavedTraceAssembly.savedClause_initial ⟨561, by decide⟩, SavedInitialBindings19912_19975.hint562_binding, SavedTraceAssembly.savedClause_initial ⟨562, by decide⟩, SavedInitialBindings19912_19975.hint563_binding, SavedTraceAssembly.savedClause_initial ⟨563, by decide⟩, SavedInitialBindings19912_19975.hint564_binding, SavedTraceAssembly.savedClause_initial ⟨564, by decide⟩, SavedInitialBindings19912_19975.hint565_binding, SavedTraceAssembly.savedClause_initial ⟨565, by decide⟩, SavedInitialBindings19912_19975.hint566_binding, SavedTraceAssembly.savedClause_initial ⟨566, by decide⟩, SavedInitialBindings19912_19975.hint567_binding, SavedTraceAssembly.savedClause_initial ⟨567, by decide⟩, SavedInitialBindings19912_19975.hint568_binding, SavedTraceAssembly.savedClause_initial ⟨568, by decide⟩, SavedInitialBindings19912_19975.hint569_binding, SavedTraceAssembly.savedClause_initial ⟨569, by decide⟩, SavedInitialBindings19912_19975.hint570_binding, SavedTraceAssembly.savedClause_initial ⟨570, by decide⟩, SavedInitialBindings19912_19975.hint571_binding, SavedTraceAssembly.savedClause_initial ⟨571, by decide⟩, SavedInitialBindings19912_19975.hint572_binding, SavedTraceAssembly.savedClause_initial ⟨94, by decide⟩, SavedInitialBindings19912_19975.hint95_binding, SavedTraceAssembly.savedClause_initial ⟨13635, by decide⟩, SavedInitialBindings19912_19975.hint13636_binding] <;> rfl

theorem localFormula19955_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨492, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨492, by decide⟩)) = RupComposition.SavedStep19955Direct.localFormula := by
  rw [mappedHints19955_binding, learnedClause19955_binding]
  rfl

theorem savedLocal19955_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨492, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨492, by decide⟩)) := by
  rw [localFormula19955_binding]
  exact RupComposition.SavedStep19955Direct.saved_local_unsat

/-- Original action19956: learned ordinal493, full trace position986. -/
theorem traceLocation19956_binding :
    SavedTraceAccess.learnedLocation ⟨493, by decide⟩ = (⟨986, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19956_binding :
    traceBlock003[218]? = some (.addRup 19956 #[-11704, 11475] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13663]) := by
  rfl

theorem learnedAction19956_binding :
    SavedTraceAccess.learnedAction ⟨493, by decide⟩ = .addRup 19956 #[-11704, 11475] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13663] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19956_binding]
  change (traceBlock003[218]?).getD (.del #[]) = _
  rw [traceAction19956_binding] <;> rfl

theorem learnedHints19956_binding :
    SavedTraceAccess.learnedHints ⟨493, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13663] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19956_binding] <;> rfl

theorem learnedClause19956_binding :
    SavedTraceAccess.learnedClause ⟨493, by decide⟩ = RupComposition.SavedStep19956Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19956_binding] <;> rfl

theorem mappedHints19956_binding :
    (SavedTraceAssembly.savedHintIndices ⟨493, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19956Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨493, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 13662] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19956_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨493, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 13662] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19956Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨13662, by decide⟩, SavedInitialBindings19912_19975.hint13663_binding] <;> rfl

theorem localFormula19956_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨493, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨493, by decide⟩)) = RupComposition.SavedStep19956Direct.localFormula := by
  rw [mappedHints19956_binding, learnedClause19956_binding]
  rfl

theorem savedLocal19956_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨493, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨493, by decide⟩)) := by
  rw [localFormula19956_binding]
  exact RupComposition.SavedStep19956Direct.saved_local_unsat

/-- Original action19957: learned ordinal494, full trace position988. -/
theorem traceLocation19957_binding :
    SavedTraceAccess.learnedLocation ⟨494, by decide⟩ = (⟨988, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19957_binding :
    traceBlock003[220]? = some (.addRup 19957 #[-11705, 11494] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13664]) := by
  rfl

theorem learnedAction19957_binding :
    SavedTraceAccess.learnedAction ⟨494, by decide⟩ = .addRup 19957 #[-11705, 11494] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13664] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19957_binding]
  change (traceBlock003[220]?).getD (.del #[]) = _
  rw [traceAction19957_binding] <;> rfl

theorem learnedHints19957_binding :
    SavedTraceAccess.learnedHints ⟨494, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13664] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19957_binding] <;> rfl

theorem learnedClause19957_binding :
    SavedTraceAccess.learnedClause ⟨494, by decide⟩ = RupComposition.SavedStep19957Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19957_binding] <;> rfl

theorem mappedHints19957_binding :
    (SavedTraceAssembly.savedHintIndices ⟨494, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19957Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨494, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 13663] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19957_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨494, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 13663] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19957Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨13663, by decide⟩, SavedInitialBindings19912_19975.hint13664_binding] <;> rfl

theorem localFormula19957_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨494, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨494, by decide⟩)) = RupComposition.SavedStep19957Direct.localFormula := by
  rw [mappedHints19957_binding, learnedClause19957_binding]
  rfl

theorem savedLocal19957_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨494, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨494, by decide⟩)) := by
  rw [localFormula19957_binding]
  exact RupComposition.SavedStep19957Direct.saved_local_unsat

/-- Original action19958: learned ordinal495, full trace position990. -/
theorem traceLocation19958_binding :
    SavedTraceAccess.learnedLocation ⟨495, by decide⟩ = (⟨990, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19958_binding :
    traceBlock003[222]? = some (.addRup 19958 #[-11706, 11505] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13717]) := by
  rfl

theorem learnedAction19958_binding :
    SavedTraceAccess.learnedAction ⟨495, by decide⟩ = .addRup 19958 #[-11706, 11505] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13717] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19958_binding]
  change (traceBlock003[222]?).getD (.del #[]) = _
  rw [traceAction19958_binding] <;> rfl

theorem learnedHints19958_binding :
    SavedTraceAccess.learnedHints ⟨495, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13717] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19958_binding] <;> rfl

theorem learnedClause19958_binding :
    SavedTraceAccess.learnedClause ⟨495, by decide⟩ = RupComposition.SavedStep19958Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19958_binding] <;> rfl

theorem mappedHints19958_binding :
    (SavedTraceAssembly.savedHintIndices ⟨495, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19958Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨495, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 13716] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19958_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨495, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 13716] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19958Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨13716, by decide⟩, SavedInitialBindings19912_19975.hint13717_binding] <;> rfl

theorem localFormula19958_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨495, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨495, by decide⟩)) = RupComposition.SavedStep19958Direct.localFormula := by
  rw [mappedHints19958_binding, learnedClause19958_binding]
  rfl

theorem savedLocal19958_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨495, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨495, by decide⟩)) := by
  rw [localFormula19958_binding]
  exact RupComposition.SavedStep19958Direct.saved_local_unsat

/-- Original action19959: learned ordinal496, full trace position992. -/
theorem traceLocation19959_binding :
    SavedTraceAccess.learnedLocation ⟨496, by decide⟩ = (⟨992, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19959_binding :
    traceBlock003[224]? = some (.addRup 19959 #[-11707, 11521] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13726]) := by
  rfl

theorem learnedAction19959_binding :
    SavedTraceAccess.learnedAction ⟨496, by decide⟩ = .addRup 19959 #[-11707, 11521] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13726] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19959_binding]
  change (traceBlock003[224]?).getD (.del #[]) = _
  rw [traceAction19959_binding] <;> rfl

theorem learnedHints19959_binding :
    SavedTraceAccess.learnedHints ⟨496, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13726] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19959_binding] <;> rfl

theorem learnedClause19959_binding :
    SavedTraceAccess.learnedClause ⟨496, by decide⟩ = RupComposition.SavedStep19959Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19959_binding] <;> rfl

theorem mappedHints19959_binding :
    (SavedTraceAssembly.savedHintIndices ⟨496, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19959Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨496, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 13725] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19959_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨496, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 13725] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19959Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨13725, by decide⟩, SavedInitialBindings19912_19975.hint13726_binding] <;> rfl

theorem localFormula19959_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨496, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨496, by decide⟩)) = RupComposition.SavedStep19959Direct.localFormula := by
  rw [mappedHints19959_binding, learnedClause19959_binding]
  rfl

theorem savedLocal19959_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨496, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨496, by decide⟩)) := by
  rw [localFormula19959_binding]
  exact RupComposition.SavedStep19959Direct.saved_local_unsat

/-- Original action19960: learned ordinal497, full trace position994. -/
theorem traceLocation19960_binding :
    SavedTraceAccess.learnedLocation ⟨497, by decide⟩ = (⟨994, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19960_binding :
    traceBlock003[226]? = some (.addRup 19960 #[-11708, 11527] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13747]) := by
  rfl

theorem learnedAction19960_binding :
    SavedTraceAccess.learnedAction ⟨497, by decide⟩ = .addRup 19960 #[-11708, 11527] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13747] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19960_binding]
  change (traceBlock003[226]?).getD (.del #[]) = _
  rw [traceAction19960_binding] <;> rfl

theorem learnedHints19960_binding :
    SavedTraceAccess.learnedHints ⟨497, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13747] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19960_binding] <;> rfl

theorem learnedClause19960_binding :
    SavedTraceAccess.learnedClause ⟨497, by decide⟩ = RupComposition.SavedStep19960Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19960_binding] <;> rfl

theorem mappedHints19960_binding :
    (SavedTraceAssembly.savedHintIndices ⟨497, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19960Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨497, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 13746] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19960_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨497, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 13746] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19960Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨13746, by decide⟩, SavedInitialBindings19912_19975.hint13747_binding] <;> rfl

theorem localFormula19960_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨497, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨497, by decide⟩)) = RupComposition.SavedStep19960Direct.localFormula := by
  rw [mappedHints19960_binding, learnedClause19960_binding]
  rfl

theorem savedLocal19960_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨497, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨497, by decide⟩)) := by
  rw [localFormula19960_binding]
  exact RupComposition.SavedStep19960Direct.saved_local_unsat

/-- Original action19961: learned ordinal498, full trace position996. -/
theorem traceLocation19961_binding :
    SavedTraceAccess.learnedLocation ⟨498, by decide⟩ = (⟨996, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19961_binding :
    traceBlock003[228]? = some (.addRup 19961 #[-11710, 11559] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13844]) := by
  rfl

theorem learnedAction19961_binding :
    SavedTraceAccess.learnedAction ⟨498, by decide⟩ = .addRup 19961 #[-11710, 11559] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13844] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19961_binding]
  change (traceBlock003[228]?).getD (.del #[]) = _
  rw [traceAction19961_binding] <;> rfl

theorem learnedHints19961_binding :
    SavedTraceAccess.learnedHints ⟨498, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13844] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19961_binding] <;> rfl

theorem learnedClause19961_binding :
    SavedTraceAccess.learnedClause ⟨498, by decide⟩ = RupComposition.SavedStep19961Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19961_binding] <;> rfl

theorem mappedHints19961_binding :
    (SavedTraceAssembly.savedHintIndices ⟨498, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19961Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨498, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 13843] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19961_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨498, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 13843] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19961Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨13843, by decide⟩, SavedInitialBindings19912_19975.hint13844_binding] <;> rfl

theorem localFormula19961_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨498, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨498, by decide⟩)) = RupComposition.SavedStep19961Direct.localFormula := by
  rw [mappedHints19961_binding, learnedClause19961_binding]
  rfl

theorem savedLocal19961_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨498, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨498, by decide⟩)) := by
  rw [localFormula19961_binding]
  exact RupComposition.SavedStep19961Direct.saved_local_unsat

/-- Original action19962: learned ordinal499, full trace position998. -/
theorem traceLocation19962_binding :
    SavedTraceAccess.learnedLocation ⟨499, by decide⟩ = (⟨998, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19962_binding :
    traceBlock003[230]? = some (.addRup 19962 #[-11715, 11633] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13868]) := by
  rfl

theorem learnedAction19962_binding :
    SavedTraceAccess.learnedAction ⟨499, by decide⟩ = .addRup 19962 #[-11715, 11633] #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13868] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19962_binding]
  change (traceBlock003[230]?).getD (.del #[]) = _
  rw [traceAction19962_binding] <;> rfl

theorem learnedHints19962_binding :
    SavedTraceAccess.learnedHints ⟨499, by decide⟩ = #[9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13868] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19962_binding] <;> rfl

theorem learnedClause19962_binding :
    SavedTraceAccess.learnedClause ⟨499, by decide⟩ = RupComposition.SavedStep19962Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19962_binding] <;> rfl

theorem mappedHints19962_binding :
    (SavedTraceAssembly.savedHintIndices ⟨499, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19962Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨499, by decide⟩ = [9579, 9590, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 171, 13867] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19962_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨499, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 9579, SavedTraceAssembly.savedClause 9590, SavedTraceAssembly.savedClause 358, SavedTraceAssembly.savedClause 359, SavedTraceAssembly.savedClause 360, SavedTraceAssembly.savedClause 361, SavedTraceAssembly.savedClause 362, SavedTraceAssembly.savedClause 363, SavedTraceAssembly.savedClause 364, SavedTraceAssembly.savedClause 365, SavedTraceAssembly.savedClause 366, SavedTraceAssembly.savedClause 367, SavedTraceAssembly.savedClause 368, SavedTraceAssembly.savedClause 369, SavedTraceAssembly.savedClause 370, SavedTraceAssembly.savedClause 371, SavedTraceAssembly.savedClause 372, SavedTraceAssembly.savedClause 373, SavedTraceAssembly.savedClause 374, SavedTraceAssembly.savedClause 375, SavedTraceAssembly.savedClause 376, SavedTraceAssembly.savedClause 377, SavedTraceAssembly.savedClause 378, SavedTraceAssembly.savedClause 379, SavedTraceAssembly.savedClause 380, SavedTraceAssembly.savedClause 381, SavedTraceAssembly.savedClause 382, SavedTraceAssembly.savedClause 383, SavedTraceAssembly.savedClause 384, SavedTraceAssembly.savedClause 385, SavedTraceAssembly.savedClause 386, SavedTraceAssembly.savedClause 387, SavedTraceAssembly.savedClause 388, SavedTraceAssembly.savedClause 389, SavedTraceAssembly.savedClause 390, SavedTraceAssembly.savedClause 391, SavedTraceAssembly.savedClause 392, SavedTraceAssembly.savedClause 393, SavedTraceAssembly.savedClause 394, SavedTraceAssembly.savedClause 395, SavedTraceAssembly.savedClause 396, SavedTraceAssembly.savedClause 397, SavedTraceAssembly.savedClause 398, SavedTraceAssembly.savedClause 399, SavedTraceAssembly.savedClause 171, SavedTraceAssembly.savedClause 13867] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19962Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨9579, by decide⟩, SavedInitialBindings19912_19975.hint9580_binding, SavedTraceAssembly.savedClause_initial ⟨9590, by decide⟩, SavedInitialBindings19912_19975.hint9591_binding, SavedTraceAssembly.savedClause_initial ⟨358, by decide⟩, SavedInitialBindings19912_19975.hint359_binding, SavedTraceAssembly.savedClause_initial ⟨359, by decide⟩, SavedInitialBindings19912_19975.hint360_binding, SavedTraceAssembly.savedClause_initial ⟨360, by decide⟩, SavedInitialBindings19912_19975.hint361_binding, SavedTraceAssembly.savedClause_initial ⟨361, by decide⟩, SavedInitialBindings19912_19975.hint362_binding, SavedTraceAssembly.savedClause_initial ⟨362, by decide⟩, SavedInitialBindings19912_19975.hint363_binding, SavedTraceAssembly.savedClause_initial ⟨363, by decide⟩, SavedInitialBindings19912_19975.hint364_binding, SavedTraceAssembly.savedClause_initial ⟨364, by decide⟩, SavedInitialBindings19912_19975.hint365_binding, SavedTraceAssembly.savedClause_initial ⟨365, by decide⟩, SavedInitialBindings19912_19975.hint366_binding, SavedTraceAssembly.savedClause_initial ⟨366, by decide⟩, SavedInitialBindings19912_19975.hint367_binding, SavedTraceAssembly.savedClause_initial ⟨367, by decide⟩, SavedInitialBindings19912_19975.hint368_binding, SavedTraceAssembly.savedClause_initial ⟨368, by decide⟩, SavedInitialBindings19912_19975.hint369_binding, SavedTraceAssembly.savedClause_initial ⟨369, by decide⟩, SavedInitialBindings19912_19975.hint370_binding, SavedTraceAssembly.savedClause_initial ⟨370, by decide⟩, SavedInitialBindings19912_19975.hint371_binding, SavedTraceAssembly.savedClause_initial ⟨371, by decide⟩, SavedInitialBindings19912_19975.hint372_binding, SavedTraceAssembly.savedClause_initial ⟨372, by decide⟩, SavedInitialBindings19912_19975.hint373_binding, SavedTraceAssembly.savedClause_initial ⟨373, by decide⟩, SavedInitialBindings19912_19975.hint374_binding, SavedTraceAssembly.savedClause_initial ⟨374, by decide⟩, SavedInitialBindings19912_19975.hint375_binding, SavedTraceAssembly.savedClause_initial ⟨375, by decide⟩, SavedInitialBindings19912_19975.hint376_binding, SavedTraceAssembly.savedClause_initial ⟨376, by decide⟩, SavedInitialBindings19912_19975.hint377_binding, SavedTraceAssembly.savedClause_initial ⟨377, by decide⟩, SavedInitialBindings19912_19975.hint378_binding, SavedTraceAssembly.savedClause_initial ⟨378, by decide⟩, SavedInitialBindings19912_19975.hint379_binding, SavedTraceAssembly.savedClause_initial ⟨379, by decide⟩, SavedInitialBindings19912_19975.hint380_binding, SavedTraceAssembly.savedClause_initial ⟨380, by decide⟩, SavedInitialBindings19912_19975.hint381_binding, SavedTraceAssembly.savedClause_initial ⟨381, by decide⟩, SavedInitialBindings19912_19975.hint382_binding, SavedTraceAssembly.savedClause_initial ⟨382, by decide⟩, SavedInitialBindings19912_19975.hint383_binding, SavedTraceAssembly.savedClause_initial ⟨383, by decide⟩, SavedInitialBindings19912_19975.hint384_binding, SavedTraceAssembly.savedClause_initial ⟨384, by decide⟩, SavedInitialBindings19912_19975.hint385_binding, SavedTraceAssembly.savedClause_initial ⟨385, by decide⟩, SavedInitialBindings19912_19975.hint386_binding, SavedTraceAssembly.savedClause_initial ⟨386, by decide⟩, SavedInitialBindings19912_19975.hint387_binding, SavedTraceAssembly.savedClause_initial ⟨387, by decide⟩, SavedInitialBindings19912_19975.hint388_binding, SavedTraceAssembly.savedClause_initial ⟨388, by decide⟩, SavedInitialBindings19912_19975.hint389_binding, SavedTraceAssembly.savedClause_initial ⟨389, by decide⟩, SavedInitialBindings19912_19975.hint390_binding, SavedTraceAssembly.savedClause_initial ⟨390, by decide⟩, SavedInitialBindings19912_19975.hint391_binding, SavedTraceAssembly.savedClause_initial ⟨391, by decide⟩, SavedInitialBindings19912_19975.hint392_binding, SavedTraceAssembly.savedClause_initial ⟨392, by decide⟩, SavedInitialBindings19912_19975.hint393_binding, SavedTraceAssembly.savedClause_initial ⟨393, by decide⟩, SavedInitialBindings19912_19975.hint394_binding, SavedTraceAssembly.savedClause_initial ⟨394, by decide⟩, SavedInitialBindings19912_19975.hint395_binding, SavedTraceAssembly.savedClause_initial ⟨395, by decide⟩, SavedInitialBindings19912_19975.hint396_binding, SavedTraceAssembly.savedClause_initial ⟨396, by decide⟩, SavedInitialBindings19912_19975.hint397_binding, SavedTraceAssembly.savedClause_initial ⟨397, by decide⟩, SavedInitialBindings19912_19975.hint398_binding, SavedTraceAssembly.savedClause_initial ⟨398, by decide⟩, SavedInitialBindings19912_19975.hint399_binding, SavedTraceAssembly.savedClause_initial ⟨399, by decide⟩, SavedInitialBindings19912_19975.hint400_binding, SavedTraceAssembly.savedClause_initial ⟨171, by decide⟩, SavedInitialBindings19912_19975.hint172_binding, SavedTraceAssembly.savedClause_initial ⟨13867, by decide⟩, SavedInitialBindings19912_19975.hint13868_binding] <;> rfl

theorem localFormula19962_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨499, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨499, by decide⟩)) = RupComposition.SavedStep19962Direct.localFormula := by
  rw [mappedHints19962_binding, learnedClause19962_binding]
  rfl

theorem savedLocal19962_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨499, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨499, by decide⟩)) := by
  rw [localFormula19962_binding]
  exact RupComposition.SavedStep19962Direct.saved_local_unsat

/-- Original action19963: learned ordinal500, full trace position1000. -/
theorem traceLocation19963_binding :
    SavedTraceAccess.learnedLocation ⟨500, by decide⟩ = (⟨1000, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19963_binding :
    traceBlock003[232]? = some (.addRup 19963 #[-10407, 11736] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13903]) := by
  rfl

theorem learnedAction19963_binding :
    SavedTraceAccess.learnedAction ⟨500, by decide⟩ = .addRup 19963 #[-10407, 11736] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13903] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19963_binding]
  change (traceBlock003[232]?).getD (.del #[]) = _
  rw [traceAction19963_binding] <;> rfl

theorem learnedHints19963_binding :
    SavedTraceAccess.learnedHints ⟨500, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13903] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19963_binding] <;> rfl

theorem learnedClause19963_binding :
    SavedTraceAccess.learnedClause ⟨500, by decide⟩ = RupComposition.SavedStep19963Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19963_binding] <;> rfl

theorem mappedHints19963_binding :
    (SavedTraceAssembly.savedHintIndices ⟨500, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19963Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨500, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13902] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19963_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨500, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13902] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19963Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13902, by decide⟩, SavedInitialBindings19912_19975.hint13903_binding] <;> rfl

theorem localFormula19963_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨500, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨500, by decide⟩)) = RupComposition.SavedStep19963Direct.localFormula := by
  rw [mappedHints19963_binding, learnedClause19963_binding]
  rfl

theorem savedLocal19963_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨500, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨500, by decide⟩)) := by
  rw [localFormula19963_binding]
  exact RupComposition.SavedStep19963Direct.saved_local_unsat

/-- Original action19964: learned ordinal501, full trace position1002. -/
theorem traceLocation19964_binding :
    SavedTraceAccess.learnedLocation ⟨501, by decide⟩ = (⟨1002, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19964_binding :
    traceBlock003[234]? = some (.addRup 19964 #[-10408, 11738] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13904]) := by
  rfl

theorem learnedAction19964_binding :
    SavedTraceAccess.learnedAction ⟨501, by decide⟩ = .addRup 19964 #[-10408, 11738] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13904] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19964_binding]
  change (traceBlock003[234]?).getD (.del #[]) = _
  rw [traceAction19964_binding] <;> rfl

theorem learnedHints19964_binding :
    SavedTraceAccess.learnedHints ⟨501, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13904] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19964_binding] <;> rfl

theorem learnedClause19964_binding :
    SavedTraceAccess.learnedClause ⟨501, by decide⟩ = RupComposition.SavedStep19964Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19964_binding] <;> rfl

theorem mappedHints19964_binding :
    (SavedTraceAssembly.savedHintIndices ⟨501, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19964Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨501, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13903] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19964_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨501, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13903] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19964Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13903, by decide⟩, SavedInitialBindings19912_19975.hint13904_binding] <;> rfl

theorem localFormula19964_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨501, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨501, by decide⟩)) = RupComposition.SavedStep19964Direct.localFormula := by
  rw [mappedHints19964_binding, learnedClause19964_binding]
  rfl

theorem savedLocal19964_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨501, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨501, by decide⟩)) := by
  rw [localFormula19964_binding]
  exact RupComposition.SavedStep19964Direct.saved_local_unsat

/-- Original action19965: learned ordinal502, full trace position1004. -/
theorem traceLocation19965_binding :
    SavedTraceAccess.learnedLocation ⟨502, by decide⟩ = (⟨1004, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19965_binding :
    traceBlock003[236]? = some (.addRup 19965 #[-10409, 11742] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13905]) := by
  rfl

theorem learnedAction19965_binding :
    SavedTraceAccess.learnedAction ⟨502, by decide⟩ = .addRup 19965 #[-10409, 11742] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13905] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19965_binding]
  change (traceBlock003[236]?).getD (.del #[]) = _
  rw [traceAction19965_binding] <;> rfl

theorem learnedHints19965_binding :
    SavedTraceAccess.learnedHints ⟨502, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13905] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19965_binding] <;> rfl

theorem learnedClause19965_binding :
    SavedTraceAccess.learnedClause ⟨502, by decide⟩ = RupComposition.SavedStep19965Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19965_binding] <;> rfl

theorem mappedHints19965_binding :
    (SavedTraceAssembly.savedHintIndices ⟨502, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19965Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨502, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13904] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19965_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨502, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13904] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19965Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13904, by decide⟩, SavedInitialBindings19912_19975.hint13905_binding] <;> rfl

theorem localFormula19965_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨502, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨502, by decide⟩)) = RupComposition.SavedStep19965Direct.localFormula := by
  rw [mappedHints19965_binding, learnedClause19965_binding]
  rfl

theorem savedLocal19965_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨502, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨502, by decide⟩)) := by
  rw [localFormula19965_binding]
  exact RupComposition.SavedStep19965Direct.saved_local_unsat

/-- Original action19966: learned ordinal503, full trace position1006. -/
theorem traceLocation19966_binding :
    SavedTraceAccess.learnedLocation ⟨503, by decide⟩ = (⟨1006, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19966_binding :
    traceBlock003[238]? = some (.addRup 19966 #[-10410, 11745] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13906]) := by
  rfl

theorem learnedAction19966_binding :
    SavedTraceAccess.learnedAction ⟨503, by decide⟩ = .addRup 19966 #[-10410, 11745] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13906] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19966_binding]
  change (traceBlock003[238]?).getD (.del #[]) = _
  rw [traceAction19966_binding] <;> rfl

theorem learnedHints19966_binding :
    SavedTraceAccess.learnedHints ⟨503, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13906] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19966_binding] <;> rfl

theorem learnedClause19966_binding :
    SavedTraceAccess.learnedClause ⟨503, by decide⟩ = RupComposition.SavedStep19966Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19966_binding] <;> rfl

theorem mappedHints19966_binding :
    (SavedTraceAssembly.savedHintIndices ⟨503, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19966Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨503, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13905] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19966_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨503, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13905] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19966Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13905, by decide⟩, SavedInitialBindings19912_19975.hint13906_binding] <;> rfl

theorem localFormula19966_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨503, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨503, by decide⟩)) = RupComposition.SavedStep19966Direct.localFormula := by
  rw [mappedHints19966_binding, learnedClause19966_binding]
  rfl

theorem savedLocal19966_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨503, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨503, by decide⟩)) := by
  rw [localFormula19966_binding]
  exact RupComposition.SavedStep19966Direct.saved_local_unsat

/-- Original action19967: learned ordinal504, full trace position1008. -/
theorem traceLocation19967_binding :
    SavedTraceAccess.learnedLocation ⟨504, by decide⟩ = (⟨1008, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19967_binding :
    traceBlock003[240]? = some (.addRup 19967 #[-10411, 11749] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13907]) := by
  rfl

theorem learnedAction19967_binding :
    SavedTraceAccess.learnedAction ⟨504, by decide⟩ = .addRup 19967 #[-10411, 11749] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13907] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19967_binding]
  change (traceBlock003[240]?).getD (.del #[]) = _
  rw [traceAction19967_binding] <;> rfl

theorem learnedHints19967_binding :
    SavedTraceAccess.learnedHints ⟨504, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13907] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19967_binding] <;> rfl

theorem learnedClause19967_binding :
    SavedTraceAccess.learnedClause ⟨504, by decide⟩ = RupComposition.SavedStep19967Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19967_binding] <;> rfl

theorem mappedHints19967_binding :
    (SavedTraceAssembly.savedHintIndices ⟨504, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19967Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨504, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13906] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19967_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨504, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13906] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19967Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13906, by decide⟩, SavedInitialBindings19912_19975.hint13907_binding] <;> rfl

theorem localFormula19967_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨504, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨504, by decide⟩)) = RupComposition.SavedStep19967Direct.localFormula := by
  rw [mappedHints19967_binding, learnedClause19967_binding]
  rfl

theorem savedLocal19967_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨504, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨504, by decide⟩)) := by
  rw [localFormula19967_binding]
  exact RupComposition.SavedStep19967Direct.saved_local_unsat

/-- Original action19968: learned ordinal505, full trace position1010. -/
theorem traceLocation19968_binding :
    SavedTraceAccess.learnedLocation ⟨505, by decide⟩ = (⟨1010, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19968_binding :
    traceBlock003[242]? = some (.addRup 19968 #[-10412, 11753] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13908]) := by
  rfl

theorem learnedAction19968_binding :
    SavedTraceAccess.learnedAction ⟨505, by decide⟩ = .addRup 19968 #[-10412, 11753] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13908] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19968_binding]
  change (traceBlock003[242]?).getD (.del #[]) = _
  rw [traceAction19968_binding] <;> rfl

theorem learnedHints19968_binding :
    SavedTraceAccess.learnedHints ⟨505, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13908] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19968_binding] <;> rfl

theorem learnedClause19968_binding :
    SavedTraceAccess.learnedClause ⟨505, by decide⟩ = RupComposition.SavedStep19968Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19968_binding] <;> rfl

theorem mappedHints19968_binding :
    (SavedTraceAssembly.savedHintIndices ⟨505, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19968Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨505, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13907] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19968_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨505, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13907] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19968Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13907, by decide⟩, SavedInitialBindings19912_19975.hint13908_binding] <;> rfl

theorem localFormula19968_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨505, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨505, by decide⟩)) = RupComposition.SavedStep19968Direct.localFormula := by
  rw [mappedHints19968_binding, learnedClause19968_binding]
  rfl

theorem savedLocal19968_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨505, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨505, by decide⟩)) := by
  rw [localFormula19968_binding]
  exact RupComposition.SavedStep19968Direct.saved_local_unsat

/-- Original action19969: learned ordinal506, full trace position1012. -/
theorem traceLocation19969_binding :
    SavedTraceAccess.learnedLocation ⟨506, by decide⟩ = (⟨1012, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19969_binding :
    traceBlock003[244]? = some (.addRup 19969 #[-10413, 11757] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13909]) := by
  rfl

theorem learnedAction19969_binding :
    SavedTraceAccess.learnedAction ⟨506, by decide⟩ = .addRup 19969 #[-10413, 11757] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13909] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19969_binding]
  change (traceBlock003[244]?).getD (.del #[]) = _
  rw [traceAction19969_binding] <;> rfl

theorem learnedHints19969_binding :
    SavedTraceAccess.learnedHints ⟨506, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13909] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19969_binding] <;> rfl

theorem learnedClause19969_binding :
    SavedTraceAccess.learnedClause ⟨506, by decide⟩ = RupComposition.SavedStep19969Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19969_binding] <;> rfl

theorem mappedHints19969_binding :
    (SavedTraceAssembly.savedHintIndices ⟨506, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19969Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨506, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13908] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19969_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨506, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13908] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19969Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13908, by decide⟩, SavedInitialBindings19912_19975.hint13909_binding] <;> rfl

theorem localFormula19969_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨506, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨506, by decide⟩)) = RupComposition.SavedStep19969Direct.localFormula := by
  rw [mappedHints19969_binding, learnedClause19969_binding]
  rfl

theorem savedLocal19969_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨506, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨506, by decide⟩)) := by
  rw [localFormula19969_binding]
  exact RupComposition.SavedStep19969Direct.saved_local_unsat

/-- Original action19970: learned ordinal507, full trace position1014. -/
theorem traceLocation19970_binding :
    SavedTraceAccess.learnedLocation ⟨507, by decide⟩ = (⟨1014, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19970_binding :
    traceBlock003[246]? = some (.addRup 19970 #[-10414, 11758] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13910]) := by
  rfl

theorem learnedAction19970_binding :
    SavedTraceAccess.learnedAction ⟨507, by decide⟩ = .addRup 19970 #[-10414, 11758] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13910] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19970_binding]
  change (traceBlock003[246]?).getD (.del #[]) = _
  rw [traceAction19970_binding] <;> rfl

theorem learnedHints19970_binding :
    SavedTraceAccess.learnedHints ⟨507, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13910] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19970_binding] <;> rfl

theorem learnedClause19970_binding :
    SavedTraceAccess.learnedClause ⟨507, by decide⟩ = RupComposition.SavedStep19970Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19970_binding] <;> rfl

theorem mappedHints19970_binding :
    (SavedTraceAssembly.savedHintIndices ⟨507, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19970Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨507, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13909] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19970_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨507, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13909] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19970Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13909, by decide⟩, SavedInitialBindings19912_19975.hint13910_binding] <;> rfl

theorem localFormula19970_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨507, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨507, by decide⟩)) = RupComposition.SavedStep19970Direct.localFormula := by
  rw [mappedHints19970_binding, learnedClause19970_binding]
  rfl

theorem savedLocal19970_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨507, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨507, by decide⟩)) := by
  rw [localFormula19970_binding]
  exact RupComposition.SavedStep19970Direct.saved_local_unsat

/-- Original action19971: learned ordinal508, full trace position1016. -/
theorem traceLocation19971_binding :
    SavedTraceAccess.learnedLocation ⟨508, by decide⟩ = (⟨1016, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19971_binding :
    traceBlock003[248]? = some (.addRup 19971 #[-10415, 11761] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13911]) := by
  rfl

theorem learnedAction19971_binding :
    SavedTraceAccess.learnedAction ⟨508, by decide⟩ = .addRup 19971 #[-10415, 11761] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13911] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19971_binding]
  change (traceBlock003[248]?).getD (.del #[]) = _
  rw [traceAction19971_binding] <;> rfl

theorem learnedHints19971_binding :
    SavedTraceAccess.learnedHints ⟨508, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13911] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19971_binding] <;> rfl

theorem learnedClause19971_binding :
    SavedTraceAccess.learnedClause ⟨508, by decide⟩ = RupComposition.SavedStep19971Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19971_binding] <;> rfl

theorem mappedHints19971_binding :
    (SavedTraceAssembly.savedHintIndices ⟨508, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19971Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨508, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13910] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19971_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨508, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13910] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19971Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13910, by decide⟩, SavedInitialBindings19912_19975.hint13911_binding] <;> rfl

theorem localFormula19971_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨508, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨508, by decide⟩)) = RupComposition.SavedStep19971Direct.localFormula := by
  rw [mappedHints19971_binding, learnedClause19971_binding]
  rfl

theorem savedLocal19971_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨508, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨508, by decide⟩)) := by
  rw [localFormula19971_binding]
  exact RupComposition.SavedStep19971Direct.saved_local_unsat

/-- Original action19972: learned ordinal509, full trace position1018. -/
theorem traceLocation19972_binding :
    SavedTraceAccess.learnedLocation ⟨509, by decide⟩ = (⟨1018, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19972_binding :
    traceBlock003[250]? = some (.addRup 19972 #[-10416, 11763] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13912]) := by
  rfl

theorem learnedAction19972_binding :
    SavedTraceAccess.learnedAction ⟨509, by decide⟩ = .addRup 19972 #[-10416, 11763] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13912] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19972_binding]
  change (traceBlock003[250]?).getD (.del #[]) = _
  rw [traceAction19972_binding] <;> rfl

theorem learnedHints19972_binding :
    SavedTraceAccess.learnedHints ⟨509, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13912] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19972_binding] <;> rfl

theorem learnedClause19972_binding :
    SavedTraceAccess.learnedClause ⟨509, by decide⟩ = RupComposition.SavedStep19972Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19972_binding] <;> rfl

theorem mappedHints19972_binding :
    (SavedTraceAssembly.savedHintIndices ⟨509, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19972Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨509, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13911] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19972_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨509, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13911] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19972Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13911, by decide⟩, SavedInitialBindings19912_19975.hint13912_binding] <;> rfl

theorem localFormula19972_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨509, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨509, by decide⟩)) = RupComposition.SavedStep19972Direct.localFormula := by
  rw [mappedHints19972_binding, learnedClause19972_binding]
  rfl

theorem savedLocal19972_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨509, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨509, by decide⟩)) := by
  rw [localFormula19972_binding]
  exact RupComposition.SavedStep19972Direct.saved_local_unsat

/-- Original action19973: learned ordinal510, full trace position1020. -/
theorem traceLocation19973_binding :
    SavedTraceAccess.learnedLocation ⟨510, by decide⟩ = (⟨1020, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19973_binding :
    traceBlock003[252]? = some (.addRup 19973 #[-10417, 11765] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13913]) := by
  rfl

theorem learnedAction19973_binding :
    SavedTraceAccess.learnedAction ⟨510, by decide⟩ = .addRup 19973 #[-10417, 11765] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13913] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19973_binding]
  change (traceBlock003[252]?).getD (.del #[]) = _
  rw [traceAction19973_binding] <;> rfl

theorem learnedHints19973_binding :
    SavedTraceAccess.learnedHints ⟨510, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13913] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19973_binding] <;> rfl

theorem learnedClause19973_binding :
    SavedTraceAccess.learnedClause ⟨510, by decide⟩ = RupComposition.SavedStep19973Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19973_binding] <;> rfl

theorem mappedHints19973_binding :
    (SavedTraceAssembly.savedHintIndices ⟨510, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19973Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨510, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13912] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19973_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨510, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13912] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19973Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13912, by decide⟩, SavedInitialBindings19912_19975.hint13913_binding] <;> rfl

theorem localFormula19973_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨510, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨510, by decide⟩)) = RupComposition.SavedStep19973Direct.localFormula := by
  rw [mappedHints19973_binding, learnedClause19973_binding]
  rfl

theorem savedLocal19973_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨510, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨510, by decide⟩)) := by
  rw [localFormula19973_binding]
  exact RupComposition.SavedStep19973Direct.saved_local_unsat

/-- Original action19974: learned ordinal511, full trace position1022. -/
theorem traceLocation19974_binding :
    SavedTraceAccess.learnedLocation ⟨511, by decide⟩ = (⟨1022, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19974_binding :
    traceBlock003[254]? = some (.addRup 19974 #[-10418, 11769] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13914]) := by
  rfl

theorem learnedAction19974_binding :
    SavedTraceAccess.learnedAction ⟨511, by decide⟩ = .addRup 19974 #[-10418, 11769] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13914] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19974_binding]
  change (traceBlock003[254]?).getD (.del #[]) = _
  rw [traceAction19974_binding] <;> rfl

theorem learnedHints19974_binding :
    SavedTraceAccess.learnedHints ⟨511, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13914] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19974_binding] <;> rfl

theorem learnedClause19974_binding :
    SavedTraceAccess.learnedClause ⟨511, by decide⟩ = RupComposition.SavedStep19974Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19974_binding] <;> rfl

theorem mappedHints19974_binding :
    (SavedTraceAssembly.savedHintIndices ⟨511, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19974Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨511, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13913] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19974_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨511, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13913] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19974Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13913, by decide⟩, SavedInitialBindings19912_19975.hint13914_binding] <;> rfl

theorem localFormula19974_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨511, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨511, by decide⟩)) = RupComposition.SavedStep19974Direct.localFormula := by
  rw [mappedHints19974_binding, learnedClause19974_binding]
  rfl

theorem savedLocal19974_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨511, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨511, by decide⟩)) := by
  rw [localFormula19974_binding]
  exact RupComposition.SavedStep19974Direct.saved_local_unsat

/-- Original action19975: learned ordinal512, full trace position1024. -/
theorem traceLocation19975_binding :
    SavedTraceAccess.learnedLocation ⟨512, by decide⟩ = (⟨1024, by decide⟩ : Fin 22118) := by
  apply Fin.ext
  rfl

theorem traceAction19975_binding :
    traceBlock004[0]? = some (.addRup 19975 #[-10419, 11774] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13915]) := by
  rfl

theorem learnedAction19975_binding :
    SavedTraceAccess.learnedAction ⟨512, by decide⟩ = .addRup 19975 #[-10419, 11774] #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13915] := by
  unfold SavedTraceAccess.learnedAction
  rw [traceLocation19975_binding]
  change (traceBlock004[0]?).getD (.del #[]) = _
  rw [traceAction19975_binding] <;> rfl

theorem learnedHints19975_binding :
    SavedTraceAccess.learnedHints ⟨512, by decide⟩ = #[272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13915] := by
  unfold SavedTraceAccess.learnedHints
  rw [learnedAction19975_binding] <;> rfl

theorem learnedClause19975_binding :
    SavedTraceAccess.learnedClause ⟨512, by decide⟩ = RupComposition.SavedStep19975Direct.savedLearned := by
  unfold SavedTraceAccess.learnedClause
  rw [learnedAction19975_binding] <;> rfl

theorem mappedHints19975_binding :
    (SavedTraceAssembly.savedHintIndices ⟨512, by decide⟩).map SavedTraceAssembly.savedClause =
      RupComposition.SavedStep19975Direct.savedHints := by
  have hi : SavedTraceAssembly.savedHintIndices ⟨512, by decide⟩ = [271, 616, 2337, 9580, 9591, 2336, 614, 593, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 87, 13914] := by
    unfold SavedTraceAssembly.savedHintIndices
    rw [learnedHints19975_binding] <;> rfl
  calc
    (SavedTraceAssembly.savedHintIndices ⟨512, by decide⟩).map SavedTraceAssembly.savedClause =
        [SavedTraceAssembly.savedClause 271, SavedTraceAssembly.savedClause 616, SavedTraceAssembly.savedClause 2337, SavedTraceAssembly.savedClause 9580, SavedTraceAssembly.savedClause 9591, SavedTraceAssembly.savedClause 2336, SavedTraceAssembly.savedClause 614, SavedTraceAssembly.savedClause 593, SavedTraceAssembly.savedClause 573, SavedTraceAssembly.savedClause 574, SavedTraceAssembly.savedClause 575, SavedTraceAssembly.savedClause 576, SavedTraceAssembly.savedClause 577, SavedTraceAssembly.savedClause 578, SavedTraceAssembly.savedClause 579, SavedTraceAssembly.savedClause 580, SavedTraceAssembly.savedClause 581, SavedTraceAssembly.savedClause 582, SavedTraceAssembly.savedClause 583, SavedTraceAssembly.savedClause 584, SavedTraceAssembly.savedClause 585, SavedTraceAssembly.savedClause 586, SavedTraceAssembly.savedClause 587, SavedTraceAssembly.savedClause 588, SavedTraceAssembly.savedClause 589, SavedTraceAssembly.savedClause 590, SavedTraceAssembly.savedClause 591, SavedTraceAssembly.savedClause 592, SavedTraceAssembly.savedClause 594, SavedTraceAssembly.savedClause 595, SavedTraceAssembly.savedClause 596, SavedTraceAssembly.savedClause 597, SavedTraceAssembly.savedClause 598, SavedTraceAssembly.savedClause 599, SavedTraceAssembly.savedClause 600, SavedTraceAssembly.savedClause 601, SavedTraceAssembly.savedClause 602, SavedTraceAssembly.savedClause 603, SavedTraceAssembly.savedClause 604, SavedTraceAssembly.savedClause 605, SavedTraceAssembly.savedClause 606, SavedTraceAssembly.savedClause 607, SavedTraceAssembly.savedClause 608, SavedTraceAssembly.savedClause 609, SavedTraceAssembly.savedClause 610, SavedTraceAssembly.savedClause 611, SavedTraceAssembly.savedClause 612, SavedTraceAssembly.savedClause 613, SavedTraceAssembly.savedClause 87, SavedTraceAssembly.savedClause 13914] :=
      congrArg (List.map SavedTraceAssembly.savedClause) hi
    _ = RupComposition.SavedStep19975Direct.savedHints := by
      simp only [SavedTraceAssembly.savedClause_initial ⟨271, by decide⟩, SavedInitialBindings19912_19975.hint272_binding, SavedTraceAssembly.savedClause_initial ⟨616, by decide⟩, SavedInitialBindings19912_19975.hint617_binding, SavedTraceAssembly.savedClause_initial ⟨2337, by decide⟩, SavedInitialBindings19912_19975.hint2338_binding, SavedTraceAssembly.savedClause_initial ⟨9580, by decide⟩, SavedInitialBindings19912_19975.hint9581_binding, SavedTraceAssembly.savedClause_initial ⟨9591, by decide⟩, SavedInitialBindings19912_19975.hint9592_binding, SavedTraceAssembly.savedClause_initial ⟨2336, by decide⟩, SavedInitialBindings19912_19975.hint2337_binding, SavedTraceAssembly.savedClause_initial ⟨614, by decide⟩, SavedInitialBindings19912_19975.hint615_binding, SavedTraceAssembly.savedClause_initial ⟨593, by decide⟩, SavedInitialBindings19912_19975.hint594_binding, SavedTraceAssembly.savedClause_initial ⟨573, by decide⟩, SavedInitialBindings19912_19975.hint574_binding, SavedTraceAssembly.savedClause_initial ⟨574, by decide⟩, SavedInitialBindings19912_19975.hint575_binding, SavedTraceAssembly.savedClause_initial ⟨575, by decide⟩, SavedInitialBindings19912_19975.hint576_binding, SavedTraceAssembly.savedClause_initial ⟨576, by decide⟩, SavedInitialBindings19912_19975.hint577_binding, SavedTraceAssembly.savedClause_initial ⟨577, by decide⟩, SavedInitialBindings19912_19975.hint578_binding, SavedTraceAssembly.savedClause_initial ⟨578, by decide⟩, SavedInitialBindings19912_19975.hint579_binding, SavedTraceAssembly.savedClause_initial ⟨579, by decide⟩, SavedInitialBindings19912_19975.hint580_binding, SavedTraceAssembly.savedClause_initial ⟨580, by decide⟩, SavedInitialBindings19912_19975.hint581_binding, SavedTraceAssembly.savedClause_initial ⟨581, by decide⟩, SavedInitialBindings19912_19975.hint582_binding, SavedTraceAssembly.savedClause_initial ⟨582, by decide⟩, SavedInitialBindings19912_19975.hint583_binding, SavedTraceAssembly.savedClause_initial ⟨583, by decide⟩, SavedInitialBindings19912_19975.hint584_binding, SavedTraceAssembly.savedClause_initial ⟨584, by decide⟩, SavedInitialBindings19912_19975.hint585_binding, SavedTraceAssembly.savedClause_initial ⟨585, by decide⟩, SavedInitialBindings19912_19975.hint586_binding, SavedTraceAssembly.savedClause_initial ⟨586, by decide⟩, SavedInitialBindings19912_19975.hint587_binding, SavedTraceAssembly.savedClause_initial ⟨587, by decide⟩, SavedInitialBindings19912_19975.hint588_binding, SavedTraceAssembly.savedClause_initial ⟨588, by decide⟩, SavedInitialBindings19912_19975.hint589_binding, SavedTraceAssembly.savedClause_initial ⟨589, by decide⟩, SavedInitialBindings19912_19975.hint590_binding, SavedTraceAssembly.savedClause_initial ⟨590, by decide⟩, SavedInitialBindings19912_19975.hint591_binding, SavedTraceAssembly.savedClause_initial ⟨591, by decide⟩, SavedInitialBindings19912_19975.hint592_binding, SavedTraceAssembly.savedClause_initial ⟨592, by decide⟩, SavedInitialBindings19912_19975.hint593_binding, SavedTraceAssembly.savedClause_initial ⟨594, by decide⟩, SavedInitialBindings19912_19975.hint595_binding, SavedTraceAssembly.savedClause_initial ⟨595, by decide⟩, SavedInitialBindings19912_19975.hint596_binding, SavedTraceAssembly.savedClause_initial ⟨596, by decide⟩, SavedInitialBindings19912_19975.hint597_binding, SavedTraceAssembly.savedClause_initial ⟨597, by decide⟩, SavedInitialBindings19912_19975.hint598_binding, SavedTraceAssembly.savedClause_initial ⟨598, by decide⟩, SavedInitialBindings19912_19975.hint599_binding, SavedTraceAssembly.savedClause_initial ⟨599, by decide⟩, SavedInitialBindings19912_19975.hint600_binding, SavedTraceAssembly.savedClause_initial ⟨600, by decide⟩, SavedInitialBindings19912_19975.hint601_binding, SavedTraceAssembly.savedClause_initial ⟨601, by decide⟩, SavedInitialBindings19912_19975.hint602_binding, SavedTraceAssembly.savedClause_initial ⟨602, by decide⟩, SavedInitialBindings19912_19975.hint603_binding, SavedTraceAssembly.savedClause_initial ⟨603, by decide⟩, SavedInitialBindings19912_19975.hint604_binding, SavedTraceAssembly.savedClause_initial ⟨604, by decide⟩, SavedInitialBindings19912_19975.hint605_binding, SavedTraceAssembly.savedClause_initial ⟨605, by decide⟩, SavedInitialBindings19912_19975.hint606_binding, SavedTraceAssembly.savedClause_initial ⟨606, by decide⟩, SavedInitialBindings19912_19975.hint607_binding, SavedTraceAssembly.savedClause_initial ⟨607, by decide⟩, SavedInitialBindings19912_19975.hint608_binding, SavedTraceAssembly.savedClause_initial ⟨608, by decide⟩, SavedInitialBindings19912_19975.hint609_binding, SavedTraceAssembly.savedClause_initial ⟨609, by decide⟩, SavedInitialBindings19912_19975.hint610_binding, SavedTraceAssembly.savedClause_initial ⟨610, by decide⟩, SavedInitialBindings19912_19975.hint611_binding, SavedTraceAssembly.savedClause_initial ⟨611, by decide⟩, SavedInitialBindings19912_19975.hint612_binding, SavedTraceAssembly.savedClause_initial ⟨612, by decide⟩, SavedInitialBindings19912_19975.hint613_binding, SavedTraceAssembly.savedClause_initial ⟨613, by decide⟩, SavedInitialBindings19912_19975.hint614_binding, SavedTraceAssembly.savedClause_initial ⟨87, by decide⟩, SavedInitialBindings19912_19975.hint88_binding, SavedTraceAssembly.savedClause_initial ⟨13914, by decide⟩, SavedInitialBindings19912_19975.hint13915_binding] <;> rfl

theorem localFormula19975_binding :
    ((SavedTraceAssembly.savedHintIndices ⟨512, by decide⟩).map SavedTraceAssembly.savedClause ++
      negUnits (SavedTraceAccess.learnedClause ⟨512, by decide⟩)) = RupComposition.SavedStep19975Direct.localFormula := by
  rw [mappedHints19975_binding, learnedClause19975_binding]
  rfl

theorem savedLocal19975_unsat :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices ⟨512, by decide⟩).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause ⟨512, by decide⟩)) := by
  rw [localFormula19975_binding]
  exact RupComposition.SavedStep19975Direct.saved_local_unsat

/-- Only the selected64 global local-UNSAT premises; no complete-trace claim. -/
theorem selected_local_claims (j : Fin 11649)
    (hl : 449 ≤ j.val) (hu : j.val < 513) :
    CNF.Unsat
      ((SavedTraceAssembly.savedHintIndices j).map SavedTraceAssembly.savedClause ++
        negUnits (SavedTraceAccess.learnedClause j)) := by
  have hjcases : j.val = 449 ∨ j.val = 450 ∨ j.val = 451 ∨ j.val = 452 ∨ j.val = 453 ∨ j.val = 454 ∨ j.val = 455 ∨ j.val = 456 ∨ j.val = 457 ∨ j.val = 458 ∨ j.val = 459 ∨ j.val = 460 ∨ j.val = 461 ∨ j.val = 462 ∨ j.val = 463 ∨ j.val = 464 ∨ j.val = 465 ∨ j.val = 466 ∨ j.val = 467 ∨ j.val = 468 ∨ j.val = 469 ∨ j.val = 470 ∨ j.val = 471 ∨ j.val = 472 ∨ j.val = 473 ∨ j.val = 474 ∨ j.val = 475 ∨ j.val = 476 ∨ j.val = 477 ∨ j.val = 478 ∨ j.val = 479 ∨ j.val = 480 ∨ j.val = 481 ∨ j.val = 482 ∨ j.val = 483 ∨ j.val = 484 ∨ j.val = 485 ∨ j.val = 486 ∨ j.val = 487 ∨ j.val = 488 ∨ j.val = 489 ∨ j.val = 490 ∨ j.val = 491 ∨ j.val = 492 ∨ j.val = 493 ∨ j.val = 494 ∨ j.val = 495 ∨ j.val = 496 ∨ j.val = 497 ∨ j.val = 498 ∨ j.val = 499 ∨ j.val = 500 ∨ j.val = 501 ∨ j.val = 502 ∨ j.val = 503 ∨ j.val = 504 ∨ j.val = 505 ∨ j.val = 506 ∨ j.val = 507 ∨ j.val = 508 ∨ j.val = 509 ∨ j.val = 510 ∨ j.val = 511 ∨ j.val = 512 := by omega
  rcases hjcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hj : j = (⟨449, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19912_unsat
  · have hj : j = (⟨450, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19913_unsat
  · have hj : j = (⟨451, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19914_unsat
  · have hj : j = (⟨452, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19915_unsat
  · have hj : j = (⟨453, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19916_unsat
  · have hj : j = (⟨454, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19917_unsat
  · have hj : j = (⟨455, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19918_unsat
  · have hj : j = (⟨456, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19919_unsat
  · have hj : j = (⟨457, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19920_unsat
  · have hj : j = (⟨458, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19921_unsat
  · have hj : j = (⟨459, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19922_unsat
  · have hj : j = (⟨460, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19923_unsat
  · have hj : j = (⟨461, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19924_unsat
  · have hj : j = (⟨462, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19925_unsat
  · have hj : j = (⟨463, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19926_unsat
  · have hj : j = (⟨464, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19927_unsat
  · have hj : j = (⟨465, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19928_unsat
  · have hj : j = (⟨466, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19929_unsat
  · have hj : j = (⟨467, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19930_unsat
  · have hj : j = (⟨468, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19931_unsat
  · have hj : j = (⟨469, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19932_unsat
  · have hj : j = (⟨470, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19933_unsat
  · have hj : j = (⟨471, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19934_unsat
  · have hj : j = (⟨472, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19935_unsat
  · have hj : j = (⟨473, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19936_unsat
  · have hj : j = (⟨474, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19937_unsat
  · have hj : j = (⟨475, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19938_unsat
  · have hj : j = (⟨476, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19939_unsat
  · have hj : j = (⟨477, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19940_unsat
  · have hj : j = (⟨478, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19941_unsat
  · have hj : j = (⟨479, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19942_unsat
  · have hj : j = (⟨480, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19943_unsat
  · have hj : j = (⟨481, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19944_unsat
  · have hj : j = (⟨482, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19945_unsat
  · have hj : j = (⟨483, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19946_unsat
  · have hj : j = (⟨484, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19947_unsat
  · have hj : j = (⟨485, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19948_unsat
  · have hj : j = (⟨486, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19949_unsat
  · have hj : j = (⟨487, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19950_unsat
  · have hj : j = (⟨488, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19951_unsat
  · have hj : j = (⟨489, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19952_unsat
  · have hj : j = (⟨490, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19953_unsat
  · have hj : j = (⟨491, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19954_unsat
  · have hj : j = (⟨492, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19955_unsat
  · have hj : j = (⟨493, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19956_unsat
  · have hj : j = (⟨494, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19957_unsat
  · have hj : j = (⟨495, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19958_unsat
  · have hj : j = (⟨496, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19959_unsat
  · have hj : j = (⟨497, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19960_unsat
  · have hj : j = (⟨498, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19961_unsat
  · have hj : j = (⟨499, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19962_unsat
  · have hj : j = (⟨500, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19963_unsat
  · have hj : j = (⟨501, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19964_unsat
  · have hj : j = (⟨502, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19965_unsat
  · have hj : j = (⟨503, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19966_unsat
  · have hj : j = (⟨504, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19967_unsat
  · have hj : j = (⟨505, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19968_unsat
  · have hj : j = (⟨506, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19969_unsat
  · have hj : j = (⟨507, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19970_unsat
  · have hj : j = (⟨508, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19971_unsat
  · have hj : j = (⟨509, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19972_unsat
  · have hj : j = (⟨510, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19973_unsat
  · have hj : j = (⟨511, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19974_unsat
  · have hj : j = (⟨512, by decide⟩ : Fin 11649) := Fin.ext h
    subst j
    exact savedLocal19975_unsat

#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19912_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19912_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19912_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19912_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19912_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19912_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19912_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19912_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19913_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19913_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19913_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19913_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19913_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19913_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19913_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19913_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19914_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19914_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19914_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19914_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19914_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19914_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19914_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19914_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19915_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19915_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19915_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19915_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19915_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19915_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19915_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19915_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19916_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19916_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19916_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19916_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19916_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19916_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19916_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19916_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19917_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19917_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19917_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19917_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19917_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19917_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19917_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19917_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19918_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19918_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19918_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19918_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19918_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19918_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19918_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19918_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19919_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19919_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19919_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19919_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19919_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19919_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19919_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19919_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19920_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19920_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19920_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19920_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19920_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19920_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19920_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19920_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19921_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19921_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19921_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19921_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19921_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19921_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19921_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19921_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19922_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19922_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19922_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19922_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19922_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19922_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19922_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19922_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19923_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19923_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19923_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19923_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19923_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19923_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19923_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19923_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19924_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19924_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19924_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19924_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19924_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19924_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19924_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19924_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19925_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19925_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19925_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19925_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19925_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19925_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19925_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19925_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19926_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19926_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19926_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19926_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19926_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19926_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19926_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19926_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19927_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19927_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19927_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19927_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19927_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19927_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19927_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19927_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19928_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19928_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19928_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19928_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19928_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19928_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19928_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19928_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19929_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19929_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19929_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19929_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19929_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19929_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19929_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19929_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19930_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19930_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19930_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19930_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19930_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19930_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19930_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19930_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19931_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19931_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19931_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19931_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19931_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19931_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19931_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19931_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19932_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19932_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19932_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19932_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19932_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19932_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19932_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19932_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19933_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19933_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19933_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19933_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19933_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19933_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19933_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19933_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19934_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19934_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19934_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19934_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19934_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19934_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19934_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19934_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19935_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19935_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19935_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19935_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19935_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19935_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19935_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19935_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19936_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19936_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19936_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19936_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19936_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19936_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19936_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19936_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19937_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19937_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19937_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19937_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19937_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19937_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19937_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19937_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19938_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19938_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19938_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19938_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19938_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19938_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19938_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19938_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19939_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19940_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19941_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19942_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19943_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19944_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19945_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19946_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19947_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19948_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19949_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19950_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19951_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19952_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19953_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19954_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19955_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19956_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19957_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19958_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19959_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19960_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19961_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19962_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19963_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19964_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19965_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19966_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19967_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19968_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19969_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19970_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19971_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19972_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19973_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19974_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceLocation19975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.traceAction19975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedAction19975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedHints19975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.learnedClause19975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.mappedHints19975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.localFormula19975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.savedLocal19975_unsat
#print axioms Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975.selected_local_claims

end Agent104.DFASafety.Native22Refutation.SavedGlobalBindings19912_19975
