import P196.FoldedDFAMonitor.Native22CoreFacts.Data
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part00
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part01
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part02
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part03
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part04
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part05
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part06
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part07
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part08
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part09
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part10
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part11
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part12
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part13
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part14
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part15
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part16
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part17
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part18
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part19
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part20
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part21
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part22
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part23
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part24
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part25
import P196.FoldedDFAMonitor.Native22CoreFacts.ProjectionParts.Part26

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def projectedNegativeWords : List Word :=
  ProjectionParts.Part00.words ++
  ProjectionParts.Part01.words ++
  ProjectionParts.Part02.words ++
  ProjectionParts.Part03.words ++
  ProjectionParts.Part04.words ++
  ProjectionParts.Part05.words ++
  ProjectionParts.Part06.words ++
  ProjectionParts.Part07.words ++
  ProjectionParts.Part08.words ++
  ProjectionParts.Part09.words ++
  ProjectionParts.Part10.words ++
  ProjectionParts.Part11.words ++
  ProjectionParts.Part12.words ++
  ProjectionParts.Part13.words ++
  ProjectionParts.Part14.words ++
  ProjectionParts.Part15.words ++
  ProjectionParts.Part16.words ++
  ProjectionParts.Part17.words ++
  ProjectionParts.Part18.words ++
  ProjectionParts.Part19.words ++
  ProjectionParts.Part20.words ++
  ProjectionParts.Part21.words ++
  ProjectionParts.Part22.words ++
  ProjectionParts.Part23.words ++
  ProjectionParts.Part24.words ++
  ProjectionParts.Part25.words ++
  ProjectionParts.Part26.words

theorem negative_projection_exact : selectedNegativeWords = projectedNegativeWords := by
  rfl

#print axioms negative_projection_exact
end Agent104.DFASafety.Native22CoreFacts
