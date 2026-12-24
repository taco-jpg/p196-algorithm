import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part000
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part001
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part002
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part003
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part004
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part005
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part006
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part007
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part008
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part009
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part010
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part011
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part012
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part013
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part014
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part015
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part016
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part017
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part018
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part019
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part020
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part021
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part022
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part023
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part024
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part025
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part026
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part027
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part028
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part029
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part030
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part031
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part032
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part033
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part034
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part035
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part036
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part037
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part038
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part039
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part040
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part041
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part042
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part043
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part044
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part045
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part046
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part047
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part048
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part049
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part050
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part051
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part052
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part053
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part054
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part055
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part056
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part057
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part058
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part059
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part060
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part061
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part062
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part063
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part064
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part065
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part066
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part067
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part068
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part069
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part070
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part071
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part072
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part073
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part074
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part075
import P196.FoldedDFAMonitor.Native22ClauseBinding.Parts.Part076
import P196.FoldedDFAMonitor.Native22Refutation.CoreData

/-! Exact composition of the selected native22 clause blocks.
Each finite block uses its own kernel-checked rule and literal certificates.
The final contradiction requires the separately proved FactsSound premise;
neither numeric history nor a native verdict supplies that premise. -/
namespace Agent104.DFASafety.Native22ClauseBinding
open Agent107.FoldedDFA
open NativeCNF FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def allRules : List (Rule 22) :=
  List.flatten [
    rules000, rules001, rules002, rules003, rules004,
    rules005, rules006, rules007, rules008, rules009,
    rules010, rules011, rules012, rules013, rules014,
    rules015, rules016, rules017, rules018, rules019,
    rules020, rules021, rules022, rules023, rules024,
    rules025, rules026, rules027, rules028, rules029,
    rules030, rules031, rules032, rules033, rules034,
    rules035, rules036, rules037, rules038, rules039,
    rules040, rules041, rules042, rules043, rules044,
    rules045, rules046, rules047, rules048, rules049,
    rules050, rules051, rules052, rules053, rules054,
    rules055, rules056, rules057, rules058, rules059,
    rules060, rules061, rules062, rules063, rules064,
    rules065, rules066, rules067, rules068, rules069,
    rules070, rules071, rules072, rules073, rules074,
    rules075, rules076
  ]

private theorem cnf_relabel_flatten {α β : Type} (f : α → β)
    (blocks : List (Std.Sat.CNF α)) :
    Std.Sat.CNF.relabel f (List.flatten blocks) =
      List.flatten (blocks.map (fun block => block.relabel f)) := by
  unfold Std.Sat.CNF.relabel
  exact List.map_flatten

theorem allRules_checked : allRules.all (Rule.check coreFacts) = true := by
  simp only [allRules, List.all_flatten, List.all_cons, List.all_nil,
    rules000_checked, rules001_checked, rules002_checked, rules003_checked,
    rules004_checked, rules005_checked, rules006_checked, rules007_checked,
    rules008_checked, rules009_checked, rules010_checked, rules011_checked,
    rules012_checked, rules013_checked, rules014_checked, rules015_checked,
    rules016_checked, rules017_checked, rules018_checked, rules019_checked,
    rules020_checked, rules021_checked, rules022_checked, rules023_checked,
    rules024_checked, rules025_checked, rules026_checked, rules027_checked,
    rules028_checked, rules029_checked, rules030_checked, rules031_checked,
    rules032_checked, rules033_checked, rules034_checked, rules035_checked,
    rules036_checked, rules037_checked, rules038_checked, rules039_checked,
    rules040_checked, rules041_checked, rules042_checked, rules043_checked,
    rules044_checked, rules045_checked, rules046_checked, rules047_checked,
    rules048_checked, rules049_checked, rules050_checked, rules051_checked,
    rules052_checked, rules053_checked, rules054_checked, rules055_checked,
    rules056_checked, rules057_checked, rules058_checked, rules059_checked,
    rules060_checked, rules061_checked, rules062_checked, rules063_checked,
    rules064_checked, rules065_checked, rules066_checked, rules067_checked,
    rules068_checked, rules069_checked, rules070_checked, rules071_checked,
    rules072_checked, rules073_checked, rules074_checked, rules075_checked,
    rules076_checked,
    Bool.true_and]

theorem selectedCore_matches :
    Native22Refutation.selectedCore.relabel label = allRules.map Rule.clause := by
  simp only [Native22Refutation.selectedCore, allRules, cnf_relabel_flatten,
    List.map_flatten, List.map_cons, List.map_nil,
    block000_matches, block001_matches, block002_matches, block003_matches,
    block004_matches, block005_matches, block006_matches, block007_matches,
    block008_matches, block009_matches, block010_matches, block011_matches,
    block012_matches, block013_matches, block014_matches, block015_matches,
    block016_matches, block017_matches, block018_matches, block019_matches,
    block020_matches, block021_matches, block022_matches, block023_matches,
    block024_matches, block025_matches, block026_matches, block027_matches,
    block028_matches, block029_matches, block030_matches, block031_matches,
    block032_matches, block033_matches, block034_matches, block035_matches,
    block036_matches, block037_matches, block038_matches, block039_matches,
    block040_matches, block041_matches, block042_matches, block043_matches,
    block044_matches, block045_matches, block046_matches, block047_matches,
    block048_matches, block049_matches, block050_matches, block051_matches,
    block052_matches, block053_matches, block054_matches, block055_matches,
    block056_matches, block057_matches, block058_matches, block059_matches,
    block060_matches, block061_matches, block062_matches, block063_matches,
    block064_matches, block065_matches, block066_matches, block067_matches,
    block068_matches, block069_matches, block070_matches, block071_matches,
    block072_matches, block073_matches, block074_matches, block075_matches,
    block076_matches]

theorem selectedCore_satisfiable (M : DFA 22)
    (hc : Closed M) (hs : Safe M) (hf : FactsSound M coreFacts) :
    ∃ assignment : Nat → Bool,
      Std.Sat.CNF.Sat assignment Native22Refutation.selectedCore := by
  exact numeric_cnf_sat_of_checked_rules M hc hs coreFacts hf
    allRules allRules_checked Native22Refutation.selectedCore label selectedCore_matches

#print axioms allRules_checked
#print axioms selectedCore_matches
#print axioms selectedCore_satisfiable
end Agent104.DFASafety.Native22ClauseBinding
