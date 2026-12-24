import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part000
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part001
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part002
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part003
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part004
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part005
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part006
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part007
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part008
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part009
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part010
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part011
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part012
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part013
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part014
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part015
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part016
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part017
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part018
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part019
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part020
import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part021
import Std.Tactic.BVDecide.LRAT.Actions

/-! Every retained saved RUP addition and deletion, in exact order.
Rebased trace SHA256: 9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1
The original proof is not re-solved or replaced. -/
namespace Agent104.DFASafety.Native22Refutation
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def certificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  (List.flatten [traceBlock000, traceBlock001, traceBlock002, traceBlock003, traceBlock004, traceBlock005, traceBlock006, traceBlock007, traceBlock008, traceBlock009, traceBlock010, traceBlock011, traceBlock012, traceBlock013, traceBlock014, traceBlock015, traceBlock016, traceBlock017, traceBlock018, traceBlock019, traceBlock020, traceBlock021, traceBlock022, traceBlock023, traceBlock024, traceBlock025, traceBlock026, traceBlock027, traceBlock028, traceBlock029, traceBlock030, traceBlock031, traceBlock032, traceBlock033, traceBlock034, traceBlock035, traceBlock036, traceBlock037, traceBlock038, traceBlock039, traceBlock040, traceBlock041, traceBlock042, traceBlock043, traceBlock044, traceBlock045, traceBlock046, traceBlock047, traceBlock048, traceBlock049, traceBlock050, traceBlock051, traceBlock052, traceBlock053, traceBlock054, traceBlock055, traceBlock056, traceBlock057, traceBlock058, traceBlock059, traceBlock060, traceBlock061, traceBlock062, traceBlock063, traceBlock064, traceBlock065, traceBlock066, traceBlock067, traceBlock068, traceBlock069, traceBlock070, traceBlock071, traceBlock072, traceBlock073, traceBlock074, traceBlock075, traceBlock076, traceBlock077, traceBlock078, traceBlock079, traceBlock080, traceBlock081, traceBlock082, traceBlock083, traceBlock084, traceBlock085, traceBlock086]).toArray

end Agent104.DFASafety.Native22Refutation
