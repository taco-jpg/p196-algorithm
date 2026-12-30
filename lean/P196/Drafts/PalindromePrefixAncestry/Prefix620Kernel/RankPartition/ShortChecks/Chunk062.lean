/- Agent #104 finite-list partition of the frozen 620 instance.
Agent #124's original semantic checker and enumerations are unchanged. -/
import P196.Drafts.PalindromePrefixAncestry.Prefix620Kernel.RankPartition.RankTree
import P196.Drafts.PalindromePrefixAncestry.Prefix620Kernel.RankPartition.ShortWords

namespace Agent104.Prefix620
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem short_ok062 : short_block062.all (shortOKC ranks) = true := by
  decide +kernel

end Agent104.Prefix620
