import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf012_checked : leaf012.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf028_checked : leaf028.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf044_checked : leaf044.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf060_checked : leaf060.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf076_checked : leaf076.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf092_checked : leaf092.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf108_checked : leaf108.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf124_checked : leaf124.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch012_checked : rowOK tree 7 956133403 0=true := by
  decide +kernel

theorem branch028_checked : rowOK tree 7 988561795 1=true := by
  decide +kernel

theorem branch044_checked : rowOK tree 7 1028219811 1=true := by
  decide +kernel

theorem branch060_checked : rowOK tree 7 1082489937 1=true := by
  decide +kernel

theorem branch076_checked : rowOK tree 7 1160240232 2=true := by
  decide +kernel

theorem branch092_checked : rowOK tree 7 1270518454 3=true := by
  decide +kernel

theorem branch108_checked : rowOK tree 7 1399124258 3=true := by
  decide +kernel

theorem branch124_checked : rowOK tree 7 1446417293 2=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
