import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf011_checked : leaf011.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf027_checked : leaf027.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf043_checked : leaf043.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf059_checked : leaf059.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf075_checked : leaf075.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf091_checked : leaf091.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf107_checked : leaf107.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf123_checked : leaf123.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch011_checked : rowOK tree 7 957990140 0=true := by
  decide +kernel

theorem branch027_checked : rowOK tree 7 990981834 1=true := by
  decide +kernel

theorem branch043_checked : rowOK tree 7 1028520670 1=true := by
  decide +kernel

theorem branch059_checked : rowOK tree 7 1088092799 2=true := by
  decide +kernel

theorem branch075_checked : rowOK tree 7 1171262434 2=true := by
  decide +kernel

theorem branch091_checked : rowOK tree 7 1282313935 3=true := by
  decide +kernel

theorem branch107_checked : rowOK tree 7 1425240366 3=true := by
  decide +kernel

theorem branch123_checked : rowOK tree 7 1594411579 3=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
