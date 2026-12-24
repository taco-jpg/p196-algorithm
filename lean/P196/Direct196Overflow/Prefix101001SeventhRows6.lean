import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf006_checked : leaf006.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf022_checked : leaf022.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf038_checked : leaf038.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf054_checked : leaf054.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf070_checked : leaf070.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf086_checked : leaf086.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf102_checked : leaf102.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf118_checked : leaf118.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch006_checked : rowOK tree 7 942462632 0=true := by
  decide +kernel

theorem branch022_checked : rowOK tree 7 983201202 0=true := by
  decide +kernel

theorem branch038_checked : rowOK tree 7 1018358800 1=true := by
  decide +kernel

theorem branch054_checked : rowOK tree 7 1087630873 21=true := by
  decide +kernel

theorem branch070_checked : rowOK tree 7 1141940004 10=true := by
  decide +kernel

theorem branch086_checked : rowOK tree 7 1281417233 3=true := by
  decide +kernel

theorem branch102_checked : rowOK tree 7 1424129287 3=true := by
  decide +kernel

theorem branch118_checked : rowOK tree 7 1650014399 4=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
