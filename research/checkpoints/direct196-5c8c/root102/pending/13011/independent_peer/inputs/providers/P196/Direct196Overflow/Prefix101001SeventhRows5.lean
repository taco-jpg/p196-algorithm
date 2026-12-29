import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf005_checked : leaf005.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf021_checked : leaf021.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf037_checked : leaf037.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf053_checked : leaf053.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf069_checked : leaf069.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf085_checked : leaf085.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf101_checked : leaf101.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf117_checked : leaf117.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch005_checked : rowOK tree 7 947029706 0=true := by
  decide +kernel

theorem branch021_checked : rowOK tree 7 978167951 0=true := by
  decide +kernel

theorem branch037_checked : rowOK tree 7 1006308795 1=true := by
  decide +kernel

theorem branch053_checked : rowOK tree 7 1082958758 2=true := by
  decide +kernel

theorem branch069_checked : rowOK tree 7 1118840500 2=true := by
  decide +kernel

theorem branch085_checked : rowOK tree 7 1272008230 3=true := by
  decide +kernel

theorem branch101_checked : rowOK tree 7 1401448293 3=true := by
  decide +kernel

theorem branch117_checked : rowOK tree 7 1650076317 4=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
