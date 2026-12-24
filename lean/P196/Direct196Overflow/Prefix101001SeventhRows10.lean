import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf010_checked : leaf010.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf026_checked : leaf026.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf042_checked : leaf042.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf058_checked : leaf058.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf074_checked : leaf074.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf090_checked : leaf090.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf106_checked : leaf106.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf122_checked : leaf122.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch010_checked : rowOK tree 7 956118645 0=true := by
  decide +kernel

theorem branch026_checked : rowOK tree 7 991211910 1=true := by
  decide +kernel

theorem branch042_checked : rowOK tree 7 1033818774 1=true := by
  decide +kernel

theorem branch058_checked : rowOK tree 7 1088856412 6=true := by
  decide +kernel

theorem branch074_checked : rowOK tree 7 1171296467 2=true := by
  decide +kernel

theorem branch090_checked : rowOK tree 7 1283672048 8=true := by
  decide +kernel

theorem branch106_checked : rowOK tree 7 1446352361 3=true := by
  decide +kernel

theorem branch122_checked : rowOK tree 7 1651249030 4=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
