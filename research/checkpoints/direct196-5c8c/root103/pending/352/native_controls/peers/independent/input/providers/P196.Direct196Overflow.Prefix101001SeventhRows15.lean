import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf015_checked : leaf015.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf031_checked : leaf031.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf047_checked : leaf047.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf063_checked : leaf063.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf079_checked : leaf079.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf095_checked : leaf095.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf111_checked : leaf111.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf127_checked : leaf127.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch015_checked : rowOK tree 7 961191848 0=true := by
  decide +kernel

theorem branch031_checked : rowOK tree 7 1000212188 0=true := by
  decide +kernel

theorem branch047_checked : rowOK tree 7 1065310858 1=true := by
  decide +kernel

theorem branch063_checked : rowOK tree 7 1106528510 2=true := by
  decide +kernel

theorem branch079_checked : rowOK tree 7 1233063277 2=true := by
  decide +kernel

theorem branch095_checked : rowOK tree 7 1376836288 3=true := by
  decide +kernel

theorem branch111_checked : rowOK tree 7 1447587238 0=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
