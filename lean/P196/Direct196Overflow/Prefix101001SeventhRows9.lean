import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf009_checked : leaf009.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf025_checked : leaf025.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf041_checked : leaf041.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf057_checked : leaf057.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf073_checked : leaf073.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf089_checked : leaf089.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf105_checked : leaf105.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf121_checked : leaf121.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch009_checked : rowOK tree 7 950169132 0=true := by
  decide +kernel

theorem branch025_checked : rowOK tree 7 990734436 0=true := by
  decide +kernel

theorem branch041_checked : rowOK tree 7 1028504270 1=true := by
  decide +kernel

theorem branch057_checked : rowOK tree 7 1106392805 0=true := by
  decide +kernel

theorem branch073_checked : rowOK tree 7 1160821719 12=true := by
  decide +kernel

theorem branch089_checked : rowOK tree 7 1341007421 0=true := by
  decide +kernel

theorem branch105_checked : rowOK tree 7 1446368559 3=true := by
  decide +kernel

theorem branch121_checked : rowOK tree 7 1672328348 4=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
