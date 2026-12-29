import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf014_checked : leaf014.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf030_checked : leaf030.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf046_checked : leaf046.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf062_checked : leaf062.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf078_checked : leaf078.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf094_checked : leaf094.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf110_checked : leaf110.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf126_checked : leaf126.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch014_checked : rowOK tree 7 947067605 0=true := by
  decide +kernel

theorem branch030_checked : rowOK tree 7 961045967 0=true := by
  decide +kernel

theorem branch046_checked : rowOK tree 7 1034122590 1=true := by
  decide +kernel

theorem branch062_checked : rowOK tree 7 1000181050 1=true := by
  decide +kernel

theorem branch078_checked : rowOK tree 7 1171902257 2=true := by
  decide +kernel

theorem branch094_checked : rowOK tree 7 1341281541 3=true := by
  decide +kernel

theorem branch110_checked : rowOK tree 7 1554122418 3=true := by
  decide +kernel

theorem branch126_checked : rowOK tree 7 1106444556 0=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
