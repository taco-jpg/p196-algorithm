import P196.Direct196Overflow.Prefix10101SixthData

namespace Direct196Overflow.Prefix10101Sixth
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf001_checked : leaf001.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf005_checked : leaf005.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf009_checked : leaf009.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf013_checked : leaf013.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf017_checked : leaf017.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf021_checked : leaf021.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf025_checked : leaf025.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf029_checked : leaf029.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch001_checked : rowOK tree 6 50320407 0=true := by
  decide +kernel

theorem branch005_checked : rowOK tree 6 51998117 1=true := by
  decide +kernel

theorem branch009_checked : rowOK tree 6 53596971 1=true := by
  decide +kernel

theorem branch013_checked : rowOK tree 6 54427506 1=true := by
  decide +kernel

theorem branch017_checked : rowOK tree 6 60026334 2=true := by
  decide +kernel

theorem branch021_checked : rowOK tree 6 61648459 1=true := by
  decide +kernel

theorem branch025_checked : rowOK tree 6 76188789 3=true := by
  decide +kernel

theorem branch029_checked : rowOK tree 6 70587890 3=true := by
  decide +kernel

end Direct196Overflow.Prefix10101Sixth
