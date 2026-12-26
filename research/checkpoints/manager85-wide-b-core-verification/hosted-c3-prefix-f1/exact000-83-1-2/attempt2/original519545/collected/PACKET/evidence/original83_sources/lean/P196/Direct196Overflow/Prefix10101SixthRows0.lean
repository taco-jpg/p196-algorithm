import P196.Direct196Overflow.Prefix10101SixthData

namespace Direct196Overflow.Prefix10101Sixth
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf000_checked : leaf000.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf004_checked : leaf004.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf008_checked : leaf008.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf012_checked : leaf012.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf016_checked : leaf016.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf020_checked : leaf020.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf024_checked : leaf024.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf028_checked : leaf028.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch000_checked : rowOK tree 6 49603303 0=true := by
  decide +kernel

theorem branch004_checked : rowOK tree 6 52163043 1=true := by
  decide +kernel

theorem branch008_checked : rowOK tree 6 54117490 0=true := by
  decide +kernel

theorem branch012_checked : rowOK tree 6 56997829 2=true := by
  decide +kernel

theorem branch016_checked : rowOK tree 6 61094331 2=true := by
  decide +kernel

theorem branch020_checked : rowOK tree 6 65479519 2=true := by
  decide +kernel

theorem branch024_checked : rowOK tree 6 74358628 27=true := by
  decide +kernel

theorem branch028_checked : rowOK tree 6 76123990 3=true := by
  decide +kernel

end Direct196Overflow.Prefix10101Sixth
