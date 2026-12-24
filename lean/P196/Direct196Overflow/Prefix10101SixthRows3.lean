import P196.Direct196Overflow.Prefix10101SixthData

namespace Direct196Overflow.Prefix10101Sixth
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf003_checked : leaf003.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf007_checked : leaf007.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf011_checked : leaf011.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf015_checked : leaf015.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf019_checked : leaf019.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf023_checked : leaf023.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf027_checked : leaf027.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf031_checked : leaf031.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch003_checked : rowOK tree 6 51620596 0=true := by
  decide +kernel

theorem branch007_checked : rowOK tree 6 52964172 0=true := by
  decide +kernel

theorem branch011_checked : rowOK tree 6 58229500 2=true := by
  decide +kernel

theorem branch015_checked : rowOK tree 6 58884726 1=true := by
  decide +kernel

theorem branch019_checked : rowOK tree 6 67477184 3=true := by
  decide +kernel

theorem branch023_checked : rowOK tree 6 75012652 3=true := by
  decide +kernel

theorem branch027_checked : rowOK tree 6 82893655 3=true := by
  decide +kernel

end Direct196Overflow.Prefix10101Sixth
