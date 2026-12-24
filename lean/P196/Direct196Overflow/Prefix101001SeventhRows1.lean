import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf001_checked : leaf001.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf017_checked : leaf017.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf033_checked : leaf033.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf049_checked : leaf049.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf065_checked : leaf065.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf081_checked : leaf081.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf097_checked : leaf097.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf113_checked : leaf113.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch001_checked : rowOK tree 7 941217834 0=true := by
  decide +kernel

theorem branch017_checked : rowOK tree 7 963841606 0=true := by
  decide +kernel

theorem branch033_checked : rowOK tree 7 1000247072 1=true := by
  decide +kernel

theorem branch049_checked : rowOK tree 7 1069708704 0=true := by
  decide +kernel

theorem branch065_checked : rowOK tree 7 1118734474 2=true := by
  decide +kernel

theorem branch081_checked : rowOK tree 7 1243199544 0=true := by
  decide +kernel

theorem branch097_checked : rowOK tree 7 1386825391 3=true := by
  decide +kernel

theorem branch113_checked : rowOK tree 7 1592590404 2=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
