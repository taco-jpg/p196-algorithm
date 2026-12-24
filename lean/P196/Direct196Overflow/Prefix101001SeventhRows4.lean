import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf004_checked : leaf004.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf020_checked : leaf020.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf036_checked : leaf036.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf052_checked : leaf052.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf068_checked : leaf068.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf084_checked : leaf084.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf100_checked : leaf100.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf116_checked : leaf116.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch004_checked : rowOK tree 7 947053251 0=true := by
  decide +kernel

theorem branch020_checked : rowOK tree 7 980775434 0=true := by
  decide +kernel

theorem branch036_checked : rowOK tree 7 1006357579 1=true := by
  decide +kernel

theorem branch052_checked : rowOK tree 7 1065373833 0=true := by
  decide +kernel

theorem branch068_checked : rowOK tree 7 1135963787 2=true := by
  decide +kernel

theorem branch084_checked : rowOK tree 7 1234493051 2=true := by
  decide +kernel

theorem branch100_checked : rowOK tree 7 1386752591 5=true := by
  decide +kernel

theorem branch116_checked : rowOK tree 7 1648337690 3=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
