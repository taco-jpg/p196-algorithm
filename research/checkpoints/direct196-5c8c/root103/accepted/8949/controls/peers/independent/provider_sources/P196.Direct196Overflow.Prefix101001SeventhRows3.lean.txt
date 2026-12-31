import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf003_checked : leaf003.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf019_checked : leaf019.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf035_checked : leaf035.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf051_checked : leaf051.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf067_checked : leaf067.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf083_checked : leaf083.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf099_checked : leaf099.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf115_checked : leaf115.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch003_checked : rowOK tree 7 942606804 0=true := by
  decide +kernel

theorem branch019_checked : rowOK tree 7 982388858 0=true := by
  decide +kernel

theorem branch035_checked : rowOK tree 7 1015819974 1=true := by
  decide +kernel

theorem branch051_checked : rowOK tree 7 1070133558 1=true := by
  decide +kernel

theorem branch067_checked : rowOK tree 7 1140411849 2=true := by
  decide +kernel

theorem branch083_checked : rowOK tree 7 1243234438 1=true := by
  decide +kernel

theorem branch099_checked : rowOK tree 7 1387054407 3=true := by
  decide +kernel

theorem branch115_checked : rowOK tree 7 1570305505 3=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
