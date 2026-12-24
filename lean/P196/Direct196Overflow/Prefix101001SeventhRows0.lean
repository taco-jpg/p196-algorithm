import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf000_checked : leaf000.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf016_checked : leaf016.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf032_checked : leaf032.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf048_checked : leaf048.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf064_checked : leaf064.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf080_checked : leaf080.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf096_checked : leaf096.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf112_checked : leaf112.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch000_checked : rowOK tree 7 941031546 0=true := by
  decide +kernel

theorem branch016_checked : rowOK tree 7 963989197 0=true := by
  decide +kernel

theorem branch032_checked : rowOK tree 7 1006274628 14=true := by
  decide +kernel

theorem branch048_checked : rowOK tree 7 1064247065 1=true := by
  decide +kernel

theorem branch064_checked : rowOK tree 7 1118763068 2=true := by
  decide +kernel

theorem branch080_checked : rowOK tree 7 1223446634 0=true := by
  decide +kernel

theorem branch096_checked : rowOK tree 7 1341345178 3=true := by
  decide +kernel

theorem branch112_checked : rowOK tree 7 1572126517 1=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
