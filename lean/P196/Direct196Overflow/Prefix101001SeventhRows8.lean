import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf008_checked : leaf008.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf024_checked : leaf024.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf040_checked : leaf040.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf056_checked : leaf056.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf072_checked : leaf072.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf088_checked : leaf088.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf104_checked : leaf104.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf120_checked : leaf120.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch008_checked : rowOK tree 7 954907745 0=true := by
  decide +kernel

theorem branch024_checked : rowOK tree 7 988045034 1=true := by
  decide +kernel

theorem branch040_checked : rowOK tree 7 1018387888 1=true := by
  decide +kernel

theorem branch056_checked : rowOK tree 7 1088545248 2=true := by
  decide +kernel

theorem branch072_checked : rowOK tree 7 1154513744 26=true := by
  decide +kernel

theorem branch088_checked : rowOK tree 7 1283088860 3=true := by
  decide +kernel

theorem branch104_checked : rowOK tree 7 1425302096 13=true := by
  decide +kernel

theorem branch120_checked : rowOK tree 7 1673472181 3=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
