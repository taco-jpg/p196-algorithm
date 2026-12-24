import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf002_checked : leaf002.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf018_checked : leaf018.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf034_checked : leaf034.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf050_checked : leaf050.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf066_checked : leaf066.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf082_checked : leaf082.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf098_checked : leaf098.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf114_checked : leaf114.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch002_checked : rowOK tree 7 941148740 0=true := by
  decide +kernel

theorem branch018_checked : rowOK tree 7 980730832 0=true := by
  decide +kernel

theorem branch034_checked : rowOK tree 7 1006340827 0=true := by
  decide +kernel

theorem branch050_checked : rowOK tree 7 1082055297 2=true := by
  decide +kernel

theorem branch066_checked : rowOK tree 7 1130893214 2=true := by
  decide +kernel

theorem branch082_checked : rowOK tree 7 1244144163 2=true := by
  decide +kernel

theorem branch098_checked : rowOK tree 7 1387116216 3=true := by
  decide +kernel

theorem branch114_checked : rowOK tree 7 1576410729 0=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
