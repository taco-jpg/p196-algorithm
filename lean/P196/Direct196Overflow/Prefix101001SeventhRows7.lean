import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf007_checked : leaf007.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf023_checked : leaf023.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf039_checked : leaf039.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf055_checked : leaf055.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf071_checked : leaf071.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf087_checked : leaf087.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf103_checked : leaf103.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf119_checked : leaf119.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch007_checked : rowOK tree 7 950154700 0=true := by
  decide +kernel

theorem branch023_checked : rowOK tree 7 988407683 1=true := by
  decide +kernel

theorem branch039_checked : rowOK tree 7 1021999780 1=true := by
  decide +kernel

theorem branch055_checked : rowOK tree 7 1083247107 2=true := by
  decide +kernel

theorem branch071_checked : rowOK tree 7 1160215607 2=true := by
  decide +kernel

theorem branch087_checked : rowOK tree 7 1272588009 3=true := by
  decide +kernel

theorem branch103_checked : rowOK tree 7 1424070887 14=true := by
  decide +kernel

theorem branch119_checked : rowOK tree 7 1670687690 4=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
