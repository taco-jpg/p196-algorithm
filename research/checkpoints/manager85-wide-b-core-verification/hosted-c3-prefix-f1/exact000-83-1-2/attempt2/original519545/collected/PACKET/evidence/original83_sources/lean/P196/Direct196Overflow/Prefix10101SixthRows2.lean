import P196.Direct196Overflow.Prefix10101SixthData

namespace Direct196Overflow.Prefix10101Sixth
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf002_checked : leaf002.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf006_checked : leaf006.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf010_checked : leaf010.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf014_checked : leaf014.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf018_checked : leaf018.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf022_checked : leaf022.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf026_checked : leaf026.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf030_checked : leaf030.All (fun c r => rowOK tree 6 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch002_checked : rowOK tree 6 49845220 0=true := by
  decide +kernel

theorem branch006_checked : rowOK tree 6 50581684 0=true := by
  decide +kernel

theorem branch010_checked : rowOK tree 6 56300459 0=true := by
  decide +kernel

theorem branch014_checked : rowOK tree 6 52643087 1=true := by
  decide +kernel

theorem branch018_checked : rowOK tree 6 64974029 2=true := by
  decide +kernel

theorem branch022_checked : rowOK tree 6 72990633 3=true := by
  decide +kernel

theorem branch026_checked : rowOK tree 6 86663778 4=true := by
  decide +kernel

theorem branch030_checked : rowOK tree 6 58236722 2=true := by
  decide +kernel

end Direct196Overflow.Prefix10101Sixth
