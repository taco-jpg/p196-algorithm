import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem leaf013_checked : leaf013.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf029_checked : leaf029.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf045_checked : leaf045.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf061_checked : leaf061.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf077_checked : leaf077.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf093_checked : leaf093.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf109_checked : leaf109.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem leaf125_checked : leaf125.All (fun c r => rowOK tree 7 c r=true) :=
  allRowsC_sound (by decide +kernel)

theorem branch013_checked : rowOK tree 7 956087307 0=true := by
  decide +kernel

theorem branch029_checked : rowOK tree 7 983175485 0=true := by
  decide +kernel

theorem branch045_checked : rowOK tree 7 1018302591 1=true := by
  decide +kernel

theorem branch061_checked : rowOK tree 7 1033834264 0=true := by
  decide +kernel

theorem branch077_checked : rowOK tree 7 1140526510 2=true := by
  decide +kernel

theorem branch093_checked : rowOK tree 7 1171320692 1=true := by
  decide +kernel

theorem branch109_checked : rowOK tree 7 1447528442 3=true := by
  decide +kernel

theorem branch125_checked : rowOK tree 7 1341130868 3=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
