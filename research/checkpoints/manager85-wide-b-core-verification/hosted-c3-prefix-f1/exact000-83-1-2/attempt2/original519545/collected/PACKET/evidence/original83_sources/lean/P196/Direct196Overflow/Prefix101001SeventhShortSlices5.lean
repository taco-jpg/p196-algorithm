import P196.Direct196Overflow.Prefix101001SeventhShortBase

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem short5_slice10 : (shortSlice 5 10).all (shortOKC tree)=true := by
  decide +kernel

theorem short6_slice10 : (shortSlice 6 10).all (shortOKC tree)=true := by
  decide +kernel

theorem short5_slice11 : (shortSlice 5 11).all (shortOKC tree)=true := by
  decide +kernel

theorem short6_slice11 : (shortSlice 6 11).all (shortOKC tree)=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
