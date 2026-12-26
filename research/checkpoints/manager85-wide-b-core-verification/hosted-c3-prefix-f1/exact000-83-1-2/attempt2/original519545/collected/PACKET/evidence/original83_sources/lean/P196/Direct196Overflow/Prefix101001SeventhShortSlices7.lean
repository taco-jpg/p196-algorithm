import P196.Direct196Overflow.Prefix101001SeventhShortBase

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem short5_slice14 : (shortSlice 5 14).all (shortOKC tree)=true := by
  decide +kernel

theorem short6_slice14 : (shortSlice 6 14).all (shortOKC tree)=true := by
  decide +kernel

theorem short5_slice15 : (shortSlice 5 15).all (shortOKC tree)=true := by
  decide +kernel

theorem short6_slice15 : (shortSlice 6 15).all (shortOKC tree)=true := by
  decide +kernel

end Direct196Overflow.Prefix101001Seventh
