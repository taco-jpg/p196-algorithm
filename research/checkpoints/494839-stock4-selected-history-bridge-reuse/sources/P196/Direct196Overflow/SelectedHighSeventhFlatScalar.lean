import Lean

/-! SOURCE_ONLY_UNCOMPILED. Four SAME nongrowing maps from the original
[1,0,10,4,10,11] row with seventh13..15. The retained reflected-seventh
condition gives final fifth13 and sixth at least15. -/
namespace Direct196Overflow.SelectedHighSeventhFlatScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem four_flat_high_seventh_scalar
    (t r3f r3s r3t r2f r2s r2t r1f r1s r1t df ds : Nat)
    (uf6 uf7 b c e f g h : Nat)
    (tLower : 13≤t) (tUpper : t≤15)
    (u6bit : uf6≤1) (u7bit : uf7≤1)
    (bbit : b≤1) (cbit : c≤1) (ebit : e≤1) (fbit : f≤1)
    (gbit : g≤1) (hbit : h≤1)
    (uPort : t≤14 → uf7=1)
    (uReverse : uf6=(t+uf7)/10)
    (ur3f : r3f=10%10+(10+(11+uf6)/10)%10)
    (ur3s : r3s=(11+1)%10+(11+uf6)%10)
    (ur3t : r3t=(t+1)%10+(t+uf7)%10)
    (r3Reverse : b=(r3t+c)/10)
    (r3r2f : r2f=(r3f+1)%10+(r3f+(r3s+b)/10)%10)
    (r3r2s : r2s=(r3s+(r3f+1)/10)%10+(r3s+b)%10)
    (r3r2t : r2t=(r3t+(r3s+(r3f+1)/10)/10)%10+(r3t+c)%10)
    (r2Reverse : e=(r2t+f)/10)
    (r2r1f : r1f=r2f%10+(r2f+(r2s+e)/10)%10)
    (r2r1s : r1s=(r2s+r2f/10)%10+(r2s+e)%10)
    (r2r1t : r1t=(r2t+(r2s+r2f/10)/10)%10+(r2t+f)%10)
    (r1Reverse : g=(r1t+h)/10)
    (r1df : df=r1f%10+(r1f+(r1s+g)/10)%10)
    (r1ds : ds=(r1s+r1f/10)%10+(r1s+g)%10) :
    df=13 ∧ 15≤ds := by
  have uCarry : uf6=1 := by
    clear u6bit bbit cbit ebit fbit gbit hbit
    clear uPort ur3f ur3s ur3t r3Reverse r3r2f r3r2s
    clear r3r2t r2Reverse r2r1f r2r1s r2r1t r1Reverse r1df
    clear r1ds
    omega
  have first : r3f=1 ∧ r3s=4 := by
    clear tLower tUpper u6bit u7bit bbit cbit ebit
    clear fbit gbit hbit uPort uReverse ur3t r3Reverse
    clear r3r2f r3r2s r3r2t r2Reverse r2r1f r2r1s r2r1t
    clear r1Reverse r1df r1ds
    omega
  have seventh : r3t=8 ∨ (10≤r3t ∧ r3t≤12) := by
    clear u6bit bbit cbit ebit fbit gbit hbit
    clear uReverse ur3f ur3s r3Reverse r3r2f r3r2s r3r2t
    clear r2Reverse r2r1f r2r1s r2r1t r1Reverse r1df r1ds
    clear uCarry first
    have tCases : t=13 ∨ t=14 ∨ t=15 := by
      clear u7bit uPort ur3t
      omega
    rcases tCases with ht | ht | ht <;> omega
  have secondFifth : r2f=3 := by
    clear tLower tUpper u6bit u7bit cbit ebit fbit
    clear gbit hbit uPort uReverse ur3f ur3s ur3t
    clear r3Reverse r3r2s r3r2t r2Reverse r2r1f r2r1s r2r1t
    clear r1Reverse r1df r1ds uCarry seventh
    omega
  rcases seventh with low | high
  · have second : b=0 ∧ r2s=8 ∧ 16≤r2t ∧ r2t≤17 := by
      clear tLower tUpper u6bit u7bit bbit ebit fbit
      clear gbit hbit uPort uReverse ur3f ur3s ur3t
      clear r3r2f r2Reverse r2r1f r2r1s r2r1t r1Reverse r1df
      clear r1ds uCarry secondFifth
      omega
    have secondCarry : e=1 := by
      clear tLower tUpper u6bit u7bit bbit cbit ebit
      clear gbit hbit uPort uReverse ur3f ur3s ur3t
      clear r3Reverse r3r2f r3r2s r3r2t r2r1f r2r1s r2r1t
      clear r1Reverse r1df r1ds uCarry first secondFifth low
      omega
    have third : r1f=6 ∧ r1s=17 ∧ 12≤r1t ∧ r1t≤15 := by
      clear tLower tUpper u6bit u7bit bbit cbit ebit
      clear gbit hbit uPort uReverse ur3f ur3s ur3t
      clear r3Reverse r3r2f r3r2s r3r2t r2Reverse r1Reverse r1df
      clear r1ds uCarry first low
      omega
    have thirdCarry : g=1 := by
      clear tLower tUpper u6bit u7bit bbit cbit ebit
      clear fbit gbit uPort uReverse ur3f ur3s ur3t
      clear r3Reverse r3r2f r3r2s r3r2t r2Reverse r2r1f r2r1s
      clear r2r1t r1df r1ds uCarry first secondFifth low
      clear second secondCarry
      omega
    clear tLower tUpper u6bit u7bit bbit cbit ebit
    clear fbit gbit hbit uPort uReverse ur3f ur3s
    clear ur3t r3Reverse r3r2f r3r2s r3r2t r2Reverse r2r1f
    clear r2r1s r2r1t r1Reverse uCarry first secondFifth low
    clear second secondCarry
    omega
  · have second : b=1 ∧ r2s=9 ∧ r2t≤5 := by
      clear tLower tUpper u6bit u7bit bbit ebit fbit
      clear gbit hbit uPort uReverse ur3f ur3s ur3t
      clear r3r2f r2Reverse r2r1f r2r1s r2r1t r1Reverse r1df
      clear r1ds uCarry secondFifth
      omega
    have secondCarry : e=0 := by
      clear tLower tUpper u6bit u7bit bbit cbit ebit
      clear gbit hbit uPort uReverse ur3f ur3s ur3t
      clear r3Reverse r3r2f r3r2s r3r2t r2r1f r2r1s r2r1t
      clear r1Reverse r1df r1ds uCarry first secondFifth high
      omega
    have third : r1f=6 ∧ r1s=18 := by
      clear tLower tUpper u6bit u7bit bbit cbit ebit
      clear fbit gbit hbit uPort uReverse ur3f ur3s
      clear ur3t r3Reverse r3r2f r3r2s r3r2t r2Reverse r2r1t
      clear r1Reverse r1df r1ds uCarry first high
      omega
    clear tLower tUpper u6bit u7bit bbit cbit ebit
    clear fbit hbit uPort uReverse ur3f ur3s ur3t
    clear r3Reverse r3r2f r3r2s r3r2t r2Reverse r2r1f r2r1s
    clear r2r1t r1Reverse uCarry first secondFifth high second
    clear secondCarry
    omega

#print axioms four_flat_high_seventh_scalar
end Direct196Overflow.SelectedHighSeventhFlatScalar
