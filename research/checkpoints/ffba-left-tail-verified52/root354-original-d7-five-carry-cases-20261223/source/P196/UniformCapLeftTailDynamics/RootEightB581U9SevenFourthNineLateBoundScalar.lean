import Std

/-! Scalar bound for the fourth9 continuation.
The five carry bounds remain independent. In particular the final map
has forward inlet0, so its first summand is k%10, not (k+1)%10.
Only the displayed natural-number equations are assumed; no original
orbit, physical word, terminal state or row conclusion is asserted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.B581U9SevenFourthNineLateBoundScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fourth_nine_later_head_upper
    (a b d r t m w n j k z : Nat)
    (ha : a≤1) (hb : b≤1) (hd : d≤1) (hr : r≤1) (ht : t≤1)
    (hA : (9+a)/10=1)
    (hM : m=9%10+(9+a)%10)
    (hW : w=(m+1)%10+9)
    (hB : (w+b)/10=1)
    (hN : n=w%10+(w+b)%10)
    (hJ : j=(n+1)%10+1+(n+d)/10)
    (hK : k=(j+1)%10+(j+r)%10)
    (hZ : z=k%10+3+(k+t)/10) : z≤9 := by
  have haOne : a=1 := by omega
  have hmNine : m=9 := by
    simpa only [haOne,Nat.reduceAdd,Nat.reduceMod] using hM
  have hwNine : w=9 := by
    simpa only [hmNine,Nat.reduceAdd,Nat.reduceMod] using hW
  have hbOne : b=1 := by omega
  have hnNine : n=9 := by
    simpa only [hwNine,hbOne,Nat.reduceAdd,Nat.reduceMod] using hN
  have hJReduced : j=1+(9+d)/10 := by
    simpa only [hnNine,Nat.reduceAdd,Nat.reduceMod] using hJ
  have hjTwo : j≤2 := by omega
  have hkSix : k≤6 := by omega
  omega

#print axioms fourth_nine_later_head_upper
end UniformCapLeftTailDynamics.B581U9SevenFourthNineLateBoundScalar
