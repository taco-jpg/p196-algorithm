import DerivativeNumericAdapter

namespace Fusion196.CyclotomicMaskSafety
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A derivative source with complementary actual cap is safe even when
its cap starts5. Both C and its reversal correction may occupy a+1
digits. This includes the two cyclotomic mask aliases. -/
theorem source_safe (n A a M l Z C F : Nat)
    (ha:2≤a) (hl:3≤l) (hM:l+a+1≤M)
    (hA:A<10^a) (hZ:Z<10^(l-1))
    (hC:C<10^(a+1)) (hF:F≤10^(a+1))
    (hn:n+A=A*10^M+C*Z)
    (hs:step n+11*10^(a+l-1)=11*10^(M+a-1)+(C+F)*Z) :
    ¬Palindrome n := by
  let D:=10^a
  let B:=10^(l-1)
  let T:=10^M
  let P:=10^(a-1)
  have hD:100≤D:=Nat.pow_le_pow_right (by decide :0<10) ha
  have hB:100≤B:=by
    change (10:Nat)^2≤10^(l-1)
    exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have hp1:10^(a+l-1)=D*B:=by unfold D B;rw [←Nat.pow_add];congr 1;omega
  have hp2:10^(M+a-1)=P*T:=by unfold P T;rw [←Nat.pow_add];congr 1;omega
  rw [hp1,hp2] at hs
  rw [Nat.pow_succ] at hC hF
  change C<D*10 at hC
  change F≤D*10 at hF
  change Z<B at hZ
  change A<D at hA
  have hCmul:=Nat.mul_le_mul_right Z (show C≤D*10 by omega)
  have hFmul:=Nat.mul_le_mul_right Z hF
  have hZmul:=Nat.mul_le_mul_left (D*10) (show Z≤B by omega)
  rw [show D*10*B=10*(D*B) by ac_rfl] at hZmul
  have hT:100*(D*B)≤T:=by
    unfold D B T
    rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have hDB:D*100≤D*B:=Nat.mul_le_mul_left D hB
  intro hp
  have hnp:step n=n+n:=by unfold Palindrome at hp;unfold step;rw [hp]
  rw [hnp,Nat.add_mul] at hs
  change n+A=A*T+C*Z at hn
  have ht:2*(A*T)+C*Z+11*(D*B)=11*(P*T)+F*Z+2*A:=by
    omega
  by_cases hsmall:2*A<11*P
  · have hh:=Nat.mul_le_mul_right T (show 2*A+1≤11*P by omega)
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hh
    omega
  · have hh:=Nat.mul_le_mul_right T (show 11*P≤2*A by omega)
    rw [show 2*A*T=2*(A*T) by ac_rfl, show 11*P*T=11*(P*T) by ac_rfl] at hh
    omega

#print axioms source_safe
end Fusion196.CyclotomicMaskSafety
