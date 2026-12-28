import P196.Foundations.LychrelDigitSums
namespace P196.Research.Return40TenRows44Scalar
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem range_port (u : Nat) (hu : 9≤u ∧ u≤11) :
    u=(u-9)+9 ∧ u-9<3 := by omega

private theorem finite_rows : ∀ (offset : Fin 3) (a b c : Fin 2),
    let u := offset.val+9
    let t := (u+1)%10+(u+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    (u+a.val)/10=1 → (t+b.val)/10=0 → (r+c.val)/10=0 →
    (q=0 ∨ q=1 ∨ q=2 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=14 ∨ q=15 ∨ q=16) →
    t≤3 ∧ r≤8 ∧
    ((u=9 ∧ t=0 ∧ r=1 ∧ q=2 ∧ a.val=1 ∧ b.val=0 ∧ c.val=0) ∨
    (u=9 ∧ t=0 ∧ r=2 ∧ q=5 ∧ a.val=1 ∧ b.val=1 ∧ c.val=1) ∨
    (u=10 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0) ∨
    (u=10 ∧ t=1 ∧ r=3 ∧ q=7 ∧ a.val=0 ∧ b.val=0 ∧ c.val=1) ∨
    (u=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ a.val=0 ∧ b.val=1 ∧ c.val=1) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a.val=1 ∧ b.val=0 ∧ c.val=0) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=11 ∧ a.val=1 ∧ b.val=0 ∧ c.val=1) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=14 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a.val=0 ∧ b.val=0 ∧ c.val=1) ∨
    (u=11 ∧ t=3 ∧ r=8 ∧ q=16 ∧ a.val=0 ∧ b.val=1 ∧ c.val=0)) := by decide

theorem ten_rows_scalar (u t r q a b c : Nat)
    (hu : 9≤u ∧ u≤11) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=1) (et : (t+b)/10=0) (er : (r+c)/10=0)
    (ht : t=(u+1)%10+(u+a)%10)
    (hr : r=(t+1)%10+(t+b)%10)
    (hq : q=r%10+(r+c)%10)
    (support : q=0 ∨ q=1 ∨ q=2 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=14 ∨ q=15 ∨ q=16) :
    t≤3 ∧ r≤8 ∧
    ((u=9 ∧ t=0 ∧ r=1 ∧ q=2 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=9 ∧ t=0 ∧ r=2 ∧ q=5 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=10 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=1 ∧ r=3 ∧ q=7 ∧ a=0 ∧ b=0 ∧ c=1) ∨
    (u=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=11 ∧ a=1 ∧ b=0 ∧ c=1) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=14 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=0 ∧ b=0 ∧ c=1) ∨
    (u=11 ∧ t=3 ∧ r=8 ∧ q=16 ∧ a=0 ∧ b=1 ∧ c=0)) := by
  obtain ⟨huEq,huRange⟩ := range_port u hu
  subst t r q
  have f := finite_rows ⟨u-9,huRange⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩
  dsimp only at f
  rw [←huEq] at f
  exact f eu et er support

#print axioms ten_rows_scalar
end P196.Research.Return40TenRows44Scalar
