import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.MassOffset

namespace N228SpatialThreeBulk
set_option Elab.async false
set_option maxHeartbeats 4000000

def massAdvance (x : Int) (s start : Nat) : Nat → Int
  | 0 => x%9
  | n+1 => (2*massAdvance x s start n+rightMassOffset (start+n) s)%9

theorem massAdvance_mod (x : Int) (s start n : Nat) :
    massAdvance x s start n%9=massAdvance x s start n := by
  cases n <;> simp [massAdvance]

theorem massAdvance_add (x : Int) (s start m n : Nat) :
    massAdvance x s start (m+n)=
      massAdvance (massAdvance x s start m) s (start+m) n := by
  induction n with
  | zero => simp only [Nat.add_zero,massAdvance,massAdvance_mod]
  | succ n ih =>
    change (2*massAdvance x s start (m+n)+rightMassOffset (start+(m+n)) s)%9 =
      (2*massAdvance (massAdvance x s start m) s (start+m) n+
        rightMassOffset ((start+m)+n) s)%9
    rw [ih]
    simp only [Nat.add_assoc]

theorem massAdvance_affine (x : Int) (s start n : Nat) :
    massAdvance x s start n=
      ((2:Int)^n*x+massAdvance 0 s start n)%9 := by
  induction n with
  | zero => simp [massAdvance]
  | succ n ih =>
    rw [massAdvance,ih]
    change (2*((2^n*x+massAdvance 0 s start n)%9)+
      rightMassOffset (start+n) s)%9 =
      (2^(n+1)*x+(2*massAdvance 0 s start n+
        rightMassOffset (start+n) s)%9)%9
    rw [Int.pow_succ]
    let p : Int := 2^n
    let b := massAdvance 0 s start n
    let e := rightMassOffset (start+n) s
    change (2*((p*x+b)%9)+e)%9=((p*2)*x+(2*b+e)%9)%9
    have h1 : (2*((p*x+b)%9)+e)%9=(2*(p*x+b)+e)%9 := by omega
    have h2 : ((p*2)*x+(2*b+e)%9)%9=((p*2)*x+(2*b+e))%9 := by omega
    have ha : 2*(p*x+b)+e=(p*2)*x+(2*b+e) := by
      simp only [Int.mul_add,Int.mul_assoc,Int.mul_comm,
        Int.mul_left_comm,Int.add_assoc]
    exact h1.trans ((congrArg (fun z : Int => z%9) ha).trans h2.symm)

theorem massAdvance_actual (M : Nat → Int) (s start n : Nat)
    (hstep : ∀ j, j<n → M (start+j+1)%9=
      (2*M (start+j)+rightMassOffset (start+j) s)%9) :
    M (start+n)%9=massAdvance (M start%9) s start n := by
  induction n with
  | zero => simp [massAdvance]
  | succ n ih =>
    have hp := ih (by intro j hj; exact hstep j (by omega))
    have hs := hstep n (by omega)
    rw [show start+(n+1)=start+n+1 by omega,hs]
    simpa [massAdvance,Int.add_emod,Int.mul_emod] using
      congrArg (fun z : Int => (2*z+rightMassOffset (start+n) s)%9) hp

#print axioms massAdvance_add
#print axioms massAdvance_affine
#print axioms massAdvance_actual
end N228SpatialThreeBulk
