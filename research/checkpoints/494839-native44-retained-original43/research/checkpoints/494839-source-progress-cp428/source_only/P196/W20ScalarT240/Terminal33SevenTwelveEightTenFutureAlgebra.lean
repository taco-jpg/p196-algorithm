import P196.W20ScalarT240.Terminal33SevenTwelveEightSixthRefinedAlgebra

namespace W20ScalarT240.Terminal33SevenTwelveEightTenFuture
open Terminal76Boundary Terminal33SevenTwelveEightSixthRefined
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem nine_ports (a b c h : Nat) (q43 q44 q45 : List Nat)
    (p : Terminal41TripleFuture.TailProfile 1 0 9 a b c h q43 q44 q45) :
    a=1 ∧ b=1 ∧ c=0 ∧ h=0 := by
  rcases p with low | high | other
  · rcases low.2.2.2.1 with first | second
    · omega
    · exact ⟨second.2.2.1,second.2.1,low.2.1,low.2.2.1⟩
  · have choices:=high.2.2.2.1
    omega
  · have impossible:=other.1
    omega

def first9 (x a : Nat) : Nat := x%10+(x+a)%10

theorem nine42 : ∀ x : Fin 19, ∀ a : Fin 2,
    (x.val+a.val)/10=1 →
    (step 41 [2,7,9,x.val] a.val).take 4=[4,15,9,first9 x.val a.val] := by
  decide +kernel

theorem first9_bound (x a : Nat) : first9 x a≤18 := by
  have h1 : x%10<10 := Nat.mod_lt _ (by decide)
  have h2 : (x+a)%10<10 := Nat.mod_lt _ (by decide)
  unfold first9
  omega

theorem short_ninth_image (x a b c d : Nat)
    (xb : x≤14) (ab : a≤1) (bb : b≤1) (cb : c≤1) (db : d≤1)
    (source : (x+a)/10=1) (middle : (first9 x a+b)/10=1) :
    last3 (next4 ((first9 x a+1)%10) c) d≤7 := by
  have low_x : 9≤x := by omega
  have u_upper : first9 x a≤9 := by
    unfold first9
    omega
  have u_lower : 9≤first9 x a := by omega
  have v_upper : (first9 x a+1)%10≤1 := by omega
  have vm : ((first9 x a+1)%10)%10=(first9 x a+1)%10 :=
    Nat.mod_eq_of_lt (by omega)
  have vcm : ((first9 x a+1)%10+c)%10=(first9 x a+1)%10+c :=
    Nat.mod_eq_of_lt (by omega)
  have w_upper : next4 ((first9 x a+1)%10) c≤3 := by
    unfold next4
    rw [vm,vcm]
    omega
  have wm : (next4 ((first9 x a+1)%10) c+1)%10=
      next4 ((first9 x a+1)%10) c+1 := Nat.mod_eq_of_lt (by omega)
  have wq : (next4 ((first9 x a+1)%10) c+d)/10=0 := by omega
  unfold last3
  rw [wm,wq]
  omega

theorem low39_40 : ∀ v : Fin 19, ∀ c : Fin 2,
    (v.val+c.val)/10=0 →
    (step 39 [10,9,13,5,v.val] c.val).take 5=[2,0,7,11,next4 v.val c.val] := by
  decide +kernel

def low_last (w d : Nat) : Nat := (w+1)%10+1+(w+d)/10

theorem low40_41 : ∀ w : Fin 19, ∀ d : Fin 2,
    (step 40 [2,0,7,11,w.val] d.val).take 4=[2,7,9,low_last w.val d.val] := by
  decide +kernel

theorem low_last_upper (w d : Nat) (wb : w≤18) (db : d≤1) :
    low_last w d≤11 := by
  have m : (w+1)%10<10 := Nat.mod_lt _ (by decide)
  have q : (w+d)/10≤1 := by omega
  unfold low_last
  omega

theorem old39_five (b : Fin 2) :
    Terminal33SevenTwelveEightFiveFuture.row39 7 0 b.val=[10,9,13,5] := by
  have h : ∀ b : Fin 2,
      Terminal33SevenTwelveEightFiveFuture.row39 7 0 b.val=[10,9,13,5] := by
    decide +kernel
  exact h b

#print axioms nine_ports
#print axioms nine42
#print axioms first9_bound
#print axioms short_ninth_image
#print axioms low39_40
#print axioms low40_41
#print axioms low_last_upper
#print axioms old39_five
end W20ScalarT240.Terminal33SevenTwelveEightTenFuture
