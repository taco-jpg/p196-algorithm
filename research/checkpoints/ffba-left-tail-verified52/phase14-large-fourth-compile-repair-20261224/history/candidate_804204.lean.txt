import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix

/-! A large fourth coefficient after the actual 4,8,16 prefix forces the
third coefficient of the same phase15 B word to be large. The complete
phase14 terminal16 is retained, including every short-output boundary. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenLargeFourth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :
    (digits (a::A).reverse c).reverse=
      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_nil,List.nil_append,List.singleton_append]

private theorem phase14_length (U : List Nat) :
    (phase14Prefix U).length=U.length+1 := by
  simp [phase14Prefix,digits_length]

/-- The fourth phase14 output is the third coefficient of the original B.
Its actual reverse inlet1 exits1. The terminal16 cannot stand for that cell. -/
theorem phase14_four_eight_sixteen_large_fourth
    (U B : List Nat) (j : Nat) (Z : List Nat)
    (hU : bounded U) (hB : bounded B)
    (hUword : U=4::8::16::j::Z)
    (hjlo : 14≤j) (hjhi : j≤18)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    12≤B.tail.tail.headD 0 ∧ exitCarry B.tail.tail.reverse 1=1 := by
  have hZ : bounded Z := by
    intro x hx
    apply hU x
    rw [hUword]
    exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem 8
      (List.mem_cons_of_mem 16 (List.mem_cons_of_mem j hx)))
  have hc : exitCarry Z.reverse 0≤1 :=
    exit_bound Z.reverse 0 (by decide)
      (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hjr : exitCarry (j::Z).reverse 0=1 := by
    have hq : (j+exitCarry Z.reverse 0)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (4::8::16::j::Z).reverse 0).reverse=
      (4+exitCarry (8::16::j::Z).reverse 0)%10::
      (8+exitCarry (16::j::Z).reverse 0)%10::
      (16+exitCarry (j::Z).reverse 0)%10::
      (digits (j::Z).reverse 0).reverse := by
    simp only [reverse_digits_cons]
  have hfourth : (phase14Prefix U).tail.tail.tail.headD 0=
      (j+1)%10+7 := by
    rw [hUword]
    simp only [phase14Prefix,hhi,digits,hjr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]
  have hlen := congrArg List.length hmap
  rw [phase14_length,hUword] at hlen
  simp only [List.length_cons,List.length_append,List.length_nil] at hlen
  have hBlen : 3≤B.length := by omega
  cases B with
  | nil =>
    simp only [List.length_nil] at hBlen
    omega
  | cons b0 B1 =>
    cases B1 with
    | nil =>
      simp only [List.length_cons,List.length_nil] at hBlen
      omega
    | cons b1 B2 =>
      cases B2 with
      | nil =>
        simp only [List.length_cons,List.length_nil] at hBlen
        omega
      | cons b2 B3 =>
        have hh := congrArg (fun W : List Nat => W.tail.tail.tail.headD 0) hmap
        have hcell : (j+1)%10+7=b2 := by
          simpa only [hfourth,List.cons_append,List.tail_cons,List.headD_cons] using hh
        have hb2 : 12≤b2 := by omega
        have hB2 : bounded (b2::B3) := by
          intro x hx
          exact hB x (List.mem_cons_of_mem b0 (List.mem_cons_of_mem b1 hx))
        have hbound : exitCarry (b2::B3).reverse 1≤1 :=
          exit_bound (b2::B3).reverse 1 (by decide)
            (fun x hx => hB2 x (List.mem_reverse.mp hx))
        have hout : exitCarry (b2::B3).reverse 1=1 := by
          simp only [List.reverse_cons,exit_append,exitCarry] at hbound ⊢
          omega
        exact ⟨by simpa only [List.tail_cons,List.headD_cons] using hb2,
          by simpa only [List.tail_cons] using hout⟩

/-- The actual reverse-zero suffix after V's third coefficient8 transports
a fourth coefficient at least7 to the preceding phase14 theorem. -/
theorem aligned_two_four_eight_large_fourth
    (V U B : List Nat) (f : Nat) (H : List Nat)
    (hU : bounded U) (hB : bounded B)
    (hV : V=2::4::8::f::H) (hf : 7≤f)
    (hr : exitCarry (f::H).reverse 0=0)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    12≤B.tail.tail.headD 0 ∧ exitCarry B.tail.tail.reverse 1=1 := by
  have hsmall : f+exitCarry H.reverse 0<10 := by
    have hq : (f+exitCarry H.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    omega
  have hf10 : f<10 := by omega
  have hfdiv : f/10=0 := Nat.div_eq_of_lt hf10
  let j := 2*f+exitCarry H.reverse 0
  have hjlo : 14≤j := by dsimp only [j]; omega
  have hjhi : j≤18 := by dsimp only [j]; omega
  have hcell : f%10+(f+exitCarry H.reverse 0)%10=j := by
    rw [Nat.mod_eq_of_lt hf10,Nat.mod_eq_of_lt hsmall]
    dsimp only [j]
    omega
  have h8r : exitCarry (8::f::H).reverse 0=0 := by
    have hq : (8+exitCarry (f::H).reverse 0)/10=0 := by
      rw [hr]
      decide
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have h4r : exitCarry (4::8::f::H).reverse 0=0 := by
    have hq : (4+exitCarry (8::f::H).reverse 0)/10=0 := by
      rw [h8r]
      decide
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hshape : U=4::8::16::j::
      N152CarrySeparation.NeutralRunInverse.aligned H 0 0 := by
    have hh := hUform
    rw [hV] at hh
    simpa only [aligned_cons,h4r,h8r,hr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,hcell,hfdiv] using hh
  exact phase14_four_eight_sixteen_large_fourth
    U B j (N152CarrySeparation.NeutralRunInverse.aligned H 0 0)
    hU hB hshape hjlo hjhi hmap

#print axioms phase14_four_eight_sixteen_large_fourth
#print axioms aligned_two_four_eight_large_fourth
end UniformCapLeftTailDynamics.PhaseFourteenLargeFourth
