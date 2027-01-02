import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix

/-! The retained head14 row pulls back to the second cells of the SAME
phase13 and phase14 words. No upper-bound classification is repeated. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenSecondPullback
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem second_fourteen_forces (r q : Nat)
    (hr : r≤18) (hq : q≤1) (he : r%10+(4+q)%10=14) :
    r=9 ∧ q=1 := by
  have hm : (4+q)%10=4+q := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  by_cases hs : r<10
  · rw [Nat.mod_eq_of_lt hs] at he
    omega
  · have hm : r%10=r-10 := by omega
    rw [hm] at he
    omega

private theorem zero_source_nine_forces (v c : Nat)
    (hc : c≤1) (hq : (v+c)/10=0)
    (he : v%10+(v+c)%10=9) : v=4 ∧ c=1 := by
  have hlt : v+c<10 := by omega
  have hvl : v<10 := by omega
  rw [Nat.mod_eq_of_lt hvl,Nat.mod_eq_of_lt hlt] at he
  omega

private theorem nine_outlet_one (d : Nat) (hd : d≤1)
    (h : (9+d)/10=1) : d=1 := by omega

/-- The unchanged phase14 map retains the target leading11 and terminal16.
The remaining source tail and its actual aligned image both have reverse
inlet0 carry1. The literal prefix is part of the conclusion. -/
theorem phase14_head_fourteen_second_pullback
    (V U B : List Nat) (hV : bounded V) (hU : bounded U)
    (hVhead : V.headD 0=2) (hVtail : exitCarry V.tail.reverse 0=0)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hBne : B≠[]) (hBhead : B.headD 0=14)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    ∃ X, V=2::4::X ∧
      U=4::9::N152CarrySeparation.NeutralRunInverse.aligned X 0 0 ∧
      bounded X ∧ X≠[] ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) ∧
      exitCarry X.reverse 0=1 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1 ∧
      exitCarry U.tail.reverse 0=1 := by
  cases V with
  | nil =>
    change (0 : Nat)=2 at hVhead
    exact False.elim ((by decide : (0 : Nat)≠2) hVhead)
  | cons v0 P =>
    have hv0 : v0=2 := by simpa only [List.headD_cons] using hVhead
    subst v0
    cases P with
    | nil =>
      have hUone : U=[4] := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]
          using hUform
      have hlen : 2=B.length+2 := by
        simpa [hUone,phase14Prefix,digits,exitCarry,Nat.add_assoc,
          Nat.add_comm,Nat.add_left_comm] using congrArg List.length hmap
      have hz : B.length=0 := by omega
      exact False.elim (hBne (List.length_eq_zero_iff.mp hz))
    | cons v X =>
      change exitCarry (v::X).reverse 0=0 at hVtail
      have hX : bounded X := by
        intro y hy
        exact hV y (List.mem_cons_of_mem 2 (List.mem_cons_of_mem v hy))
      let c := exitCarry X.reverse 0
      let r := v%10+(v+c)%10
      let R := N152CarrySeparation.NeutralRunInverse.aligned X (v/10) 0
      let q := exitCarry (r::R).reverse 0
      have hc : c≤1 := exit_bound X.reverse 0 (by decide)
        (by simpa [bounded] using hX)
      have hsource : (v+c)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hVtail
      have hUword : U=4::r::R := by
        simpa only [aligned_cons,hVtail,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv] using hUform
      have hRcons : bounded (r::R) := by
        intro y hy
        apply hU y
        rw [hUword]
        exact List.mem_cons_of_mem 4 hy
      have hr : r≤18 := hRcons r (by simp)
      have hR : bounded R := by
        intro y hy
        exact hRcons y (List.mem_cons_of_mem r hy)
      have hq : q≤1 := exit_bound (r::R).reverse 0 (by decide)
        (fun y hy => hRcons y (List.mem_reverse.mp hy))
      have hhi :
          (digits (4::r::R).reverse 0).reverse=
            (4+exitCarry (r::R).reverse 0)%10::
              (digits (r::R).reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.singleton_append]
      have hBcat : (B++[16]).headD 0=14 := by
        cases B with
        | nil => exact False.elim (hBne rfl)
        | cons b T => simpa only [List.cons_append,List.headD_cons] using hBhead
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      dsimp only at hh
      rw [hUword] at hh
      change (phase14Prefix (4::r::R)).tail.headD 0=
        (B++[16]).headD 0 at hh
      rw [hBcat] at hh
      have he : r%10+(4+q)%10=14 := by
        simpa only [phase14Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero,Nat.reduceDiv] using hh
      obtain ⟨hr9,hq1⟩ := second_fourteen_forces r q hr hq he
      obtain ⟨hv4,hc1⟩ := zero_source_nine_forces v c hc hsource hr9
      have hd : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0
        (by decide) (by simpa [bounded] using hR)
      have hqform : (9+exitCarry R.reverse 0)/10=1 := by
        change exitCarry (r::R).reverse 0=1 at hq1
        simpa only [List.reverse_cons,exit_append,exitCarry,hr9] using hq1
      have hd1 := nine_outlet_one (exitCarry R.reverse 0) hd hqform
      have hRzero : R=N152CarrySeparation.NeutralRunInverse.aligned X 0 0 := by
        simp only [R,hv4,Nat.reduceDiv]
      have hUfinal : U=4::9::N152CarrySeparation.NeutralRunInverse.aligned X 0 0 := by
        simpa only [hr9,hRzero] using hUword
      have hRbounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) := by
        simpa only [hRzero] using hR
      have hRcarry :
          exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1 := by
        simpa only [hRzero] using hd1
      have hUtail : exitCarry U.tail.reverse 0=1 := by
        simpa only [hUword,List.tail_cons] using hq1
      have hXne : X≠[] := by
        intro hz
        have hp : exitCarry X.reverse 0=1 := hc1
        rw [hz] at hp
        change (0 : Nat)=1 at hp
        exact False.elim ((by decide : (0 : Nat)≠1) hp)
      refine ⟨X,?_,hUfinal,hX,hXne,hRbounded,hc1,hRcarry,hUtail⟩
      simp only [hv4]

#print axioms phase14_head_fourteen_second_pullback
end UniformCapLeftTailDynamics.PhaseFourteenSecondPullback
