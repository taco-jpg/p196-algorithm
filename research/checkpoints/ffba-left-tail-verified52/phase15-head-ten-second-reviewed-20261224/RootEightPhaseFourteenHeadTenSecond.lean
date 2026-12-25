import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix

/-! Necessary second-cell states for the SAME phase15 head10 case.
The full terminal16 and actual reverse-tail carries are retained. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenHeadTenSecond
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev HeadTenSecondState (v0 v c u0 r q : Nat) : Prop :=
  (v0=2 ∧ v=3 ∧ c=0 ∧ u0=4 ∧ r=6 ∧ q=0) ∨
  (v0=2 ∧ v=7 ∧ c=1 ∧ u0=4 ∧ r=15 ∧ q=1) ∨
  (v0=6 ∧ v=13 ∧ c=0 ∧ u0=13 ∧ r=6 ∧ q=0) ∨
  (v0=6 ∧ v=17 ∧ c=1 ∧ u0=13 ∧ r=15 ∧ q=1)

private theorem head_ten_scalar (v0 v c u0 r e q : Nat)
    (hv : v≤18) (hc : c≤1) (he : e≤1) (hr : r≤18)
    (hstart : (v0=2 ∧ (v+c)/10=0) ∨
      (v0=6 ∧ (v+c)/10=1))
    (hu : u0=2*v0+(v+c)/10)
    (hrform : r=v%10+(v+c)%10)
    (hqform : q=(r+e)/10)
    (hsecond : (r+u0/10)%10+(u0+q)%10=10) :
    HeadTenSecondState v0 v c u0 r q := by
  have hq : q≤1 := by omega
  rcases hstart with ⟨h2,hzero⟩|⟨h6,hone⟩
  · have hu4 : u0=4 := by omega
    have hvl : v<10 := by omega
    have hvcl : v+c<10 := by omega
    have hrlinear : r=2*v+c := by
      rw [Nat.mod_eq_of_lt hvl,Nat.mod_eq_of_lt hvcl] at hrform
      omega
    have hmod : (u0+q)%10=4+q := by rw [hu4]; omega
    have hdiv : u0/10=0 := by rw [hu4]; decide
    rw [hdiv,Nat.add_zero,hmod] at hsecond
    by_cases hq0 : q=0
    · have hr6 : r=6 := by omega
      have hv3 : v=3 := by omega
      have hc0 : c=0 := by omega
      exact Or.inl ⟨h2,hv3,hc0,hu4,hr6,hq0⟩
    · have hq1 : q=1 := by omega
      have hr15 : r=15 := by omega
      have hv7 : v=7 := by omega
      have hc1 : c=1 := by omega
      exact Or.inr (Or.inl ⟨h2,hv7,hc1,hu4,hr15,hq1⟩)
  · have hu13 : u0=13 := by omega
    have hmod : (u0+q)%10=3+q := by rw [hu13]; omega
    have hdiv : u0/10=1 := by rw [hu13]; decide
    rw [hdiv,hmod] at hsecond
    have hvlo : 10≤v := by
      by_cases h : 10≤v
      · exact h
      · have hv9 : v=9 := by omega
        have hc1 : c=1 := by omega
        have hr9 : r=9 := by
          simpa only [hv9,hc1,Nat.reduceAdd,Nat.reduceMod] using hrform
        rw [hr9] at hsecond
        simp only [Nat.reduceAdd,Nat.reduceMod] at hsecond
        omega
    have hrlinear : r+20=2*v+c := by omega
    by_cases hq0 : q=0
    · have hr6 : r=6 := by omega
      have hv13 : v=13 := by omega
      have hc0 : c=0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨h6,hv13,hc0,hu13,hr6,hq0⟩))
    · have hq1 : q=1 := by omega
      have hr15 : r=15 := by omega
      have hv17 : v=17 := by omega
      have hc1 : c=1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨h6,hv17,hc1,hu13,hr15,hq1⟩))

/-- Every displayed carry belongs to the same source or target tail.
The remaining source tail is nonempty by the complete terminal equation
and the actual B-tail reverse inlet1 outlet0. -/
theorem phase14_head_ten_second_states (V U B : List Nat)
    (hV : bounded V) (hU : bounded U)
    (hhead : (V.headD 0=2 ∧ exitCarry V.tail.reverse 0=0) ∨
      (V.headD 0=6 ∧ exitCarry V.tail.reverse 0=1))
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hBhead : B.headD 0=10) (hBtail : exitCarry B.tail.reverse 1=0)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    V.tail.tail≠[] ∧
      HeadTenSecondState (V.headD 0) (V.tail.headD 0)
        (exitCarry V.tail.tail.reverse 0) (U.headD 0) (U.tail.headD 0)
        (exitCarry U.tail.reverse 0) := by
  have hBne : B≠[] := by
    intro hz
    rw [hz] at hBhead
    change (0 : Nat)=10 at hBhead
    omega
  cases V with
  | nil => simp at hhead
  | cons v0 P =>
    cases P with
    | nil =>
      have hlen := congrArg List.length hmap
      rw [hUform] at hlen
      simp [phase14Prefix,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,exitCarry] at hlen
      have hz : B=[] := List.length_eq_zero.mp (by omega)
      exact False.elim (hBne hz)
    | cons v X =>
      have hv : v≤18 := hV v (by simp)
      have hX : bounded X := by
        intro x hx
        exact hV x (List.mem_cons_of_mem v0 (List.mem_cons_of_mem v hx))
      let c := exitCarry X.reverse 0
      let s := (v+c)/10
      let u0 := 2*v0+s
      let r := v%10+(v+c)%10
      let R := N152CarrySeparation.NeutralRunInverse.aligned X (v/10) 0
      let e := exitCarry R.reverse 0
      let q := exitCarry (r::R).reverse 0
      have hc : c≤1 := exit_bound X.reverse 0 (by decide)
        (by simpa [bounded] using hX)
      have hstart : (v0=2 ∧ (v+c)/10=0) ∨
          (v0=6 ∧ (v+c)/10=1) := by
        simpa only [List.headD_cons,List.tail_cons,List.reverse_cons,
          exit_append,exitCarry,c] using hhead
      have hfirst : (v0+0)%10+(v0+s)%10=u0 := by
        rcases hstart with ⟨h2,h0⟩|⟨h6,h1⟩
        · simp only [u0,s,h2,h0,Nat.reduceMul,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod]
        · simp only [u0,s,h6,h1,Nat.reduceMul,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod]
      have hlow : (v0+0)/10=0 := by
        rcases hstart with ⟨h2,_⟩|⟨h6,_⟩ <;> omega
      have htail : exitCarry (v::X).reverse 0=s := by
        simp only [List.reverse_cons,exit_append,exitCarry,s,c]
      have hUword : U=u0::r::R := by
        rw [aligned_cons,htail,hlow,hfirst,aligned_cons] at hUform
        simpa only [Nat.add_zero,c,r,R] using hUform
      have hRcons : bounded (r::R) := by
        intro x hx
        apply hU x
        rw [hUword]
        exact List.mem_cons_of_mem u0 hx
      have hr : r≤18 := hRcons r (by simp)
      have hR : bounded R := by
        intro x hx
        exact hRcons x (List.mem_cons_of_mem r hx)
      have he : e≤1 := exit_bound R.reverse 0 (by decide)
        (by simpa [bounded] using hR)
      have hqform : q=(r+e)/10 := by
        simp only [q,List.reverse_cons,exit_append,exitCarry,e]
      have hhi : (digits (u0::r::R).reverse 0).reverse =
          (u0+q)%10::(digits (r::R).reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.singleton_append,q]
      have hBcat : (B++[16]).headD 0=10 := by
        cases B with
        | nil => exact False.elim (hBne rfl)
        | cons b C =>
          simpa only [List.cons_append,List.headD_cons] using hBhead
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      dsimp only at hh
      rw [hUword] at hh
      change (phase14Prefix (u0::r::R)).tail.headD 0=
        (B++[16]).headD 0 at hh
      rw [hBcat] at hh
      have hsecond : (r+u0/10)%10+(u0+q)%10=10 := by
        simpa only [phase14Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero] using hh
      have hstate := head_ten_scalar v0 v c u0 r e q hv hc he hr hstart
        rfl rfl hqform hsecond
      have hXne : X≠[] := by
        intro hz
        have hlen := congrArg List.length hmap
        rw [hUword] at hlen
        simp [hz,R,phase14Prefix,N152CarrySeparation.NeutralRunInverse.aligned,
          digits,exitCarry] at hlen
        have hBlen : B.length=1 := by omega
        cases B with
        | nil => simp at hBlen
        | cons b C =>
          have hC : C=[] := List.length_eq_zero.mp (by simp at hBlen; omega)
          rw [hC] at hBtail
          change (1 : Nat)=0 at hBtail
          omega
      refine ⟨hXne,?_⟩
      simpa only [hUword,List.headD_cons,List.tail_cons,c,q] using hstate

#print axioms phase14_head_ten_second_states
end UniformCapLeftTailDynamics.PhaseFourteenHeadTenSecond
