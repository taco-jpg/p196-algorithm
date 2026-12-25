import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix

/-! Incompatible third-cell bounds for the same phase13 prefix 6,13.
All finite tails, actual reverse carries, and the phase14 terminal remain. -/
namespace UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


private theorem bounded_phase12_first (u c : Nat) (hu : u≤18) (hc : c≤1)
    (hh : u%10+(2+(u+c)/10)=6) : u=4 ∨ u=13 := by
  have hfinite : ∀ u : Fin 19, ∀ c : Fin 2,
      u.val%10+(2+(u.val+c.val)/10)=6 → u.val=4 ∨ u.val=13 := by decide
  exact hfinite ⟨u,by omega⟩ ⟨c,by omega⟩ hh

private theorem bounded_phase12_second (u r e : Nat)
    (hr : r≤18) (he : e≤1) (hu : u=4 ∨ u=13)
    (hs : (r+u/10)%10+(u+(r+e)/10)%10=13) :
    8≤(r+e)%10 := by
  have hfinite : ∀ r : Fin 19, ∀ e : Fin 2,
      (r.val%10+(4+(r.val+e.val)/10)%10=13 → 8≤(r.val+e.val)%10) ∧
      ((r.val+1)%10+(13+(r.val+e.val)/10)%10=13 → 8≤(r.val+e.val)%10) := by
    decide
  rcases hu with rfl|rfl
  · apply (hfinite ⟨r,by omega⟩ ⟨e,by omega⟩).1
    simpa only [Nat.reduceDiv,Nat.add_zero] using hs
  · apply (hfinite ⟨r,by omega⟩ ⟨e,by omega⟩).2
    simpa only [Nat.reduceDiv] using hs

private theorem bounded_phase14_third (w d e : Nat)
    (hw : w≤18) (hd : d≤1) (he : e≤1) (hin : (w+d)/10=0)
    (hupper : ((w+1)%10+(w+d)%10)%10+6+
      (((w+1)%10+(w+d)%10+e)/10)≤9) : w≤5 := by
  have hfinite : ∀ w : Fin 19, ∀ d : Fin 2, ∀ e : Fin 2,
      (w.val+d.val)/10=0 →
      ((w.val+1)%10+(w.val+d.val)%10)%10+6+
        (((w.val+1)%10+(w.val+d.val)%10+e.val)/10)≤9 → w.val≤5 := by
    decide
  exact hfinite ⟨w,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩ hin hupper

private theorem high_two (a b : Nat) (D : List Nat) (k : Nat) :
    (digits (a::b::D).reverse k).reverse =
      (a+exitCarry (b::D).reverse k)%10::
        (b+exitCarry D.reverse k)%10::(digits D.reverse k).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem first12 (a : Nat) (D : List Nat) :
    (phase12Prefix (a::D)).headD 0 =
      a%10+(2+(a+exitCarry D.reverse 0)/10) := by
  simp only [phase12Prefix,digits,List.cons_append,List.zipWith_cons_cons,
    List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_zero]

private theorem second12 (a b : Nat) (D : List Nat) :
    (phase12Prefix (a::b::D)).tail.headD 0 =
      (b+a/10)%10+(a+exitCarry (b::D).reverse 0)%10 := by
  have hh := high_two a b D 0
  simp only [phase12Prefix,hh,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem third12 (a b c : Nat) (D : List Nat) :
    (phase12Prefix (a::b::c::D)).tail.tail.headD 0 =
      (c+(b+a/10)/10)%10+(b+exitCarry (c::D).reverse 0)%10 := by
  have hh := high_two a b (c::D) 0
  simp only [phase12Prefix,hh,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem third14 (a b c : Nat) (D : List Nat) :
    (phase14Prefix (a::b::c::D)).tail.tail.headD 0 =
      (c+(b+a/10)/10)%10+(b+exitCarry (c::D).reverse 0)%10 := by
  have hh := high_two a b (c::D) 0
  simp only [phase14Prefix,hh,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem reverse_zero_head_upper (L : List Nat) (i : Nat)
    (h : exitCarry L.reverse i=0) : L.headD 0≤9 := by
  cases L with
  | nil => simp
  | cons a A =>
    simp only [List.reverse_cons,exit_append,exitCarry] at h
    change a≤9
    omega

/-- The full phase12 map has a third cell at least eight whenever its
first two cells are six and thirteen. Singleton source words are checked. -/
theorem phase12_six_thirteen_third_lower
    (U V : List Nat) (hU : bounded U)
    (hVform : V=phase12Prefix U)
    (hhead : V.headD 0=6) (hsecond : V.tail.headD 0=13) :
    V.tail.tail≠[] ∧ 8≤V.tail.tail.headD 0 := by
  cases U with
  | nil => simp [hVform,phase12Prefix,digits,exitCarry] at hhead
  | cons u A =>
    have hu : u≤18 := hU u List.mem_cons_self
    have hA : bounded A := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    have ha : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0
      (by decide) (fun x hx => hA x (List.mem_reverse.mp hx))
    have hh := hhead
    rw [hVform,first12] at hh
    have huc : u=4 ∨ u=13 := bounded_phase12_first u (exitCarry A.reverse 0) hu ha hh
    cases A with
    | nil =>
      rcases huc with rfl|rfl <;>
        simp [hVform,phase12Prefix,digits,exitCarry] at hsecond
    | cons r D =>
      have hr : r≤18 := hA r List.mem_cons_self
      have hD : bounded D := by
        intro x hx
        exact hA x (List.mem_cons_of_mem r hx)
      let e := exitCarry D.reverse 0
      let q := exitCarry (r::D).reverse 0
      have he : e≤1 := exit_bound D.reverse 0 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
      have hqform : q=(r+e)/10 := by
        simp only [q,List.reverse_cons,exit_append,exitCarry,e]
      have hq : q≤1 := by omega
      have hs : (r+u/10)%10+(u+q)%10=13 := by
        simpa only [hVform,second12,q] using hsecond
      have hhigh : 8≤(r+e)%10 := by
        rw [hqform] at hs
        exact bounded_phase12_second u r e hr he huc hs
      have hlower : 8≤V.tail.tail.headD 0 := by
        cases D with
        | nil =>
          have hh0 : 8≤r%10 := by
            simpa only [e,List.reverse_nil,exitCarry,Nat.add_zero] using hhigh
          have hv : V.tail.tail.headD 0 =
              2+(r+u/10)/10+r%10 := by
            simp [hVform,phase12Prefix,digits,exitCarry]
          rw [hv]
          omega
        | cons d E =>
          have hv : V.tail.tail.headD 0 =
              (d+(r+u/10)/10)%10+(r+e)%10 := by
            simpa only [hVform,third12,e]
          rw [hv]
          omega
      refine ⟨?_,hlower⟩
      intro hz
      rw [hz] at hlower
      change 8≤0 at hlower
      omega

/-- The same phase14 terminal equation and actual B-tail outlet force
the third coefficient of the prefix six,thirteen to be at most five. -/
theorem phase14_six_thirteen_third_upper
    (V W B : List Nat) (hV : bounded V) (hW : bounded W)
    (hhead : V.headD 0=6) (hsecond : V.tail.headD 0=13)
    (hVr : exitCarry V.tail.tail.reverse 0=0)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hBtail : exitCarry B.tail.reverse 1=0)
    (hmap : phase14Prefix W=(11::B)++[16]) :
    V.tail.tail.headD 0≤5 := by
  cases V with
  | nil => simp at hhead
  | cons a A =>
    have ha : a=6 := by simpa only [List.headD_cons] using hhead
    subst a
    cases A with
    | nil => simp at hsecond
    | cons b T =>
      have hb : b=13 := by
        simpa only [List.tail_cons,List.headD_cons] using hsecond
      subst b
      cases T with
      | nil => simp
      | cons w E =>
        have hw : w≤18 := hV w (by simp)
        have hE : bounded E := by
          intro x hx
          exact hV x (by simp [hx])
        let d := exitCarry E.reverse 0
        have hd : d≤1 := exit_bound E.reverse 0 (by decide)
          (fun x hx => hE x (List.mem_reverse.mp hx))
        have hT0 : exitCarry (w::E).reverse 0=0 := by
          simpa only [List.tail_cons] using hVr
        have hin : (w+d)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,d] using hT0
        have h13 : exitCarry (13::w::E).reverse 0=1 := by
          rw [List.reverse_cons,exit_append,hT0]
          rfl
        let r := (w+1)%10+(w+d)%10
        let F := N152CarrySeparation.NeutralRunInverse.aligned E ((w+1)/10) 0
        have hWword : W=13::6::r::F := by
          simp only [hWform,aligned_cons,h13,hT0,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,r,d,F]
        have hF : bounded F := by
          intro x hx
          exact hW x (by rw [hWword]; simp [hx])
        have hr : r≤18 := hW r (by rw [hWword]; simp)
        let e := exitCarry F.reverse 0
        let q := exitCarry (r::F).reverse 0
        have he : e≤1 := exit_bound F.reverse 0 (by decide)
          (fun x hx => hF x (List.mem_reverse.mp hx))
        have hqform : q=(r+e)/10 := by
          simp only [q,List.reverse_cons,exit_append,exitCarry,e]
        have hq : q≤1 := by omega
        have hBne : B.tail≠[] := by
          intro hz
          rw [hz] at hBtail
          change (1:Nat)=0 at hBtail
          omega
        have hBbound : B.tail.headD 0≤9 :=
          reverse_zero_head_upper B.tail 1 hBtail
        have hcat : (((11::B)++[16]).tail.tail).headD 0=B.tail.headD 0 := by
          cases B with
          | nil => simp at hBne
          | cons b C =>
            cases C with
            | nil => simp at hBne
            | cons c C => rfl
        have hh := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
        dsimp only at hh
        rw [hcat,hWword,third14] at hh
        have hthird : r%10+6+q=B.tail.headD 0 := by
          simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,q] at hh
          have hm : (6+q)%10=6+q := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hh
          omega
        have hscalar : r%10+6+(r+e)/10≤9 := by
          rw [← hqform]
          omega
        change w≤5
        exact bounded_phase14_third w d e hw hd he hin hscalar

#print axioms phase12_six_thirteen_third_lower
#print axioms phase14_six_thirteen_third_upper
end UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion
