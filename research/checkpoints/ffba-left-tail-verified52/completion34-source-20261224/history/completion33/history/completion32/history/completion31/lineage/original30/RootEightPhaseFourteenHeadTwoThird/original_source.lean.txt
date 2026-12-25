import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix

/-! Necessary third-cell states for the same phase13 head2 word.
The full phase14 terminal16, both reverse scans, and the preceding
normalization are retained. This does not assert a returning-cap example. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenHeadTwoThird
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev ThirdBaseState (x c r q b : Nat) : Prop :=
  (x=0 ∧ c=1 ∧ r=1 ∧ q=0 ∧ b=9) ∨
  (x=1 ∧ c=0 ∧ r=2 ∧ q=0 ∧ b=10) ∨
  (x=3 ∧ c=0 ∧ r=6 ∧ q=0 ∧ b=14) ∨
  (x=3 ∧ c=1 ∧ r=7 ∧ q=0 ∧ b=15) ∨
  (x=5 ∧ c=0 ∧ r=10 ∧ q=1 ∧ b=9) ∨
  (x=5 ∧ c=1 ∧ r=11 ∧ q=1 ∧ b=10) ∨
  (x=7 ∧ c=1 ∧ r=15 ∧ q=1 ∧ b=14) ∨
  (x=8 ∧ c=0 ∧ r=16 ∧ q=1 ∧ b=15)

abbrev HeadTwoThirdState (v x c r q b : Nat) : Prop :=
  (v=4 ∧ ThirdBaseState x c r q b) ∨
  (v=8 ∧ ∃ y : Nat, x=y+10 ∧ ThirdBaseState y c r q b)

private theorem image_branch (u r e q b : Nat)
    (hu : u=8 ∨ u=17) (hr : r≤18) (he : e≤1)
    (hqform : q=(r+e)/10) (hblo : 9≤b) (hbhi : b≤15)
    (hform : b=(r+u/10)%10+(u+q)%10) :
    (q=0 ∧ b=r+8) ∨ (q=1 ∧ b+1=r) := by
  have hqbit : q≤1 := by omega
  by_cases hq0 : q=0
  · have hrlt : r<10 := by omega
    rcases hu with rfl|rfl
    · simp only [hq0,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] at hform
      rw [Nat.mod_eq_of_lt hrlt] at hform
      exact Or.inl ⟨hq0,by omega⟩
    · simp only [hq0,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] at hform
      have hr8 : r≤8 := by omega
      have hm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hform
      exact Or.inl ⟨hq0,by omega⟩
  · have hq1 : q=1 := by omega
    have hr9 : 9≤r := by omega
    rcases hu with rfl|rfl
    · simp only [hq1,Nat.reduceDiv,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] at hform
      have hr10 : 10≤r := by omega
      have hm : r%10+10=r := by omega
      exact Or.inr ⟨hq1,by omega⟩
    · simp only [hq1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hform
      have hr10 : 10≤r := by omega
      have hm : (r+1)%10+9=r := by omega
      exact Or.inr ⟨hq1,by omega⟩

private theorem base_states (x c r q b : Nat)
    (hc : c≤1) (hrform : r=2*x+c)
    (hbranch : (q=0 ∧ b=r+8) ∨ (q=1 ∧ b+1=r))
    (hb : b=9 ∨ b=10 ∨ b=14 ∨ b=15) :
    ThirdBaseState x c r q b := by
  rcases hbranch with ⟨hq,hbr⟩|⟨hq,hbr⟩ <;>
    rcases hb with rfl|rfl|rfl|rfl <;>
    simp only [ThirdBaseState,hq,Nat.reduceEq,false_and,and_false,
      true_and,and_true,false_or,or_false] <;> omega

private theorem source_states (v x c r q b : Nat)
    (hx : x≤18) (hc : c≤1)
    (hstart : (v=4 ∧ (x+c)/10=0) ∨
      (v=8 ∧ (x+c)/10=1))
    (hrform : r=x%10+(x+c)%10)
    (hbranch : (q=0 ∧ b=r+8) ∨ (q=1 ∧ b+1=r))
    (hb : b=9 ∨ b=10 ∨ b=14 ∨ b=15) :
    HeadTwoThirdState v x c r q b := by
  rcases hstart with ⟨hv,hzero⟩|⟨hv,hone⟩
  · have hxl : x<10 := by omega
    have hxcl : x+c<10 := by omega
    have hlinear : r=2*x+c := by
      rw [Nat.mod_eq_of_lt hxl,Nat.mod_eq_of_lt hxcl] at hrform
      omega
    exact Or.inl ⟨hv,base_states x c r q b hc hlinear hbranch hb⟩
  · have hrne : r≠9 := by
      rcases hbranch with ⟨hq,hbr⟩|⟨hq,hbr⟩ <;> omega
    have hxlo : 10≤x := by
      by_cases hx10 : 10≤x
      · exact hx10
      · have hx9 : x=9 := by omega
        have hc1 : c=1 := by omega
        have hr9 : r=9 := by
          simpa only [hx9,hc1,Nat.reduceAdd,Nat.reduceMod] using hrform
        exact False.elim (hrne hr9)
    have hlinear : r=2*(x-10)+c := by omega
    have hxsplit : x=(x-10)+10 := by omega
    exact Or.inr ⟨hv,x-10,hxsplit,
      base_states (x-10) c r q b hc hlinear hbranch hb⟩

/-- All carries are exits of the displayed actual tails. The terminal16
is retained in hmap; no replacement output prefix is selected. -/
theorem phase14_head_two_twelve_third_states
    (V U B : List Nat) (hV : bounded V) (hU : bounded U)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hhead : V.headD 0=2)
    (hstart : (V.tail.headD 0=4 ∧ exitCarry V.tail.tail.reverse 0=0) ∨
      (V.tail.headD 0=8 ∧ exitCarry V.tail.tail.reverse 0=1))
    (hXne : V.tail.tail≠[])
    (hmap : phase14Prefix U=(11::B)++[16])
    (hBsecond : B.tail.headD 0∈[9,10,14,15]) :
    HeadTwoThirdState (V.tail.headD 0) (V.tail.tail.headD 0)
      (exitCarry V.tail.tail.tail.reverse 0) (U.tail.tail.headD 0)
      (exitCarry U.tail.tail.reverse 0) (B.tail.headD 0) := by
  cases V with
  | nil => simp at hhead
  | cons v0 P =>
    have hv0 : v0=2 := by simpa only [List.headD_cons] using hhead
    subst v0
    cases P with
    | nil => exact False.elim (hXne rfl)
    | cons v X =>
      cases X with
      | nil => exact False.elim (hXne rfl)
      | cons x Y =>
        have hx : x≤18 := hV x (by simp)
        have hY : bounded Y := by
          intro y hy
          exact hV y (List.mem_cons_of_mem 2
            (List.mem_cons_of_mem v (List.mem_cons_of_mem x hy)))
        let c := exitCarry Y.reverse 0
        let k := exitCarry (x::Y).reverse 0
        let r := x%10+(x+c)%10
        let T := N152CarrySeparation.NeutralRunInverse.aligned Y (x/10) 0
        let R := N152CarrySeparation.NeutralRunInverse.aligned (x::Y) 0 0
        let u := 2*v+k
        let q := exitCarry R.reverse 0
        let e := exitCarry T.reverse 0
        let b := B.tail.headD 0
        have hc : c≤1 := exit_bound Y.reverse 0 (by decide)
          (fun y hy => hY y (List.mem_reverse.mp hy))
        have hkform : k=(x+c)/10 := by
          simp only [k,List.reverse_cons,exit_append,exitCarry,c]
        have hkin : exitCarry (x::Y).reverse 0=k := rfl
        have hstart' : (v=4 ∧ k=0) ∨ (v=8 ∧ k=1) := by
          simpa only [List.tail_cons,List.headD_cons,k] using hstart
        have hvlt : v<10 := by
          rcases hstart' with ⟨hv,hk⟩|⟨hv,hk⟩ <;> omega
        have hvklt : v+k<10 := by
          rcases hstart' with ⟨hv,hk⟩|⟨hv,hk⟩ <;> omega
        have hvmod : v%10=v := Nat.mod_eq_of_lt hvlt
        have hvkmod : (v+k)%10=v+k := Nat.mod_eq_of_lt hvklt
        have hvdiv : v/10=0 := Nat.div_eq_of_lt hvlt
        have htail : exitCarry (v::x::Y).reverse 0=0 := by
          have hz : (v+k)/10=0 := Nat.div_eq_of_lt hvklt
          simpa only [List.reverse_cons,exit_append,exitCarry,k] using hz
        have hsum : v+(v+k)=2*v+k := by omega
        have hRword : R=r::T := by
          change N152CarrySeparation.NeutralRunInverse.aligned (x::Y) 0 0=
            (x%10+(x+c)%10)::
              N152CarrySeparation.NeutralRunInverse.aligned Y (x/10) 0
          rw [aligned_cons] <;> simp only [c,Nat.add_zero]
        have hUshape : U=4::u::R := by
          change U=4::(2*v+k)::
            N152CarrySeparation.NeutralRunInverse.aligned (x::Y) 0 0
          have hh := hUform
          rw [aligned_cons,aligned_cons] at hh
          simpa only [htail,hkin,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
            Nat.add_zero,hvmod,hvkmod,hvdiv,hsum] using hh
        have hUword : U=4::u::r::T := by
          simpa only [hRword] using hUshape
        have hr : r≤18 := hU r (by rw [hUword]; simp)
        have hT : bounded T := by
          intro y hy
          apply hU y
          rw [hUword]
          exact List.mem_cons_of_mem 4
            (List.mem_cons_of_mem u (List.mem_cons_of_mem r hy))
        have he : e≤1 := exit_bound T.reverse 0 (by decide)
          (fun y hy => hT y (List.mem_reverse.mp hy))
        have hqform : q=(r+e)/10 := by
          simp only [q,hRword,List.reverse_cons,exit_append,exitCarry,e]
        have hu : u=8 ∨ u=17 := by
          rcases hstart' with ⟨rfl,hk⟩|⟨rfl,hk⟩
          · left
            simp only [u,hk,Nat.reduceMul,Nat.reduceAdd]
          · right
            simp only [u,hk,Nat.reduceMul,Nat.reduceAdd]
        have hb : b=9 ∨ b=10 ∨ b=14 ∨ b=15 := by
          simpa only [List.mem_cons,List.mem_nil_iff,or_false,b] using hBsecond
        have hblo : 9≤b := by omega
        have hbhi : b≤15 := by omega
        have hBtailne : B.tail≠[] := by
          intro hz
          have hb0 : b=0 := by simp only [b,hz,List.headD_nil]
          omega
        have hright : (((11::B)++[16]).tail.tail).headD 0=B.tail.headD 0 := by
          cases B with
          | nil => exact False.elim (hBtailne rfl)
          | cons b0 C =>
            cases C with
            | nil => exact False.elim (hBtailne rfl)
            | cons b1 Z => rfl
        have hhi : (digits (4::u::r::T).reverse 0).reverse=
            (4+exitCarry (u::r::T).reverse 0)%10::
              (u+q)%10::(digits (r::T).reverse 0).reverse := by
          simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
            List.reverse_cons,List.reverse_nil,List.nil_append,
            List.singleton_append,q,hRword]
        have hh : (phase14Prefix U).tail.tail.headD 0=
            (((11::B)++[16]).tail.tail).headD 0 :=
          congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
        rw [hright,hUword] at hh
        have hform : b=(r+u/10)%10+(u+q)%10 := by
          simpa only [phase14Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
            Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,b] using hh.symm
        have hbranch := image_branch u r e q b hu hr he hqform hblo hbhi hform
        have hscalarStart : (v=4 ∧ (x+c)/10=0) ∨
            (v=8 ∧ (x+c)/10=1) := by
          rcases hstart' with ⟨hv,hk⟩|⟨hv,hk⟩
          · exact Or.inl ⟨hv,hkform.symm.trans hk⟩
          · exact Or.inr ⟨hv,hkform.symm.trans hk⟩
        have hs := source_states v x c r q b hx hc hscalarStart rfl hbranch hb
        change HeadTwoThirdState v x c (U.tail.tail.headD 0)
          (exitCarry U.tail.tail.reverse 0) b
        simpa only [hUshape,List.tail_cons,hRword,List.headD_cons,q] using hs

#print axioms phase14_head_two_twelve_third_states
end UniformCapLeftTailDynamics.PhaseFourteenHeadTwoThird
