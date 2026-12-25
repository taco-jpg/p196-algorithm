import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
import P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import Lean.PrivateName

/-! Recover the complete phase10 source of the actual phase11 prefix9,11.
The same residual word and the original terminal inlet are retained.
The empty residual source has its explicit terminal image [13]. -/
namespace UniformCapLeftTailDynamics.PhaseTenNineElevenSource
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTenFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_nine11_first10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.first10))

macro "ffba_nine11_second10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.second10))

macro "ffba_nine11_digit_pair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

private theorem first10 (r : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::A) z).headD 0=
      r%10+(6+(r+exitCarry A.reverse ((z+1)/10))/10) := by
  exact ffba_nine11_first10 r A z

private theorem second10 (r s : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::s::A) z).tail.headD 0=
      (s+r/10)%10+(r+exitCarry (s::A).reverse ((z+1)/10))%10 := by
  exact ffba_nine11_second10 r s A z

private theorem digit_pair (x k d : Nat)
    (hx : x≤18) (hk : k≤1) (hd : d≤8)
    (h : (x+k)/10+x%10=d ∨ (x+k)/10+(x+1)%10=d+1) :
    x=d ∨ x=d+9 := by
  exact ffba_nine11_digit_pair x k d hx hk hd h

def residualImage (A : List Nat) (s z : Nat) : List Nat :=
  List.zipWith (·+·)
    (digits A (s/10)++[(z+exitCarry A (s/10))%10])
    ((s+exitCarry A.reverse ((z+1)/10))%10::
      (digits A.reverse ((z+1)/10)).reverse)

private theorem source_factor
    (r s z : Nat) (A : List Nat)
    (hr : r=3 ∨ r=12) (hs : s=8 ∨ s=17)
    (hc : exitCarry A.reverse ((z+1)/10)≤1) :
    phase10Prefix (r::s::A) z=9::11::residualImage A s z := by
  have hdiv : (s+exitCarry A.reverse ((z+1)/10))/10=s/10 := by
    rcases hs with rfl|rfl <;> omega
  have hsq : exitCarry (s::A).reverse ((z+1)/10)=s/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hdiv
  have hrq : exitCarry (r::s::A).reverse ((z+1)/10)=r/10 := by
    calc
      exitCarry (r::s::A).reverse ((z+1)/10)=
          (r+exitCarry (s::A).reverse ((z+1)/10))/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      _=r/10 := by
        rw [hsq]
        rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> decide
  have hhi : (digits (r::s::A).reverse ((z+1)/10)).reverse=
      (r+s/10)%10::(s+exitCarry A.reverse ((z+1)/10))%10::
        (digits A.reverse ((z+1)/10)).reverse := by
    simp only [List.reverse_cons,digits_append,digits,exit_append,exitCarry,
      List.reverse_append,List.reverse_nil,List.nil_append,
      List.singleton_append,hdiv]
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;>
    simp only [phase10Prefix,hhi,hrq,residualImage,digits,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons]

/-- Both source cells and the complete remaining image belong to the
given phase10 word. No residual carry or replacement word is selected. -/
theorem phase10_nine_eleven_source
    (R T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hword : phase10Prefix R z=9::11::T) :
    ∃ r s A, bounded A ∧ R=r::s::A ∧
      (r=3 ∨ r=12) ∧ (s=8 ∨ s=17) ∧
      T=residualImage A s z ∧ (A=[] → T=[13]) := by
  have hk : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  have hhead : (phase10Prefix R z).headD 0=9 := by
    simp only [hword,List.headD_cons]
  cases R with
  | nil =>
    rcases hz with rfl|rfl <;>
      simp [phase10Prefix,digits,exitCarry] at hhead
  | cons r C =>
    have hr : r≤18 := hR r List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hR x (List.mem_cons_of_mem r hx)
    have hc : exitCarry C.reverse ((z+1)/10)≤1 :=
      exit_bound C.reverse ((z+1)/10) hk
        (fun x hx => hC x (List.mem_reverse.mp hx))
    rw [first10] at hhead
    have hrpair : r=3 ∨ r=12 := by
      apply digit_pair r (exitCarry C.reverse ((z+1)/10)) 3
        hr hc (by decide)
      left
      omega
    cases C with
    | nil =>
      rcases hrpair with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simp [phase10Prefix,digits,exitCarry] at hword
    | cons s A =>
      have hs : s≤18 := hC s List.mem_cons_self
      have hA : bounded A := by
        intro x hx
        exact hC x (List.mem_cons_of_mem s hx)
      let c := exitCarry A.reverse ((z+1)/10)
      have hcA : c≤1 :=
        exit_bound A.reverse ((z+1)/10) hk
          (fun x hx => hA x (List.mem_reverse.mp hx))
      have hq : (s+c)/10≤1 := by omega
      have hqform : exitCarry (s::A).reverse ((z+1)/10)=(s+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hsecond : (phase10Prefix (r::s::A) z).tail.headD 0=11 := by
        simp only [hword,List.tail_cons,List.headD_cons]
      rw [second10,hqform] at hsecond
      have hspair : s=8 ∨ s=17 := by
        apply digit_pair s c 8 hs hcA (by decide)
        rcases hrpair with hr3|hr12
        · have hm : (3+(s+c)/10)%10=3+(s+c)/10 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hr3] at hsecond
          simp only [Nat.reduceDiv,Nat.add_zero,hm] at hsecond
          left
          omega
        · have hm : (12+(s+c)/10)%10=2+(s+c)/10 := by omega
          rw [hr12] at hsecond
          simp only [Nat.reduceDiv,hm] at hsecond
          right
          omega
      have hfactor := source_factor r s z A hrpair hspair hcA
      have hT : T=residualImage A s z :=
        (List.cons.inj ((List.cons.inj (hword.symm.trans hfactor)).2)).2
      refine ⟨r,s,A,hA,rfl,hrpair,hspair,hT,?_⟩
      intro hnil
      rw [hT,hnil]
      rcases hspair with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simp [residualImage,digits,exitCarry]

#print axioms phase10_nine_eleven_source
end UniformCapLeftTailDynamics.PhaseTenNineElevenSource
