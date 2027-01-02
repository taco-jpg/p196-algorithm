import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical
import Lean.PrivateName

/-! The surviving phase23 head-six arm retains all phase20, phase22,
and phase24 words. The closed control below concerns only the stated
word block; it is not an Accept or returning-family witness. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwentyPrefix PhaseTwentyFourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem six_reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :
    (digits (a::A).reverse c).reverse=
      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem six_phase20_length (W : List Nat) :
    (phase20Prefix W).length=W.length+1 := by
  simp [phase20Prefix,List.length_zipWith,digits_length]

/-- A control for the loose-bound inference only. In particular, no
phase22 predecessor, Accept edge, or ReturningLeftCap witness is claimed. -/
theorem phase23_six_zero_loose_bound_control :
    let A : List Nat := [6,4,5,15]
    let D : List Nat := [13,8,11,11]
    let Z : List Nat := [5,12,10,4]
    bounded A ∧ bounded D ∧ bounded Z ∧
      N152CarrySeparation.NeutralRunInverse.aligned A 1 1=D ∧
      phase24Prefix D=Z++[4] ∧
      A.headD 0=6 ∧ A.tail.headD 0≤10 ∧
      exitCarry A 1=1 ∧ exitCarry A.reverse 1=0 ∧
      exitCarry A.tail.reverse 1=0 ∧
      Z.headD 0=5 ∧ 8<Z.tail.headD 0 ∧
      exitCarry Z 0=0 ∧ exitCarry Z.reverse 0=0 ∧
      exitCarry Z.tail.reverse 0=1 := by
  simp [bounded,N152CarrySeparation.NeutralRunInverse.aligned,
    phase24Prefix,digits,exitCarry]

/-- The full phase20 terminal16 excludes both short source words.
When its target begins7,9, the next target cell is at most12. -/
private theorem six_phase20_nine_third_upper
    (W V : List Nat) (hW : bounded W) (hhead : W.headD 0=7)
    (hmap : phase20Prefix W=(7::9::V)++[16]) :
    V≠[] ∧ V.headD 0≤12 := by
  cases W with
  | nil =>
    change (0:Nat)=7 at hhead
    omega
  | cons w T =>
    have hw : w=7 := by simpa only [List.headD_cons] using hhead
    subst w
    cases T with
    | nil =>
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      change (15:Nat)=9 at hh
      omega
    | cons r S =>
      have hr18 : r≤18 := hW r (by simp)
      have hS : bounded S := by
        intro x hx
        exact hW x (List.mem_cons_of_mem 7 (List.mem_cons_of_mem r hx))
      let e := exitCarry S.reverse 0
      have he : e≤1 := exit_bound S.reverse 0 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
      have hq : exitCarry (r::S).reverse 0=(r+e)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,e]
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      have hhi := six_reverse_digits_cons 7 (r::S) 0
      have hp : r%10+(r+e)/10=2 := by
        have ht : r%10+(7+exitCarry (r::S).reverse 0)%10=9 := by
          simpa only [phase20Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
            Nat.add_zero,Nat.reduceDiv] using hh
        rw [hq] at ht
        have hqb : (r+e)/10≤1 := by omega
        have hm : (7+(r+e)/10)%10=7+(r+e)/10 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at ht
        omega
      have hrCases : r=2 ∨ r=11 :=
        phase30_digit_preimage r e 2 hr18 he (by decide) (Or.inl (by omega))
      cases S with
      | nil =>
        have hl := congrArg (fun L : List Nat => L.getLastD 0) hmap
        simp only [List.getLastD_concat] at hl
        rcases hrCases with rfl|rfl <;>
          change (10:Nat)=16 at hl <;> omega
      | cons s T =>
        have hlen := congrArg (fun L : List Nat => L.length) hmap
        dsimp only at hlen
        rw [six_phase20_length] at hlen
        simp only [List.length_append,List.length_cons,List.length_nil] at hlen
        cases V with
        | nil =>
          simp only [List.length_nil] at hlen
          omega
        | cons v U =>
          have ht := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
          have hhi0 := six_reverse_digits_cons 7 (r::s::T) 0
          have hhi1 := six_reverse_digits_cons r (s::T) 0
          have ht' : (s+r/10)%10+(r+e)%10=v := by
            simpa only [phase20Prefix,hhi0,hhi1,digits,List.cons_append,
              List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
              Nat.add_zero,Nat.reduceDiv,e] using ht
          have hv : v≤12 := by
            rcases hrCases with h2|h11
            · rw [h2] at ht'
              have hm := Nat.mod_lt (s+2/10) (by decide : 0<10)
              have hemod : (2+e)%10=2+e := Nat.mod_eq_of_lt (by omega)
              rw [hemod] at ht'
              omega
            · rw [h11] at ht'
              have hm := Nat.mod_lt (s+11/10) (by decide : 0<10)
              have hemod : (11+e)%10=1+e := by omega
              rw [hemod] at ht'
              omega
          exact ⟨by simp,by simpa only [List.headD_cons] using hv⟩

/-- The phase24 output's actual tail outlet excludes phase23 second0/1.
The source tail inlet is the actual1 and its outlet is the actual0. -/
private theorem six_phase24_second_ge_two
    (C E Z : List Nat) (hC : bounded C) (hE : bounded E) (hZ : bounded Z)
    (hhead : C.headD 0=6) (hctail : exitCarry C.tail.reverse 1=0)
    (hEform : E=N152CarrySeparation.NeutralRunInverse.aligned C 1 1)
    (hmap : phase24Prefix E=Z++[4])
    (hztail : exitCarry Z.tail.reverse 0=1) :
    2≤C.tail.headD 0 := by
  cases C with
  | nil =>
    change (0:Nat)=6 at hhead
    omega
  | cons c T =>
    have hc : c=6 := by simpa only [List.headD_cons] using hhead
    subst c
    cases T with
    | nil =>
      change (1:Nat)=0 at hctail
      omega
    | cons x X =>
      have hX : bounded X := by
        intro t ht
        exact hC t (List.mem_cons_of_mem 6 (List.mem_cons_of_mem x ht))
      let k := exitCarry X.reverse 1
      have hk : k≤1 := exit_bound X.reverse 1 (by decide)
        (fun t ht => hX t (List.mem_reverse.mp ht))
      have hqx : (x+k)/10=0 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,k] using hctail
      let r := x%10+(x+k)%10
      let R := N152CarrySeparation.NeutralRunInverse.aligned X (x/10) 1
      have hr : r=2*x+k := by
        dsimp only [r]
        have hm0 : x%10=x := Nat.mod_eq_of_lt (by omega)
        have hm1 : (x+k)%10=x+k := Nat.mod_eq_of_lt (by omega)
        rw [hm0,hm1]
        omega
      have hc0 : exitCarry (x::X).reverse 1=0 := hctail
      have hEword : E=13::r::R := by
        simpa only [aligned_cons,hc0,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,Nat.add_zero,r,R,k] using hEform
      have hR : bounded R := by
        intro t ht
        exact hE t (by rw [hEword]; simp [ht])
      let e := exitCarry R.reverse 0
      have he : e≤1 := exit_bound R.reverse 0 (by decide)
        (fun t ht => hR t (List.mem_reverse.mp ht))
      cases Z with
      | nil =>
        change (0:Nat)=1 at hztail
        omega
      | cons z Y =>
        cases Y with
        | nil =>
          change (0:Nat)=1 at hztail
          omega
        | cons y Y =>
          have hY : bounded Y := by
            intro t ht
            exact hZ t (List.mem_cons_of_mem z (List.mem_cons_of_mem y ht))
          have hg := exit_bound Y.reverse 0 (by decide)
            (fun t ht => hY t (List.mem_reverse.mp ht))
          have hyq : (y+exitCarry Y.reverse 0)/10=1 := by
            simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hztail
          have hy9 : 9≤y := by omega
          have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
          have hhi := six_reverse_digits_cons 13 (r::R) 0
          have hqR : exitCarry (r::R).reverse 0=(r+e)/10 := by
            simp only [List.reverse_cons,exit_append,exitCarry,e]
          have hp0 : (r+1)%10+(13+exitCarry (r::R).reverse 0)%10=y := by
            simpa only [hEword,phase24Prefix,hhi,digits,List.cons_append,
              List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
              Nat.add_zero,Nat.reduceDiv] using hh
          have hp : (r+1)%10+(13+(r+e)/10)%10=y := by
            simpa only [hqR] using hp0
          have hx2 : 2≤x := by
            by_cases hx : 2≤x
            · exact hx
            · have hx1 : x≤1 := by omega
              have hr3 : r≤3 := by omega
              have hq0 : (r+e)/10=0 := Nat.div_eq_of_lt (by omega)
              have hm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
              rw [hq0,hm] at hp
              change r+1+3=y at hp
              omega
          simpa only [List.tail_cons,List.headD_cons] using hx2

/-- Reuse the already accepted exact consumed-six scalar implication. -/
macro "phase23_six_second_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical
    `UniformCapLeftTailDynamics.phase30_consumed_six_head_scalar))

/-- These are actual second cells and their original reverse-tail
carries. No independent choice of any carry is asserted. -/
abbrev PhaseTwentyOneSixSecondState (A D : List Nat) : Prop :=
  A.tail≠[] ∧
    ((A.tail.headD 0=10 ∧ exitCarry A.tail.tail.reverse 1=0) ∨
     (A.tail.headD 0=14 ∧ exitCarry A.tail.tail.reverse 1=1 ∧
       exitCarry D.tail.tail.reverse 1=1))

/-- Exact full-word support for the phase23 head6/reverse-tail0 arm.
The phase20 terminal16 and phase24 terminal4 remain in the premises. -/
theorem phase23_six_zero_second_support
    (W A D C E Z : List Nat)
    (hW : bounded W) (hA : bounded A) (hD : bounded D)
    (hC : bounded C) (hE : bounded E) (hZ : bounded Z)
    (hw7 : W.headD 0=7) (ha7 : A.headD 0=7)
    (hatail : exitCarry A.tail.reverse 1=1)
    (hm20 : phase20Prefix W=A++[16])
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hm22 : phase22Prefix D=10::C)
    (hc6 : C.headD 0=6) (hctail : exitCarry C.tail.reverse 1=0)
    (hEform : E=N152CarrySeparation.NeutralRunInverse.aligned C 1 1)
    (hm24 : phase24Prefix E=Z++[4])
    (hztail : exitCarry Z.tail.reverse 0=1) :
    PhaseTwentyOneSixSecondState A D := by
  cases A with
  | nil =>
    change (0:Nat)=7 at ha7
    omega
  | cons a T =>
    have ha : a=7 := by simpa only [List.headD_cons] using ha7
    subst a
    cases T with
    | nil =>
      have hDword : D=[15] := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]
          using hDform
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hm22
      rw [hDword] at hh
      change (11:Nat)=C.headD 0 at hh
      omega
    | cons t V =>
      have ht18 : t≤18 := hA t (by simp)
      have hV : bounded V := by
        intro x hx
        exact hA x (List.mem_cons_of_mem 7 (List.mem_cons_of_mem t hx))
      let k := exitCarry V.reverse 1
      have hk : k≤1 := exit_bound V.reverse 1 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
      have htk : (t+k)/10=1 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,k] using hatail
      let r := t%10+(t+k)%10
      let S := N152CarrySeparation.NeutralRunInverse.aligned V (t/10) 1
      let d := exitCarry S.reverse 1
      have hat1 : exitCarry (t::V).reverse 1=1 := hatail
      have hDword : D=15::r::S := by
        simpa only [aligned_cons,hat1,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,Nat.add_zero,r,S,k] using hDform
      have hr18 : r≤18 := hD r (by rw [hDword]; simp)
      have hS : bounded S := by
        intro x hx
        exact hD x (by rw [hDword]; simp [hx])
      have hd : d≤1 := exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
      have hq : exitCarry (r::S).reverse 1=(r+d)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,d]
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hm22
      have hhi := six_reverse_digits_cons 15 (r::S) 1
      have hp : (r+1)%10+5+(r+d)/10=6 := by
        have ht : (r+1)%10+(15+exitCarry (r::S).reverse 1)%10=
            C.headD 0 := by
          simpa only [hDword,phase22Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
            Nat.add_zero,Nat.reduceDiv] using hh
        rw [hq,hc6] at ht
        have hqb : (r+d)/10≤1 := by omega
        have hm : (15+(r+d)/10)%10=5+(r+d)/10 := by omega
        rw [hm] at ht
        omega
      have hpre := phase23_six_second_preimage t k d r ht18 hk hd htk rfl hp
      change (t::V)≠[] ∧
        ((t=10 ∧ k=0) ∨
         (t=14 ∧ k=1 ∧ exitCarry D.tail.tail.reverse 1=1))
      rcases hpre with ⟨ht9,hk1,hd1⟩|⟨ht10,hk0⟩|⟨ht14,hk1,hd1⟩
      · have hupper := six_phase20_nine_third_upper W V hW hw7
          (by simpa only [ht9] using hm20)
        have hx2 := six_phase24_second_ge_two C E Z hC hE hZ
          hc6 hctail hEform hm24 hztail
        have hr9 : r=9 := by
          dsimp only [r]
          rw [ht9,hk1]
        have hSform : S=N152CarrySeparation.NeutralRunInverse.aligned V 0 1 := by
          dsimp only [S]
          rw [ht9]
        cases V with
        | nil => exact False.elim (hupper.1 rfl)
        | cons v U =>
          have hv18 : v≤18 := hV v (by simp)
          have hU : bounded U := by
            intro x hx
            exact hV x (List.mem_cons_of_mem v hx)
          let c := exitCarry U.reverse 1
          have hc : c≤1 := exit_bound U.reverse 1 (by decide)
            (fun x hx => hU x (List.mem_reverse.mp hx))
          have hvq : (v+c)/10=1 := by
            simpa only [k,List.reverse_cons,exit_append,exitCarry,c] using hk1
          let s := v%10+(v+c)%10
          let R := N152CarrySeparation.NeutralRunInverse.aligned U (v/10) 1
          have hSword : S=s::R := by
            simpa only [aligned_cons,Nat.add_zero,s,R,c] using hSform
          have hs18 : s≤18 := hS s (by rw [hSword]; simp)
          have hR : bounded R := by
            intro x hx
            exact hS x (by rw [hSword]; simp [hx])
          have hg := exit_bound R.reverse 1 (by decide)
            (fun x hx => hR x (List.mem_reverse.mp hx))
          have hSexit : exitCarry (s::R).reverse 1=1 := by
            rw [← hSword]
            exact hd1
          have hsq : (s+exitCarry R.reverse 1)/10=1 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hSexit
          have hs9 : 9≤s := by omega
          have hthird := congrArg (fun L : List Nat => L.tail.tail.headD 0) hm22
          have hhi0 := six_reverse_digits_cons 15 (9::s::R) 1
          have hhi1 := six_reverse_digits_cons 9 (s::R) 1
          have hsecond : (s+1)%10=C.tail.headD 0 := by
            simpa only [hDword,hr9,hSword,phase22Prefix,hhi0,hhi1,
              hSexit,digits,List.cons_append,List.zipWith_cons_cons,
              List.tail_cons,List.headD_cons,Nat.add_zero,Nat.zero_add,
              Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hthird
          have hs11 : 11≤s := by omega
          have hv15 : 15≤v := by
            have hv9 : 9≤v := by omega
            by_cases hv : v=9
            · have hc1 : c=1 := by omega
              have hsEq : s=9 := by
                dsimp only [s]
                rw [hv,hc1]
              omega
            · have hv10 : 10≤v := by omega
              have hm0 : v%10=v-10 := by omega
              have hm1 : (v+c)%10=v+c-10 := by omega
              have hlin : s+20=2*v+c := by
                dsimp only [s]
                rw [hm0,hm1]
                omega
              omega
          have hv12 : v≤12 := by simpa only [List.headD_cons] using hupper.2
          omega
      · exact ⟨by simp,Or.inl ⟨ht10,hk0⟩⟩
      · refine ⟨by simp,Or.inr ⟨ht14,hk1,?_⟩⟩
        simpa only [hDword,List.tail_cons,d] using hd1

#print axioms phase23_six_zero_loose_bound_control
#print axioms phase23_six_zero_second_support
end UniformCapLeftTailDynamics
