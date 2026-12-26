import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
import Lean.PrivateName

/-! Generic small-third obstruction extracted from the uncompiled
phase43/head7 source. The complete inner phase54 residual, its genuine
inlets and pad, and the identical following aligned word are explicit.
The head9 outlet implication is a premise about that same following word.
No returning orbit or physical K7 exclusion is asserted here. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyThreeSevenSmallThirdRaw

macro "ffba_phase53_seven_raw_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

def phase54Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    ((8+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def sevenSmallFiftyFourTail (V : List Nat) (n : Nat) : List Nat :=
  List.zipWith (·+·) (digits V 0++[2+exitCarry V 0])
    ((n+exitCarry V.reverse 0)::(digits V.reverse 0).reverse)

private theorem phase54_fourteen_small_factor
    (V : List Nat) (n : Nat) (hV : bounded V) (hn : n≤3) :
    phase54Prefix (14::n::V)=14::(5+n)::sevenSmallFiftyFourTail V n := by
  let r := exitCarry V.reverse 0
  have hr : r≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hnd : (n+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hnm : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
  have hnrd : (n+r)/10=0 := Nat.div_eq_of_lt (by omega)
  have hnrm : (n+r)%10=n+r := Nat.mod_eq_of_lt (by omega)
  have hinner : exitCarry (n::V).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hnrd
  have hwhole : exitCarry (14::n::V).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (14+exitCarry (n::V).reverse 0)/10=1
    simp only [hinner,Nat.reduceAdd,Nat.reduceDiv]
  have hhiInner : (digits (n::V).reverse 0).reverse=
      (n+r)::(digits V.reverse 0).reverse := by
    have hh := ffba_phase53_seven_raw_reverse_digits_cons n V 0
    change (digits (n::V).reverse 0).reverse=
      ((n+r)%10)::(digits V.reverse 0).reverse at hh
    simpa only [hnrm] using hh
  have hhi : (digits (14::n::V).reverse 0).reverse=
      4::(n+r)::(digits V.reverse 0).reverse := by
    have hh := ffba_phase53_seven_raw_reverse_digits_cons 14 (n::V) 0
    simpa only [hinner,hhiInner,Nat.reduceAdd,Nat.reduceMod] using hh
  have hsecond : (n+1)+4=5+n := by omega
  unfold phase54Prefix sevenSmallFiftyFourTail
  rw [hhi,hwhole] <;>
    simp only [digits,exitCarry,hnd,hnm,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,List.cons_append,List.zipWith_cons_cons,hsecond,r]

/-- The same complete source and image force a head9 word whose following
coefficient is at least11. Its actual reverse0 tail outlet cannot be zero.
D and the derived residual suffixes are permitted to be empty. -/
theorem phase53_seven_small_third_impossible
    (c : Nat) (D V0 A B : List Nat)
    (hc : c≤1) (hD : bounded D) (hV0 : bounded V0) (hA : bounded A)
    (hV0word : V0=N152CarrySeparation.NeutralRunInverse.aligned (7::c::D) 0 1)
    (hmap54 : phase54Prefix V0=A)
    (h56aligned : B=N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
    (hhead9 : B.headD 0=9 → exitCarry B.tail.reverse 0=0) : False := by
  let q := exitCarry D.reverse 1
  have hq : q≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hcd : c/10=0 := Nat.div_eq_of_lt (by omega)
  have hcm : c%10=c := Nat.mod_eq_of_lt (by omega)
  have hcqd : (c+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hcqm : (c+q)%10=c+q := Nat.mod_eq_of_lt (by omega)
  have hCr : exitCarry (c::D).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using hcqd
  let n := 2*c+q
  let V := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hn : n≤3 := by dsimp only [n]; omega
  have hsum : c+(c+q)=n := by dsimp only [n]; omega
  have hsmall : N152CarrySeparation.NeutralRunInverse.aligned (c::D) 0 1=n::V := by
    have hh := aligned_cons c D 0 1
    change N152CarrySeparation.NeutralRunInverse.aligned (c::D) 0 1=
      (c%10+(c+q)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned D (c/10) 1 at hh
    simpa only [hcd,hcm,hcqm,hsum,V] using hh
  have hVshape : V0=14::n::V := by
    have hh := hV0word
    rw [aligned_cons] at hh
    simpa only [hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hsmall] using hh
  have hV : bounded V := by
    intro x hx
    apply hV0 x
    rw [hVshape]
    exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem n hx)
  let H := sevenSmallFiftyFourTail V n
  have h55word : A=14::(5+n)::H :=
    hmap54.symm.trans ((congrArg phase54Prefix hVshape).trans
      (phase54_fourteen_small_factor V n hV hn))
  have hH : bounded H := by
    intro x hx
    apply hA x
    rw [h55word]
    exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem (5+n) hx)
  let r := exitCarry H.reverse 0
  have hr : r≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  let a := 5+n
  have haLo : 5≤a := by dsimp only [a]; omega
  have haHi : a≤8 := by dsimp only [a]; omega
  have had : (a+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have ham : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  have hard : (a+r)/10=0 := Nat.div_eq_of_lt (by omega)
  have harm : (a+r)%10=a+r := Nat.mod_eq_of_lt (by omega)
  have htailr : exitCarry (a::H).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hard
  let k := 2*a+1+r
  have hk : 11≤k := by dsimp only [k]; omega
  have hksum : (a+1)+(a+r)=k := by dsimp only [k]; omega
  have hinnerAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (a::H) 1 0=
        k::N152CarrySeparation.NeutralRunInverse.aligned H 0 0 := by
    have hh := aligned_cons a H 1 0
    change N152CarrySeparation.NeutralRunInverse.aligned (a::H) 1 0=
      ((a+1)%10+(a+r)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned H ((a+1)/10) 0 at hh
    simpa only [had,ham,harm,hksum] using hh
  have h55a : A=14::a::H := h55word
  have h56word : B=9::k::N152CarrySeparation.NeutralRunInverse.aligned H 0 0 := by
    have hh := h56aligned
    rw [h55a,aligned_cons] at hh
    simpa only [htailr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hinnerAligned] using hh
  have h56head : (B).headD 0=9 := by
    simp only [h56word,List.headD_cons]
  have h56port : exitCarry B.tail.reverse 0=0 := hhead9 h56head
  have hquot : (k+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 0).reverse 0)/10=0 := by
    simpa only [h56word,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using h56port
  omega

#print axioms phase53_seven_small_third_impossible
end PhaseFiftyThreeSevenSmallThirdRaw
end UniformCapLeftTailDynamics
