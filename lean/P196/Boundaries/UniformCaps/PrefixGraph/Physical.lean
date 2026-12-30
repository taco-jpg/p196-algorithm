import P196.Boundaries.UniformCaps.PrefixGraph.Local
import P196.Boundaries.UniformCaps.UniformCapGluing.Core

/-! Soundness of the two-coefficient prefix relaxation for a complete actual
synthetic right-cap edge. The third source coefficient is retained at moving
frames. No result about short caps or cap existence is asserted here. -/
namespace N76UniformCapPrefixGraph
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem nonmoving_edge (f : CapFrame) (H : Bool)
    (u a b y z : Nat) (T Z : List Nat)
    (hu : u≤18) (hh : f.highIn≤1)
    (hr : ∀ k, k≤1 → (u+k)/10=u/10)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=0)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      (u::u::a::b::T)
      (((u+u/10)%10+(u+u/10)%10)::((u+u/10)%10+(u+u/10)%10)::y::z::Z)) :
    LocalEdge H false u a b y z := by
  let c := u/10
  let d := (u+c)%10
  let beta := exitCarry T.reverse f.highIn
  have hc : c≤1 := by dsimp [c]; omega
  have hcc : (u+c)/10=c := hr c hc
  have ha : a≤18 := hcap.1 a (by simp)
  have hb : b≤18 := hcap.1 b (by simp)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (by simp [List.mem_reverse.mp hx])
  have hbeta : beta≤1 := exit_bound T.reverse f.highIn hh hT
  have hba : (b+beta)/10≤1 := by omega
  have haa : (a+(b+beta)/10)/10≤1 := by omega
  have hreset := hr ((a+(b+beta)/10)/10) haa
  have hlo : digits (u::u::a::b::T) c =
      d::d::((a+c)%10)::((b+(a+c)/10)%10)::digits T ((b+(a+c)/10)/10) := by
    simp only [digits,hcc,d]
  have hhi : (digits (u::u::a::b::T).reverse f.highIn).reverse =
      d::((u+(a+(b+beta)/10)/10)%10)::((a+(b+beta)/10)%10)::
        ((b+beta)%10)::(digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,exitCarry,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_nil,List.cons_append,List.singleton_append]
    rw [hreset]
  change Accept (rightFrame f c d (d+d)) (u::u::a::b::T)
    ((d+d)::(d+d)::y::z::Z) at hcap
  have hpre := congrArg (fun A : List Nat => A.take 4) hcap.2.2.1
  cases H with
  | false =>
    simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,ite_self,window,
      List.nil_append,List.cons_append,hlo,hhi,List.zipWith_cons_cons,
      List.take_succ_cons,List.take_zero,Bool.false_eq_true,↓reduceIte] at hpre
    have he : d+(u+(a+(b+beta)/10)/10)%10=d+d ∧
        (a+c)%10+(a+(b+beta)/10)%10=y ∧
        (b+(a+c)/10)%10+(b+beta)%10=z := by simpa using hpre
    have hcol : (u+(a+(b+beta)/10)/10)%10=d := by omega
    dsimp [c,d] at hcol
    dsimp [c,d] at he
    refine ⟨0,beta,(by decide),hbeta,(by simp),?_⟩
    simpa only [localStep,c,d,Bool.false_eq_true,↓reduceIte,Bool.false_or,
      Bool.not_false,Bool.true_or,Bool.and_true,hcol,decide_true,↓reduceIte]
      using congrArg some (show
        ((a+c)%10+(a+(b+beta)/10)%10,
          (b+(a+c)/10)%10+(b+beta)%10)=(y,z) from Prod.ext he.2.1 he.2.2)
  | true =>
    simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,List.replicate_succ,
      ite_self,window,List.nil_append,List.cons_append,hlo,hhi,List.zipWith_cons_cons,
      List.take_succ_cons,List.take_zero,↓reduceIte] at hpre
    have he : (a+c)%10+(u+(a+(b+beta)/10)/10)%10=y ∧
        (b+(a+c)/10)%10+(a+(b+beta)/10)%10=z := by simpa using hpre
    dsimp [c,d] at he
    refine ⟨0,beta,(by decide),hbeta,(by simp),?_⟩
    simpa only [localStep,c,d,↓reduceIte,Bool.true_or,Bool.not_false,
      Bool.and_true,↓reduceIte] using congrArg some (show
        ((a+c)%10+(u+(a+(b+beta)/10)/10)%10,
          (b+(a+c)/10)%10+(a+(b+beta)/10)%10)=(y,z) from Prod.ext he.1 he.2)

private theorem moving_edge (f : CapFrame) (H : Bool)
    (u a b e y z : Nat) (T Z : List Nat)
    (hu : u≤18) (hh : f.highIn≤1)
    (hr : ∀ k, k≤1 → (u+k)/10=u/10)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      (u::u::a::b::e::T)
      (((u+u/10)%10+(u+u/10)%10)::((u+u/10)%10+(u+u/10)%10)::y::z::Z)) :
    LocalEdge H true u a b y z := by
  let c := u/10
  let d := (u+c)%10
  let beta := exitCarry T.reverse f.highIn
  have hc : c≤1 := by dsimp [c]; omega
  have hcc : (u+c)/10=c := hr c hc
  have ha : a≤18 := hcap.1 a (by simp)
  have hb : b≤18 := hcap.1 b (by simp)
  have he : e≤18 := hcap.1 e (by simp)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (by simp [List.mem_reverse.mp hx])
  have hbeta : beta≤1 := exit_bound T.reverse f.highIn hh hT
  have hea : (e+beta)/10≤1 := by omega
  have hba : (b+(e+beta)/10)/10≤1 := by omega
  have haa : (a+(b+(e+beta)/10)/10)/10≤1 := by omega
  have hreset := hr ((a+(b+(e+beta)/10)/10)/10) haa
  have hlo : digits (u::u::a::b::e::T) c =
      d::d::((a+c)%10)::((b+(a+c)/10)%10)::
        ((e+(b+(a+c)/10)/10)%10)::digits T ((e+(b+(a+c)/10)/10)/10) := by
    simp only [digits,hcc,d]
  have hhi : (digits (u::u::a::b::e::T).reverse f.highIn).reverse =
      d::((u+(a+(b+(e+beta)/10)/10)/10)%10)::
        ((a+(b+(e+beta)/10)/10)%10)::((b+(e+beta)/10)%10)::
        ((e+beta)%10)::(digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,exitCarry,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_nil,List.cons_append,List.singleton_append]
    rw [hreset]
  change Accept (rightFrame f c d (d+d)) (u::u::a::b::e::T)
    ((d+d)::(d+d)::y::z::Z) at hcap
  have hpre := congrArg (fun A : List Nat => A.take 5) hcap.2.2.1
  cases H with
  | false =>
    simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,List.replicate_succ,
      ite_self,window,List.nil_append,List.cons_append,hlo,hhi,List.zipWith_cons_cons,
      List.take_succ_cons,List.take_zero,Bool.false_eq_true,↓reduceIte] at hpre
    have hx : d+(u+(a+(b+(e+beta)/10)/10)/10)%10=d+d ∧
        (a+c)%10+(a+(b+(e+beta)/10)/10)%10=d+d ∧
        (b+(a+c)/10)%10+(b+(e+beta)/10)%10=y ∧
        (e+(b+(a+c)/10)/10)%10+(e+beta)%10=z := by simpa using hpre
    have hcol : (u+(a+(b+(e+beta)/10)/10)/10)%10=d := by omega
    dsimp [c,d] at hcol
    dsimp [c,d] at hx
    refine ⟨e,beta,he,hbeta,(by simp),?_⟩
    simpa only [localStep,c,d,Bool.false_eq_true,↓reduceIte,Bool.false_or,
      Bool.not_true,Bool.false_or,hcol,hx.2.1,decide_true,↓reduceIte,Bool.true_and]
      using congrArg some (show
        ((b+(a+c)/10)%10+(b+(e+beta)/10)%10,
          (e+(b+(a+c)/10)/10)%10+(e+beta)%10)=(y,z) from Prod.ext hx.2.2.1 hx.2.2.2)
  | true =>
    simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,List.replicate_succ,
      ite_self,window,List.nil_append,List.cons_append,hlo,hhi,List.zipWith_cons_cons,
      List.take_succ_cons,List.take_zero,↓reduceIte] at hpre
    have hx : (a+c)%10+(u+(a+(b+(e+beta)/10)/10)/10)%10=d+d ∧
        (b+(a+c)/10)%10+(a+(b+(e+beta)/10)/10)%10=y ∧
        (e+(b+(a+c)/10)/10)%10+(b+(e+beta)/10)%10=z := by simpa using hpre
    dsimp [c,d] at hx
    refine ⟨e,beta,he,hbeta,(by simp),?_⟩
    simpa only [localStep,c,d,↓reduceIte,Bool.true_or,Bool.not_true,Bool.false_or,
      hx.1,decide_true,↓reduceIte,Bool.true_and]
      using congrArg some (show
        ((b+(a+c)/10)%10+(a+(b+(e+beta)/10)/10)%10,
          (e+(b+(a+c)/10)/10)%10+(b+(e+beta)/10)%10)=(y,z) from Prod.ext hx.2.1 hx.2.2)

/-- A complete accepted physical right-cap edge of source width at least
three supplies the relaxed two-cell transition. The actual omitted-suffix
carry is used as witness; no arbitrary carry is substituted into acceptance. -/
theorem accepted_right_local_edge (f : CapFrame) (H m : Bool)
    (u a b e y z : Nat) (T Z : List Nat)
    (hu : u≤18) (hh : f.highIn≤1)
    (hr : ∀ k, k≤1 → (u+k)/10=u/10)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      (u::u::a::b::e::T)
      (((u+u/10)%10+(u+u/10)%10)::((u+u/10)%10+(u+u/10)%10)::y::z::Z)) :
    LocalEdge H m u a b y z := by
  cases m with
  | false => exact nonmoving_edge f H u a b y z (e::T) Z hu hh hr hH hM hcap
  | true => exact moving_edge f H u a b e y z T Z hu hh hr hH hM hcap

#print axioms accepted_right_local_edge
end N76UniformCapPrefixGraph
