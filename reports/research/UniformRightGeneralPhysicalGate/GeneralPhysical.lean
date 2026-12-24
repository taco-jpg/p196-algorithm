import P196.UniformCapGluing.HeadPin

/-! Generalization of the checked bulk14/bulk10 Physical extraction.
The same complete accepted windows and actual suffix carries are retained;
only the uniform reset parameters vary. No cap existence is asserted. -/
namespace N76UniformRightCapCorner
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Three actual output cells for a shifted nonmoving resetting bulk. -/
theorem accepted_shifted_first_three_uniform (f : CapFrame)
    (u C D a b e p q s : Nat) (T Z : List Nat)
    (hu : u≤18) (hr : ∀ j, j≤1 → (u+j)/10=C) (hd : (u+C)%10=D)
    (hh : f.highIn≤1) (hH : f.highLeft0.length=1)
    (hM : f.targetLeft.length=0)
    (hcap : Accept (rightFrame f C D (D+D))
      (u::u::a::b::e::T) ((D+D)::(D+D)::p::q::s::Z)) :
    a≤18 ∧ b≤18 ∧ e≤18 ∧ ∃ k, k≤1 ∧
      (a+C)%10+(u+(a+(b+(e+k)/10)/10)/10)%10=p ∧
      (b+(a+C)/10)%10+(a+(b+(e+k)/10)/10)%10=q ∧
      (e+(b+(a+C)/10)/10)%10+(b+(e+k)/10)%10=s := by
  have hc : C≤1 := by have h := hr 0 (by decide); omega
  let k := exitCarry T.reverse f.highIn
  have ha : a≤18 := hcap.1 a (by simp)
  have hb : b≤18 := hcap.1 b (by simp)
  have he : e≤18 := hcap.1 e (by simp)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (by simp [List.mem_reverse.mp hx])
  have hk : k≤1 := exit_bound T.reverse f.highIn hh hT
  have hek : (e+k)/10≤1 := by omega
  have hbk : (b+(e+k)/10)/10≤1 := by omega
  have hak : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  have hreset : (u+(a+(b+(e+k)/10)/10)/10)/10=C := hr _ hak
  have hlo : digits (u::u::a::b::e::T) C =
      D::D::((a+C)%10)::((b+(a+C)/10)%10)::
        ((e+(b+(a+C)/10)/10)%10)::digits T ((e+(b+(a+C)/10)/10)/10) := by
    simp only [digits,hr C hc,hd]
  have hhi : (digits (u::u::a::b::e::T).reverse f.highIn).reverse =
      D::((u+(a+(b+(e+k)/10)/10)/10)%10)::
        ((a+(b+(e+k)/10)/10)%10)::((b+(e+k)/10)%10)::
        ((e+k)%10)::(digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,exitCarry,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_nil,List.cons_append,List.singleton_append]
    rw [hreset,hd]
  have hpre := congrArg (fun A : List Nat => A.take 5) hcap.2.2.1
  simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,List.replicate_succ,
    ite_self,window,List.nil_append,List.cons_append,hlo,hhi,
    List.zipWith_cons_cons,List.take_succ_cons,List.take_zero] at hpre
  have hout :
      (a+C)%10+(u+(a+(b+(e+k)/10)/10)/10)%10=p ∧
      (b+(a+C)/10)%10+(a+(b+(e+k)/10)/10)%10=q ∧
      (e+(b+(a+C)/10)/10)%10+(b+(e+k)/10)%10=s := by
    simpa using hpre
  exact ⟨ha,hb,he,k,hk,hout⟩

/-- Two actual output cells for a flat advancing resetting bulk after HeadPin.
Only three source cap coefficients are needed, even with an empty suffix. -/
theorem accepted_advancing_first_two_uniform (f : CapFrame)
    (u C D q s y z : Nat) (T Z : List Nat)
    (hu : u≤18) (hr : ∀ j, j≤1 → (u+j)/10=C) (hd : (u+C)%10=D)
    (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f C D (D+D))
      (u::u::u::q::s::T) ((D+D)::(D+D)::y::z::Z)) :
    q≤18 ∧ s≤18 ∧ ∃ k, k≤1 ∧
      (q+C)%10+(q+(s+k)/10)%10=y ∧
      (s+(q+C)/10)%10+(s+k)%10=z := by
  have hc : C≤1 := by have h := hr 0 (by decide); omega
  let k := exitCarry T.reverse f.highIn
  have hq : q≤18 := hcap.1 q (by simp)
  have hs : s≤18 := hcap.1 s (by simp)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (by simp [List.mem_reverse.mp hx])
  have hk : k≤1 := exit_bound T.reverse f.highIn hh hT
  have hsk : (s+k)/10≤1 := by omega
  have hqk : (q+(s+k)/10)/10≤1 := by omega
  have hreset : (u+(q+(s+k)/10)/10)/10=C := hr _ hqk
  have hlo : digits (u::u::u::q::s::T) C =
      D::D::D::((q+C)%10)::((s+(q+C)/10)%10)::
        digits T ((s+(q+C)/10)/10) := by
    simp only [digits,hr C hc,hd]
  have hhi : (digits (u::u::u::q::s::T).reverse f.highIn).reverse =
      D::D::((u+(q+(s+k)/10)/10)%10)::((q+(s+k)/10)%10)::
        ((s+k)%10)::(digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,exitCarry,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_nil,List.cons_append,List.singleton_append]
    rw [hreset,hr C hc,hd]
  have hpre := congrArg (fun A : List Nat => A.take 5) hcap.2.2.1
  simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,List.replicate_succ,
    ite_self,window,List.nil_append,List.cons_append,hlo,hhi,
    List.zipWith_cons_cons,List.take_succ_cons,List.take_zero] at hpre
  have hout : D+(u+(q+(s+k)/10)/10)%10=D+D ∧
      (q+C)%10+(q+(s+k)/10)%10=y ∧
      (s+(q+C)/10)%10+(s+k)%10=z := by simpa using hpre
  exact ⟨hq,hs,k,hk,hout.2⟩

#print axioms accepted_shifted_first_three_uniform
#print axioms accepted_advancing_first_two_uniform
end N76UniformRightCapCorner
