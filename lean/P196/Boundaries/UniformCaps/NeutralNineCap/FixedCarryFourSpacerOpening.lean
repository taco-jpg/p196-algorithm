import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryHead
import P196.Boundaries.UniformCaps.NeutralNineCap.FourSpacerReturn

/-!
A coupled opening obstruction for the head-four spacer family.
Every second-cell equation uses the same actual row and reverse-rest exit.
The eight private row/projection helpers below are reused verbatim from the
source-reviewed FixedCarryHeadPairs packet. No pending OpeningTrace object,
returned peeled tail or complement symmetry is assumed. The public results
retain the complete original 228-edge return.
-/
namespace NeutralNineCap.FixedCarryFourSpacerOpening

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private abbrev headAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).headD 0
private abbrev secondAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).tail.headD 0
private abbrev restAt (Q : Nat → List Nat) (t : Nat) : List Nat := (Q t).tail.tail
private abbrev restCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (restAt Q t).reverse (tableFrame (t%76)).highIn

private theorem row_pair (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (hwidth : 2≤(Q 0).length)
    (t : Nat) (ht : t<228) :
    Q t=headAt Q t::secondAt Q t::restAt Q t := by
  have hw := returning_neutral_constant_width C Q h t ht
  have hl : 2≤(Q t).length := by omega
  cases he : Q t with
  | nil => simp [he] at hl
  | cons x W =>
    cases W with
    | nil => simp [he] at hl
    | cons u T => simp [headAt,secondAt,restAt,he]

private theorem pair_bounds (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (hwidth : 2≤(Q 0).length)
    (t : Nat) (ht : t<228) :
    headAt Q t≤18 ∧ secondAt Q t≤18 ∧ restCarry Q t≤1 := by
  have hw := returning_neutral_constant_width C Q h t ht
  have hl : 2≤(Q t).length := by omega
  cases he : Q t with
  | nil => simp [he] at hl
  | cons x W =>
    cases W with
    | nil => simp [he] at hl
    | cons u T =>
      have ha := (h t ht).2
      have hx : x≤18 := ha.1 x (by simp [he])
      have hu : u≤18 := ha.1 u (by simp [he])
      have hT : bounded T.reverse := by
        intro a ham
        exact ha.1 a (by simp [he,List.mem_reverse.mp ham])
      have hb := exit_bound T.reverse (tableFrame (t%76)).highIn
        (original_high_in_le (t%76) (Nat.mod_lt _ (by decide))) hT
      simpa [headAt,secondAt,restAt,restCarry,he] using
        (show x≤18 ∧ u≤18 ∧
          exitCarry T.reverse (tableFrame (t%76)).highIn≤1 from ⟨hx,hu,hb⟩)

/-- Head and next-cell equations of one complete accepted nonmoving edge.
The quotient in both equations is the actual reverse exit of u::T. -/
private theorem accepted_pair_equations (f : CapFrame) (H : Bool)
    (c x u y v : Nat) (T Z : List Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hm : f.targetLeft.length=0)
    (ha : Accept (rightFrame f c (9*c) 9)
      (9::9::x::u::T) (9::9::y::v::Z)) :
    y=(x+c)%10+
      (if H then 9*c else (x+(u+exitCarry T.reverse f.highIn)/10)%10) ∧
    v=(u+(x+c)/10)%10+
      (if H then (x+(u+exitCarry T.reverse f.highIn)/10)%10
       else (u+exitCarry T.reverse f.highIn)%10) := by
  let b := exitCarry T.reverse f.highIn
  let k := (u+b)/10
  let r := (x+k)/10
  have hx : x≤18 := ha.1 x (by simp)
  have hu : u≤18 := ha.1 u (by simp)
  have hT : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [List.mem_reverse.mp ham])
  have hb : b≤1 := exit_bound T.reverse f.highIn hh hT
  have hk : k≤1 := by dsimp [k]; omega
  have hr : r≤1 := by dsimp [r]; omega
  have hnc := nine_carry c hc
  have hnr := nine_carry r hr
  have he := accepted_head_equations f H false c x y (u::T) (v::Z)
    hc hh hH hm ha
  have hlo : digits (9::9::x::u::T) c =
      (9+c)%10::(9+c)%10::(x+c)%10::(u+(x+c)/10)%10::
        digits T ((u+(x+c)/10)/10) := by
    simp only [digits,hnc]
  have hhi : (digits (9::9::x::u::T).reverse f.highIn).reverse =
      (9+r)%10::(9+r)%10::(x+k)%10::(u+b)%10::
        (digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,digits,exitCarry,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,hnr,b,k,r]
  refine ⟨?_,?_⟩
  · simpa only [List.reverse_cons,exit_append,exitCarry] using he.2
  · have hp := congrArg (fun A : List Nat => A.getD 3 0) ha.2.2.1
    cases H <;>
      simp only [frameWindow,rightFrame,window,ite_self,hlo,hhi,hH,hm,
        Bool.false_eq_true,↓reduceIte,List.replicate_zero,List.replicate_succ,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.getD_cons_succ,List.getD_cons_zero,b,k] at hp ⊢
    all_goals exact hp.symm

private theorem pair_step (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (hwidth : 2≤(Q 0).length)
    (t : Nat) (ht : t<6) (H : Bool)
    (hH : (tableFrame (t%76)).highLeft0.length=if H then 1 else 0)
    (hm : (tableFrame (t%76)).targetLeft.length=0) :
    headAt Q (t+1)=(headAt Q t+C t)%10+
      (if H then 9*C t else (headAt Q t+(secondAt Q t+restCarry Q t)/10)%10) ∧
    secondAt Q (t+1)=(secondAt Q t+(headAt Q t+C t)/10)%10+
      (if H then (headAt Q t+(secondAt Q t+restCarry Q t)/10)%10
       else (secondAt Q t+restCarry Q t)%10) := by
  have ht' : t<228 := by omega
  have hn : t+1<228 := by omega
  have ha : Accept (rightFrame (tableFrame (t%76)) (C t) (9*C t) 9)
      (9::9::headAt Q t::secondAt Q t::restAt Q t)
      (9::9::headAt Q (t+1)::secondAt Q (t+1)::restAt Q (t+1)) := by
    have hh := (h t ht').2
    rw [Nat.mod_eq_of_lt hn] at hh
    rw [row_pair C Q h hwidth t ht',row_pair C Q h hwidth (t+1) hn] at hh
    exact hh
  exact accepted_pair_equations (tableFrame (t%76)) H (C t)
    (headAt Q t) (secondAt Q t) (headAt Q (t+1)) (secondAt Q (t+1))
    (restAt Q t) (restAt Q (t+1)) (h t ht').1
    (original_high_in_le (t%76) (Nat.mod_lt _ (by decide))) hH hm ha

/-- A root beginning 4,9 cannot have reverse-rest exit zero. Phase-two
opposition uses the same actual second cell constrained by edges zero and one.
The remaining tail T is arbitrary. -/
theorem fixed_zero_four_nine_rest_exit (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (T : List Nat) (hroot : Q 0=4::9::T) :
    exitCarry T.reverse (tableFrame 0).highIn=1 := by
  have hw : 2≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  have hb0 := (pair_bounds (fixedCarry 0) Q h hw 0 (by decide)).2.2
  have hb1 := pair_bounds (fixedCarry 0) Q h hw 1 (by decide)
  have hb2 := pair_bounds (fixedCarry 0) Q h hw 2 (by decide)
  have e0 := pair_step (fixedCarry 0) Q h hw 0 (by decide)
    true (by decide) (by decide)
  have e1 := pair_step (fixedCarry 0) Q h hw 1 (by decide)
    false (by decide) (by decide)
  have hx0 : headAt Q 0=4 := by simp [headAt,hroot]
  have hu0 : secondAt Q 0=9 := by simp [secondAt,hroot]
  have h0 := e0.1
  change headAt Q 1=(headAt Q 0+1)%10+9 at h0
  rw [hx0] at h0
  have hx1 : headAt Q 1=14 := h0
  have h1 := e1.1
  change headAt Q 2=(headAt Q 1)%10+
    (headAt Q 1+(secondAt Q 1+restCarry Q 1)/10)%10 at h1
  rw [hx1] at h1
  have hk1 : (secondAt Q 1+restCarry Q 1)/10≤1 := by
    have hu1 := hb1.2.1
    have hr1 := hb1.2.2
    omega
  have hx2 : headAt Q 2≤9 := by omega
  have hop := returning_neutral_actual_opposition (fixedCarry 0) Q h 2 (by decide)
  rw [row_pair (fixedCarry 0) Q h hw 2 (by decide)] at hop
  change 0+exitCarry (headAt Q 2::secondAt Q 2::restAt Q 2).reverse
    (tableFrame 2).highIn=1 at hop
  have op2 : (headAt Q 2+(secondAt Q 2+restCarry Q 2)/10)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add,restCarry]
      using hop
  have hb : restCarry Q 0=1 := by
    apply Classical.byContradiction
    intro hn
    have hz : restCarry Q 0=0 := by omega
    have u0 := e0.2
    change secondAt Q 1=(secondAt Q 0+(headAt Q 0+1)/10)%10+
      (headAt Q 0+(secondAt Q 0+restCarry Q 0)/10)%10 at u0
    rw [hx0,hu0,hz] at u0
    have hu1 : secondAt Q 1=13 := u0
    have u1 := e1.2
    change secondAt Q 2=(secondAt Q 1+(headAt Q 1)/10)%10+
      (secondAt Q 1+restCarry Q 1)%10 at u1
    rw [hx1,hu1] at u1
    have hr1 := hb1.2.2
    have hu2 : secondAt Q 2≤8 := by omega
    have hr2 := hb2.2.2
    have hz2 : (secondAt Q 2+restCarry Q 2)/10=0 := by omega
    rw [hz2] at op2
    omega
  change exitCarry ((Q 0).tail.tail).reverse (tableFrame 0).highIn=1 at hb
  rw [hroot] at hb
  exact hb

private theorem exit_replicate_nine (m c : Nat) (hc : c≤1) :
    exitCarry (List.replicate m 9) c=c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa only [List.replicate_succ,exitCarry,nine_carry c hc] using ih

private theorem small_suffix_exit_zero (m d u c : Nat)
    (hd : d≤8) (hu : u≤18) (hc : c≤1) :
    exitCarry (List.replicate m 9++[d,u,4]).reverse c=0 := by
  have h4 : (4+c)/10=0 := by omega
  have hs : exitCarry [4,u,d] c=0 := by
    simp only [exitCarry,h4,Nat.add_zero]
    omega
  rw [List.reverse_append,List.reverse_replicate,exit_append]
  change exitCarry (List.replicate m 9) (exitCarry [4,u,d] c)=0
  rw [hs]
  exact exit_replicate_nine m 0 (by decide)

private theorem no_small_suffix (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (m d u : Nat) (hd : d≤8) (hu : u≤18) :
    Q 0≠4::(List.replicate (m+1) 9++[d,u,4]) := by
  intro hroot
  have hr : Q 0=4::9::(List.replicate m 9++[d,u,4]) := by
    simpa only [List.replicate_succ,List.cons_append] using hroot
  have he := fixed_zero_four_nine_rest_exit Q h
    (List.replicate m 9++[d,u,4]) hr
  have hz := small_suffix_exit_zero m d u (tableFrame 0).highIn hd hu
    (original_high_in_le 0 (by decide))
  omega

/-- At every positive spacer length, the actual opening eliminates the two
small-d alternatives left by charge. The two retained suffix pairs are
necessary only; this theorem does not construct a return. -/
theorem fixed_zero_four_spacer_suffix_options (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (m d u : Nat) (hm : 0<m)
    (hu : u=1 ∨ u=10)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (hroot : Q 0=4::(List.replicate m 9++[d,u,4])) :
    m%2=1 ∧ ((d=12 ∧ u=10) ∨ (d=14 ∧ u=1)) := by
  have hq := FourSpacerReturn.returning_four_spacer_root_choices
    (fixedCarry 0) Q h ⟨0,by decide⟩ m d u hu hd hroot
  rcases hq with ⟨hodd,hchoices⟩
  refine ⟨hodd,?_⟩
  cases m with
  | zero => omega
  | succ n =>
    rcases hchoices with hsmall | hsmall | hlarge | hlarge
    · rcases hsmall with ⟨rfl,rfl⟩
      exact False.elim (no_small_suffix Q h n 1 10 (by decide) (by decide) hroot)
    · rcases hsmall with ⟨rfl,rfl⟩
      exact False.elim (no_small_suffix Q h n 3 1 (by decide) (by decide) hroot)
    · exact Or.inl hlarge
    · exact Or.inr hlarge

#print axioms fixed_zero_four_nine_rest_exit
#print axioms fixed_zero_four_spacer_suffix_options

end NeutralNineCap.FixedCarryFourSpacerOpening
