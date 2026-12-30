import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Core
import P196.Boundaries.UniformCaps.UniformCapGluing.SixChecker

/-! Reusable finite collars for resetting periodic tiles.
The existing nonconstant gluing theorem and original decimal assembly are
reused. No returning physical cap pair is asserted. -/
namespace PeriodicCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure ResetTile where
  word : List Nat
  first : Nat
  second : Nat
  last : Nat
  rest : List Nat
  init : List Nat
  head_form : word = first::second::rest
  last_form : word = init++[last]
  bound : bounded word
  first_reset : first ≠ 9
  second_reset : second ≠ 9
  last_reset : last ≠ 9

namespace ResetTile

def lowPort (W : ResetTile) : Nat := W.last/10
def highPort (W : ResetTile) : Nat := W.first/10
def lowDigit (W : ResetTile) : Nat := (W.first+W.lowPort)%10
def highDigit (W : ResetTile) : Nat := (W.first+W.second/10)%10
def lastDigit (W : ResetTile) : Nat := (W.last+W.highPort)%10

private theorem append_bound (A B : List Nat) (hA : bounded A) (hB : bounded B) :
    bounded (A++B) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact hA x hx
  · exact hB x hx

private theorem reverse_bound (A : List Nat) (hA : bounded A) : bounded A.reverse := by
  simpa only [bounded,List.mem_reverse] using hA

private theorem first_bound (W : ResetTile) : W.first≤18 :=
  W.bound W.first (by rw [W.head_form]; simp)

private theorem second_bound (W : ResetTile) : W.second≤18 :=
  W.bound W.second (by rw [W.head_form]; simp)

private theorem last_bound (W : ResetTile) : W.last≤18 :=
  W.bound W.last (by rw [W.last_form]; simp)

private theorem rest_bound (W : ResetTile) : bounded W.rest := by
  intro x hx
  exact W.bound x (by rw [W.head_form]; simp only [List.mem_cons]; exact Or.inr (Or.inr hx))

private theorem tail_bound (W : ResetTile) : bounded (W.second::W.rest) := by
  intro x hx
  exact W.bound x (by rw [W.head_form]; exact List.mem_cons_of_mem _ hx)

private theorem init_bound (W : ResetTile) : bounded W.init := by
  intro x hx
  exact W.bound x (by rw [W.last_form]; exact List.mem_append_left _ hx)

private theorem reset_last (A : List Nat) (z c : Nat)
    (hA : bounded A) (hz : z≤18) (hn : z≠9) (hc : c≤1) :
    exitCarry (A++[z]) c=z/10 := by
  have hb := exit_bound A c hc hA
  rw [exit_append]
  simp only [exitCarry]
  omega

theorem left_exit (W : ResetTile) (P : List Nat) (c : Nat)
    (hP : bounded P) (hc : c≤1) :
    exitCarry (P++W.word) c=W.lowPort := by
  rw [W.last_form,← List.append_assoc]
  exact reset_last (P++W.init) W.last c
    (append_bound _ _ hP (init_bound W)) (last_bound W) W.last_reset hc

theorem right_exit (W : ResetTile) (R : List Nat) (c : Nat)
    (hR : bounded R) (hc : c≤1) :
    exitCarry (W.word++R).reverse c=W.highPort := by
  have hr : (W.word++R).reverse =
      (R.reverse++(W.second::W.rest).reverse)++[W.first] := by
    simp only [W.head_form,List.reverse_append,List.reverse_cons,List.append_assoc]
  rw [hr]
  exact reset_last _ _ _
    (append_bound _ _ (reverse_bound R hR) (reverse_bound _ (tail_bound W)))
    (first_bound W) W.first_reset hc

theorem low_head (W : ResetTile) (R : List Nat) :
    ∃ D, digits (W.word++R) W.lowPort=W.lowDigit::D := by
  refine ⟨digits ((W.second::W.rest)++R) ((W.first+W.lowPort)/10),?_⟩
  rw [W.head_form]
  rfl

theorem high_head (W : ResetTile) (R : List Nat) (c : Nat)
    (hR : bounded R) (hc : c≤1) :
    ∃ D, (digits (W.word++R).reverse c).reverse=W.highDigit::D := by
  let T := (W.second::W.rest)++R
  have hr : T.reverse=(R.reverse++W.rest.reverse)++[W.second] := by
    simp only [T,List.reverse_append,List.reverse_cons,List.append_assoc]
  have he : exitCarry T.reverse c=W.second/10 := by
    rw [hr]
    exact reset_last _ _ _
      (append_bound _ _ (reverse_bound R hR) (reverse_bound _ (rest_bound W)))
      (second_bound W) W.second_reset hc
  have hQ : W.word++R=W.first::T := by rw [W.head_form]; rfl
  rw [hQ,List.reverse_cons,digits_append,he]
  refine ⟨(digits T.reverse c).reverse,?_⟩
  simp only [digits,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,highDigit]

theorem high_last (W : ResetTile) (P : List Nat) :
    ∃ D, (digits (P++W.word).reverse W.highPort).reverse=D++[W.lastDigit] := by
  let A := P++W.init
  have hQ : P++W.word=A++[W.last] := by
    rw [W.last_form]
    simp only [A,List.append_assoc]
  rw [hQ,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    digits,List.reverse_cons]
  refine ⟨(digits A.reverse ((W.last+W.highPort)/10)).reverse,?_⟩
  rfl

/-- The five exact normalization facts needed by the existing gluing theorem. -/
theorem interfaces (W : ResetTile) (P R : List Nat) (li hi : Nat)
    (hP : bounded P) (hR : bounded R) (hli : li≤1) (hhi : hi≤1) :
    exitCarry (P++W.word) li=W.lowPort ∧
    exitCarry (W.word++R).reverse hi=W.highPort ∧
    (∃ D, digits (W.word++R) W.lowPort=W.lowDigit::D) ∧
    (∃ D, (digits (W.word++R).reverse hi).reverse=W.highDigit::D) ∧
    (∃ D, (digits (P++W.word).reverse W.highPort).reverse=D++[W.lastDigit]) :=
  ⟨W.left_exit P li hP hli,W.right_exit R hi hR hhi,W.low_head R,
    W.high_head R hi hR hhi,W.high_last P⟩

end ResetTile

namespace ResetTiles

def leftFrameAt (W : Nat → ResetTile) (t : Nat) : CapFrame :=
  leftFrame (tableFrame (t%76)) (W t).highPort
    (W t).lowDigit (W t).highDigit (W (t+1)).first

def rightFrameAt (W : Nat → ResetTile) (t : Nat) : CapFrame :=
  rightFrame (tableFrame (t%76)) (W t).lowPort
    (W t).lastDigit (W (t+1)).last

theorem collar_accept (W : Nat → ResetTile) (t : Nat) (P R P' R' : List Nat)
    (hL : Accept (leftFrameAt W t) (P++(W t).word) (P'++(W (t+1)).word))
    (hR : Accept (rightFrameAt W t) ((W t).word++R) ((W (t+1)).word++R')) :
    Accept (tableFrame (t%76))
      ((P++(W t).word)++((W t).word++R))
      ((P'++(W (t+1)).word)++((W (t+1)).word++R')) := by
  have hbP : bounded P := by
    intro x hx
    exact hL.1 x (List.mem_append_left _ hx)
  have hbR : bounded R := by
    intro x hx
    exact hR.1 x (List.mem_append_right _ hx)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  obtain ⟨hA,hB,hDR,hHR,hHL⟩ :=
    (W t).interfaces P R (tableFrame (t%76)).lowIn (tableFrame (t%76)).highIn
      hbP hbR hf.lowIn hf.highIn
  have hZB : ∃ Z, (W (t+1)).word++R'=(W (t+1)).first::Z := by
    refine ⟨(W (t+1)).second::((W (t+1)).rest++R'),?_⟩
    rw [(W (t+1)).head_form]
    rfl
  exact PeriodicCapGluing.accept_join (tableFrame (t%76))
    (P++(W t).word) ((W t).word++R)
    (P'++(W (t+1)).word) ((W (t+1)).word++R')
    (W t).lowPort (W t).highPort (W t).lowDigit (W t).highDigit
    (W t).lastDigit (W (t+1)).first (W (t+1)).last
    hf.highLeft hf.highRight hf.highSum hf.targetSum hA hB hDR hHR hHL hZB hL hR

def seam (W : Nat → ResetTile) (P R : Nat → List Nat) (t : Nat) : List Nat :=
  (P (t%228)++(W (t%228)).word)++((W (t%228)).word++R (t%228))

def LeftCaps228 (W : Nat → ResetTile) (P : Nat → List Nat) : Prop :=
  ∀ t, t<228 → Accept (leftFrameAt W t) (P t++(W t).word)
    (P ((t+1)%228)++(W (t+1)).word)

def RightCaps228 (W : Nat → ResetTile) (R : Nat → List Nat) : Prop :=
  ∀ t, t<228 → Accept (rightFrameAt W t) ((W t).word++R t)
    ((W (t+1)).word++R ((t+1)%228))

/-- Complete finite cap streams, including227to0, supply original First228. -/
theorem first228_of_caps (W : Nat → ResetTile)
    (hperiod : ∀ t, (W (t%228)).word=(W t).word)
    (P R : Nat → List Nat) (hL : LeftCaps228 W P) (hR : RightCaps228 W R) :
    N228Construction.First228 (seam W P R) := by
  apply (literal_first228_iff_original _).mp
  intro t ht
  have he := collar_accept W t (P t) (R t)
    (P ((t+1)%228)) (R ((t+1)%228)) (hL t ht) (hR t ht)
  simpa only [seam,Nat.mod_mod,Nat.mod_eq_of_lt ht,hperiod] using he

theorem lychrel_of_caps (W : Nat → ResetTile)
    (hperiod : ∀ t, (W (t%228)).word=(W t).word)
    (P R : Nat → List Nat) (hL : LeftCaps228 W P) (hR : RightCaps228 W R)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < N76CycleLift.seed (seam W P R) a k ∧
      Agent120.Neutral.Lychrel 10 (N76CycleLift.seed (seam W P R) a k) :=
  N228Construction.lychrel_from_first228 _
    (first228_of_caps W hperiod P R hL hR) a k ha hk

def leftRowsB (W : Nat → ResetTile) (rows : List (List Nat)) : Bool :=
  decide (rows.length=228) && (List.range 228).all (fun t =>
    N76UniformCapGluing.acceptB (leftFrameAt W t)
      (rows.getD t []++(W t).word)
      (rows.getD ((t+1)%228) []++(W (t+1)).word))

def rightRowsB (W : Nat → ResetTile) (rows : List (List Nat)) : Bool :=
  decide (rows.length=228) && (List.range 228).all (fun t =>
    N76UniformCapGluing.acceptB (rightFrameAt W t)
      ((W t).word++rows.getD t [])
      ((W (t+1)).word++rows.getD ((t+1)%228) []))

def capsB (W : Nat → ResetTile) (left right : List (List Nat)) : Bool :=
  leftRowsB W left && rightRowsB W right

theorem capsB_sound (W : Nat → ResetTile) (left right : List (List Nat))
    (h : capsB W left right=true) :
    LeftCaps228 W (fun t=>left.getD t []) ∧
      RightCaps228 W (fun t=>right.getD t []) := by
  have h' := h
  simp only [capsB,leftRowsB,rightRowsB,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at h'
  constructor
  · intro t ht
    exact (N76UniformCapGluing.acceptB_iff _ _ _).mp
      (h'.1.2 t (List.mem_range.mpr ht))
  · intro t ht
    exact (N76UniformCapGluing.acceptB_iff _ _ _).mp
      (h'.2.2 t (List.mem_range.mpr ht))

theorem first228_of_checked (W : Nat → ResetTile)
    (hperiod : ∀ t, (W (t%228)).word=(W t).word)
    (left right : List (List Nat)) (h : capsB W left right=true) :
    N228Construction.First228 (seam W (fun t=>left.getD t []) (fun t=>right.getD t [])) :=
  first228_of_caps W hperiod _ _ (capsB_sound W left right h).1
    (capsB_sound W left right h).2

#print axioms collar_accept
#print axioms first228_of_caps
#print axioms lychrel_of_caps
#print axioms capsB_sound
#print axioms first228_of_checked
end ResetTiles

#print axioms ResetTile.interfaces
end PeriodicCapGluing
