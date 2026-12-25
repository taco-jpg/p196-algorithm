import Std

/-!
Finite third-growth restriction used to strengthen the actual196 nine-prefix lane.
This module proves only the displayed finite model statement. Connecting its five
prefixes and three growth edges to the original actual196 hypothesis is a separate
obligation. The old accepted history is evidence for that connection, not an
unverified import or an additional assumption silently added to an endpoint.
-/
namespace ThirdGrowthZeroSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

structure Eight where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat

def lowEight (p : Eight) : Eight :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  let l7 := (p.c6 + l6) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩

def highEight (p : Eight) (a : Nat) : Eight :=
  let h7 := (p.c7 + a) / 10
  let h6 := (p.c6 + h7) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

def gEight (p : Eight) (a : Nat) : Eight :=
  let l := lowEight p
  let h := highEight p a
  ⟨(p.c0 + l.c0) % 10 + 1, (p.c1 + l.c1) % 10 + (p.c0 + h.c1) % 10, (p.c2 + l.c2) % 10 + (p.c1 + h.c2) % 10, (p.c3 + l.c3) % 10 + (p.c2 + h.c3) % 10, (p.c4 + l.c4) % 10 + (p.c3 + h.c4) % 10, (p.c5 + l.c5) % 10 + (p.c4 + h.c5) % 10, (p.c6 + l.c6) % 10 + (p.c5 + h.c6) % 10, (p.c7 + l.c7) % 10 + (p.c6 + h.c7) % 10⟩



def predecessor (i x y : Nat) : Eight :=
  match i with
  | 0 => ⟨18, 7, 4, 5, 11, 10, x, y⟩
  | 1 => ⟨18, 16, 13, 5, 2, 1, x, y⟩
  | 2 => ⟨18, 16, 13, 5, 2, 10, x, y⟩
  | 3 => ⟨18, 16, 13, 5, 11, 10, x, y⟩
  | _ => ⟨18, 16, 13, 5, 2, 9, x, y⟩

def targetTest (p : Eight) : Bool :=
  decide (p.c0 = 1) && decide (p.c1 = 7) && decide (p.c2 = 15) &&
  decide (p.c3 = 10) && decide (p.c4 = 9) && decide (p.c5 = 9) &&
  decide (p.c6 = 0)

def conclusionTest (p : Eight) : Bool :=
  decide (p.c7 = 9) || decide (p.c7 = 17) || decide (p.c7 = 18)

def model (i x y a b c : Nat) : Eight :=
  gEight (gEight (gEight (predecessor i x y) a) b) c

def checkModel (i x y a b c : Nat) : Bool :=
  !targetTest (model i x y a b c) || conclusionTest (model i x y a b c)

private theorem row_0 :
    ∀ (x y : Fin 19) (a b c : Fin 2),
      checkModel 0 x.val y.val a.val b.val c.val = true := by
  decide

private theorem row_1 :
    ∀ (x y : Fin 19) (a b c : Fin 2),
      checkModel 1 x.val y.val a.val b.val c.val = true := by
  decide

private theorem row_2 :
    ∀ (x y : Fin 19) (a b c : Fin 2),
      checkModel 2 x.val y.val a.val b.val c.val = true := by
  decide

private theorem row_3 :
    ∀ (x y : Fin 19) (a b c : Fin 2),
      checkModel 3 x.val y.val a.val b.val c.val = true := by
  decide

private theorem row_4 :
    ∀ (x y : Fin 19) (a b c : Fin 2),
      checkModel 4 x.val y.val a.val b.val c.val = true := by
  decide

theorem finite_certificate (i : Fin 5) (x y : Fin 19) (a b c : Fin 2) :
    checkModel i.val x.val y.val a.val b.val c.val = true := by
  have h : ∀ i : Fin 5, checkModel i.val x.val y.val a.val b.val c.val = true := by
    exact Fin.cases (row_0 x y a b c)
      (Fin.cases (row_1 x y a b c)
        (Fin.cases (row_2 x y a b c)
          (Fin.cases (row_3 x y a b c)
            (Fin.cases (row_4 x y a b c) (fun z => Fin.elim0 z)))))
  exact h i

theorem third_growth_zero_seventh
    (i : Fin 5) (x y : Fin 19) (a b c : Fin 2)
    (h0 : (model i.val x.val y.val a.val b.val c.val).c0 = 1)
    (h1 : (model i.val x.val y.val a.val b.val c.val).c1 = 7)
    (h2 : (model i.val x.val y.val a.val b.val c.val).c2 = 15)
    (h3 : (model i.val x.val y.val a.val b.val c.val).c3 = 10)
    (h4 : (model i.val x.val y.val a.val b.val c.val).c4 = 9)
    (h5 : (model i.val x.val y.val a.val b.val c.val).c5 = 9)
    (h6 : (model i.val x.val y.val a.val b.val c.val).c6 = 0) :
    (model i.val x.val y.val a.val b.val c.val).c7 = 9 ∨
    (model i.val x.val y.val a.val b.val c.val).c7 = 17 ∨
    (model i.val x.val y.val a.val b.val c.val).c7 = 18 := by
  have h := finite_certificate i x y a b c
  have ht : targetTest (model i.val x.val y.val a.val b.val c.val) = true := by
    simp only [targetTest, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  have hc : conclusionTest (model i.val x.val y.val a.val b.val c.val) = true := by
    simpa only [checkModel, ht, Bool.not_true, Bool.false_or] using h
  simpa only [conclusionTest, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hc

#print axioms finite_certificate
#print axioms third_growth_zero_seventh
end ThirdGrowthZeroSupport
