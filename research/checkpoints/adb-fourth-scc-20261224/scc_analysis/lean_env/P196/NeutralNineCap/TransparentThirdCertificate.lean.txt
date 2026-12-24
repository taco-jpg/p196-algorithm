import P196.NeutralNineCap.TransparentThirdLocal
namespace NeutralNineCap.TransparentThirdCertificate
open NeutralNineCap.TransparentThirdLocal
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rankTwo (a : Nat) : Bool := (3≤a && a≤7) || (10≤a && a≤16)
def hasOut (a x : Nat) : Bool :=
  match a with
  | 3 => [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15].contains x
  | 4 => [5, 6, 7, 8, 9, 14, 15, 16, 17, 18].contains x
  | 5 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 6 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 7 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 10 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 11 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 12 => [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15].contains x
  | 13 => [5, 6, 7, 8, 14, 15, 16, 17, 18].contains x
  | 14 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 15 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 16 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | _ => false
def hasIn (a x : Nat) : Bool :=
  match a with
  | 3 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 4 => [0, 1, 9].contains x
  | 5 => [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 6 => [0, 1, 2, 3, 9].contains x
  | 7 => [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 10 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].contains x
  | 11 => [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 12 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].contains x
  | 13 => [10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 14 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].contains x
  | 15 => [12, 13, 14, 15, 16, 17, 18].contains x
  | 16 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].contains x
  | _ => false
def hasOutAfter (a x : Nat) : Bool :=
  match a with
  | 3 => [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15].contains x
  | 4 => [9].contains x
  | 5 => [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 6 => [1, 2, 3, 9].contains x
  | 7 => [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 10 => [0, 1, 2, 4, 5, 6, 8, 9].contains x
  | 11 => [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].contains x
  | 12 => [0, 1, 2, 3, 4, 5, 6, 9, 10, 11].contains x
  | 13 => [14, 15, 16, 17, 18].contains x
  | 14 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].contains x
  | 15 => [12, 13, 14, 15, 16, 17, 18].contains x
  | 16 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].contains x
  | _ => false
def keep0 (a x : Nat) : Bool := hasOut a x && hasIn a x
def keep1 (a x : Nat) : Bool := keep0 a x && hasOutAfter a x

def localCheck (a x r s : Nat) : Bool :=
  let b := pairB a x r
  let y := pairY a x r
  let d := pairD a x r s
  let z := pairZ a x r s
  if rankTwo a && rankTwo d && b+(y+s)/10≤9 then
    hasOut a x && hasIn d z &&
      (if keep0 a x && keep0 d z then hasOutAfter a x else true)
  else true
private theorem block3 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 3 x.val r.val s.val = true := by decide
private theorem block4 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 4 x.val r.val s.val = true := by decide
private theorem block5 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 5 x.val r.val s.val = true := by decide
private theorem block6 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 6 x.val r.val s.val = true := by decide
private theorem block7 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 7 x.val r.val s.val = true := by decide
private theorem block10 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 10 x.val r.val s.val = true := by decide
private theorem block11 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 11 x.val r.val s.val = true := by decide
private theorem block12 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 12 x.val r.val s.val = true := by decide
private theorem block13 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 13 x.val r.val s.val = true := by decide
private theorem block14 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 14 x.val r.val s.val = true := by decide
private theorem block15 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 15 x.val r.val s.val = true := by decide
private theorem block16 : ∀ (x : Fin 19) (r s : Fin 2), localCheck 16 x.val r.val s.val = true := by decide

theorem checked_local (a x r s : Nat) (ha : rankTwo a = true)
    (hx : x≤18) (hr : r≤1) (hs : s≤1) : localCheck a x r s = true := by
  have ax : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by
    simp [rankTwo] at ha
    omega
  let X : Fin 19 := ⟨x, by omega⟩
  let R : Fin 2 := ⟨r, by omega⟩
  let S : Fin 2 := ⟨s, by omega⟩
  rcases ax with h|h|h|h|h|h|h|h|h|h|h|h <;> subst a
  · exact block3 X R S
  · exact block4 X R S
  · exact block5 X R S
  · exact block6 X R S
  · exact block7 X R S
  · exact block10 X R S
  · exact block11 X R S
  · exact block12 X R S
  · exact block13 X R S
  · exact block14 X R S
  · exact block15 X R S
  · exact block16 X R S

theorem local_support (a x r s : Nat) (ha : rankTwo a = true)
    (hx : x≤18) (hr : r≤1) (hs : s≤1)
    (hd : rankTwo (pairD a x r s) = true)
    (hv : pairB a x r+(pairY a x r+s)/10≤9) :
    hasOut a x = true ∧ hasIn (pairD a x r s) (pairZ a x r s) = true ∧
      (keep0 a x = true → keep0 (pairD a x r s) (pairZ a x r s) = true → hasOutAfter a x = true) := by
  have H := checked_local a x r s ha hx hr hs
  simp only [localCheck,ha,hd,hv,decide_true,Bool.true_and,if_true,Bool.and_eq_true] at H
  refine ⟨H.1.1,H.1.2,?_⟩
  intro h0 h1
  simpa [h0,h1] using H.2
#print axioms checked_local
#print axioms local_support
end NeutralNineCap.TransparentThirdCertificate
