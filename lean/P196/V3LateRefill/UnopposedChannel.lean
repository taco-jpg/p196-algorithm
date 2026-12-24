import P196.V3NeutralChannel.Transport

/-! Full original channel transport for every pair of actual inlet bits.
Opposite inlets emit9. Equal zero inlets emit18; equal one inlets emit0.
The original finite boundaries and actual complete normalization exits remain.
This extends the V3 wrapper only; scalar run rewriting is already established
in PaperRunRewrite and absorbing-run normalization in AbsorbingBand. -/
namespace V3LateRefill.UnopposedChannel
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def emitted (e d : Nat) : Nat := 9*(1-e)+9*(1-d)

/-- The two input bits are exits of the complete respective finite words. -/
theorem odd_middle_any (t : Nat) (A R : List Nat) (q e d : Nat)
    (he : e≤1) (hd : d≤1) (hlo : lowCarry t A=e)
    (hhi : highCarry t R=d) :
    oddMiddle t (word A q R)=
      leftOdd t A d++(List.replicate q (emitted e d)++capOdd t R e) := by
  unfold oddMiddle
  rw [low_normalization t A R q e he hlo,high_normalization t A R q d hd hhi]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rw [List.zipWith_append (by simp [norm_length]),
    List.zipWith_append (by simp)]
  simp only [List.zipWith_replicate,Nat.min_self]
  rfl

theorem odd_raw_any (t : Nat) (A R : List Nat) (q e d : Nat)
    (ht : t%2=1) (he : e≤1) (hd : d≤1)
    (hlo : lowCarry t A=e) (hhi : highCarry t R=d)
    (hJ : ∀ x∈word A q R,x≤18) :
    mwNextJ 10 (B t) (U t) (word A q R) (V t) (C t)=
      leftPort t (norm 10 A.reverse d).2++
        (leftOdd t A d++(List.replicate q (emitted e d)++
          (capOdd t R e++rightPort t (norm 10 R e).2))) := by
  have hx := junction_exits t A R q e d he hd hlo hhi hJ
  rw [odd_raw t (word A q R) ht hJ,hx.1,hx.2,
    odd_middle_any t A R q e d he hd hlo hhi]
  simp only [List.append_assoc]

/-- The one-position shift consumes one source nine. All remaining
channel coefficients use both actual inlet bits, without opposition. -/
theorem even_middle_any (t : Nat) (A R : List Nat) (q x e d : Nat)
    (he : e≤1) (hd : d≤1) (hlo : lowCarry t A=e)
    (hhi : highCarry t (R++[x])=d)
    (hJ : ∀ y∈word A (q+1) (R++[x]),y≤18) :
    evenMiddle t (word A (q+1) R) x=
      leftEven t A e d++(List.replicate q (emitted e d)++capEven t R x e d) := by
  have hw : word A (q+1) R++[x]=word A (q+1) (R++[x]) := by
    simp only [word,List.append_assoc]
  have hx := junction_exits t A (R++[x]) (q+1) e d he hd hlo hhi hJ
  have hri : (norm 10 R.reverse ((x+rightCarry t)/10)).2=d := by
    simpa only [highCarry,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,norm_cons] using hhi
  have hr : norm 10 (word A (q+1) R).reverse ((x+rightCarry t)/10)=
      ((norm 10 R.reverse ((x+rightCarry t)/10)).1++
        (List.replicate (q+1) (9*(1-d))++(norm 10 A.reverse d).1),
       (norm 10 A.reverse d).2) := by
    simp only [word,List.reverse_append,List.reverse_replicate,norm_append,hri,
      norm_replicate_neutral 10 (by decide) (q+1) d hd,List.append_assoc]
  unfold evenMiddle
  rw [hw,hx.2,low_normalization t A (R++[x]) (q+1) e he hlo,hr]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  let L := (norm 10 A (mwcU 10 (B t) (U t))).1
  let H := (norm 10 A.reverse d).1.reverse
  let X := (norm 10 (R++[x]) e).1
  let Y := (norm 10 R.reverse ((x+rightCarry t)/10)).1.reverse
  let z := (norm 10 (U t).reverse (norm 10 A.reverse d).2).1.headD 0
  have hlow : L++(List.replicate (q+1) (9*(1-e))++X)=
      (L++[9*(1-e)])++(List.replicate q (9*(1-e))++X) := by
    simp only [List.replicate_succ,List.cons_append,List.singleton_append,
      List.append_assoc,List.nil_append]
  have hhigh : z::(H++(List.replicate (q+1) (9*(1-d))++Y))=
      (z::H)++(List.replicate q (9*(1-d))++(9*(1-d)::Y)) := by
    rw [List.replicate_succ']
    simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
  change List.zipWith (·+·) (L++(List.replicate (q+1) (9*(1-e))++X))
      (z::(H++(List.replicate (q+1) (9*(1-d))++Y)))=_
  rw [hlow,hhigh,List.zipWith_append (by simp [L,H,norm_length]),
    List.zipWith_append (by simp)]
  simp only [List.zipWith_replicate,Nat.min_self]
  rfl

/-- Complete original even junction equation. In particular the RIGHT
normalization uses e itself, not the opposed-inlet abbreviation capIn. -/
theorem even_raw_any (t : Nat) (A R : List Nat) (q x e d : Nat)
    (ht : t%2=0) (he : e≤1) (hd : d≤1)
    (hlo : lowCarry t A=e) (hhi : highCarry t (R++[x])=d)
    (hJ : ∀ y∈word A (q+1) (R++[x]),y≤18) :
    mwNextJ 10 (B t) (U t) (word A (q+1) (R++[x])) (V t) (C t)=
      U (t+1)++(leftEven t A e d++(List.replicate q (emitted e d)++
        (capEven t R x e d++evenRightPort t x (norm 10 R e).2))) := by
  have hw : word A (q+1) R++[x]=word A (q+1) (R++[x]) := by
    simp only [word,List.append_assoc]
  have hJ' : ∀ y∈word A (q+1) R++[x],y≤18 := by
    simpa only [hw] using hJ
  have hg := even_raw t (word A (q+1) R) x ht hJ'
  rw [hw] at hg
  have hl := even_left_port t
    (mweJb 10 (B t) (U t) (word A (q+1) (R++[x])) (V t) (C t))
    ht (background_hyp t _ hJ).eJb_le
  have hc := congrArg (fun p : List Nat×Nat => p.2)
    (low_normalization t A R (q+1) e he hlo)
  change (norm 10 (word A (q+1) R) (mwcU 10 (B t) (U t))).2=
    (norm 10 R e).2 at hc
  rw [hg,hl,even_middle_any t A R q x e d he hd hlo hhi hJ,hc]
  simp only [List.append_assoc]

/-- The exact repair at an even phase with both actual channel inlets zero.
This proves the whole junction image, not just a uniform interior. -/
theorem even_zero_inlets (t q x : Nat) (A R : List Nat)
    (ht : t%2=0) (hlo : lowCarry t A=0) (hhi : highCarry t (R++[x])=0)
    (hJ : ∀ y∈word A (q+1) (R++[x]),y≤18) :
    mwNextJ 10 (B t) (U t) (word A (q+1) (R++[x])) (V t) (C t)=
      U (t+1)++(leftEven t A 0 0++(List.replicate q 18++
        (capEven t R x 0 0++evenRightPort t x (norm 10 R 0).2))) := by
  simpa only [emitted,Nat.sub_zero,Nat.mul_one,Nat.reduceAdd] using
    even_raw_any t A R q x 0 0 ht (by decide) (by decide) hlo hhi hJ

theorem even_one_inlets (t q x : Nat) (A R : List Nat)
    (ht : t%2=0) (hlo : lowCarry t A=1) (hhi : highCarry t (R++[x])=1)
    (hJ : ∀ y∈word A (q+1) (R++[x]),y≤18) :
    mwNextJ 10 (B t) (U t) (word A (q+1) (R++[x])) (V t) (C t)=
      U (t+1)++(leftEven t A 1 1++(List.replicate q 0++
        (capEven t R x 1 1++evenRightPort t x (norm 10 R 1).2))) := by
  simpa only [emitted,Nat.sub_self,Nat.mul_zero,Nat.add_zero] using
    even_raw_any t A R q x 1 1 ht (by decide) (by decide) hlo hhi hJ

#print axioms odd_middle_any
#print axioms odd_raw_any
#print axioms even_middle_any
#print axioms even_raw_any
#print axioms even_zero_inlets
#print axioms even_one_inlets
end V3LateRefill.UnopposedChannel
