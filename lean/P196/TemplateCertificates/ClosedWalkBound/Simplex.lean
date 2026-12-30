import P196.TemplateCertificates.ClosedWalkBound.Scaling

/-! The exact normalized cone used in the paper: one variable for each
supported edge and one common strictly positive margin. Redundant unit
bounds make boundedness explicit without changing the coefficient bound. -/

namespace PaperClosedWalkBound

theorem sumOn_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumOn xs (fun j => f j-g j)=sumOn xs f-sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [sumOn,ih]; omega

theorem sumOn_range_succ (f : Nat → Int) (s : Nat) :
    sumOn (List.range (s+1)) f=sumOn (List.range s) f+f s := by
  rw [List.range_succ,sumOn_append]
  simp only [sumOn,Int.add_zero]

theorem dotOn_basis (p j : Nat) (hj : j<p) (x : Nat → Int) :
    dotOn (List.range p) (basis j) x=x j := by
  unfold dotOn
  rw [sumOn_congr _ _ (fun i => if i=j then x j else 0)]
  · rw [sumOn_single _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
  · intro i _
    by_cases he : i=j <;> simp [basis,he]

theorem dotOn_neg_left (cols : List Nat) (a x : Nat → Int) :
    dotOn cols (fun j => -a j) x= -dotOn cols a x := by
  unfold dotOn
  have hh := sumOn_scale cols (fun j => a j*x j) (-1)
  simpa only [Int.neg_one_mul,Int.neg_mul,Int.one_mul] using hh

theorem dotOn_sub_left (cols : List Nat) (a b x : Nat → Int) :
    dotOn cols (fun j => a j-b j) x=dotOn cols a x-dotOn cols b x := by
  unfold dotOn
  simp only [Int.sub_mul,sumOn_sub]

inductive LPTag where
  | normalizePos
  | normalizeNeg
  | lower (j : Nat)
  | upper (j : Nat)
  | support (j : Nat)
  | cone (i : Nat)
  deriving DecidableEq

def lpTags (s r : Nat) : List LPTag :=
  [.normalizePos,.normalizeNeg]++
    (List.range (s+1)).map .lower++(List.range (s+1)).map .upper++
    (List.range s).map .support++(List.range r).map .cone

def normalRow (s : Nat) (j : Nat) : Int := if j<s then 1 else 0

def coneRow (s : Nat) (a : Nat → Int) (strict : Bool) (j : Nat) : Int :=
  if j<s then a j else if j=s ∧ strict=true then -1 else 0

def lpCoeff (s : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool) : LPTag → Nat → Int
  | .normalizePos => normalRow s
  | .normalizeNeg => fun j => -normalRow s j
  | .lower j => basis j
  | .upper j => fun c => -basis j c
  | .support j => fun c => basis j c-basis s c
  | .cone i => coneRow s (A i) (strict i)

def lpRhs : LPTag → Int
  | .normalizePos => 1
  | .normalizeNeg => -1
  | .upper _ => -1
  | _ => 0

def lpA (s r : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool) (i : Nat) : Nat → Int :=
  lpCoeff s A strict ((lpTags s r).getD i .normalizePos)

def lpB (s r i : Nat) : Int := lpRhs ((lpTags s r).getD i .normalizePos)

theorem normalRow_dot (s : Nat) (x : Nat → Int) :
    dotOn (List.range (s+1)) (normalRow s) x=sumOn (List.range s) x := by
  unfold dotOn
  rw [sumOn_range_succ]
  have hh : sumOn (List.range s) (fun j => normalRow s j*x j)=sumOn (List.range s) x := by
    apply sumOn_congr
    intro j hj
    simp only [normalRow,if_pos (List.mem_range.mp hj),Int.one_mul]
  rw [hh]
  simp [normalRow]

theorem coneRow_dot (s : Nat) (a x : Nat → Int) (strict : Bool) :
    dotOn (List.range (s+1)) (coneRow s a strict) x =
      dotOn (List.range s) a x-(if strict then x s else 0) := by
  unfold dotOn
  rw [sumOn_range_succ]
  have hh : sumOn (List.range s) (fun j => coneRow s a strict j*x j)=
      sumOn (List.range s) (fun j => a j*x j) := by
    apply sumOn_congr
    intro j hj
    simp only [coneRow,if_pos (List.mem_range.mp hj)]
  rw [hh]
  cases strict <;> simp [coneRow,Int.sub_eq_add_neg]

theorem lp_feasible_tags (s r : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool)
    (q : Int) (x : Nat → Int) :
    Feasible (List.range (lpTags s r).length) (List.range (s+1))
      (lpA s r A strict) (lpB s r) q x ↔
    0<q ∧ ∀ tag, tag∈lpTags s r → q*lpRhs tag≤dotOn (List.range (s+1)) (lpCoeff s A strict tag) x := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro tag ht
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ht
    have hh := h.2 i (List.mem_range.mpr hi)
    simpa only [lpA,lpB,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some,he] using hh
  · rintro ⟨hq,h⟩
    refine ⟨hq,?_⟩
    intro i hi
    have hi' := List.mem_range.mp hi
    apply h
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]
      using List.getElem_mem (l:=lpTags s r) hi'

def LPConditions (s r : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool)
    (q : Int) (x : Nat → Int) : Prop :=
  0<q ∧ sumOn (List.range s) x=q ∧
  (∀ j, j<s+1 → 0≤x j ∧ x j≤q) ∧
  (∀ j, j<s → x s≤x j) ∧
  ∀ i, i<r → (if strict i then x s else 0)≤dotOn (List.range s) (A i) x

theorem lp_conditions_iff (s r : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool)
    (q : Int) (x : Nat → Int) :
    Feasible (List.range (lpTags s r).length) (List.range (s+1))
      (lpA s r A strict) (lpB s r) q x ↔ LPConditions s r A strict q x := by
  rw [lp_feasible_tags]
  constructor
  · rintro ⟨hq,h⟩
    have hp := h .normalizePos (by simp [lpTags])
    have hn := h .normalizeNeg (by simp [lpTags])
    simp only [lpCoeff,lpRhs,normalRow_dot,dotOn_neg_left,Int.mul_one,Int.mul_neg_one] at hp hn
    refine ⟨hq,by omega,?_,?_,?_⟩
    · intro j hj
      have hl := h (.lower j) (by simp [lpTags,hj])
      have hu := h (.upper j) (by simp [lpTags,hj])
      simp only [lpCoeff,lpRhs,Int.mul_zero,Int.mul_neg_one,dotOn_neg_left,
        dotOn_basis _ _ hj] at hl hu
      omega
    · intro j hj
      have hs := h (.support j) (by simp [lpTags,hj])
      simp only [lpCoeff,lpRhs,Int.mul_zero,dotOn_sub_left,
        dotOn_basis _ j (by omega : j<s+1),dotOn_basis _ s (by omega : s<s+1)] at hs
      omega
    · intro i hi
      have hc := h (.cone i) (by simp [lpTags,hi])
      simp only [lpCoeff,lpRhs,Int.mul_zero,coneRow_dot] at hc
      omega
  · rintro ⟨hq,hn,hbounds,hsupport,hcone⟩
    refine ⟨hq,?_⟩
    intro tag ht
    cases tag with
    | normalizePos => simp only [lpRhs,lpCoeff,Int.mul_one,normalRow_dot,hn,Int.le_refl]
    | normalizeNeg => simp only [lpRhs,lpCoeff,Int.mul_neg_one,dotOn_neg_left,
        normalRow_dot,hn,Int.le_refl]
    | lower j =>
      have hj : j<s+1 := by simpa [lpTags] using ht
      simpa only [lpRhs,lpCoeff,Int.mul_zero,dotOn_basis _ _ hj] using (hbounds j hj).1
    | upper j =>
      have hj : j<s+1 := by simpa [lpTags] using ht
      simp only [lpRhs,lpCoeff,Int.mul_neg_one,dotOn_neg_left,dotOn_basis _ _ hj]
      have hh := (hbounds j hj).2
      omega
    | support j =>
      have hj : j<s := by simpa [lpTags] using ht
      simp only [lpRhs,lpCoeff,Int.mul_zero,dotOn_sub_left,
        dotOn_basis _ j (by omega : j<s+1),dotOn_basis _ s (by omega : s<s+1)]
      have hh := hsupport j hj
      omega
    | cone i =>
      have hi : i<r := by simpa [lpTags] using ht
      simp only [lpRhs,lpCoeff,Int.mul_zero,coneRow_dot]
      have hh := hcone i hi
      omega

theorem lp_coefficient_bound (s r M : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool)
    (hM : 1≤M) (hA : ∀ i, i<r → ∀ j, j<s → (A i j).natAbs≤M)
    (i j : Nat) (hi : i<(lpTags s r).length) : (lpA s r A strict i j).natAbs≤M := by
  have hmem : (lpTags s r).getD i .normalizePos∈lpTags s r := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      using List.getElem_mem (l:=lpTags s r) hi
  generalize ht : (lpTags s r).getD i .normalizePos=tag at hmem
  unfold lpA
  rw [ht]
  cases tag with
  | normalizePos => simp only [lpCoeff,normalRow]; split <;> simp <;> omega
  | normalizeNeg => simp only [lpCoeff,normalRow]; split <;> simp <;> omega
  | lower k => simp only [lpCoeff,basis]; split <;> simp <;> omega
  | upper k => simp only [lpCoeff,basis]; split <;> simp <;> omega
  | support k =>
    simp only [lpCoeff,basis]
    split <;> split <;> simp <;> omega
  | cone k =>
    have hk : k<r := by simpa [lpTags] using hmem
    simp only [lpCoeff,coneRow]
    split
    · rename_i hj
      exact hA k hk j hj
    · split <;> simp <;> omega

end PaperClosedWalkBound
