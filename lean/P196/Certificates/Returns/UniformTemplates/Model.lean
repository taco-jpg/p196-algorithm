import P196.Certificates.Returns.UniformTemplates.Normalize

/-! The literal independently parameterized mirrored words of REPORT201.6.
Every fixed block is split into single columns, and every variable run is
retained, including when adjacent symbols happen to agree. -/

namespace PaperUniformTemplates

def sumN : {d : Nat} → (Fin d → Nat) → Nat
  | 0,_ => 0
  | _d+1,f => f 0+sumN (fun i=>f i.succ)

theorem sumN_add {d : Nat} (f g : Fin d → Nat) :
    sumN (fun i=>f i+g i)=sumN f+sumN g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sumN,ih]; omega

theorem sumN_le {d : Nat} (f : Fin d → Nat) (B : Nat) (h : ∀ i,f i≤B) :
    sumN f≤d*B := by
  induction d with
  | zero => simp [sumN]
  | succ d ih =>
    have ht:=ih (fun i=>f i.succ) (fun i=>h i.succ)
    have hh:=h 0
    simp only [sumN,Nat.succ_mul]
    omega

structure Template (r : Nat) where
  letters : Fin r → Nat
  blocks : Fin r → List Nat
  tail : List Nat
  center : List Nat
  deriving DecidableEq

def fixedSegments (d : Nat) (w : List Nat) : List (Segment d) :=
  w.map (fun a=>⟨a,Affine.const d 1⟩)

def buildHalf {d : Nat} : (r : Nat) → (Fin r → List Nat) →
    (Fin r → Segment d) → List Nat → List (Segment d)
  | 0,_,_,tail => fixedSegments d tail
  | r+1,B,R,tail => fixedSegments d (B 0)++[R 0]++
      buildHalf r (fun i=>B i.succ) (fun i=>R i.succ) tail

def literalHalf : (r : Nat) → (Fin r → List Nat) → (Fin r → Nat) →
    (Fin r → Nat) → List Nat → List Nat
  | 0,_,_,_,tail => tail
  | r+1,B,a,x,tail => B 0++List.replicate (x 0) (a 0)++
      literalHalf r (fun i=>B i.succ) (fun i=>a i.succ) (fun i=>x i.succ) tail

namespace Template

def halfSegments {r : Nat} (v : Template r) : List (Segment r) :=
  buildHalf r v.blocks (fun i=>⟨v.letters i,Affine.coordinate i⟩) v.tail

def segments {r : Nat} (v : Template r) : List (Segment r) :=
  v.halfSegments++fixedSegments r v.center++v.halfSegments.reverse

def half {r : Nat} (v : Template r) (x : Fin r → Nat) : List Nat :=
  literalHalf r v.blocks v.letters x v.tail

def word {r : Nat} (v : Template r) (x : Fin r → Nat) : List Nat :=
  v.half x++v.center++(v.half x).reverse

def fixedColumns {r : Nat} (v : Template r) : Nat :=
  2*(sumN (fun i=>(v.blocks i).length)+v.tail.length)+v.center.length

def Bounded {r : Nat} (B : Nat) (v : Template r) : Prop :=
  (∀ i,v.letters i≤18) ∧
  (∀ i,(v.blocks i).length≤B ∧ ∀ a∈v.blocks i,a≤18) ∧
  v.tail.length≤B ∧ (∀ a∈v.tail,a≤18) ∧
  v.center.length≤B ∧ (∀ a∈v.center,a≤18)

instance {r : Nat} (B : Nat) (v : Template r) : Decidable (v.Bounded B) := by
  unfold Bounded
  infer_instance

def CenterGood {r : Nat} (v : Template r) : Prop :=
  v.center.reverse=v.center ∧
    (v.center.length%2=0 ∨ v.center.getD (v.center.length/2) 0%2=0)

instance {r : Nat} (v : Template r) : Decidable v.CenterGood := by
  unfold CenterGood
  infer_instance

def Exterior {r : Nat} (v : Template r) : Prop :=
  0<(v.half (fun _=>1)).headD 0

instance {r : Nat} (v : Template r) : Decidable v.Exterior := by
  unfold Exterior
  infer_instance

def Valid {r : Nat} (B : Nat) (v : Template r) : Prop :=
  v.Bounded B ∧ v.CenterGood ∧ v.Exterior

instance {r : Nat} (B : Nat) (v : Template r) : Decidable (v.Valid B) := by
  unfold Valid
  infer_instance

end Template

@[simp] theorem expand_fixed {d : Nat} (w : List Nat) (x : Fin d → Nat) :
    expand (fixedSegments d w) x=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [fixedSegments,List.map_cons,expand_cons,Affine.eval_const]
    simpa only [List.replicate_one,List.singleton_append] using congrArg (List.cons a) ih

theorem fixed_positive {d : Nat} (w : List Nat) (x : Fin d → Nat) :
    Positive (fixedSegments d w) x := by
  intro s hs
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp hs
  simp only [Affine.eval_const]
  decide

theorem fixed_bound {d : Nat} (w : List Nat) (b : Nat) (h : ∀ a∈w,a≤b) :
    SymbolBound (fixedSegments d w) b := by
  intro s hs
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hs
  exact h a ha

theorem buildHalf_expand {d r : Nat} (B : Fin r → List Nat) (R : Fin r → Segment d)
    (tail : List Nat) (x : Fin d → Nat) :
    expand (buildHalf r B R tail) x=
      literalHalf r B (fun i=>(R i).symbol) (fun i=>((R i).length.eval x).toNat) tail := by
  induction r with
  | zero => exact expand_fixed tail x
  | succ r ih =>
    simp only [buildHalf,expand_append,expand_cons,expand_nil,List.append_nil,
      expand_fixed,literalHalf,ih]

theorem buildHalf_positive {d r : Nat} (B : Fin r → List Nat) (R : Fin r → Segment d)
    (tail : List Nat) (x : Fin d → Nat) (h : ∀ i,0<(R i).length.eval x) :
    Positive (buildHalf r B R tail) x := by
  induction r with
  | zero => exact fixed_positive tail x
  | succ r ih =>
    intro s hs
    simp only [buildHalf,List.mem_append,List.mem_singleton] at hs
    rcases hs with (hs|hs)|hs
    · exact fixed_positive (B 0) x s hs
    · subst s; exact h 0
    · exact ih (fun i=>B i.succ) (fun i=>R i.succ) (fun i=>h i.succ) s hs

theorem buildHalf_bound {d r : Nat} (B : Fin r → List Nat) (R : Fin r → Segment d)
    (tail : List Nat) (b : Nat) (hB : ∀ i,∀ a∈B i,a≤b)
    (hR : ∀ i,(R i).symbol≤b) (ht : ∀ a∈tail,a≤b) :
    SymbolBound (buildHalf r B R tail) b := by
  induction r with
  | zero => exact fixed_bound tail b ht
  | succ r ih =>
    intro s hs
    simp only [buildHalf,List.mem_append,List.mem_singleton] at hs
    rcases hs with (hs|hs)|hs
    · exact fixed_bound (B 0) b (hB 0) s hs
    · subst s; exact hR 0
    · exact ih (fun i=>B i.succ) (fun i=>R i.succ) (fun i=>hB i.succ)
        (fun i=>hR i.succ) s hs

theorem buildHalf_length {d r : Nat} (B : Fin r → List Nat) (R : Fin r → Segment d)
    (tail : List Nat) :
    (buildHalf r B R tail).length=sumN (fun i=>(B i).length)+r+tail.length := by
  induction r with
  | zero => simp [buildHalf,fixedSegments,sumN]
  | succ r ih =>
    simp only [buildHalf,List.length_append,List.length_singleton,fixedSegments,List.length_map,ih,sumN]
    omega

theorem literalHalf_length {r : Nat} (B : Fin r → List Nat) (a x : Fin r → Nat)
    (tail : List Nat) :
    (literalHalf r B a x tail).length=sumN (fun i=>(B i).length)+sumN x+tail.length := by
  induction r with
  | zero => simp [literalHalf,sumN]
  | succ r ih =>
    simp only [literalHalf,List.length_append,List.length_replicate,ih,sumN]
    omega

namespace Template

theorem halfSegments_expand {r : Nat} (v : Template r) (x : Fin r → Nat) :
    expand v.halfSegments x=v.half x := by
  rw [halfSegments,buildHalf_expand]
  simp only [Affine.eval_coordinate,Int.toNat_ofNat]
  rfl

theorem segments_expand {r : Nat} (v : Template r) (x : Fin r → Nat) :
    expand v.segments x=v.word x := by
  simp only [segments,expand_append,expand_reverse,expand_fixed,halfSegments_expand,word]

theorem segments_positive {r : Nat} (v : Template r) (x : Fin r → Nat)
    (hx : ∀ i,0<x i) : Positive v.segments x := by
  have hh : Positive v.halfSegments x :=
    buildHalf_positive _ _ _ _ (by
      intro i
      simp only [Affine.eval_coordinate]
      have h:=hx i
      omega)
  intro s hs
  simp only [segments,List.mem_append,List.mem_reverse] at hs
  rcases hs with (hs|hs)|hs
  · exact hh s hs
  · exact fixed_positive v.center x s hs
  · exact hh s hs

theorem segments_bound {r : Nat} (v : Template r) (B : Nat) (hv : v.Bounded B) :
    SymbolBound v.segments 18 := by
  have hh : SymbolBound v.halfSegments 18 :=
    buildHalf_bound _ _ _ _ (fun i=>(hv.2.1 i).2) hv.1 hv.2.2.2.1
  intro s hs
  simp only [segments,List.mem_append,List.mem_reverse] at hs
  rcases hs with (hs|hs)|hs
  · exact hh s hs
  · exact fixed_bound v.center 18 hv.2.2.2.2.2 s hs
  · exact hh s hs

theorem word_bounded {r : Nat} (v : Template r) (B : Nat) (hv : v.Bounded B)
    (x : Fin r → Nat) : Agent8.Bounded (v.word x) 18 := by
  rw [←segments_expand]
  exact expand_symbolBound _ _ _ (segments_bound v B hv)

theorem word_length {r : Nat} (v : Template r) (x : Fin r → Nat) :
    (v.word x).length=2*sumN x+v.fixedColumns := by
  simp only [word,half,literalHalf_length,List.length_append,List.length_reverse,fixedColumns]
  omega

theorem segments_length {r : Nat} (v : Template r) :
    v.segments.length=2*r+v.fixedColumns := by
  simp only [segments,halfSegments,List.length_append,List.length_reverse,
    fixedSegments,List.length_map,buildHalf_length,fixedColumns]
  omega

theorem fixedColumns_bound {r : Nat} (v : Template r) (B : Nat) (hv : v.Bounded B) :
    v.fixedColumns≤(2*r+3)*B := by
  have hsum:=sumN_le (fun i=>(v.blocks i).length) B (fun i=>(hv.2.1 i).1)
  have ht:=hv.2.2.1
  have hc:=hv.2.2.2.2.1
  simp only [fixedColumns,Nat.add_mul,Nat.mul_assoc]
  omega

theorem normalized_segment_bound {r : Nat} (v : Template r) (B : Nat) (hv : v.Bounded B) :
    (normalizeSegments v.segments 0).length≤2*(2*r+(2*r+3)*B)+1 := by
  have h:=normalizeSegments_length v.segments 0
  rw [segments_length] at h
  have hf:=fixedColumns_bound v B hv
  omega

end Template
end PaperUniformTemplates
