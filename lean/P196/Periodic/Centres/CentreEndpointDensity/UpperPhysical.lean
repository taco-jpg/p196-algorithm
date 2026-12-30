import P196.Periodic.Centres.CentreEndpointDensity.UpperCore

/-! Exact decimal cut arithmetic and four-addition block packing. -/
namespace CentreEndpointDensity.UpperPhysical
open UpperCore

def PointValid (a : Label) : Prop := a.low≤1 ∧ a.high≤1 ∧ a.lag≤9

def PointStep (g x y : Nat) (a b : Label) : Prop :=
  b.low = (x+a.low)/10 ∧ a.high = (x+b.high)/10 ∧
  b.lag = (x+b.high)%10 ∧
  y = (x+a.low)%10 + (if g=0 then (x+b.high)%10 else a.lag)

def complement (a : Label) : Label := ⟨1-a.low,1-a.high,9-a.lag⟩

theorem complement_valid (a : Label) : PointValid (complement a) := by
  dsimp [PointValid,complement]
  omega

private theorem finite_complement :
    ∀ x ∈ List.range 19, ∀ c ∈ List.range 2,
      (18-x+(1-c))/10 = 1-(x+c)/10 ∧
      (18-x+(1-c))%10 = 9-(x+c)%10 := by decide

theorem point_complement (g x y : Nat) (a b : Label)
    (hx : x≤18) (ha : PointValid a) (hb : PointValid b)
    (hs : PointStep g x y a b) :
    PointStep g (18-x) (18-y) (complement a) (complement b) := by
  have hL := finite_complement x (List.mem_range.mpr (by omega)) a.low
    (List.mem_range.mpr (by have := ha.1; omega))
  have hC := finite_complement x (List.mem_range.mpr (by omega)) b.high
    (List.mem_range.mpr (by have := hb.2.1; omega))
  rcases hs with ⟨hA,hH,hZ,hY⟩
  dsimp [PointStep,complement]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hL.1,hA]
  · rw [hC.1,hH]
  · rw [hC.2,hZ]
  · rw [hL.2]
    have hdl : (x+a.low)%10≤9 := by omega
    have hdh : (x+b.high)%10≤9 := by omega
    by_cases hg : g=0
    · rw [if_pos hg] at hY ⊢
      rw [hC.2]
      omega
    · rw [if_neg hg] at hY ⊢
      have := ha.2.2
      omega

def pack (f : Nat → Nat) : Nat := f 0 + 2*f 1 + 4*f 2 + 8*f 3

def blockLabel (a : Nat → Label) : Label :=
  ⟨pack (fun t => (a t).low), pack (fun t => (a t).high), (a 3).lag⟩

theorem pack_bound (f : Nat → Nat) (hf : ∀ t, t<4 → f t≤1) : pack f<16 := by
  have h0 := hf 0 (by omega)
  have h1 := hf 1 (by omega)
  have h2 := hf 2 (by omega)
  have h3 := hf 3 (by omega)
  dsimp [pack]
  omega

theorem pack_bit (f : Nat → Nat) (hf : ∀ t, t<4 → f t≤1)
    (i : Nat) (hi : i<4) : bit (pack f) i = f i := by
  have h0 := hf 0 (by omega)
  have h1 := hf 1 (by omega)
  have h2 := hf 2 (by omega)
  have h3 := hf 3 (by omega)
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl <;>
    simp [bit,pack] <;> omega

theorem blockLabel_bounds (a : Nat → Label) (ha : ∀ t, t<4 → PointValid (a t)) :
    (blockLabel a).low<16 ∧ (blockLabel a).high<16 ∧ (blockLabel a).lag<10 := by
  exact ⟨pack_bound _ (fun t ht => (ha t ht).1),
    pack_bound _ (fun t ht => (ha t ht).2.1), by
      change (a 3).lag<10
      have := (ha 3 (by omega)).2.2
      omega⟩

/-- Four genuine point steps produce precisely the finite certificate's block.
The next coefficient is retained, including the last-to-first temporal seam. -/
theorem four_steps (x : Nat → Nat) (a b : Nat → Label)
    (ha : ∀ t, t<4 → PointValid (a t)) (hb : ∀ t, t<4 → PointValid (b t))
    (hs : ∀ t, t<4 → PointStep (if t=3 then 1 else 0)
      (x t) (x (t+1)) (a t) (b t)) :
    block (x 0) (blockLabel a).low (blockLabel b).high (blockLabel a).lag =
      (blockLabel b,blockLabel a,x 4) := by
  have hl (t : Nat) (ht : t<4) : bit (blockLabel a).low t = (a t).low :=
    pack_bit _ (fun i hi => (ha i hi).1) t ht
  have hc (t : Nat) (ht : t<4) : bit (blockLabel b).high t = (b t).high :=
    pack_bit _ (fun i hi => (hb i hi).2.1) t ht
  have h0 := hs 0 (by omega)
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  have h3 := hs 3 (by omega)
  simp only [PointStep, Nat.reduceAdd, Nat.reduceEqDiff, if_false, if_true] at h0 h1 h2 h3
  simp only [block,hl 0 (by omega),hl 1 (by omega),hl 2 (by omega),hl 3 (by omega),
    hc 0 (by omega),hc 1 (by omega),hc 2 (by omega),hc 3 (by omega)]
  rw [←h0.2.2.2,←h1.2.2.2,←h2.2.2.2]
  rw [←h0.1,←h1.1,←h2.1,←h3.1,←h0.2.1,←h1.2.1,←h2.2.1,←h3.2.1,
    ←h3.2.2.1]
  have hx4 : (x 3+(a 3).low)%10+(blockLabel a).lag=x 4 := h3.2.2.2.symm
  rw [hx4]
  rfl

def blockAt (a : Nat → Label) (j : Nat) : Label :=
  blockLabel (fun t => a (4*j+t))

theorem blockAt_pairs (a : Nat → Label) (A B : Label)
    (ha : ∀ j, a (2*j)=A ∧ a (2*j+1)=B) (j : Nat) :
    blockAt a j = ⟨A.low+2*B.low+4*A.low+8*B.low,
      A.high+2*B.high+4*A.high+8*B.high,B.lag⟩ := by
  have h0 := ha (2*j)
  have h2 := ha (2*j+1)
  have he0 : 2*(2*j)=4*j := by omega
  have he2 : 2*(2*j+1)=4*j+2 := by omega
  rw [he0] at h0
  rw [he2] at h2
  have he3 : 4*j+2+1=4*j+3 := by omega
  rw [he3] at h2
  simp only [blockAt,blockLabel,pack,Nat.add_zero,h0.1,h0.2,h2.1,h2.2]

def maskComplement (a : Label) : Label := ⟨15-a.low,15-a.high,9-a.lag⟩

theorem blockLabel_complement (a : Nat → Label)
    (ha : ∀ t, t<4 → PointValid (a t)) :
    blockLabel (fun t => complement (a t)) = maskComplement (blockLabel a) := by
  have h0 := ha 0 (by omega)
  have h1 := ha 1 (by omega)
  have h2 := ha 2 (by omega)
  have h3 := ha 3 (by omega)
  dsimp [PointValid] at h0 h1 h2 h3
  dsimp [blockLabel,pack,complement,maskComplement]
  congr 1 <;> omega

/-- The finite graph certificate applies to genuine point-column equations
at every exterior width and every positive temporal repetition count. -/
theorem point_spatial_exclusion (r W : Nat) (x : Nat → Nat → Nat)
    (a : Nat → Nat → Label) (hr : 0<r)
    (hclose : ∀ i, i<W → x i (4*r)=x i 0)
    (hx : ∀ i, i<W → ∀ t, t<4*r → x i t≤18)
    (ha : ∀ i, i≤W → ∀ t, t<4*r → PointValid (a i t))
    (hs : ∀ i, i<W → ∀ t, t<4*r →
      PointStep (if t%4=3 then 1 else 0) (x i t) (x i (t+1)) (a i t) (a (i+1) t))
    (hroot : (blockAt (a 0) 0).high=7 ∨ (blockAt (a 0) 0).high=8)
    (htarget : ∀ j, j<r → blockAt (a W) j=⟨10,10,3⟩) : False := by
  apply spatial_exclusion r W (fun i j => x i (4*j)) (fun i j => blockAt (a i) j) hr
  · intro i hi
    simpa only [Nat.mul_zero] using hclose i hi
  · intro i hi j hj
    have := hx i hi (4*j) (by omega)
    omega
  · intro i hi j hj
    exact (blockLabel_bounds (fun t => a i (4*j+t))
      (fun t ht => ha i (by omega) (4*j+t) (by omega))).1
  · intro i hi j hj
    exact (blockLabel_bounds (fun t => a i (4*j+t))
      (fun t ht => ha i (by omega) (4*j+t) (by omega))).2.2
  · intro i hi j hj
    have hh := four_steps (fun t => x i (4*j+t))
      (fun t => a i (4*j+t)) (fun t => a (i+1) (4*j+t))
      (fun t ht => ha i (by omega) (4*j+t) (by omega))
      (fun t ht => ha (i+1) (by omega) (4*j+t) (by omega))
      (fun t ht => by
        have h := hs i hi (4*j+t) (by omega)
        have hm : (4*j+t)%4=t := by omega
        rw [hm] at h
        simpa only [Nat.add_assoc] using h)
    have hind : 4*j+4=4*(j+1) := by omega
    simpa only [Nat.add_zero,hind,blockAt] using hh
  · exact hroot
  · exact htarget

/-- Both scalar phases of the uniform 6/12 coefficient band are excluded.
The second phase is transformed algebraically, without asserting that its
complement is a canonical numeral. -/
theorem uniform_two_cycle_exclusion (r W : Nat) (x : Nat → Nat → Nat)
    (a : Nat → Nat → Label) (hr : 0<r)
    (hclose : ∀ i, i<W → x i (4*r)=x i 0)
    (hx : ∀ i, i<W → ∀ t, t<4*r → x i t≤18)
    (ha : ∀ i, i≤W → ∀ t, t<4*r → PointValid (a i t))
    (hs : ∀ i, i<W → ∀ t, t<4*r →
      PointStep (if t%4=3 then 1 else 0) (x i t) (x i (t+1)) (a i t) (a (i+1) t))
    (hroot : (blockAt (a 0) 0).high=8)
    (htarget : (∀ j, j<r → blockAt (a W) j=⟨10,10,3⟩) ∨
      (∀ j, j<r → blockAt (a W) j=⟨5,5,6⟩)) : False := by
  rcases htarget with htarget | htarget
  · exact point_spatial_exclusion r W x a hr hclose hx ha hs (Or.inr hroot) htarget
  · apply point_spatial_exclusion r W (fun i t => 18-x i t)
      (fun i t => complement (a i t)) hr
    · intro i hi
      rw [hclose i hi]
    · intro i hi t ht
      omega
    · intro i hi t ht
      exact complement_valid _
    · intro i hi t ht
      exact point_complement _ _ _ _ _ (hx i hi t ht)
        (ha i (by omega) t ht) (ha (i+1) (by omega) t ht) (hs i hi t ht)
    · left
      have hc := blockLabel_complement (fun t => a 0 t)
        (fun t ht => ha 0 (by omega) t (by omega))
      have he := congrArg Label.high hc
      change (blockAt (fun t => complement (a 0 t)) 0).high = _ at he
      change (blockAt (fun t => complement (a 0 t)) 0).high = 7
      change _ = 15-(blockAt (a 0) 0).high at he
      omega
    · intro j hj
      have hc := blockLabel_complement (fun t => a W (4*j+t))
        (fun t ht => ha W (Nat.le_refl _) (4*j+t) (by omega))
      change blockAt (fun t => complement (a W t)) j = maskComplement (blockAt (a W) j) at hc
      rw [htarget j hj] at hc
      exact hc

end CentreEndpointDensity.UpperPhysical
