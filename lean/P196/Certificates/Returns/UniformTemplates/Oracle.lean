import P196.Certificates.Returns.UniformTemplates.Model
import P196.Certificates.Returns.UniformTemplates.Pairing

/-! Executable, complete tests for the entire lower-guard orthants.
The arithmetic solver searches all natural assignments, not a sampled box. -/

namespace PaperUniformTemplates

def Lower {r : Nat} (H : Nat) (x : Fin r → Nat) : Prop := ∀ i,H≤x i
def edgeBase {r : Nat} (H : Nat) (δ : Fin r → Int) (i : Fin r) : Nat :=
  H+(-δ i).toNat
def targetBase {r : Nat} (H : Nat) (δ : Fin r → Int) (i : Fin r) : Nat :=
  H+(δ i).toNat
def Guard {r : Nat} (H : Nat) (δ : Fin r → Int) (x : Fin r → Nat) : Prop :=
  ∀ i,edgeBase H δ i≤x i
def translate {r : Nat} (x : Fin r → Nat) (δ : Fin r → Int) (i : Fin r) : Nat :=
  ((x i:Int)+δ i).toNat

theorem guard_lower {r : Nat} (H : Nat) (δ : Fin r → Int) (x : Fin r → Nat)
    (h : Guard H δ x) : Lower H x := by
  intro i
  have hh:=h i
  simp only [edgeBase] at hh
  omega

theorem translated_base {r : Nat} (H : Nat) (δ : Fin r → Int) (y : Fin r → Nat) :
    translate (fun i=>edgeBase H δ i+y i) δ=(fun i=>targetBase H δ i+y i) := by
  funext i
  have hh:=Int.toNat_sub_toNat_neg (δ i)
  simp only [translate,edgeBase,targetBase]
  omega

theorem translate_cast {r : Nat} (H : Nat) (δ : Fin r → Int) (x : Fin r → Nat)
    (h : Guard H δ x) (i : Fin r) : (translate x δ i:Int)=(x i:Int)+δ i := by
  have hh:=h i
  have hn:=Int.toNat_sub_toNat_neg (δ i)
  simp only [edgeBase] at hh
  simp only [translate]
  omega

theorem translate_lower {r : Nat} (H : Nat) (δ : Fin r → Int) (x : Fin r → Nat)
    (h : Guard H δ x) : Lower H (translate x δ) := by
  intro i
  have hh:=h i
  have hn:=Int.toNat_sub_toNat_neg (δ i)
  have hc:=translate_cast H δ x h i
  simp only [edgeBase] at hh
  omega

theorem guard_of_endpoints {r : Nat} (H : Nat) (δ : Fin r → Int)
    (x y : Fin r → Nat) (hx : Lower H x) (hy : Lower H y)
    (he : ∀ i,(y i:Int)=(x i:Int)+δ i) : Guard H δ x := by
  intro i
  have hxi:=hx i
  have hyi:=hy i
  have hei:=he i
  simp only [edgeBase]
  omega

theorem translate_of_equation {r : Nat} (δ : Fin r → Int) (x y : Fin r → Nat)
    (he : ∀ i,(y i:Int)=(x i:Int)+δ i) : translate x δ=y := by
  funext i
  simp only [translate,←he i,Int.toNat_ofNat]

theorem positive_shift {r : Nat} (rs : List (Segment r)) (a x : Fin r → Nat)
    (h : Positive rs (fun i=>a i+x i)) : Positive (shiftSegments rs a) x := by
  intro s hs
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
  simpa only [Affine.eval_shift] using h t ht

theorem symbolBound_shift {r : Nat} (rs : List (Segment r)) (a : Fin r → Nat)
    (b : Nat) (h : SymbolBound rs b) : SymbolBound (shiftSegments rs a) b := by
  intro s hs
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
  exact h t ht

namespace Template

def Safe {r : Nat} (H : Nat) (v : Template r) : Prop :=
  ∀ x,Lower H x → Agent8.normalize (v.word x) 0≠(Agent8.normalize (v.word x) 0).reverse

def Uniform {r : Nat} (H : Nat) (v w : Template r) (δ : Fin r → Int) : Prop :=
  ∀ x,Guard H δ x → Agent8.stepWord (v.word x)=w.word (translate x δ)

def safeTest {r : Nat} (H : Nat) (v : Template r) : Bool :=
  safeWordTest (normalizeSegments (shiftSegments v.segments (fun _=>H)) 0)

def uniformTest {r : Nat} (H : Nat) (v w : Template r) (δ : Fin r → Int) : Bool :=
  pairWordTest (normalizeSegments (shiftSegments v.segments (edgeBase H δ)) 0)
    (shiftSegments w.segments (targetBase H δ))

theorem shifted_positive {r : Nat} (H : Nat) (hH : 0<H) (v : Template r)
    (a : Fin r → Nat) (ha : Lower H a) (y : Fin r → Nat) :
    Positive (shiftSegments v.segments a) y :=
  positive_shift _ _ _ (v.segments_positive _ (by intro i; have hh:=ha i; omega))

theorem shifted_normalization {r : Nat} (H B : Nat) (hH : 0<H) (v : Template r)
    (hv : v.Bounded B) (a : Fin r → Nat) (ha : Lower H a) (y : Fin r → Nat) :
    expand (normalizeSegments (shiftSegments v.segments a) 0) y=
      Agent8.normalize (v.word (fun i=>a i+y i)) 0 := by
  rw [←normalizeSegments_spec _ _ _ (symbolBound_shift _ _ _ (v.segments_bound B hv))
    (by decide) (shifted_positive H hH v a ha y),expand_shift,segments_expand]

theorem safeTest_spec {r : Nat} (H B : Nat) (hH : 0<H) (v : Template r)
    (hv : v.Bounded B) : v.safeTest H=true ↔ v.Safe H := by
  have hp := shifted_positive H hH v (fun _=>H) (fun _=>Nat.le_refl H)
  have he := shifted_normalization H B hH v hv (fun _=>H) (fun _=>Nat.le_refl H)
  rw [safeTest,safeWordTest_spec _ (fun y=>normalizeSegments_nonnegative _ _ y (hp y))]
  constructor
  · intro h x hx
    let y : Fin r → Nat:=fun i=>x i-H
    have hxy : (fun i=>H+y i)=x := by funext i; have hh:=hx i; dsimp [y]; omega
    have hh:=h y
    rw [he y,hxy] at hh
    exact hh
  · intro h y
    rw [he y]
    exact h _ (by intro i; change H≤H+y i; omega)

theorem uniformTest_spec {r : Nat} (H B : Nat) (hH : 0<H) (v w : Template r)
    (hv : v.Bounded B) (hw : w.Bounded B) (δ : Fin r → Int) :
    uniformTest H v w δ=true ↔ Uniform H v w δ := by
  have _ := hw
  have ha : Lower H (edgeBase H δ) := fun i=>by simp only [edgeBase]; omega
  have hb : Lower H (targetBase H δ) := fun i=>by simp only [targetBase]; omega
  have hp := shifted_positive H hH v (edgeBase H δ) ha
  have ht := shifted_positive H hH w (targetBase H δ) hb
  have he := shifted_normalization H B hH v hv (edgeBase H δ) ha
  rw [uniformTest,pairWordTest_spec _ _
    (fun y=>normalizeSegments_nonnegative _ _ y (hp y))
    (fun y=>positive_nonnegative _ _ (ht y))]
  constructor
  · intro h x hx
    let y : Fin r → Nat:=fun i=>x i-edgeBase H δ i
    have hxy : (fun i=>edgeBase H δ i+y i)=x := by
      funext i
      have hh:=hx i
      dsimp [y]
      omega
    have htr:=translated_base H δ y
    rw [hxy] at htr
    have hh:=h y
    rw [he y,expand_shift,segments_expand,hxy,←htr] at hh
    exact hh
  · intro h y
    rw [he y,expand_shift,segments_expand]
    have hh:=h (fun i=>edgeBase H δ i+y i)
      (by intro i; change edgeBase H δ i≤edgeBase H δ i+y i; omega)
    rw [translated_base] at hh
    exact hh

theorem uniform_actual {r : Nat} (H : Nat) (v w : Template r) (δ : Fin r → Int)
    (h : Uniform H v w δ) (x y : Fin r → Nat) (hx : Lower H x) (hy : Lower H y)
    (he : ∀ i,(y i:Int)=(x i:Int)+δ i) : Agent8.stepWord (v.word x)=w.word y := by
  have hh:=h x (guard_of_endpoints H δ x y hx hy he)
  rwa [translate_of_equation δ x y he] at hh

theorem normalized_word_length {r : Nat} (H B : Nat) (hH : 0<H)
    (v : Template r) (hv : v.Bounded B) (x : Fin r → Nat) (hx : Lower H x) :
    (Agent8.normalize (v.word x) 0).length=
      2*sumN x+v.fixedColumns+(scanSegments v.segments 0).2 := by
  have hp:=v.segments_positive x (fun i=>by have h:=hx i; omega)
  have hh:=normalizeSegments_expand_length v.segments 0 x (v.segments_bound B hv) (by decide) hp
  rw [←normalizeSegments_spec _ _ _ (v.segments_bound B hv) (by decide) hp,
    v.segments_expand x,v.word_length x] at hh
  exact hh

end Template
end PaperUniformTemplates
