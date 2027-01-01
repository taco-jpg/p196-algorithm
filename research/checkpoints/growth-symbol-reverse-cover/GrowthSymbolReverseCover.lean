import GrowthSymbolTwelve
import ReverseCoverExistence
namespace Fusion196.GrowthSymbolReverseCover
open DecimalDigits FoldedDecimal OverflowCarryNormalization NormalizationBridge CarryHistory
open Fusion196.GrowthSymbolTwelve Fusion196.ReverseCoverExistence
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure SymbolState where
  m : Nat
  odd : Bool
  U : Nat → Int
  V : Nat → Int
  rc : Int

def width (s : SymbolState) : Nat := reconstructedWidth s.m s.odd
def raw (s : SymbolState) : Nat → Nat :=
  reconstruct s.m s.odd s.U s.V s.rc

def Valid (s : SymbolState) : Prop :=
  0<s.m ∧ Admissible (width s) (raw s)

def Safe (s : SymbolState) : Prop := ¬ BadWord (width s) (raw s)

/-- Only ordinary columns and the real odd center are compared.  Irrelevant
infinite function tails play no role in a finite quotient word. -/
def Matches (s : SymbolState) (q : Nat→Nat) (L : Nat) : Prop :=
  L = 2*s.m+(if s.odd then 1 else 0) ∧
  (∀ i, i<s.m → s.U i=u q L i ∧ s.V i=v q L i) ∧
  (s.odd=true → s.rc=u q L s.m)

theorem reconstruct_congr (m : Nat) (odd : Bool)
    (U V U' V' : Nat→Int) (rc rc' : Int) (hm : 0<m)
    (h : ∀ j, j<m → U j=U' j ∧ V j=V' j)
    (hc : odd=true → rc=rc') :
    ∀ i, i<reconstructedWidth m odd →
      reconstruct m odd U V rc i=reconstruct m odd U' V' rc' i := by
  intro i hi
  let j:=min i (2*m+(if odd then 1 else 0)-i)
  change (if j=0 then (U 0).toNat else if j<m then (U j+V (j-1)).toNat
    else (if odd then rc+V (m-1) else 2*V (m-1)).toNat) =
    (if j=0 then (U' 0).toNat else if j<m then (U' j+V' (j-1)).toNat
    else (if odd then rc'+V' (m-1) else 2*V' (m-1)).toNat)
  by_cases h0:j=0
  · simp only [if_pos h0]
    rw [(h 0 hm).1]
  · by_cases hj:j<m
    · simp only [if_neg h0,if_pos hj]
      rw [(h j hj).1,(h (j-1) (by omega)).2]
    · simp only [if_neg h0,if_neg hj]
      rw [(h (m-1) (by omega)).2]
      by_cases ho:odd=true
      · rw [hc ho]
      · cases odd <;> simp_all

/-- Extracted symbols reproduce the genuine next row, with the actual
head/center and exact full decimal width. -/
theorem matching_growth (s : SymbolState) (q : Nat→Nat) (L : Nat)
    (hm:0<s.m) (ha:Admissible L q) (hg:carry q L=1)
    (h:Matches s q L) :
    width s=L+1 ∧ ∀ i, i<width s → raw s i=nextColumns q L i := by
  have hw:width s=L+1:=by unfold width reconstructedWidth;rw [h.1];omega
  refine ⟨hw,?_⟩
  intro i hi
  cases ho:s.odd
  · have hl:L=2*s.m:=by simpa [ho] using h.1
    have hc:=reconstruct_congr s.m false s.U s.V (u q L) (v q L) s.rc 0 hm h.2.1 (by intro hh; cases hh) i (by simpa [width,ho] using hi)
    unfold raw
    rw [ho,hc,hl]
    have ha':Admissible (2*s.m) q:=hl ▸ ha
    have hg':carry q (2*s.m)=1:=hl ▸ hg
    apply reconstruct_growth_even q s.m hm ha' hg' i
    simpa [width,reconstructedWidth,ho] using hi
  · have hl:L=2*s.m+1:=by simpa [ho] using h.1
    have hc:=reconstruct_congr s.m true s.U s.V (u q L) (v q L) s.rc (u q L s.m) hm h.2.1
      (fun _=>h.2.2 ho) i (by simpa [width,ho] using hi)
    unfold raw
    rw [ho,hc,hl]
    have ha':Admissible (2*s.m+1) q:=hl ▸ ha
    have hg':carry q (2*s.m+1)=1:=hl ▸ hg
    apply reconstruct_growth_odd q s.m hm ha' hg' i
    simpa [width,reconstructedWidth,ho] using hi

/-- Authentic variable growth return: begin at the reconstructed row, do
r actual flats, then one actual growth.  The target is extracted from
that genuine growth source; no carry alias or earlier numeral is guessed. -/
def Return (s : SymbolState) (r : Nat) (t : SymbolState) : Prop :=
  r≤4 ∧
  (∀ j, j<r → carry (iterPairs (raw s) (width s) j).2 (iterPairs (raw s) (width s) j).1=0) ∧
  (iterPairs (raw s) (width s) r).1=width s ∧
  carry (iterPairs (raw s) (width s) r).2 (iterPairs (raw s) (width s) r).1=1 ∧
  Matches t (iterPairs (raw s) (width s) r).2 (iterPairs (raw s) (width s) r).1 ∧
  ∀ j, j≤r → ¬ BadWord (iterPairs (raw s) (width s) j).1 (iterPairs (raw s) (width s) j).2

theorem return_sound (s t : SymbolState) (r : Nat)
    (hs : Valid s) (ht : Valid t) (h : Return s r t) :
    width t=width s+1 ∧
      (iterPairs (raw s) (width s) (r+1)).1=width t ∧
      ∀ i, i<width t → (iterPairs (raw s) (width s) (r+1)).2 i=raw t i := by
  let p:=iterPairs (raw s) (width s) r
  have ha:Admissible p.1 p.2:=iterPairs_admissible (raw s) (width s) r hs.2
  have hw:p.1=width s:=h.2.2.1
  have hg:carry p.2 p.1=1:=h.2.2.2.1
  obtain ⟨hl,he⟩:=matching_growth t p.2 p.1 ht.1 ha hg h.2.2.2.2.1
  refine ⟨by omega,?_,?_⟩
  · change nextWidth p.2 p.1=width t
    simp [nextWidth,hg,hl]
  · intro i hi
    change nextColumns p.2 p.1 i=raw t i
    exact (he i hi).symm

/-- An actual unbounded quotient language with genuine reverse coverage
above a fixed width yields a single finite actual decimal Lychrel seed.
The reconstructed raw rows are used as seeds, so no preimage of the fake
old carry aliases is required. -/
theorem quotient_reverse_cover_existence
    (S : SymbolState→Prop) (B : Nat)
    (hv : ∀ s, S s → Valid s)
    (hs : ∀ s, S s → Safe s)
    (hc : ∀ t, S t → B<width t → ∃ s r, S s ∧ Return s r t)
    (hu : ∀ D, ∃ s, S s ∧ D≤width s) :
    ∃ n, n≤2*10^B ∧ Lychrel196.IsLychrel n := by
  let P : Nat→(Nat→Nat)→Prop := fun L q => ∃ s, S s ∧ L=width s ∧ q=raw s
  apply reverse_cover_existence P B
  · rintro L q ⟨s,hS,rfl,rfl⟩
    exact (hv s hS).2
  · rintro L q ⟨s,hS,rfl,rfl⟩
    exact hs s hS
  · rintro L q ⟨t,hT,rfl,rfl⟩ hB
    obtain ⟨s,r,hS,hR⟩:=hc t hT hB
    obtain ⟨hl,hw,he⟩:=return_sound s t r (hv s hS) (hv t hT) hR
    refine ⟨width s,raw s,r+1,by omega,⟨s,hS,rfl,rfl⟩,by omega,hw,he,?_⟩
    intro j hj
    by_cases hjr:j≤r
    · exact hR.2.2.2.2.2 j hjr
    · have hj':j=r+1:=by omega
      subst j
      intro hb
      apply hs t hT
      rw [hw] at hb
      rcases hb with hlow | hexc
      · exact Or.inl (fun i hi=>by rw [←he i hi];exact hlow i hi)
      · refine Or.inr ⟨?_,?_⟩
        · have h0:(0:Nat)<width t:=(hv t hT).2.1
          rw [←he 0 h0]
          exact hexc.1
        · intro i hi
          rw [←he i hi]
          exact hexc.2 i hi
  · intro D
    obtain ⟨s,hS,hD⟩:=hu D
    exact ⟨width s,raw s,hD,⟨s,hS,rfl,rfl⟩⟩

#print axioms reconstruct_congr
#print axioms matching_growth
#print axioms return_sound
#print axioms quotient_reverse_cover_existence
end Fusion196.GrowthSymbolReverseCover
