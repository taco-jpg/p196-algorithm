import P196.N228PairedRowSupport.Basic
import P196.N228OddRowSupport.Paths

/-! Whole-path support for the shared two-row cells. Every projection retains
all original scalar values; no intermediate-word or carry projection is made. -/
namespace N228PairedRowSupport
open N228OddRowSupport
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def singletonLayers (cells : List Cell) : List (List Cell) :=
  cells.map (fun c => [c])

def maskedRows (allowed : Nat → Nat → Bool) : List Cell :=
  pairedRows.filter fun c => (List.range 16).all fun k => allowed k ((values c).getD k 0)

theorem mem_maskedRows (c : Cell) (allowed : Nat → Nat → Bool)
    (hc : c∈pairedRows)
    (hm : ∀ k, k<16 → allowed k ((values c).getD k 0)=true) :
    c∈maskedRows allowed := by
  apply List.mem_filter.mpr
  refine ⟨hc,?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  exact hm k (List.mem_range.mp hk)

/-- Position-aware masks for an actual cell sequence. -/
def Matches (allowed : Nat → Nat → Nat → Bool) : Nat → List Cell → Prop
  | _, [] => True
  | j, c::cs => (∀ k, k<16 → allowed j k ((values c).getD k 0)=true) ∧
      Matches allowed (j+1) cs

theorem path_restrict (cells : List Cell) (allowed : Nat → Nat → Nat → Bool)
    (first s t : Nat)
    (hp : RowPath leftState rightState (singletonLayers cells) s t)
    (hc : ∀ c∈cells,c∈pairedRows) (hm : Matches allowed first cells) :
    RowPath leftState rightState
      (chainLayers (fun j => maskedRows (allowed j)) first cells.length) s t := by
  induction cells generalizing first s with
  | nil => exact hp
  | cons c cs ih =>
    obtain ⟨r,hr,hs,ht⟩ := hp
    have he : r=c := by simpa using hr
    subst r
    refine ⟨c,mem_maskedRows c (allowed first) (hc c (by simp)) hm.1,hs,?_⟩
    exact ih (first+1) (rightState c) ht
      (fun r hr => hc r (by simp [hr])) hm.2

theorem split_selected (before after : List Cell) (c : Cell) (s t : Nat)
    (hp : RowPath leftState rightState
      (singletonLayers (before++c::after)) s t) :
    RowPath leftState rightState (singletonLayers before) s (leftState c) ∧
    RowPath leftState rightState (singletonLayers after) (rightState c) t := by
  induction before generalizing s with
  | nil =>
    obtain ⟨r,hr,hs,ht⟩ := hp
    have he : r=c := by simpa using hr
    subst r
    exact ⟨hs.symm,ht⟩
  | cons b bs ih =>
    obtain ⟨r,hr,hs,ht⟩ := hp
    have he : r=b := by simpa using hr
    subst r
    obtain ⟨hpre,hpost⟩ := ih (rightState b) ht
    exact ⟨⟨b,by simp,hs,hpre⟩,hpost⟩

/-- Any of the sixteen actual values survives the coupled complete path.
The same middle coefficient and all four normalization carries occur in
both the prefix and suffix path states. -/
theorem original_value_survives (before after : List Cell) (c : Cell)
    (allowed : Nat → Nat → Nat → Bool) (starts ends : List Nat) (s t : Nat)
    (k : Fin 16) (hs : s∈starts) (ht : t∈ends)
    (hp : RowPath leftState rightState
      (singletonLayers (before++c::after)) s t)
    (hc : ∀ r∈before++c::after,r∈pairedRows)
    (hm0 : Matches allowed 0 before)
    (hm1 : ∀ a, a<16 → allowed before.length a ((values c).getD a 0)=true)
    (hm2 : Matches allowed (before.length+1) after) :
    (values c).getD k.val 0 ∈
      (supportedRows leftState rightState
        (chainLayers (fun j => maskedRows (allowed j)) 0 before.length)
        (maskedRows (allowed before.length))
        (chainLayers (fun j => maskedRows (allowed j)) (before.length+1) after.length)
        starts ends).map (fun r => (values r).getD k.val 0) := by
  obtain ⟨hpre,hpost⟩ := split_selected before after c s t hp
  have hpre' := path_restrict before allowed 0 s (leftState c) hpre
    (fun r hr => hc r (by simp [hr])) hm0
  have hpost' := path_restrict after allowed (before.length+1) (rightState c) t hpost
    (fun r hr => hc r (by simp [hr])) hm2
  exact retain_supported_value leftState rightState _ _ _ starts ends c
    (fun r => (values r).getD k.val 0)
    (mem_maskedRows c (allowed before.length) (hc c (by simp)) hm1)
    s t hs ht hpre' hpost'

#print axioms path_restrict
#print axioms split_selected
#print axioms original_value_survives
end N228PairedRowSupport
