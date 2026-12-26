import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Words
import P196.DigitCarry.Centres.ThreeRun.Count

/-! Exact maximal constant-run counts. The estimates count all discarded
positions and merge adjacent equal pieces automatically. -/

namespace PaperPeriodTwoBound

open Agent109 PaperIsolatedInterfaces PaperThreeRun

theorem runs_le_length (W : Word) : runCount W≤W.length := by
  induction W with
  | nil => exact Nat.le_refl _
  | cons a W ih => rw [runCount_cons]; split <;> simp only [List.length_cons] <;> omega

theorem runs_append_le (A B : Word) : runCount (A++B)≤runCount A+runCount B := by
  induction A with
  | nil => simp [runCount]
  | cons a A ih =>
      cases A with
      | nil => rw [List.cons_append,List.nil_append,runCount_cons]; simp only [runCount]; split <;> omega
      | cons b A =>
          simp only [List.cons_append,runCount] at ih ⊢
          split <;> omega

theorem runs_append_right (A B : Word) : runCount B≤runCount (A++B) := by
  induction A with
  | nil => simp
  | cons a A ih => rw [List.cons_append,runCount_cons]; split <;> omega

theorem runs_append_left (A B : Word) : runCount A≤runCount (A++B) := by
  have h:=runs_append_right B.reverse A.reverse
  rw [runCount_reverse,←List.reverse_append,runCount_reverse] at h
  exact h

theorem runs_middle (A B C : Word) : runCount B≤runCount (A++B++C) :=
  Nat.le_trans (runs_append_right A B) (runs_append_left (A++B) C)

theorem constant_list (W : Word) (s : Nat) (h : ∀ i,(hi : i<W.length) → W[i]=s) :
    W=List.replicate W.length s := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_replicate]
    exact h i hi

theorem constant_runs (W : Word) (s : Nat) (h : ∀ i,(hi : i<W.length) → W[i]=s) :
    runCount W≤1 := by
  rw [constant_list W s h,runCount_replicate]
  split <;> omega

theorem take_drop_decomposition (W : Word) (a b : Nat) :
    W=W.take a++(W.drop a).take b++(W.drop a).drop b := by
  rw [List.append_assoc,List.take_append_drop,List.take_append_drop]

theorem core_runs (W : Word) (p : Nat)
    (hc : ConstantOn (extend W) (p:Int) ((W.length:Int)-p)) : runCount W≤2*p+1 := by
  by_cases hs : W.length≤2*p
  · exact Nat.le_trans (runs_le_length W) (by omega)
  obtain ⟨s,hsame⟩:=hc
  let V:=(W.drop p).take (W.length-2*p)
  have hv : runCount V≤1 := by
    apply constant_runs V s
    intro i hi
    have hi' : i<W.length-2*p := by
      have hl : V.length=min (W.length-2*p) (W.length-p) := by simp [V]
      omega
    have hp : p+i<W.length := by omega
    have he:=hsame ((p+i:Nat):Int) (by omega) (by omega)
    rw [extend_nat,List.getElem?_eq_getElem hp,Option.getD_some] at he
    simpa only [V,List.getElem_take,List.getElem_drop] using he
  have h0:=runs_append_le (W.take p) V
  have h1:=runs_append_le (W.take p++V) ((W.drop p).drop (W.length-2*p))
  have h2:=runs_le_length (W.take p)
  have h3:=runs_le_length ((W.drop p).drop (W.length-2*p))
  have he:=take_drop_decomposition W p (W.length-2*p)
  change W=W.take p++V++(W.drop p).drop (W.length-2*p) at he
  rw [←he] at h1
  simp only [List.length_take,List.length_drop] at h2 h3
  omega

theorem extend_take (W : Word) (n i : Nat) (hi : i<n) :
    extend (W.take n) (i:Int)=extend W (i:Int) := by
  simp only [extend_nat,List.getElem?_take,hi,if_true]

theorem extend_drop (W : Word) (n i : Nat) :
    extend (W.drop n) (i:Int)=extend W ((n+i:Nat):Int) := by
  simp only [extend_nat,List.getElem?_drop]

theorem alternating_runs (W : Word)
    (h : ∀ i,(hi : i+1<W.length) → W[i]≠W[i+1]) : runCount W=W.length := by
  induction W with
  | nil => rfl
  | cons a W ih =>
      cases W with
      | nil => rfl
      | cons b W =>
          have hab : a≠b := h 0 (by simp)
          have ht : ∀ i,(hi : i+1<(b::W).length) → (b::W)[i]≠(b::W)[i+1] := by
            intro i hi
            simpa only [List.getElem_cons_succ,Nat.add_assoc] using h (i+1) (by simpa using Nat.succ_lt_succ hi)
          rw [runCount,if_neg hab,ih ht]
          simp

theorem alternating_subword_bound (A W B : Word) (K : Nat)
    (h : ∀ i,(hi : i+1<W.length) → W[i]≠W[i+1])
    (hk : runCount (A++W++B)≤K) : W.length≤K := by
  rw [←alternating_runs W h]
  exact Nat.le_trans (runs_middle A W B) hk

end PaperPeriodTwoBound
