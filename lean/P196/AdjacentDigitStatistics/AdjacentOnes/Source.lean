import P196.AdjacentDigitStatistics.AdjacentOnes.Ports

/-!
The bauto position graph stores the upper partner digit only when g=1.
This module restores the unused g=0 fields before lifting to TStep.  Thus
the public no-go applies to the source graph, including its digit quotient.
-/
namespace P196.PaperAdjacentOnes

def SourceStep (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) (o : Port) : Prop :=
  x ≤ 18 ∧ y ≤ 18 ∧ (x+bit c)/10=s.high ∧ y=nextCoeff g s x c ∧
    o.low=(x+s.low)/10 ∧ o.high=bit c ∧ (g=true → o.digit=(x+bit c)%10)

theorem sourceStep_of_step {g : Bool} {s o : Port} {x y : Nat} {c : Bool}
    (h : Step g s x c y o) : SourceStep g s x c y o := by
  obtain ⟨hx,hy,hq,he,ho⟩ := h
  subst o
  exact ⟨hx,hy,hq,he,rfl,rfl,fun _ => rfl⟩

structure SourcePrefix (p width : Nat) (g : Nat → Bool) where
  coefficient : Nat → Nat → Nat
  port : Nat → Nat → Port
  carry : Nat → Nat → Bool
  bounded : ∀ i, i < width → ∀ t, t ≤ p → coefficient i t ≤ 18
  closed : ∀ i, i < width → coefficient i p=coefficient i 0
  steps : ∀ i, i < width → ∀ t, t < p →
    SourceStep (g t) (port i t) (coefficient i t) (carry i t)
      (coefficient i (t+1)) (port (i+1) t)
  canonical : ∀ t, t < p → port 0 t=rootPort (g t)

def SourcePrefix.restorePort {p width : Nat} {g : Nat → Bool} (P : SourcePrefix p width g) :
    Nat → Nat → Port
  | 0,t => P.port 0 t
  | i+1,t => ⟨(P.port (i+1) t).low,(P.port (i+1) t).high,
      if g t then (P.port (i+1) t).digit else (P.coefficient i t+bit (P.carry i t))%10⟩

theorem SourcePrefix.restore_low {p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix p width g) (i t : Nat) : (P.restorePort i t).low=(P.port i t).low := by
  cases i <;> rfl

theorem SourcePrefix.restore_high {p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix p width g) (i t : Nat) : (P.restorePort i t).high=(P.port i t).high := by
  cases i <;> rfl

theorem SourcePrefix.restore_next {p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix p width g) (i t x : Nat) (c : Bool) :
    nextCoeff (g t) (P.restorePort i t) x c=nextCoeff (g t) (P.port i t) x c := by
  cases i <;> cases hg : g t <;> simp [restorePort,nextCoeff,hg]

/-- The unused partner digits can always be filled with the exact
previous upper digit.  Coefficients and every chosen carry are preserved. -/
def SourcePrefix.toPorts {p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix p width g) : PortPrefix p width g where
  coefficient := P.coefficient
  port := P.restorePort
  carry := P.carry
  bounded := P.bounded
  closed := P.closed
  steps := by
    intro i hi t ht
    obtain ⟨hx,hy,hq,he,hl,hh,hd⟩ := P.steps i hi t ht
    refine ⟨hx,hy,?_,?_,?_⟩
    · simpa only [P.restore_high] using hq
    · simpa only [P.restore_next] using he
    · unfold nextPort
      rw [P.restore_low]
      change (⟨(P.port (i+1) t).low,(P.port (i+1) t).high,
        if g t then (P.port (i+1) t).digit else (P.coefficient i t+bit (P.carry i t))%10⟩ : Port) = _
      rw [hl,hh]
      cases hg : g t
      · rfl
      · simp only [↓reduceIte,hd hg]
  canonical := P.canonical

theorem no_six_source_columns {k width : Nat} (P : SourcePrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 6 ≤ width) : False := no_six_port_columns P.toPorts hk hw

end P196.PaperAdjacentOnes
