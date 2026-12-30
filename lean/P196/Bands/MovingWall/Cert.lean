import P196.Bands.MovingWall.Step
import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Certificate

/-!
# Certificates for moving-wall two-band templates

A state is `(B, U, J, V, C)` representing `mwtm B U J V C a k` for all sufficiently large
band counts `(a, k)`.  An edge records `(B, U, J, V, C) → (B2, U2, J2, V2, C2)` together with
the four nonnegative block-trim counts `(pB, pJL, pJR, pC)`.

One checked edge maps `(a, k)` to `(a + pB + pJL - 2, k + pJR + pC - 2)` for all `a ≥ 2, k ≥ 2`
and guarantees `¬ IsPal b`.  A closed cycle with `sumA es ≥ 2 * es.length` (`α ≥ 0`) and
`sumK es ≥ 2 * es.length` (`β ≥ 0`) certifies `Lychrel b (val b (mwtm B U J V C a k))` for every
`a ≥ minA es` and `k ≥ minK es`.
-/

namespace MovingWall

open Agent120.Neutral LatticeBand

/-- One transition of moving-wall interface states. -/
structure MWEdge where
  B : List Nat
  U : List Nat
  J : List Nat
  V : List Nat
  C : List Nat
  B2 : List Nat
  U2 : List Nat
  J2 : List Nat
  V2 : List Nat
  C2 : List Nat
  pB : Nat
  pJL : Nat
  pJR : Nat
  pC : Nat
  deriving DecidableEq, Repr

/-- Executable check of one moving-wall edge. -/
def mwedgeOK (b : Nat) (E : MWEdge) : Bool :=
  decide (2 ≤ b) &&
    E.B.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.U.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.J.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.V.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.C.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    decide (E.B ≠ []) && decide (E.B.head? ≠ some 0) &&
    decide (E.U ≠ []) && decide (E.V ≠ []) &&
    decide ((mwLext b E.B E.U ++ mwYU b E.B E.U).take ((mwRext b E.B E.U E.J E.V E.C).length + E.U.length) ≠
      (mwRext b E.B E.U E.J E.V E.C).reverse ++ (mwYUb b E.B E.U E.J E.V E.C).reverse) &&
    decide (mwNextU b E.B E.U E.J E.V E.C = E.U2) &&
    decide (mwNextV b E.B E.U E.J E.V E.C = E.V2) &&
    decide (mwNextB b E.B E.U E.J E.V E.C = E.B2 ++ rp E.U2 E.pB) &&
    decide (mwNextJ b E.B E.U E.J E.V E.C = rp E.U2 E.pJL ++ (E.J2 ++ rp E.V2 E.pJR)) &&
    decide (mwNextC b E.B E.U E.J E.V E.C = rp E.V2 E.pC ++ (E.C2 ++ rp E.V2.reverse E.pC))

theorem mwedgeOK_sound {b : Nat} {E : MWEdge} (h : mwedgeOK b E = true) :
    MWHyp b E.B E.U E.J E.V E.C ∧
      (mwLext b E.B E.U ++ mwYU b E.B E.U).take ((mwRext b E.B E.U E.J E.V E.C).length + E.U.length) ≠
        (mwRext b E.B E.U E.J E.V E.C).reverse ++ (mwYUb b E.B E.U E.J E.V E.C).reverse ∧
      mwNextU b E.B E.U E.J E.V E.C = E.U2 ∧
      mwNextV b E.B E.U E.J E.V E.C = E.V2 ∧
      mwNextB b E.B E.U E.J E.V E.C = E.B2 ++ rp E.U2 E.pB ∧
      mwNextJ b E.B E.U E.J E.V E.C = rp E.U2 E.pJL ++ (E.J2 ++ rp E.V2 E.pJR) ∧
      mwNextC b E.B E.U E.J E.V E.C = rp E.V2 E.pC ++ (E.C2 ++ rp E.V2.reverse E.pC) := by
  simp only [mwedgeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hB⟩, hU⟩, hJ⟩, hV⟩, hC⟩, hneB⟩, hextB⟩, hneU⟩, hneV⟩, hnp⟩, hU2⟩, hV2⟩, hB2⟩, hJ2⟩, hC2⟩ := h
  exact ⟨⟨hb, hB, hU, hJ, hV, hC, hneB, hextB, hneU, hneV⟩, hnp, hU2, hV2, hB2, hJ2, hC2⟩

/-- One checked edge: exact step and palindrome freedom for all `a ≥ 2`, `k ≥ 2`. -/
theorem mwedge_step {b : Nat} {E : MWEdge} (h : mwedgeOK b E = true) (a k : Nat)
    (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ¬ IsPal b (val b (mwtm E.B E.U E.J E.V E.C a k)) ∧
      step b (val b (mwtm E.B E.U E.J E.V E.C a k)) =
        val b (mwtm E.B2 E.U2 E.J2 E.V2 E.C2 (a + E.pB + E.pJL - 2) (k + E.pJR + E.pC - 2)) := by
  obtain ⟨hyp, hnp, hU2, hV2, hB2, hJ2, hC2⟩ := mwedgeOK_sound h
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  refine ⟨not_isPal_mwtm hyp a' k' hnp, ?_⟩
  rw [step_mwtm hyp a' k', hU2, hV2, hB2, hJ2, hC2, mwtm_trim]
  have e1 : a' + E.pB + E.pJL = a' + 2 + E.pB + E.pJL - 2 := by omega
  have e2 : k' + E.pJR + E.pC = k' + 2 + E.pJR + E.pC - 2 := by omega
  rw [e1, e2]

/-- Chained edges starting at `(B, U, J, V, C)`. -/
def mwchainOK (b : Nat) : List MWEdge → List Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | [], _, _, _, _, _ => true
  | e :: es, B, U, J, V, C =>
      decide (e.B = B) && decide (e.U = U) && decide (e.J = J) && decide (e.V = V) && decide (e.C = C) &&
        mwedgeOK b e && mwchainOK b es e.B2 e.U2 e.J2 e.V2 e.C2

def endB : List MWEdge → List Nat → List Nat
  | [], B => B
  | e :: es, _ => endB es e.B2

def endU : List MWEdge → List Nat → List Nat
  | [], U => U
  | e :: es, _ => endU es e.U2

def endJ : List MWEdge → List Nat → List Nat
  | [], J => J
  | e :: es, _ => endJ es e.J2

def endV : List MWEdge → List Nat → List Nat
  | [], V => V
  | e :: es, _ => endV es e.V2

def endC : List MWEdge → List Nat → List Nat
  | [], C => C
  | e :: es, _ => endC es e.C2

/-- Total outer-band trim count `∑ (pB + pJL)` along a chain. -/
def sumA : List MWEdge → Nat
  | [] => 0
  | e :: es => e.pB + e.pJL + sumA es

/-- Total inner-band trim count `∑ (pJR + pC)` along a chain. -/
def sumK : List MWEdge → Nat
  | [] => 0
  | e :: es => e.pJR + e.pC + sumK es

/-- Outer-band count after running a chain. -/
def aEnd : List MWEdge → Nat → Nat
  | [], a => a
  | e :: es, a => aEnd es (a + e.pB + e.pJL - 2)

/-- Inner-band count after running a chain. -/
def kEnd : List MWEdge → Nat → Nat
  | [], k => k
  | e :: es, k => kEnd es (k + e.pJR + e.pC - 2)

/-- Smallest starting outer-band count for which every edge has `a ≥ 2`. -/
def minA : List MWEdge → Nat
  | [] => 0
  | e :: es => max 2 (minA es + 2 - (e.pB + e.pJL))

/-- Smallest starting inner-band count for which every edge has `k ≥ 2`. -/
def minK : List MWEdge → Nat
  | [] => 0
  | e :: es => max 2 (minK es + 2 - (e.pJR + e.pC))

theorem aEnd_spec : ∀ (es : List MWEdge) (a : Nat), minA es ≤ a →
    aEnd es a + 2 * es.length = a + sumA es
  | [], a, _ => by simp [aEnd, sumA]
  | e :: es, a, ha => by
      simp only [minA] at ha
      have h1 : 2 ≤ a := by omega
      have h2 : minA es ≤ a + e.pB + e.pJL - 2 := by omega
      have ih := aEnd_spec es _ h2
      simp only [aEnd, sumA, List.length_cons]
      omega

theorem kEnd_spec : ∀ (es : List MWEdge) (k : Nat), minK es ≤ k →
    kEnd es k + 2 * es.length = k + sumK es
  | [], k, _ => by simp [kEnd, sumK]
  | e :: es, k, hk => by
      simp only [minK] at hk
      have h1 : 2 ≤ k := by omega
      have h2 : minK es ≤ k + e.pJR + e.pC - 2 := by omega
      have ih := kEnd_spec es _ h2
      simp only [kEnd, sumK, List.length_cons]
      omega

/-- Running a checked chain: palindrome freedom at every step and exact final template. -/
theorem mwchain_run (b : Nat) :
    ∀ (es : List MWEdge) (B U J V C : List Nat) (a k : Nat),
      mwchainOK b es B U J V C = true → minA es ≤ a → minK es ≤ k →
      (∀ t, t < es.length → ¬ IsPal b (orbit b (val b (mwtm B U J V C a k)) t)) ∧
      orbit b (val b (mwtm B U J V C a k)) es.length =
        val b (mwtm (endB es B) (endU es U) (endJ es J) (endV es V) (endC es C) (aEnd es a) (kEnd es k))
  | [], B, U, J, V, C, a, k, _, _, _ => by
      refine ⟨fun t ht => by simp at ht, ?_⟩
      simp [orbit, endB, endU, endJ, endV, endC, aEnd, kEnd]
  | e :: es, B, U, J, V, C, a, k, hc, ha, hk => by
      simp only [mwchainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨hB, hU⟩, hJ⟩, hV⟩, hC⟩, he⟩, hes⟩ := hc
      subst hB; subst hU; subst hJ; subst hV; subst hC
      simp only [minA] at ha
      simp only [minK] at hk
      have ha1 : 2 ≤ a := by omega
      have hk1 : 2 ≤ k := by omega
      have ha2 : minA es ≤ a + e.pB + e.pJL - 2 := by omega
      have hk2 : minK es ≤ k + e.pJR + e.pC - 2 := by omega
      obtain ⟨hnp, hstep⟩ := mwedge_step he a k ha1 hk1
      obtain ⟨ihp, ihe⟩ := mwchain_run b es e.B2 e.U2 e.J2 e.V2 e.C2 _ _ hes ha2 hk2
      refine ⟨?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simpa [orbit] using hnp
        | succ t =>
            have ht' : t < es.length := by simpa using ht
            have := ihp t ht'
            rwa [show t + 1 = 1 + t by omega, orbit_add,
              show orbit b (val b (mwtm e.B e.U e.J e.V e.C a k)) 1 =
                step b (val b (mwtm e.B e.U e.J e.V e.C a k)) from rfl, hstep]
      · have hlen : (e :: es).length = 1 + es.length := by simp; omega
        rw [hlen, orbit_add,
          show orbit b (val b (mwtm e.B e.U e.J e.V e.C a k)) 1 =
            step b (val b (mwtm e.B e.U e.J e.V e.C a k)) from rfl, hstep, ihe]
        simp only [endB, endU, endJ, endV, endC, aEnd, kEnd]

/-- Executable check of a moving-wall cycle certificate based at `(B, U, J, V, C)`. -/
def mwcycleOK (b : Nat) (es : List MWEdge) (B U J V C : List Nat) : Bool :=
  decide (es ≠ []) && mwchainOK b es B U J V C &&
    decide (endB es B = B) && decide (endU es U = U) &&
    decide (endJ es J = J) && decide (endV es V = V) && decide (endC es C = C) &&
    decide (2 * es.length ≤ sumA es) && decide (2 * es.length ≤ sumK es)

/-- Main soundness theorem: any checked moving-wall cycle certifies every template value with
`a ≥ minA es` and `k ≥ minK es` as a base-`b` Lychrel number. -/
theorem lychrel_of_mwcycle (b : Nat) (es : List MWEdge) (B U J V C : List Nat)
    (hcert : mwcycleOK b es B U J V C = true) (a k : Nat) (ha : minA es ≤ a) (hk : minK es ≤ k) :
    Lychrel b (val b (mwtm B U J V C a k)) := by
  simp only [mwcycleOK, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne, hch⟩, hB⟩, hU⟩, hJ⟩, hV⟩, hC⟩, hgainA⟩, hgainK⟩ := hcert
  have hlen : 0 < es.length := List.length_pos_iff.mpr hne
  have rounds : ∀ n : Nat, ∃ A K, a ≤ A ∧ k ≤ K ∧
      orbit b (val b (mwtm B U J V C a k)) (n * es.length) = val b (mwtm B U J V C A K) := by
    intro n
    induction n with
    | zero => exact ⟨a, k, Nat.le_refl a, Nat.le_refl k, by simp [orbit]⟩
    | succ n ih =>
        obtain ⟨A, K, hA, hK, hEq⟩ := ih
        have hAm : minA es ≤ A := by omega
        have hKm : minK es ≤ K := by omega
        obtain ⟨_, hrun⟩ := mwchain_run b es B U J V C A K hch hAm hKm
        have hspA := aEnd_spec es A hAm
        have hspK := kEnd_spec es K hKm
        refine ⟨aEnd es A, kEnd es K, by omega, by omega, ?_⟩
        rw [Nat.succ_mul, orbit_add, hEq, hrun, hB, hU, hJ, hV, hC]
  intro t
  have hdiv := Nat.div_add_mod t es.length
  obtain ⟨A, K, hA, hK, hEq⟩ := rounds (t / es.length)
  have hr : t % es.length < es.length := Nat.mod_lt _ hlen
  obtain ⟨hnp, _⟩ := mwchain_run b es B U J V C A K hch (by omega) (by omega)
  have := hnp (t % es.length) hr
  rw [← hdiv, Nat.mul_comm, orbit_add, hEq]
  exact this

end MovingWall

#print axioms MovingWall.mwedge_step
#print axioms MovingWall.mwchain_run
#print axioms MovingWall.lychrel_of_mwcycle
