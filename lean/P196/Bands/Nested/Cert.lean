import P196.Bands.Nested.Step
import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Certificate

/-!
# Soundness of two-level hierarchical (`NestedBand`) cycle certificates

An `NEdge` re-associates the raw output of `step_tm2_raw` with optional rotations `(kW, kV)` and
block counts `(p1..p4, s1..s4)` into the next state `(B2, W2, J2, V2, C2)` while shifting the
outer band count by `q ↦ q - qSub + qAdd` and the inner band count by `r ↦ r - rSub + rAdd`.

A closed cycle `es : List NEdge` with `ncycleOK b es = true` (checked once by `decide +kernel`)
has non-shrinking total drifts (`sumAddQ ≥ sumSubQ` and `sumAddR ≥ sumSubR`) and non-palindromic
edges, hence proves `Lychrel b (val b (tm2 B0 W0 J0 V0 C0 q r))` for every `q ≥ needQ es` and
every `r ≥ needR es`.
-/

namespace NestedBand

open Agent120.Neutral LatticeBand

/-- Rotation split of a block `W` at offset `k`. For `k = 0` no rotation occurs (`cost = 0`). -/
def rotU (W : List Nat) (k : Nat) : List Nat := if k = 0 then [] else W.take k
def rotV (W : List Nat) (k : Nat) : List Nat := if k = 0 then [] else W.drop k
def rotW (W : List Nat) (k : Nat) : List Nat := if k = 0 then W else W.drop k ++ W.take k
def rotCost (k : Nat) : Nat := if k = 0 then 0 else 1

theorem rp_rot (W : List Nat) (k n : Nat) :
    rp W (n + rotCost k) = rotU W k ++ rp (rotW W k) n ++ rotV W k := by
  by_cases hk : k = 0
  · subst hk; simp [rotU, rotV, rotW, rotCost]
  · simp only [rotU, rotV, rotW, rotCost, hk, if_false]
    have hW : W.take k ++ W.drop k = W := List.take_append_drop k W
    have hsp := rp_rot_split (W.take k) (W.drop k) n
    rwa [hW] at hsp

theorem rp_rev_rot (W : List Nat) (k n : Nat) :
    rp W.reverse (n + rotCost k) =
      (rotV W k).reverse ++ rp (rotW W k).reverse n ++ (rotU W k).reverse := by
  have h := congrArg List.reverse (rp_rot W k n)
  rw [reverse_rp] at h
  simp only [List.reverse_append, reverse_rp, List.append_assoc] at h
  simpa [List.append_assoc] using h

/-- One checked transition in the two-level hierarchical format. -/
structure NEdge where
  B : List Nat
  W : List Nat
  J : List Nat
  V : List Nat
  C : List Nat
  kW : Nat
  kV : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  B2 : List Nat
  W2 : List Nat
  J2 : List Nat
  V2 : List Nat
  C2 : List Nat
  deriving DecidableEq, Repr

def qSub (e : NEdge) : Nat := 2 + rotCost e.kW + e.p1 + e.p3
def qAdd (e : NEdge) : Nat := e.p2 + e.p4
def rSub (e : NEdge) : Nat := 2 + rotCost e.kV + e.s1 + e.s3
def rAdd (e : NEdge) : Nat := e.s2 + e.s4

/-- Executable check of one two-level edge. -/
def nedgeOK (b : Nat) (e : NEdge) : Bool :=
  let mx := 2 * (b - 1)
  let Br := Braw b e.B e.W
  let Wr := Wraw b e.B e.W
  let Jr := Jraw b e.B e.W e.J e.V
  let Vr := Vraw b e.B e.W e.V
  let Cr := Craw b e.B e.W e.V e.C
  let uW := rotU Wr e.kW
  let vW := rotV Wr e.kW
  let uV := rotU Vr e.kV
  let vV := rotV Vr e.kV
  decide (2 ≤ b) &&
    e.B.all (fun v => decide (v ≤ mx)) &&
    e.W.all (fun v => decide (v ≤ mx)) &&
    e.J.all (fun v => decide (v ≤ mx)) &&
    e.V.all (fun v => decide (v ≤ mx)) &&
    e.C.all (fun v => decide (v ≤ mx)) &&
    decide (e.B ≠ []) && decide (e.B.head? ≠ some 0) &&
    decide (e.W ≠ []) && decide (e.V ≠ []) &&
    decide ((norm b e.W 1).2 = (norm b e.W 0).2) &&
    decide ((norm b e.W.reverse 1).2 = (norm b e.W.reverse 0).2) &&
    decide ((norm b e.V 1).2 = (norm b e.V 0).2) &&
    decide ((norm b e.V.reverse 1).2 = (norm b e.V.reverse 0).2) &&
    decide ((LB b e.B e.W).take (RB b e.B e.W).length ≠ (RB b e.B e.W).reverse) &&
    decide (rotW Wr e.kW = e.W2) &&
    decide (rotW Vr e.kV = e.V2) &&
    decide (Br ++ uW ++ rp e.W2 e.p1 = e.B2 ++ rp e.W2 e.p2) &&
    decide (rp e.W2 e.p3 ++ vW ++ Jr ++ uV ++ rp e.V2 e.s1 =
      rp e.W2 e.p4 ++ e.J2 ++ rp e.V2 e.s2) &&
    decide (rp e.V2 e.s3 ++ vV ++ Cr ++ vV.reverse ++ rp e.V2.reverse e.s3 =
      rp e.V2 e.s4 ++ e.C2 ++ rp e.V2.reverse e.s4)

/-- Re-association identity for `tm2` under rotation splits and block counts. -/
theorem reassoc_tm2 (Br Wr Jr Vr Cr B2 W2 J2 V2 C2 : List Nat)
    (kW kV p1 p2 p3 p4 s1 s2 s3 s4 q0 r0 : Nat)
    (hW : rotW Wr kW = W2) (hV : rotW Vr kV = V2)
    (hB : Br ++ rotU Wr kW ++ rp W2 p1 = B2 ++ rp W2 p2)
    (hJ : rp W2 p3 ++ rotV Wr kW ++ Jr ++ rotU Vr kV ++ rp V2 s1 =
      rp W2 p4 ++ J2 ++ rp V2 s2)
    (hC : rp V2 s3 ++ rotV Vr kV ++ Cr ++ (rotV Vr kV).reverse ++ rp V2.reverse s3 =
      rp V2 s4 ++ C2 ++ rp V2.reverse s4) :
    tm2 Br Wr Jr Vr Cr (rotCost kW + p1 + p3 + q0) (rotCost kV + s1 + s3 + r0) =
      tm2 B2 W2 J2 V2 C2 (p2 + p4 + q0) (s2 + s4 + r0) := by
  have hBr : rp W2.reverse p1 ++ (rotU Wr kW).reverse ++ Br.reverse =
      rp W2.reverse p2 ++ B2.reverse := by
    have := congrArg List.reverse hB
    simp only [List.reverse_append, reverse_rp, List.append_assoc] at this
    simpa [List.append_assoc] using this
  have hJr : rp V2.reverse s1 ++ (rotU Vr kV).reverse ++ Jr.reverse ++
      (rotV Wr kW).reverse ++ rp W2.reverse p3 =
      rp V2.reverse s2 ++ J2.reverse ++ rp W2.reverse p4 := by
    have := congrArg List.reverse hJ
    simp only [List.reverse_append, reverse_rp, List.append_assoc] at this
    simpa [List.append_assoc] using this
  have hrW : rp Wr (rotCost kW + p1 + p3 + q0) =
      rotU Wr kW ++ rp W2 p1 ++ rp W2 q0 ++ rp W2 p3 ++ rotV Wr kW := by
    rw [show rotCost kW + p1 + p3 + q0 = (p1 + q0 + p3) + rotCost kW by omega,
        rp_rot Wr kW, hW, rp_add, rp_add]
    simp [List.append_assoc]
  have hrWr : rp Wr.reverse (rotCost kW + p1 + p3 + q0) =
      (rotV Wr kW).reverse ++ rp W2.reverse p3 ++ rp W2.reverse q0 ++
        rp W2.reverse p1 ++ (rotU Wr kW).reverse := by
    rw [show rotCost kW + p1 + p3 + q0 = (p3 + q0 + p1) + rotCost kW by omega,
        rp_rev_rot Wr kW, hW, rp_add, rp_add]
    simp [List.append_assoc]
  have hrV : rp Vr (rotCost kV + s1 + s3 + r0) =
      rotU Vr kV ++ rp V2 s1 ++ rp V2 r0 ++ rp V2 s3 ++ rotV Vr kV := by
    rw [show rotCost kV + s1 + s3 + r0 = (s1 + r0 + s3) + rotCost kV by omega,
        rp_rot Vr kV, hV, rp_add, rp_add]
    simp [List.append_assoc]
  have hrVr : rp Vr.reverse (rotCost kV + s1 + s3 + r0) =
      (rotV Vr kV).reverse ++ rp V2.reverse s3 ++ rp V2.reverse r0 ++
        rp V2.reverse s1 ++ (rotU Vr kV).reverse := by
    rw [show rotCost kV + s1 + s3 + r0 = (s3 + r0 + s1) + rotCost kV by omega,
        rp_rev_rot Vr kV, hV, rp_add, rp_add]
    simp [List.append_assoc]
  have hW2 : rp W2 (p2 + p4 + q0) = rp W2 p2 ++ rp W2 q0 ++ rp W2 p4 := by
    rw [show p2 + p4 + q0 = p2 + q0 + p4 by omega, rp_add, rp_add]
  have hW2r : rp W2.reverse (p2 + p4 + q0) =
      rp W2.reverse p4 ++ rp W2.reverse q0 ++ rp W2.reverse p2 := by
    rw [show p2 + p4 + q0 = p4 + q0 + p2 by omega, rp_add, rp_add]
  have hV2 : rp V2 (s2 + s4 + r0) = rp V2 s2 ++ rp V2 r0 ++ rp V2 s4 := by
    rw [show s2 + s4 + r0 = s2 + r0 + s4 by omega, rp_add, rp_add]
  have hV2r : rp V2.reverse (s2 + s4 + r0) =
      rp V2.reverse s4 ++ rp V2.reverse r0 ++ rp V2.reverse s2 := by
    rw [show s2 + s4 + r0 = s4 + r0 + s2 by omega, rp_add, rp_add]
  unfold tm2
  rw [hrW, hrWr, hrV, hrVr, hW2, hW2r, hV2, hV2r]
  calc
    Br ++ ((rotU Wr kW ++ rp W2 p1 ++ rp W2 q0 ++ rp W2 p3 ++ rotV Wr kW) ++
      (Jr ++ ((rotU Vr kV ++ rp V2 s1 ++ rp V2 r0 ++ rp V2 s3 ++ rotV Vr kV) ++
        (Cr ++ (((rotV Vr kV).reverse ++ rp V2.reverse s3 ++ rp V2.reverse r0 ++
          rp V2.reverse s1 ++ (rotU Vr kV).reverse) ++
          (Jr.reverse ++ (((rotV Wr kW).reverse ++ rp W2.reverse p3 ++ rp W2.reverse q0 ++
            rp W2.reverse p1 ++ (rotU Wr kW).reverse) ++ Br.reverse)))))))
      = (Br ++ rotU Wr kW ++ rp W2 p1) ++ rp W2 q0 ++
        (rp W2 p3 ++ rotV Wr kW ++ Jr ++ rotU Vr kV ++ rp V2 s1) ++ rp V2 r0 ++
        (rp V2 s3 ++ rotV Vr kV ++ Cr ++ (rotV Vr kV).reverse ++ rp V2.reverse s3) ++
        rp V2.reverse r0 ++
        (rp V2.reverse s1 ++ (rotU Vr kV).reverse ++ Jr.reverse ++ (rotV Wr kW).reverse ++
          rp W2.reverse p3) ++ rp W2.reverse q0 ++
        (rp W2.reverse p1 ++ (rotU Wr kW).reverse ++ Br.reverse) := by
          simp [List.append_assoc]
    _ = (B2 ++ rp W2 p2) ++ rp W2 q0 ++
        (rp W2 p4 ++ J2 ++ rp V2 s2) ++ rp V2 r0 ++
        (rp V2 s4 ++ C2 ++ rp V2.reverse s4) ++
        rp V2.reverse r0 ++
        (rp V2.reverse s2 ++ J2.reverse ++ rp W2.reverse p4) ++ rp W2.reverse q0 ++
        (rp W2.reverse p2 ++ B2.reverse) := by
          rw [hB, hJ, hC, hJr, hBr]
    _ = B2 ++ ((rp W2 p2 ++ rp W2 q0 ++ rp W2 p4) ++
        (J2 ++ ((rp V2 s2 ++ rp V2 r0 ++ rp V2 s4) ++
          (C2 ++ ((rp V2.reverse s4 ++ rp V2.reverse r0 ++ rp V2.reverse s2) ++
            (J2.reverse ++ ((rp W2.reverse p4 ++ rp W2.reverse q0 ++ rp W2.reverse p2) ++
              B2.reverse))))))) := by
          simp [List.append_assoc]

/-- One checked edge: non-palindromic and exact reverse-and-add transition for all `q ≥ qSub e`, `r ≥ rSub e`. -/
theorem nedge_step {b : Nat} {e : NEdge} (h : nedgeOK b e = true) (q r : Nat)
    (hq : qSub e ≤ q) (hr : rSub e ≤ r) :
    ¬ IsPal b (val b (tm2 e.B e.W e.J e.V e.C q r)) ∧
      step b (val b (tm2 e.B e.W e.J e.V e.C q r)) =
        val b (tm2 e.B2 e.W2 e.J2 e.V2 e.C2 (q - qSub e + qAdd e) (r - rSub e + rAdd e)) := by
  simp only [nedgeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hB⟩, hW⟩, hJ⟩, hV⟩, hC⟩, hneB⟩, hextB⟩, hneW⟩, hneV⟩,
    habsW⟩, habsWr⟩, habsV⟩, habsVr⟩, hnp⟩, hW2⟩, hV2⟩, hB2⟩, hJ2⟩, hC2⟩ := h
  have hyp : NHyp b e.B e.W e.J e.V e.C :=
    ⟨hb, hB, hW, hJ, hV, hC, hneB, hextB, hneW, hneV, habsW, habsWr, habsV, habsVr⟩
  let q0 := q - qSub e
  let r0 := r - rSub e
  have hqEq : q = (rotCost e.kW + e.p1 + e.p3 + q0) + 2 := by dsimp [q0]; unfold qSub at *; omega
  have hrEq : r = (rotCost e.kV + e.s1 + e.s3 + r0) + 2 := by dsimp [r0]; unfold rSub at *; omega
  refine ⟨?_, ?_⟩
  · rw [show q = (q - 1) + 1 by unfold qSub at hq; omega,
        show r = (r - 1) + 1 by unfold rSub at hr; omega]
    exact not_isPal_tm2 hyp (q - 1) (r - 1) hnp
  · calc step b (val b (tm2 e.B e.W e.J e.V e.C q r))
        = step b (val b (tm2 e.B e.W e.J e.V e.C
            ((rotCost e.kW + e.p1 + e.p3 + q0) + 2)
            ((rotCost e.kV + e.s1 + e.s3 + r0) + 2))) := by rw [← hqEq, ← hrEq]
      _ = val b (tm2 (Braw b e.B e.W) (Wraw b e.B e.W) (Jraw b e.B e.W e.J e.V)
            (Vraw b e.B e.W e.V) (Craw b e.B e.W e.V e.C)
            (rotCost e.kW + e.p1 + e.p3 + q0) (rotCost e.kV + e.s1 + e.s3 + r0)) :=
          step_tm2_raw hyp _ _
      _ = val b (tm2 e.B2 e.W2 e.J2 e.V2 e.C2 (e.p2 + e.p4 + q0) (e.s2 + e.s4 + r0)) := by
          rw [reassoc_tm2 _ _ _ _ _ e.B2 e.W2 e.J2 e.V2 e.C2
            e.kW e.kV e.p1 e.p2 e.p3 e.p4 e.s1 e.s2 e.s3 e.s4 q0 r0 hW2 hV2 hB2 hJ2 hC2]
      _ = val b (tm2 e.B2 e.W2 e.J2 e.V2 e.C2 (q - qSub e + qAdd e) (r - rSub e + rAdd e)) := by
          have e1 : e.p2 + e.p4 + q0 = q - qSub e + qAdd e := by dsimp [q0]; unfold qAdd; omega
          have e2 : e.s2 + e.s4 + r0 = r - rSub e + rAdd e := by dsimp [r0]; unfold rAdd; omega
          rw [e1, e2]

/-- Chained two-level edges starting from `(B, W, J, V, C)`. -/
def nchainOK (b : Nat) : List NEdge → List Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | [], _, _, _, _, _ => true
  | e :: es, B, W, J, V, C =>
      decide (e.B = B) && decide (e.W = W) && decide (e.J = J) &&
        decide (e.V = V) && decide (e.C = C) && nedgeOK b e &&
        nchainOK b es e.B2 e.W2 e.J2 e.V2 e.C2

def endB2 : List NEdge → List Nat → List Nat | [], B => B | e :: es, _ => endB2 es e.B2
def endW2 : List NEdge → List Nat → List Nat | [], W => W | e :: es, _ => endW2 es e.W2
def endJ2 : List NEdge → List Nat → List Nat | [], J => J | e :: es, _ => endJ2 es e.J2
def endV2 : List NEdge → List Nat → List Nat | [], V => V | e :: es, _ => endV2 es e.V2
def endC2 : List NEdge → List Nat → List Nat | [], C => C | e :: es, _ => endC2 es e.C2

/-- Minimum starting copy counts so every edge along the chain fires cleanly. -/
def needQ : List NEdge → Nat
  | [] => 0
  | e :: es => max (qSub e) (needQ es + qSub e - qAdd e)

def needR : List NEdge → Nat
  | [] => 0
  | e :: es => max (rSub e) (needR es + rSub e - rAdd e)

def sumSubQ : List NEdge → Nat | [] => 0 | e :: es => qSub e + sumSubQ es
def sumAddQ : List NEdge → Nat | [] => 0 | e :: es => qAdd e + sumAddQ es
def sumSubR : List NEdge → Nat | [] => 0 | e :: es => rSub e + sumSubR es
def sumAddR : List NEdge → Nat | [] => 0 | e :: es => rAdd e + sumAddR es

def runQ : List NEdge → Nat → Nat
  | [], q => q
  | e :: es, q => runQ es (q - qSub e + qAdd e)

def runR : List NEdge → Nat → Nat
  | [], r => r
  | e :: es, r => runR es (r - rSub e + rAdd e)

theorem runQ_eq : ∀ (es : List NEdge) (q : Nat), needQ es ≤ q →
    runQ es q + sumSubQ es = q + sumAddQ es
  | [], q, _ => by simp [runQ, sumSubQ, sumAddQ]
  | e :: es, q, hq => by
      simp only [needQ, Nat.max_le] at hq
      have h1 : qSub e ≤ q := hq.1
      have h2 : needQ es ≤ q - qSub e + qAdd e := by omega
      have ih := runQ_eq es (q - qSub e + qAdd e) h2
      simp only [runQ, sumSubQ, sumAddQ]
      omega

theorem runR_eq : ∀ (es : List NEdge) (r : Nat), needR es ≤ r →
    runR es r + sumSubR es = r + sumAddR es
  | [], r, _ => by simp [runR, sumSubR, sumAddR]
  | e :: es, r, hr => by
      simp only [needR, Nat.max_le] at hr
      have h1 : rSub e ≤ r := hr.1
      have h2 : needR es ≤ r - rSub e + rAdd e := by omega
      have ih := runR_eq es (r - rSub e + rAdd e) h2
      simp only [runR, sumSubR, sumAddR]
      omega

/-- Running a checked chain: non-palindromic at every step and exact final template. -/
theorem nchain_run (b : Nat) :
    ∀ (es : List NEdge) (B W J V C : List Nat) (q r : Nat),
      nchainOK b es B W J V C = true → needQ es ≤ q → needR es ≤ r →
      (∀ k, k < es.length → ¬ IsPal b (orbit b (val b (tm2 B W J V C q r)) k)) ∧
      orbit b (val b (tm2 B W J V C q r)) es.length =
        val b (tm2 (endB2 es B) (endW2 es W) (endJ2 es J) (endV2 es V) (endC2 es C)
          (runQ es q) (runR es r))
  | [], B, W, J, V, C, q, r, _, _, _ => by
      refine ⟨fun k hk => by simp at hk, ?_⟩
      simp [orbit, endB2, endW2, endJ2, endV2, endC2, runQ, runR]
  | e :: es, B, W, J, V, C, q, r, hc, hq, hr => by
      simp only [nchainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨hB, hW⟩, hJ⟩, hV⟩, hC⟩, he⟩, hes⟩ := hc
      subst hB; subst hW; subst hJ; subst hV; subst hC
      simp only [needQ, needR, Nat.max_le] at hq hr
      obtain ⟨hnp, hstep⟩ := nedge_step he q r hq.1 hr.1
      have hq2 : needQ es ≤ q - qSub e + qAdd e := by omega
      have hr2 : needR es ≤ r - rSub e + rAdd e := by omega
      obtain ⟨ihp, ihe⟩ := nchain_run b es e.B2 e.W2 e.J2 e.V2 e.C2
        (q - qSub e + qAdd e) (r - rSub e + rAdd e) hes hq2 hr2
      refine ⟨?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa [orbit] using hnp
        | succ k =>
            have hk' : k < es.length := by simpa using hk
            have := ihp k hk'
            rwa [show k + 1 = 1 + k by omega, orbit_add,
              show orbit b (val b (tm2 e.B e.W e.J e.V e.C q r)) 1 =
                step b (val b (tm2 e.B e.W e.J e.V e.C q r)) from rfl,
              hstep]
      · have hlen' : (e :: es).length = 1 + es.length := by simp <;> omega
        rw [hlen', orbit_add,
          show orbit b (val b (tm2 e.B e.W e.J e.V e.C q r)) 1 =
            step b (val b (tm2 e.B e.W e.J e.V e.C q r)) from rfl,
          hstep, ihe]
        rfl

/-- Executable check of a closed two-level cycle certificate. -/
def ncycleOK (b : Nat) (es : List NEdge) : Bool :=
  match es with
  | [] => false
  | e0 :: _ =>
      nchainOK b es e0.B e0.W e0.J e0.V e0.C &&
        decide (endB2 es e0.B = e0.B) &&
        decide (endW2 es e0.W = e0.W) &&
        decide (endJ2 es e0.J = e0.J) &&
        decide (endV2 es e0.V = e0.V) &&
        decide (endC2 es e0.C = e0.C) &&
        decide (sumSubQ es ≤ sumAddQ es) &&
        decide (sumSubR es ≤ sumAddR es)

/-- Main soundness theorem: any checked two-level cycle proves Lychrel for all `q ≥ needQ es, r ≥ needR es`. -/
theorem lychrel_of_ncycle (b : Nat) (e0 : NEdge) (es : List NEdge)
    (hcert : ncycleOK b (e0 :: es) = true) (q r : Nat)
    (hq : needQ (e0 :: es) ≤ q) (hr : needR (e0 :: es) ≤ r) :
    Lychrel b (val b (tm2 e0.B e0.W e0.J e0.V e0.C q r)) := by
  simp only [ncycleOK, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨hch, hB⟩, hW⟩, hJ⟩, hV⟩, hC⟩, hdq⟩, hdr⟩ := hcert
  have hlen : 0 < (e0 :: es).length := by simp
  have rounds : ∀ n : Nat, ∃ Q R, needQ (e0 :: es) ≤ Q ∧ needR (e0 :: es) ≤ R ∧
      orbit b (val b (tm2 e0.B e0.W e0.J e0.V e0.C q r)) (n * (e0 :: es).length) =
        val b (tm2 e0.B e0.W e0.J e0.V e0.C Q R) := by
    intro n
    induction n with
    | zero => exact ⟨q, r, hq, hr, by simp [orbit]⟩
    | succ n ih =>
        obtain ⟨Q, R, hQ, hR, hEq⟩ := ih
        obtain ⟨_, hrun⟩ := nchain_run b (e0 :: es) e0.B e0.W e0.J e0.V e0.C Q R hch hQ hR
        have hQ' := runQ_eq (e0 :: es) Q hQ
        have hR' := runR_eq (e0 :: es) R hR
        refine ⟨runQ (e0 :: es) Q, runR (e0 :: es) R, by omega, by omega, ?_⟩
        rw [Nat.succ_mul, orbit_add, hEq, hrun, hB, hW, hJ, hV, hC]
  intro t
  have hdiv := Nat.div_add_mod t (e0 :: es).length
  obtain ⟨Q, R, hQ, hR, hEq⟩ := rounds (t / (e0 :: es).length)
  have hrem : t % (e0 :: es).length < (e0 :: es).length := Nat.mod_lt _ hlen
  obtain ⟨hnp, _⟩ := nchain_run b (e0 :: es) e0.B e0.W e0.J e0.V e0.C Q R hch hQ hR
  have := hnp (t % (e0 :: es).length) hrem
  rw [← hdiv, Nat.mul_comm, orbit_add, hEq]
  exact this

end NestedBand

#print axioms NestedBand.nedge_step
#print axioms NestedBand.nchain_run
#print axioms NestedBand.lychrel_of_ncycle
