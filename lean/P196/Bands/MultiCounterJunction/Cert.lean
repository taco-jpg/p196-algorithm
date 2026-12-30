import P196.Bands.MultiCounterJunction.Step
import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Certificate

/-!
# Multi-counter VASS certificates and `lychrel_of_mcycle`

An edge `MEdge` connects two multi-counter junction template states `src → dst` with `d` bands
(counters), specifying unroll/rotation counts `uSpecs` on `src` and pack/rotation counts `pSpecs`
on `dst`.  The edge updates counter `i` by `n_i ↦ (n_i - sub_i) + add_i`, valid whenever
`sub_i ≤ n_i`, allowing arbitrary integer counter drifts `add_i - sub_i ∈ ℤ` per edge.

`medgeOK b d e` checks in linear time that:
  * `src` and `dst` have `d` bands, valid bounds, and nonzero leading coefficient;
  * `stepAligned b (unrollState e.src e.uSpecs)` succeeds (`alignedOK = true`), witnesses
    non-palindromicity (`nonPalOK = true`), and equals `unrollState e.dst e.pSpecs`.

`mcycleOK b d es st0` checks a nonempty closed VASS cycle of edges starting and ending at `st0`
with every net counter drift nonnegative (`sumSub[i] ≤ sumAdd[i]`) and at least one strictly
positive (`∃ i, sumSub[i] < sumAdd[i]`).

`lychrel_of_mcycle` extends `LatticeBand.lychrel_of_lcycle` to `d` counters: for every initial
counter vector `ns` of length `d` dominating `minCounts d es` coordinatewise, `val b (evalTmpl st0 ns)`
is a base-`b` Lychrel number.
-/

namespace MultiCounterJunction

open Agent120.Neutral LatticeBand

/-- One transition in the multi-counter junction state graph. -/
structure MEdge where
  src    : MState
  dst    : MState
  uSpecs : List UnrollSpec
  pSpecs : List UnrollSpec
  deriving DecidableEq, Repr

/-- Executable check of one multi-counter edge. -/
def medgeOK (b d : Nat) (e : MEdge) : Bool :=
  let srcU := unrollState e.src e.uSpecs
  let dstU := unrollState e.dst e.pSpecs
  let res := stepAligned b srcU
  decide (2 ≤ b) &&
    decide (e.src.segs.length = d) &&
    decide (e.dst.segs.length = d) &&
    specsOK e.src.segs e.uSpecs &&
    specsOK e.dst.segs e.pSpecs &&
    stateBound b srcU &&
    decide (srcU.head ≠ []) &&
    decide (srcU.head.head? ≠ some 0) &&
    res.alignedOK &&
    res.nonPalOK &&
    decide (res.nextSt = dstU)

/-! ## Counter-vector arithmetic (coordinatewise on `List Nat`) -/

/-- Coordinatewise `≤` on equal-length counter vectors. -/
def vecLe : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => a ≤ b ∧ vecLe as bs
  | _, _ => False

def vecLeB : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && vecLeB as bs
  | _, _ => false

theorem vecLeB_sound : ∀ as bs, vecLeB as bs = true → vecLe as bs
  | [], [], _ => trivial
  | a :: as, b :: bs, h => by
      simp only [vecLeB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, vecLeB_sound as bs h.2⟩
  | [], _ :: _, h => by simp [vecLeB] at h
  | _ :: _, [], h => by simp [vecLeB] at h

/-- Strict inequality in at least one coordinate. -/
def vecStrictSomeB : List Nat → List Nat → Bool
  | a :: as, b :: bs => decide (a < b) || vecStrictSomeB as bs
  | _, _ => false

def vecAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

def vecSub : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a - b) :: vecSub as bs
  | _, _ => []

/-- Counter update of a single edge: `n_i ↦ (n_i - sub_i) + add_i`. -/
def applyEdge (ns : List Nat) (e : MEdge) : List Nat :=
  addVec (subVec ns e.uSpecs) e.pSpecs

/-- Per-coordinate consumed counts of an edge. -/
def edgeSub (e : MEdge) : List Nat := e.uSpecs.map UnrollSpec.sub

/-- Per-coordinate added counts of an edge. -/
def edgeAdd (e : MEdge) : List Nat := e.pSpecs.map UnrollSpec.sub

/-- Coordinatewise minimum required counts to traverse a chain `es` of `d`-counter edges. -/
def minStep : List Nat → List Nat → List Nat → List Nat
  | s :: ss, a :: as, m :: ms => max s (m + s - a) :: minStep ss as ms
  | _, _, _ => []

def minCounts (d : Nat) : List MEdge → List Nat
  | [] => List.replicate d 0
  | e :: es => minStep (edgeSub e) (edgeAdd e) (minCounts d es)

def sumSub (d : Nat) : List MEdge → List Nat
  | [] => List.replicate d 0
  | e :: es => vecAdd (edgeSub e) (sumSub d es)

def sumAdd (d : Nat) : List MEdge → List Nat
  | [] => List.replicate d 0
  | e :: es => vecAdd (edgeAdd e) (sumAdd d es)

/-! ## Vector lemmas -/

theorem vecLe_refl : ∀ xs, vecLe xs xs
  | [] => trivial
  | _ :: xs => ⟨Nat.le_refl _, vecLe_refl xs⟩

theorem vecLe_trans : ∀ {xs ys zs}, vecLe xs ys → vecLe ys zs → vecLe xs zs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, r1⟩, ⟨h2, r2⟩ => ⟨Nat.le_trans h1 h2, vecLe_trans r1 r2⟩
  | [], [], _ :: _, _, h => by simp [vecLe] at h
  | [], _ :: _, _, h, _ => by simp [vecLe] at h
  | _ :: _, [], _, h, _ => by simp [vecLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [vecLe] at h

theorem vecLe_length : ∀ {xs ys}, vecLe xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, r⟩ => congrArg Nat.succ (vecLe_length r)
  | [], _ :: _, h => by simp [vecLe] at h
  | _ :: _, [], h => by simp [vecLe] at h

theorem geSub_of_vecLe_map :
    ∀ (ns : List Nat) (sps : List UnrollSpec),
      vecLe (sps.map UnrollSpec.sub) ns → geSub ns sps
  | [], [], _ => trivial
  | n :: ns, sp :: sps, ⟨h, hr⟩ => ⟨h, geSub_of_vecLe_map ns sps hr⟩
  | [], _ :: _, h => by simp [vecLe] at h
  | _ :: _, [], h => by simp [vecLe] at h

theorem minStep_ge_sub :
    ∀ (s a m ns : List Nat),
      s.length = a.length → a.length = m.length →
      vecLe (minStep s a m) ns → vecLe s ns
  | [], [], [], [], _, _, _ => trivial
  | s :: ss, a :: as, m :: ms, n :: ns, h1, h2, ⟨hn, hr⟩ =>
      ⟨by omega, minStep_ge_sub ss as ms ns (by simpa using h1) (by simpa using h2) hr⟩
  | [], [], [], _ :: _, _, _, h => by simp [minStep, vecLe] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [minStep, vecLe] at h
  | [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _, [], _ :: _, _, _, h2, _ => by simp at h2
  | _, _ :: _, [], _, _, h2, _ => by simp at h2

theorem minStep_step :
    ∀ (u p : List UnrollSpec) (m ns : List Nat),
      u.length = p.length → p.length = m.length →
      vecLe (minStep (u.map UnrollSpec.sub) (p.map UnrollSpec.sub) m) ns →
      vecLe m (addVec (subVec ns u) p)
  | [], [], [], [], _, _, _ => trivial
  | u :: us, p :: ps, m :: ms, n :: ns, h1, h2, ⟨hn, hr⟩ => by
      simp only [minStep, vecLe, subVec, addVec] at hn ⊢
      exact ⟨by omega, minStep_step us ps ms ns (by simpa using h1) (by simpa using h2) hr⟩
  | [], [], [], _ :: _, _, _, h => by simp [minStep, vecLe] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [minStep, vecLe] at h
  | [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _, [], _ :: _, _, _, h2, _ => by simp at h2
  | _, _ :: _, [], _, _, h2, _ => by simp at h2

def applyChain : List MEdge → List Nat → List Nat
  | [], ns => ns
  | e :: es, ns => applyChain es (applyEdge ns e)

theorem applyEdge_balance :
    ∀ (u p ns : List Nat), u.length = p.length → vecLe u ns →
      vecAdd (List.zipWith (· + ·) (List.zipWith (· - ·) ns u) p) u = vecAdd ns p
  | [], [], [], _, _ => rfl
  | u :: us, p :: ps, n :: ns, hlen, ⟨hle, hr⟩ => by
      simp only [List.zipWith_cons_cons, vecAdd]
      rw [show n - u + p + u = n + p by omega,
        applyEdge_balance us ps ns (by simpa using hlen) hr]
  | [], [], _ :: _, _, h => by simp [vecLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [vecLe] at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

theorem subVec_eq_zip :
    ∀ (xs : List Nat) (sps : List UnrollSpec),
      xs.length = sps.length → subVec xs sps = List.zipWith (· - ·) xs (sps.map UnrollSpec.sub)
  | [], [], _ => rfl
  | x :: xs, sp :: sps, h => by
      simp only [subVec, List.map_cons, List.zipWith_cons_cons]
      rw [subVec_eq_zip xs sps (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem addVec_eq_zip :
    ∀ (xs : List Nat) (sps : List UnrollSpec),
      xs.length = sps.length → addVec xs sps = List.zipWith (· + ·) xs (sps.map UnrollSpec.sub)
  | [], [], _ => rfl
  | x :: xs, sp :: sps, h => by
      simp only [addVec, List.map_cons, List.zipWith_cons_cons]
      rw [addVec_eq_zip xs sps (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem applyEdge_eq_zip (ns : List Nat) (e : MEdge)
    (h1 : ns.length = e.uSpecs.length) (h2 : e.uSpecs.length = e.pSpecs.length) :
    applyEdge ns e = List.zipWith (· + ·) (List.zipWith (· - ·) ns (edgeSub e)) (edgeAdd e) := by
  unfold applyEdge edgeSub edgeAdd
  rw [subVec_eq_zip ns e.uSpecs h1]
  have hlen : (List.zipWith (· - ·) ns (e.uSpecs.map UnrollSpec.sub)).length = e.pSpecs.length := by
    simp [h1, h2]
  rw [addVec_eq_zip _ e.pSpecs hlen]

theorem applyEdge_balance' (ns : List Nat) (e : MEdge)
    (hlen : e.uSpecs.length = e.pSpecs.length) (hge : vecLe (edgeSub e) ns) :
    vecAdd (applyEdge ns e) (edgeSub e) = vecAdd ns (edgeAdd e) := by
  have h1 : ns.length = e.uSpecs.length := by
    have := vecLe_length hge; simp [edgeSub] at this; omega
  rw [applyEdge_eq_zip ns e h1 hlen]
  exact applyEdge_balance (edgeSub e) (edgeAdd e) ns (by simp [edgeSub, edgeAdd, hlen]) hge

theorem vecAdd_assoc :
    ∀ (a b c : List Nat), a.length = b.length → b.length = c.length →
      vecAdd (vecAdd a b) c = vecAdd a (vecAdd b c)
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      simp only [vecAdd]
      rw [Nat.add_assoc, vecAdd_assoc xs ys zs (by simpa using h1) (by simpa using h2)]
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _, [], _ :: _, _, h2 => by simp at h2
  | _, _ :: _, [], _, h2 => by simp at h2

theorem vecAdd_comm :
    ∀ (a b : List Nat), a.length = b.length → vecAdd a b = vecAdd b a
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [vecAdd]
      rw [Nat.add_comm, vecAdd_comm xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem vecAdd_zero_right :
    ∀ (ns : List Nat), vecAdd ns (List.replicate ns.length 0) = ns
  | [] => rfl
  | n :: ns => by
      simp only [List.length_cons, List.replicate_succ, vecAdd, Nat.add_zero]
      exact congrArg (List.cons n) (vecAdd_zero_right ns)

theorem vecLe_of_balance :
    ∀ (a b s t : List Nat),
      a.length = b.length → b.length = s.length →
      vecAdd b s = vecAdd a t → vecLe s t → vecLe a b
  | [], [], [], [], _, _, _, _ => trivial
  | x :: xs, y :: ys, s :: ss, t :: ts, h1, h2, hbal, ⟨hst, hrest⟩ => by
      simp only [vecAdd, List.cons.injEq] at hbal
      exact ⟨by omega, vecLe_of_balance xs ys ss ts (by simpa using h1) (by simpa using h2) hbal.2 hrest⟩
  | [], _ :: _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _, _ => by simp at h1
  | _, [], _ :: _, _, _, h2, _, _ => by simp at h2
  | _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _, _, [], _ :: _, _, _, _, h => by simp [vecLe] at h
  | _, _, _ :: _, [], _, _, _, h => by simp [vecLe] at h

theorem length_minStep :
    ∀ (s a m : List Nat), s.length = a.length → a.length = m.length → (minStep s a m).length = m.length
  | [], [], [], _, _ => rfl
  | _ :: ss, _ :: as, _ :: ms, h1, h2 =>
      congrArg Nat.succ (length_minStep ss as ms (by simpa using h1) (by simpa using h2))
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _, [], _ :: _, _, h2 => by simp at h2
  | _, _ :: _, [], _, h2 => by simp at h2

theorem length_vecAdd :
    ∀ (a b : List Nat), a.length = b.length → (vecAdd a b).length = a.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => congrArg Nat.succ (length_vecAdd as bs (by simpa using h))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_applyEdge (ns : List Nat) (e : MEdge)
    (h1 : ns.length = e.uSpecs.length) (h2 : e.uSpecs.length = e.pSpecs.length) :
    (applyEdge ns e).length = ns.length := by
  rw [applyEdge_eq_zip ns e h1 h2]
  simp [edgeSub, edgeAdd, h1, h2]

/-! ## Edge, chain, and VASS cycle soundness -/

/-- One checked multi-counter edge: exact reverse-and-add step and palindrome freedom. -/
theorem medge_step {b d : Nat} {e : MEdge} (h : medgeOK b d e = true) (ns : List Nat)
    (hge : vecLe (edgeSub e) ns) :
    ¬ IsPal b (val b (evalTmpl e.src ns)) ∧
      step b (val b (evalTmpl e.src ns)) = val b (evalTmpl e.dst (applyEdge ns e)) := by
  simp only [medgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hlenSrc⟩, hlenDst⟩, hspSrc⟩, hspDst⟩, hbnd⟩, hne⟩, hext⟩, hok⟩, hnp⟩, hnext⟩ := h
  have hgeU : geSub ns e.uSpecs := geSub_of_vecLe_map ns e.uSpecs hge
  have hlenNs : ns.length = e.uSpecs.length := length_geSub ns e.uSpecs hgeU
  have hlenU : e.src.segs.length = e.uSpecs.length := length_specsOK e.src.segs e.uSpecs hspSrc
  have hlenP : e.dst.segs.length = e.pSpecs.length := length_specsOK e.dst.segs e.pSpecs hspDst
  have hlenSub : (subVec ns e.uSpecs).length = ns.length := length_subVec ns e.uSpecs hlenNs
  have hlenUnr : (unrollState e.src e.uSpecs).segs.length = e.src.segs.length :=
    length_unrollSegs e.src.head e.src.segs e.uSpecs
  have hlenRs : (subVec ns e.uSpecs).length = (unrollState e.src e.uSpecs).segs.length := by
    rw [hlenSub, hlenNs, ← hlenU, hlenUnr]
  have hlenRsP : (subVec ns e.uSpecs).length = e.pSpecs.length := by
    rw [hlenSub, hlenNs, ← hlenU, hlenSrc, ← hlenDst, hlenP]
  rw [evalTmpl_unroll e.src e.uSpecs ns hspSrc hgeU]
  obtain ⟨hpal, hst⟩ := stepAligned_sound hb hbnd hne hext hok hnp (subVec ns e.uSpecs) hlenRs
  refine ⟨hpal, ?_⟩
  rw [hst, hnext]
  unfold applyEdge
  rw [evalTmpl_pack e.dst e.pSpecs (subVec ns e.uSpecs) hspDst hlenRsP]

/-- Chained multi-counter edges starting at `st`. -/
def mchainOK (b d : Nat) : List MEdge → MState → Bool
  | [], _ => true
  | e :: es, st => decide (e.src = st) && medgeOK b d e && mchainOK b d es e.dst

/-- Final state of a chain. -/
def endState : List MEdge → MState → MState
  | [], st => st
  | e :: es, _ => endState es e.dst

theorem medgeOK_lengths {b d : Nat} {e : MEdge} (h : medgeOK b d e = true) :
    e.uSpecs.length = d ∧ e.pSpecs.length = d := by
  simp only [medgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hlenSrc⟩, hlenDst⟩, hspSrc⟩, hspDst⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have h1 := length_specsOK e.src.segs e.uSpecs hspSrc
  have h2 := length_specsOK e.dst.segs e.pSpecs hspDst
  exact ⟨by omega, by omega⟩

theorem mchain_lengths (b d : Nat) :
    ∀ (es : List MEdge) (st : MState), mchainOK b d es st = true →
      (minCounts d es).length = d ∧ (sumSub d es).length = d ∧ (sumAdd d es).length = d
  | [], _, _ => by simp [minCounts, sumSub, sumAdd]
  | e :: es, st, hc => by
      simp only [mchainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨_, he⟩, hes⟩ := hc
      obtain ⟨hu, hp⟩ := medgeOK_lengths he
      obtain ⟨hm, hs, ha⟩ := mchain_lengths b d es e.dst hes
      refine ⟨?_, ?_, ?_⟩
      · exact (length_minStep (edgeSub e) (edgeAdd e) (minCounts d es)
          (by simp [edgeSub, edgeAdd, hu, hp]) (by simp [edgeAdd, hp, hm])).trans hm
      · exact (length_vecAdd (edgeSub e) (sumSub d es) (by simp [edgeSub, hu, hs])).trans
          (by simp [edgeSub, hu])
      · exact (length_vecAdd (edgeAdd e) (sumAdd d es) (by simp [edgeAdd, hp, ha])).trans
          (by simp [edgeAdd, hp])

/-- Running a checked chain of multi-counter edges: palindrome freedom at every step, exact final
    template at `applyChain es ns`, length preservation, and exact counter balance
    `applyChain es ns + sumSub = ns + sumAdd`. -/
theorem mchain_run (b d : Nat) :
    ∀ (es : List MEdge) (st : MState) (ns : List Nat),
      mchainOK b d es st = true →
      vecLe (minCounts d es) ns →
      (∀ k, k < es.length → ¬ IsPal b (orbit b (val b (evalTmpl st ns)) k)) ∧
      orbit b (val b (evalTmpl st ns)) es.length =
        val b (evalTmpl (endState es st) (applyChain es ns)) ∧
      (applyChain es ns).length = d ∧
      vecAdd (applyChain es ns) (sumSub d es) = vecAdd ns (sumAdd d es)
  | [], st, ns, _, hle => by
      have hlen : ns.length = d := by
        have := vecLe_length hle
        simp [minCounts] at this; omega
      refine ⟨fun k hk => by simp at hk, ?_, hlen, ?_⟩
      · simp [orbit, endState, applyChain]
      · simp [applyChain, sumSub, sumAdd]
  | e :: es, st, ns, hc, hle => by
      simp only [mchainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hsrc, he⟩, hes⟩ := hc
      subst hsrc
      obtain ⟨hu, hp⟩ := medgeOK_lengths he
      obtain ⟨hm, hs, ha⟩ := mchain_lengths b d es e.dst hes
      have hlenMin : (minCounts d (e :: es)).length = d :=
        (length_minStep (edgeSub e) (edgeAdd e) (minCounts d es)
          (by simp [edgeSub, edgeAdd, hu, hp]) (by simp [edgeAdd, hp, hm])).trans hm
      have hlenNs : ns.length = d := by
        have h1 := vecLe_length hle
        omega
      have hsubLe : vecLe (edgeSub e) ns :=
        minStep_ge_sub (edgeSub e) (edgeAdd e) (minCounts d es) ns
          (by simp [edgeSub, edgeAdd, hu, hp]) (by simp [edgeAdd, hp, hm]) hle
      obtain ⟨hnp, hstep⟩ := medge_step he ns hsubLe
      have hnextLe : vecLe (minCounts d es) (applyEdge ns e) :=
        minStep_step e.uSpecs e.pSpecs (minCounts d es) ns (by omega) (by omega) hle
      obtain ⟨ihp, ihe, ihlen, ihbal⟩ := mchain_run b d es e.dst (applyEdge ns e) hes hnextLe
      have hbalE := applyEdge_balance' ns e (by omega) hsubLe
      have hlenAE : (applyEdge ns e).length = d := by
        rw [length_applyEdge ns e (by omega) (by omega), hlenNs]
      have hlenSub : (edgeSub e).length = d := by simp [edgeSub, hu]
      have hlenAdd : (edgeAdd e).length = d := by simp [edgeAdd, hp]
      refine ⟨?_, ?_, ihlen, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa [orbit] using hnp
        | succ k =>
            have hk' : k < es.length := by simpa using hk
            have := ihp k hk'
            rwa [show k + 1 = 1 + k by omega, orbit_add,
              show orbit b (val b (evalTmpl e.src ns)) 1 = step b (val b (evalTmpl e.src ns)) from rfl,
              hstep]
      · have hlen' : (e :: es).length = 1 + es.length := by simp; omega
        rw [hlen', orbit_add,
          show orbit b (val b (evalTmpl e.src ns)) 1 = step b (val b (evalTmpl e.src ns)) from rfl,
          hstep, ihe]
        rfl
      · simp only [applyChain, sumSub, sumAdd]
        calc vecAdd (applyChain es (applyEdge ns e)) (vecAdd (edgeSub e) (sumSub d es))
            = vecAdd (applyChain es (applyEdge ns e)) (vecAdd (sumSub d es) (edgeSub e)) := by
                rw [vecAdd_comm (edgeSub e) (sumSub d es) (by omega)]
          _ = vecAdd (vecAdd (applyChain es (applyEdge ns e)) (sumSub d es)) (edgeSub e) := by
                rw [← vecAdd_assoc _ _ _ (by omega) (by omega)]
          _ = vecAdd (vecAdd (applyEdge ns e) (sumAdd d es)) (edgeSub e) := by rw [ihbal]
          _ = vecAdd (applyEdge ns e) (vecAdd (sumAdd d es) (edgeSub e)) := by
                rw [vecAdd_assoc _ _ _ (by omega) (by omega)]
          _ = vecAdd (applyEdge ns e) (vecAdd (edgeSub e) (sumAdd d es)) := by
                rw [vecAdd_comm (sumAdd d es) (edgeSub e) (by omega)]
          _ = vecAdd (vecAdd (applyEdge ns e) (edgeSub e)) (sumAdd d es) := by
                rw [← vecAdd_assoc _ _ _ (by omega) (by omega)]
          _ = vecAdd (vecAdd ns (edgeAdd e)) (sumAdd d es) := by rw [hbalE]
          _ = vecAdd ns (vecAdd (edgeAdd e) (sumAdd d es)) := by
                rw [vecAdd_assoc _ _ _ (by omega) (by omega)]

/-- Executable check of a VASS cycle certificate based at `st0`: nonempty closed chain with
    every counter drift nonnegative and at least one strictly positive. -/
def mcycleOK (b d : Nat) (es : List MEdge) (st0 : MState) : Bool :=
  decide (es ≠ []) &&
    mchainOK b d es st0 &&
    decide (endState es st0 = st0) &&
    vecLeB (sumSub d es) (sumAdd d es) &&
    vecStrictSomeB (sumSub d es) (sumAdd d es)

/-- Multi-counter extension of `LatticeBand.lychrel_of_lcycle`: a checked VASS cycle certifies
    every initial counter vector `ns` dominating `minCounts d es`. -/
theorem lychrel_of_mcycle (b d : Nat) (es : List MEdge) (st0 : MState)
    (hcert : mcycleOK b d es st0 = true) (ns : List Nat) (hmin : vecLe (minCounts d es) ns) :
    Lychrel b (val b (evalTmpl st0 ns)) := by
  simp only [mcycleOK, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨hne, hch⟩, hend⟩, hnonnegB⟩, _⟩ := hcert
  have hnonneg : vecLe (sumSub d es) (sumAdd d es) := vecLeB_sound _ _ hnonnegB
  have hlen : 0 < es.length := List.length_pos_iff.mpr hne
  obtain ⟨hm, hs, _⟩ := mchain_lengths b d es st0 hch
  have rounds : ∀ q : Nat, ∃ cur, vecLe (minCounts d es) cur ∧
      orbit b (val b (evalTmpl st0 ns)) (q * es.length) = val b (evalTmpl st0 cur) := by
    intro q
    induction q with
    | zero => exact ⟨ns, hmin, by simp [orbit]⟩
    | succ q ih =>
        obtain ⟨cur, hcur, hEq⟩ := ih
        obtain ⟨_, hrun, hlenNext, hbal⟩ := mchain_run b d es st0 cur hch hcur
        have hlenCur : cur.length = d := by
          have h1 := vecLe_length hcur; omega
        have hgrow : vecLe cur (applyChain es cur) :=
          vecLe_of_balance cur (applyChain es cur) (sumSub d es) (sumAdd d es)
            (by omega) (by omega) hbal hnonneg
        refine ⟨applyChain es cur, vecLe_trans hcur hgrow, ?_⟩
        rw [Nat.succ_mul, orbit_add, hEq, hrun, hend]
  intro t
  have hdiv := Nat.div_add_mod t es.length
  obtain ⟨cur, hcur, hEq⟩ := rounds (t / es.length)
  have hr : t % es.length < es.length := Nat.mod_lt _ hlen
  obtain ⟨hnp, _⟩ := mchain_run b d es st0 cur hch hcur
  have := hnp (t % es.length) hr
  rw [← hdiv, Nat.mul_comm, orbit_add, hEq]
  exact this

end MultiCounterJunction

#print axioms MultiCounterJunction.medge_step
#print axioms MultiCounterJunction.mchain_run
#print axioms MultiCounterJunction.lychrel_of_mcycle
