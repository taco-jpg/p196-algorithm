import P196.Bands.Lattice.Band

/-!
# Multi-counter junction templates: definitions and band unrolling/rotation

A multi-counter template state `MState` represents a family of palindromic pair-coefficient words
parameterized by `d` nonnegative band-repetition counters `ns = [n_0, ..., n_{d-1}]`:

  `evalHalf st ns = head ++ rp W_0 n_0 ++ L_1 ++ rp W_1 n_1 ++ ... ++ rp W_{d-1} n_{d-1} ++ L_d`
  `evalTmpl st ns = evalHalf st ns ++ optList mid ++ (evalHalf st ns).reverse`

Here `head` is the exterior literal, `W_i` are nonempty band period blocks (each absorbing or
neutral), `L_1, ..., L_{d-1}` are finite junction literals, `L_d` is the centre-half literal,
and `mid : Option Nat` is the optional central coefficient (for odd-length pair words).

Band unrolling and phase rotation are unified into `UnrollSpec = ⟨uL, rot, uR⟩`: peeling `uL`
copies on the left, `uR` copies on the right, and (when `rot > 0`) splitting one copy as
`W.take rot ++ W.drop rot` rotates the band block to `W.drop rot ++ W.take rot` while moving
the pieces into the adjacent literals.  Target packing is simply `unrollState dst pSpecs = dstU`,
giving arbitrary integer counter drifts `add_i - sub_i` per edge.
-/

namespace MultiCounterJunction

open Agent120.Neutral LatticeBand

/-- Template state with `segs.length` counters. -/
structure MState where
  head : List Nat
  segs : List (List Nat × List Nat)
  mid  : Option Nat
  deriving DecidableEq, Repr

/-- Unroll and optional phase-rotation specification for one band. -/
structure UnrollSpec where
  uL  : Nat
  rot : Nat
  uR  : Nat
  deriving DecidableEq, Repr

/-- Number of copies consumed from a band by an `UnrollSpec`. -/
def UnrollSpec.sub (sp : UnrollSpec) : Nat :=
  sp.uL + sp.uR + (if sp.rot = 0 then 0 else 1)

/-- Evaluate the band-and-literal tail `rp W_0 n_0 ++ L_1 ++ ...`. -/
def evalSegs : List (List Nat × List Nat) → List Nat → List Nat
  | [], _ => []
  | (W, L) :: rest, n :: ns => rp W n ++ (L ++ evalSegs rest ns)
  | (_, _) :: _, [] => []

/-- Evaluate the lower half-word of a template at counter vector `ns`. -/
def evalHalf (st : MState) (ns : List Nat) : List Nat :=
  st.head ++ evalSegs st.segs ns

/-- Optional singleton list for the central coefficient. -/
def optList : Option Nat → List Nat
  | none => []
  | some c => [c]

/-- Full palindromic pair-coefficient word of a template at counter vector `ns`. -/
def evalTmpl (st : MState) (ns : List Nat) : List Nat :=
  evalHalf st ns ++ (optList st.mid ++ (evalHalf st ns).reverse)

/-- Left piece peeled off a band `W` by `sp`. -/
def leftPiece (W : List Nat) (sp : UnrollSpec) : List Nat :=
  rp W sp.uL ++ (if sp.rot = 0 then [] else W.take sp.rot)

/-- Right piece peeled off a band `W` by `sp`. -/
def rightPiece (W : List Nat) (sp : UnrollSpec) : List Nat :=
  (if sp.rot = 0 then [] else W.drop sp.rot) ++ rp W sp.uR

/-- Rotated band block under `sp`. -/
def rotBlock (W : List Nat) (sp : UnrollSpec) : List Nat :=
  if sp.rot = 0 then W else W.drop sp.rot ++ W.take sp.rot

/-- Unroll/rotate segments, pushing `leftPiece` onto the preceding literal `acc` and
    prepending `rightPiece` onto the following literal. -/
def unrollSegs : List Nat → List (List Nat × List Nat) → List UnrollSpec →
    List Nat × List (List Nat × List Nat)
  | acc, [], _ => (acc, [])
  | acc, (W, L) :: rest, sp :: sps =>
      let (L', rest') := unrollSegs (rightPiece W sp ++ L) rest sps
      (acc ++ leftPiece W sp, (rotBlock W sp, L') :: rest')
  | acc, segs, [] => (acc, segs)

/-- Unroll/rotate an entire `MState` using per-band specifications `sps`. -/
def unrollState (st : MState) (sps : List UnrollSpec) : MState :=
  let (h', s') := unrollSegs st.head st.segs sps
  ⟨h', s', st.mid⟩

/-- Validity of `sps` relative to `segs`: matching lengths and valid rotation indices. -/
def specsOK : List (List Nat × List Nat) → List UnrollSpec → Bool
  | [], [] => true
  | (W, _) :: rest, sp :: sps =>
      decide (W ≠ []) && decide (sp.rot < W.length) && specsOK rest sps
  | _, _ => false

/-! ## Basic list/repetition identities -/

theorem rp_add (W : List Nat) : ∀ a b, rp W (a + b) = rp W a ++ rp W b
  | 0, b => by simp [rp]
  | a + 1, b => by
      rw [Nat.succ_add, rp_succ, rp_succ, rp_add W a b, List.append_assoc]

theorem rp_rot (A B : List Nat) : ∀ r, rp (A ++ B) (r + 1) = A ++ (rp (B ++ A) r ++ B)
  | 0 => by simp [rp]
  | r + 1 => by
      have ih := rp_rot A B r
      calc rp (A ++ B) (r + 2)
          = (A ++ B) ++ rp (A ++ B) (r + 1) := rfl
        _ = (A ++ B) ++ (A ++ (rp (B ++ A) r ++ B)) := by rw [ih]
        _ = A ++ ((B ++ A) ++ (rp (B ++ A) r ++ B)) := by simp [List.append_assoc]
        _ = A ++ (rp (B ++ A) (r + 1) ++ B) := by simp [rp_succ, List.append_assoc]

theorem rp_unroll (W : List Nat) (sp : UnrollSpec) (n : Nat)
    (hn : sp.sub ≤ n) :
    rp W n = leftPiece W sp ++ (rp (rotBlock W sp) (n - sp.sub) ++ rightPiece W sp) := by
  unfold leftPiece rightPiece rotBlock UnrollSpec.sub at *
  by_cases hr : sp.rot = 0
  · simp only [hr, if_true, Nat.add_zero, List.append_nil, List.nil_append] at hn ⊢
    have hsplit : n = sp.uL + ((n - (sp.uL + sp.uR)) + sp.uR) := by omega
    calc rp W n
        = rp W (sp.uL + ((n - (sp.uL + sp.uR)) + sp.uR)) := congrArg (rp W) hsplit
      _ = rp W sp.uL ++ (rp W (n - (sp.uL + sp.uR)) ++ rp W sp.uR) := by rw [rp_add, rp_add]
  · simp only [hr, if_false] at hn ⊢
    have hW : W = W.take sp.rot ++ W.drop sp.rot := (List.take_append_drop sp.rot W).symm
    have hsplit : n = sp.uL + ((n - (sp.uL + sp.uR + 1) + 1) + sp.uR) := by omega
    have hrot_eq : rp W (n - (sp.uL + sp.uR + 1) + 1) =
        W.take sp.rot ++ (rp (W.drop sp.rot ++ W.take sp.rot) (n - (sp.uL + sp.uR + 1)) ++ W.drop sp.rot) := by
      calc rp W (n - (sp.uL + sp.uR + 1) + 1)
          = rp (W.take sp.rot ++ W.drop sp.rot) (n - (sp.uL + sp.uR + 1) + 1) := by rw [← hW]
        _ = W.take sp.rot ++ (rp (W.drop sp.rot ++ W.take sp.rot) (n - (sp.uL + sp.uR + 1)) ++ W.drop sp.rot) :=
            rp_rot (W.take sp.rot) (W.drop sp.rot) (n - (sp.uL + sp.uR + 1))
    calc rp W n
        = rp W (sp.uL + ((n - (sp.uL + sp.uR + 1) + 1) + sp.uR)) := congrArg (rp W) hsplit
      _ = rp W sp.uL ++ (rp W (n - (sp.uL + sp.uR + 1) + 1) ++ rp W sp.uR) := by rw [rp_add, rp_add]
      _ = (rp W sp.uL ++ W.take sp.rot) ++
          (rp (W.drop sp.rot ++ W.take sp.rot) (n - (sp.uL + sp.uR + 1)) ++
            (W.drop sp.rot ++ rp W sp.uR)) := by
          rw [hrot_eq]; simp [List.append_assoc]

/-- Subtract `sps.map UnrollSpec.sub` coordinatewise from `ns`. -/
def subVec : List Nat → List UnrollSpec → List Nat
  | [], _ => []
  | n :: ns, sp :: sps => (n - sp.sub) :: subVec ns sps
  | ns, [] => ns

/-- Coordinatewise `≥` check `sps[i].sub ≤ ns[i]` (with matching lengths). -/
def geSub : List Nat → List UnrollSpec → Prop
  | [], [] => True
  | n :: ns, sp :: sps => sp.sub ≤ n ∧ geSub ns sps
  | _, _ => False

theorem evalSegs_unroll :
    ∀ (acc : List Nat) (segs : List (List Nat × List Nat)) (sps : List UnrollSpec) (ns : List Nat),
      specsOK segs sps = true → geSub ns sps →
      acc ++ evalSegs segs ns =
        (unrollSegs acc segs sps).1 ++ evalSegs (unrollSegs acc segs sps).2 (subVec ns sps)
  | acc, [], [], [], _, _ => by simp [evalSegs, unrollSegs, subVec]
  | acc, [], [], _ :: _, _, hge => by simp [geSub] at hge
  | acc, [], _ :: _, _, hok, _ => by simp [specsOK] at hok
  | acc, _ :: _, [], _, hok, _ => by simp [specsOK] at hok
  | acc, (W, L) :: rest, sp :: sps, [], _, hge => by simp [geSub] at hge
  | acc, (W, L) :: rest, sp :: sps, n :: ns, hok, hge => by
      simp only [specsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, _⟩, hrest⟩ := hok
      obtain ⟨hsub, hge'⟩ := hge
      simp only [unrollSegs, evalSegs, subVec]
      have hru := rp_unroll W sp n hsub
      have ih := evalSegs_unroll (rightPiece W sp ++ L) rest sps ns hrest hge'
      rw [hru]
      simp only [List.append_assoc] at ih ⊢
      rw [ih]

theorem evalHalf_unroll (st : MState) (sps : List UnrollSpec) (ns : List Nat)
    (hok : specsOK st.segs sps = true) (hge : geSub ns sps) :
    evalHalf st ns = evalHalf (unrollState st sps) (subVec ns sps) := by
  unfold evalHalf unrollState
  exact evalSegs_unroll st.head st.segs sps ns hok hge

theorem evalTmpl_unroll (st : MState) (sps : List UnrollSpec) (ns : List Nat)
    (hok : specsOK st.segs sps = true) (hge : geSub ns sps) :
    evalTmpl st ns = evalTmpl (unrollState st sps) (subVec ns sps) := by
  unfold evalTmpl
  rw [evalHalf_unroll st sps ns hok hge]
  rfl

/-- Length of `unrollSegs` segments is preserved. -/
theorem length_unrollSegs :
    ∀ (acc : List Nat) (segs : List (List Nat × List Nat)) (sps : List UnrollSpec),
      (unrollSegs acc segs sps).2.length = segs.length
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | acc, (W, L) :: rest, sp :: sps => by
      simp only [unrollSegs, List.length_cons]
      exact congrArg Nat.succ (length_unrollSegs (rightPiece W sp ++ L) rest sps)

theorem length_subVec :
    ∀ (ns : List Nat) (sps : List UnrollSpec),
      ns.length = sps.length → (subVec ns sps).length = ns.length
  | [], [], _ => rfl
  | _ :: ns, _ :: sps, h => by
      simp only [subVec, List.length_cons] at h ⊢
      exact congrArg Nat.succ (length_subVec ns sps (by omega))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_geSub :
    ∀ (ns : List Nat) (sps : List UnrollSpec), geSub ns sps → ns.length = sps.length
  | [], [], _ => rfl
  | _ :: ns, _ :: sps, ⟨_, h⟩ => congrArg Nat.succ (length_geSub ns sps h)
  | [], _ :: _, h => by simp [geSub] at h
  | _ :: _, [], h => by simp [geSub] at h

theorem length_specsOK :
    ∀ (segs : List (List Nat × List Nat)) (sps : List UnrollSpec),
      specsOK segs sps = true → segs.length = sps.length
  | [], [], _ => rfl
  | _ :: rest, _ :: sps, h => by
      simp only [specsOK, Bool.and_eq_true] at h
      exact congrArg Nat.succ (length_specsOK rest sps h.2)
  | [], _ :: _, h => by simp [specsOK] at h
  | _ :: _, [], h => by simp [specsOK] at h

/-- Add `sps.map UnrollSpec.sub` coordinatewise to `rs`. -/
def addVec : List Nat → List UnrollSpec → List Nat
  | [], _ => []
  | r :: rs, sp :: sps => (r + sp.sub) :: addVec rs sps
  | rs, [] => rs

theorem geSub_addVec :
    ∀ (rs : List Nat) (sps : List UnrollSpec),
      rs.length = sps.length → geSub (addVec rs sps) sps
  | [], [], _ => trivial
  | r :: rs, sp :: sps, h => by
      simp only [addVec, geSub]
      exact ⟨Nat.le_add_left _ _, geSub_addVec rs sps (by simpa using h)⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem subVec_addVec :
    ∀ (rs : List Nat) (sps : List UnrollSpec),
      rs.length = sps.length → subVec (addVec rs sps) sps = rs
  | [], [], _ => rfl
  | r :: rs, sp :: sps, h => by
      simp only [addVec, subVec, Nat.add_sub_cancel]
      rw [subVec_addVec rs sps (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem evalTmpl_pack (st : MState) (sps : List UnrollSpec) (rs : List Nat)
    (hok : specsOK st.segs sps = true) (hlen : rs.length = sps.length) :
    evalTmpl (unrollState st sps) rs = evalTmpl st (addVec rs sps) := by
  have h := evalTmpl_unroll st sps (addVec rs sps) hok (geSub_addVec rs sps hlen)
  rw [subVec_addVec rs sps hlen] at h
  exact h.symm

end MultiCounterJunction
