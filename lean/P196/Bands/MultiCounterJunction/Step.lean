import P196.Bands.MultiCounterJunction.Defs
import P196.Bands.Lattice.Digits

/-!
# Exact one-step reverse-and-add dynamics for aligned multi-counter templates

Given a base `b ≥ 2` and an aligned `MState` (after unrolling/rotation), this file defines the
executable one-step evaluator `stepAligned b st` returning:
  * the next `MState`,
  * the overflow bit `γ ∈ {0, 1}`,
  * a Boolean `alignedOK` verifying carry fixed-points on every band (both low and high passes)
    and, when `γ = 1`, shift invariance of every reversed high band,
  * a Boolean `nonPalOK` verifying non-palindromicity for every counter vector `rs`.

Main theorems (valid for ALL `rs : List Nat` with `rs.length = st.segs.length`):
  * `norm_evalTmpl` : exact base-`b` normalization of `evalTmpl st rs`,
  * `digits_evalTmpl` : exact canonical digits of `val b (evalTmpl st rs)`,
  * `step_evalTmpl` : `step b (val b (evalTmpl st rs)) = val b (evalTmpl nextSt rs)`,
  * `not_isPal_evalTmpl` : `¬ IsPal b (val b (evalTmpl st rs))`.

Every band may be absorbing or neutral; arbitrary `d = st.segs.length ≥ 0` counters are handled
uniformly without matrix multiplication in the kernel.
-/

namespace MultiCounterJunction

open Agent120.Neutral LatticeBand

/-- Forward (low-side) normalization of `segs`. Returns normalized segments, exit carry, and
    whether every band's carry is a fixed point. -/
def normSegsL (b : Nat) : List (List Nat × List Nat) → Nat →
    List (List Nat × List Nat) × Nat × Bool
  | [], c => ([], c, true)
  | (W, L) :: rest, c =>
      let rW := norm b W c
      let okW := decide (rW.2 = c)
      let rL := norm b L c
      let (rest', cEnd, okRest) := normSegsL b rest rL.2
      ((rW.1, rL.1) :: rest', cEnd, okW && okRest)

/-- High-side normalization of `(evalSegs segs ns).reverse`, returning the reversed digit segments
    in forward order, exit carry, and whether every reversed band's carry is a fixed point. -/
def normSegsH (b : Nat) : List (List Nat × List Nat) → Nat →
    List (List Nat × List Nat) × Nat × Bool
  | [], c => ([], c, true)
  | (W, L) :: rest, c =>
      let (rest', c1, okRest) := normSegsH b rest c
      let rL := norm b L.reverse c1
      let rW := norm b W.reverse rL.2
      let okW := decide (rW.2 = rL.2)
      ((rW.1.reverse, rL.1.reverse) :: rest', rL.2, okRest && okW)

/-- Right-shift a list by 1 position, feeding `z` in at the head and returning `(shifted, last)`. -/
def shift1 (z : Nat) : List Nat → List Nat × Nat
  | [] => ([], z)
  | a :: as =>
      let (bs, last) := shift1 a as
      (z :: bs, last)

/-- Shift reversed high-side segments by 1 position (for `γ = 1`). Checks that each band `U`
    satisfies `(shift1 z U).2 = z`, so `z :: rp U r = rp SU r ++ [z]` for all `r`. -/
def shiftSegs (z : Nat) : List (List Nat × List Nat) →
    List (List Nat × List Nat) × Nat × Bool
  | [] => ([], z, true)
  | (U, R) :: rest =>
      let (SU, zU) := shift1 z U
      let (SR, zR) := shift1 z R
      let (rest', zEnd, okRest) := shiftSegs zR rest
      ((SU, SR) :: rest', zEnd, decide (zU = z) && okRest)

/-- Pointwise addition of aligned segment lists. -/
def zipSegs : List (List Nat × List Nat) → List (List Nat × List Nat) → List (List Nat × List Nat)
  | (W1, L1) :: r1, (W2, L2) :: r2 =>
      (List.zipWith (· + ·) W1 W2, List.zipWith (· + ·) L1 L2) :: zipSegs r1 r2
  | _, _ => []

/-- Equal-length predicate on two segment lists. -/
def sameLenSegs : List (List Nat × List Nat) → List (List Nat × List Nat) → Prop
  | [], [] => True
  | (W1, L1) :: r1, (W2, L2) :: r2 =>
      W1.length = W2.length ∧ L1.length = L2.length ∧ sameLenSegs r1 r2
  | _, _ => False

/-- Checks whether some literal block differs between two aligned segment lists. -/
def diffSegs : List (List Nat × List Nat) → List (List Nat × List Nat) → Bool
  | (_, L1) :: r1, (_, L2) :: r2 => decide (L1 ≠ L2) || diffSegs r1 r2
  | _, _ => false

/-- Append a single value to the end of the last literal block of `segs`. -/
def appendLastSegs (v : Nat) : List (List Nat × List Nat) → List (List Nat × List Nat)
  | [] => []
  | [(W, L)] => [(W, L ++ [v])]
  | s :: s2 :: rest => s :: appendLastSegs v (s2 :: rest)

/-- Append a single value to the end of the half-word of an `MState` (and clear `mid`). -/
def appendEnd (st : MState) (v : Nat) : MState :=
  match st.segs with
  | [] => ⟨st.head ++ [v], [], none⟩
  | s :: rest => ⟨st.head, appendLastSegs v (s :: rest), none⟩

/-- Coefficient upper bound `≤ 2(b-1)` for all entries of a template. -/
def listBound (b : Nat) (xs : List Nat) : Bool :=
  xs.all (fun v => decide (v ≤ 2 * (b - 1)))

def segsBound (b : Nat) : List (List Nat × List Nat) → Bool
  | [] => true
  | (W, L) :: rest => listBound b W && listBound b L && segsBound b rest

def stateBound (b : Nat) (st : MState) : Bool :=
  listBound b st.head && segsBound b st.segs &&
    match st.mid with
    | none => true
    | some c => decide (c ≤ 2 * (b - 1))

/-- Result of executing one aligned step on `st`. -/
structure AlignedResult where
  nextSt    : MState
  gam       : Nat
  alignedOK : Bool
  nonPalOK  : Bool
  deriving DecidableEq, Repr

/-- Helper for `stepAligned` parameterized by the already-computed intermediate normalization pieces. -/
def stepAlignedAux (rH0_1 : List Nat) (dSegsL : List (List Nat × List Nat)) (okL : Bool)
    (dMid : Option Nat) (dSegsH : List (List Nat × List Nat)) (okH : Bool)
    (rh0 : List Nat) (gam : Nat) : AlignedResult :=
  if gam = 0 then
    let nextHead := List.zipWith (· + ·) rH0_1 rh0
    let nextSegs := zipSegs dSegsL dSegsH
    let nextMid := dMid.map (fun d => 2 * d)
    let np := decide (rH0_1 ≠ rh0) || diffSegs dSegsL dSegsH
    ⟨⟨nextHead, nextSegs, nextMid⟩, 0, okL && okH, np⟩
  else
    let (sh0, z0) := shift1 1 rh0
    let (sSegsH, zEnd, okSh) := shiftSegs z0 dSegsH
    let nextHead := List.zipWith (· + ·) rH0_1 sh0
    let nextSegs := zipSegs dSegsL sSegsH
    let baseNp := decide (rH0_1 ≠ sh0) || diffSegs dSegsL sSegsH
    match dMid with
    | none =>
        ⟨⟨nextHead, nextSegs, some (2 * zEnd)⟩, gam, okL && okH && okSh, baseNp⟩
    | some dm =>
        let baseSt : MState := ⟨nextHead, nextSegs, none⟩
        ⟨appendEnd baseSt (dm + zEnd), gam, okL && okH && okSh, baseNp || decide (dm ≠ zEnd)⟩

/-- Executable aligned one-step evaluator. -/
def stepAligned (b : Nat) (st : MState) : AlignedResult :=
  let rH0 := norm b st.head 0
  let resL := normSegsL b st.segs rH0.2
  let dMid := match st.mid with | none => none | some x => some ((x + resL.2.1) % b)
  let cHi0 := match st.mid with | none => resL.2.1 | some x => (x + resL.2.1) / b
  let resH := normSegsH b st.segs cHi0
  let rHR0 := norm b st.head.reverse resH.2.1
  stepAlignedAux rH0.1 resL.1 resL.2.2 dMid resH.1 resH.2.2 rHR0.1.reverse rHR0.2

/-! ## Normalization lemmas -/

theorem listBound_sound {b : Nat} {xs : List Nat} (h : listBound b xs = true) :
    ∀ v ∈ xs, v ≤ 2 * (b - 1) := by
  simp only [listBound, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem rp_bound {b : Nat} {W : List Nat} (hW : ∀ v ∈ W, v ≤ 2 * (b - 1)) :
    ∀ n v, v ∈ rp W n → v ≤ 2 * (b - 1)
  | 0, _, hv => by simp [rp] at hv
  | n + 1, v, hv => by
      simp only [rp_succ, List.mem_append] at hv
      rcases hv with h1 | h2
      · exact hW v h1
      · exact rp_bound hW n v h2

theorem evalSegs_bound {b : Nat} :
    ∀ (segs : List (List Nat × List Nat)) (ns : List Nat),
      segsBound b segs = true → ∀ v ∈ evalSegs segs ns, v ≤ 2 * (b - 1)
  | [], _, _, _, hv => by simp [evalSegs] at hv
  | (_, _) :: _, [], _, _, hv => by simp [evalSegs] at hv
  | (W, L) :: rest, n :: ns, hok, v, hv => by
      simp only [segsBound, Bool.and_eq_true] at hok
      obtain ⟨⟨hW, hL⟩, hR⟩ := hok
      simp only [evalSegs, List.mem_append] at hv
      rcases hv with h1 | h2 | h3
      · exact rp_bound (listBound_sound hW) n v h1
      · exact listBound_sound hL v h2
      · exact evalSegs_bound rest ns hR v h3

theorem evalTmpl_bound {b : Nat} {st : MState} (h : stateBound b st = true) (ns : List Nat) :
    ∀ v ∈ evalTmpl st ns, v ≤ 2 * (b - 1) := by
  simp only [stateBound, Bool.and_eq_true] at h
  obtain ⟨⟨hHead, hSegs⟩, hMid⟩ := h
  have hHalf : ∀ v ∈ evalHalf st ns, v ≤ 2 * (b - 1) := by
    intro v hv
    simp only [evalHalf, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact listBound_sound hHead v h1
    · exact evalSegs_bound st.segs ns hSegs v h2
  intro v hv
  simp only [evalTmpl, List.mem_append] at hv
  rcases hv with h1 | h2 | h3
  · exact hHalf v h1
  · cases hm : st.mid with
    | none => simp [hm, optList] at h2
    | some c =>
        simp only [hm, optList, List.mem_singleton] at h2
        simp only [hm, decide_eq_true_eq] at hMid
        subst h2; exact hMid
  · exact hHalf v (List.mem_reverse.mp h3)

theorem norm_evalSegsL (b : Nat) :
    ∀ (segs : List (List Nat × List Nat)) (c : Nat) (ns : List Nat),
      (normSegsL b segs c).2.2 = true → ns.length = segs.length →
      norm b (evalSegs segs ns) c =
        (evalSegs (normSegsL b segs c).1 ns, (normSegsL b segs c).2.1)
  | [], _, [], _, _ => by simp [normSegsL, evalSegs]
  | [], _, _ :: _, _, hlen => by simp at hlen
  | _ :: _, _, [], _, hlen => by simp at hlen
  | (W, L) :: rest, c, n :: ns, hok, hlen => by
      simp only [normSegsL, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      obtain ⟨hfix, hrest⟩ := hok
      have hlen' : ns.length = rest.length := by simpa using hlen
      have ih := norm_evalSegsL b rest (norm b L c).2 ns hrest hlen'
      simp only [evalSegs]
      rw [norm_append, norm_append, norm_rp_fix hfix n, ih]

theorem norm_evalSegs_reverse (b : Nat) :
    ∀ (segs : List (List Nat × List Nat)) (c : Nat) (ns : List Nat),
      (normSegsH b segs c).2.2 = true → ns.length = segs.length →
      norm b (evalSegs segs ns).reverse c =
        ((evalSegs (normSegsH b segs c).1 ns).reverse, (normSegsH b segs c).2.1)
  | [], _, [], _, _ => by simp [normSegsH, evalSegs]
  | [], _, _ :: _, _, hlen => by simp at hlen
  | _ :: _, _, [], _, hlen => by simp at hlen
  | (W, L) :: rest, c, n :: ns, hok, hlen => by
      simp only [normSegsH, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      obtain ⟨hrest, hfix⟩ := hok
      have hlen' : ns.length = rest.length := by simpa using hlen
      have ih := norm_evalSegs_reverse b rest c ns hrest hlen'
      simp only [evalSegs, List.reverse_append, reverse_rp, List.reverse_reverse]
      rw [norm_append, norm_append, ih, norm_rp_fix hfix n]

theorem length_normSegsL (b : Nat) :
    ∀ (segs : List (List Nat × List Nat)) (c : Nat),
      (normSegsL b segs c).1.length = segs.length
  | [], _ => rfl
  | (_, _) :: rest, _ => congrArg Nat.succ (length_normSegsL b rest _)

theorem length_normSegsH (b : Nat) :
    ∀ (segs : List (List Nat × List Nat)) (c : Nat),
      (normSegsH b segs c).1.length = segs.length
  | [], _ => rfl
  | (_, _) :: rest, _ => congrArg Nat.succ (length_normSegsH b rest _)

theorem sameLen_normSegs (b : Nat) :
    ∀ (segs : List (List Nat × List Nat)) (cL cH : Nat),
      sameLenSegs (normSegsL b segs cL).1 (normSegsH b segs cH).1
  | [], _, _ => trivial
  | (W, L) :: rest, cL, cH => by
      simp only [normSegsL, normSegsH, sameLenSegs]
      refine ⟨?_, ?_, sameLen_normSegs b rest _ cH⟩
      · simp [norm_length]
      · simp [norm_length]

/-! ## Shift lemmas (`γ = 1`) -/

theorem shift1_spec (z : Nat) :
    ∀ xs : List Nat, z :: xs = (shift1 z xs).1 ++ [(shift1 z xs).2]
  | [] => rfl
  | a :: as => by
      simp only [shift1, List.cons_append]
      exact congrArg (List.cons z) (shift1_spec a as)

theorem shift1_length (z : Nat) :
    ∀ xs : List Nat, (shift1 z xs).1.length = xs.length
  | [] => rfl
  | a :: as => by
      simp only [shift1, List.length_cons]
      exact congrArg Nat.succ (shift1_length a as)

theorem shift_rp (z : Nat) (U SU : List Nat) (h : z :: U = SU ++ [z]) :
    ∀ r, z :: rp U r = rp SU r ++ [z]
  | 0 => rfl
  | r + 1 => by
      calc z :: rp U (r + 1)
          = (z :: U) ++ rp U r := rfl
        _ = (SU ++ [z]) ++ rp U r := by rw [h]
        _ = SU ++ (z :: rp U r) := by simp [List.append_assoc]
        _ = SU ++ (rp SU r ++ [z]) := by rw [shift_rp z U SU h r]
        _ = rp SU (r + 1) ++ [z] := by simp [rp_succ, List.append_assoc]

theorem shift_evalSegs :
    ∀ (z : Nat) (segs : List (List Nat × List Nat)) (ns : List Nat),
      (shiftSegs z segs).2.2 = true → ns.length = segs.length →
      z :: evalSegs segs ns =
        evalSegs (shiftSegs z segs).1 ns ++ [(shiftSegs z segs).2.1]
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, hlen => by simp at hlen
  | _, _ :: _, [], _, hlen => by simp at hlen
  | z, (U, R) :: rest, n :: ns, hok, hlen => by
      simp only [shiftSegs, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      obtain ⟨hzU, hrest⟩ := hok
      have hlen' : ns.length = rest.length := by simpa using hlen
      have hU : z :: U = (shift1 z U).1 ++ [z] := by
        have h1 := shift1_spec z U
        rw [hzU] at h1; exact h1
      have hR := shift1_spec z R
      have ih := shift_evalSegs (shift1 z R).2 rest ns hrest hlen'
      simp only [evalSegs]
      calc z :: (rp U n ++ (R ++ evalSegs rest ns))
          = (z :: rp U n) ++ (R ++ evalSegs rest ns) := rfl
        _ = (rp (shift1 z U).1 n ++ [z]) ++ (R ++ evalSegs rest ns) := by rw [shift_rp z U _ hU n]
        _ = rp (shift1 z U).1 n ++ ((z :: R) ++ evalSegs rest ns) := by simp [List.append_assoc]
        _ = rp (shift1 z U).1 n ++ (((shift1 z R).1 ++ [(shift1 z R).2]) ++ evalSegs rest ns) := by rw [hR]
        _ = rp (shift1 z U).1 n ++ ((shift1 z R).1 ++ ((shift1 z R).2 :: evalSegs rest ns)) := by simp [List.append_assoc]
        _ = rp (shift1 z U).1 n ++ ((shift1 z R).1 ++ (evalSegs (shiftSegs (shift1 z R).2 rest).1 ns ++ [(shiftSegs (shift1 z R).2 rest).2.1])) := by rw [ih]
        _ = (rp (shift1 z U).1 n ++ ((shift1 z R).1 ++ evalSegs (shiftSegs (shift1 z R).2 rest).1 ns)) ++ [(shiftSegs (shift1 z R).2 rest).2.1] := by simp [List.append_assoc]

theorem sameLen_shiftSegs :
    ∀ (z : Nat) (s1 s2 : List (List Nat × List Nat)),
      sameLenSegs s1 s2 → sameLenSegs s1 (shiftSegs z s2).1
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => by simp [sameLenSegs] at h
  | _, _ :: _, [], h => by simp [sameLenSegs] at h
  | z, (W1, L1) :: r1, (U, R) :: r2, ⟨hW, hL, hRest⟩ => by
      simp only [shiftSegs, sameLenSegs]
      exact ⟨by rw [shift1_length]; exact hW, by rw [shift1_length]; exact hL,
        sameLen_shiftSegs (shift1 z R).2 r1 r2 hRest⟩

/-! ## Pairing and non-palindromicity lemmas -/

theorem length_evalSegs_eq :
    ∀ (s1 s2 : List (List Nat × List Nat)) (ns : List Nat),
      sameLenSegs s1 s2 → ns.length = s1.length →
      (evalSegs s1 ns).length = (evalSegs s2 ns).length
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => by simp at h
  | [], _ :: _, _, h, _ => by simp [sameLenSegs] at h
  | _ :: _, [], _, h, _ => by simp [sameLenSegs] at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | (W1, L1) :: r1, (W2, L2) :: r2, n :: ns, ⟨hW, hL, hRest⟩, hlen => by
      simp only [evalSegs, List.length_append, length_rp]
      have ih := length_evalSegs_eq r1 r2 ns hRest (by simpa using hlen)
      rw [hW, hL, ih]

theorem zipWith_add_rp (W1 W2 : List Nat) (h : W1.length = W2.length) :
    ∀ n, List.zipWith (· + ·) (rp W1 n) (rp W2 n) = rp (List.zipWith (· + ·) W1 W2) n
  | 0 => rfl
  | n + 1 => by
      simp only [rp_succ]
      rw [List.zipWith_append h, zipWith_add_rp W1 W2 h n]

theorem zipWith_add_evalSegs :
    ∀ (s1 s2 : List (List Nat × List Nat)) (ns : List Nat),
      sameLenSegs s1 s2 → ns.length = s1.length →
      List.zipWith (· + ·) (evalSegs s1 ns) (evalSegs s2 ns) = evalSegs (zipSegs s1 s2) ns
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => by simp at h
  | [], _ :: _, _, h, _ => by simp [sameLenSegs] at h
  | _ :: _, [], _, h, _ => by simp [sameLenSegs] at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | (W1, L1) :: r1, (W2, L2) :: r2, n :: ns, ⟨hW, hL, hRest⟩, hlen => by
      simp only [evalSegs, zipSegs]
      have hlen1 : (rp W1 n).length = (rp W2 n).length := by simp [length_rp, hW]
      rw [List.zipWith_append hlen1, List.zipWith_append hL,
        zipWith_add_rp W1 W2 hW n, zipWith_add_evalSegs r1 r2 ns hRest (by simpa using hlen)]

theorem evalSegs_ne_of_diffSegs :
    ∀ (s1 s2 : List (List Nat × List Nat)) (ns : List Nat),
      sameLenSegs s1 s2 → ns.length = s1.length → diffSegs s1 s2 = true →
      evalSegs s1 ns ≠ evalSegs s2 ns
  | [], [], _, _, _, hdiff => by simp [diffSegs] at hdiff
  | [], _ :: _, _, h, _, _ => by simp [sameLenSegs] at h
  | _ :: _, [], _, h, _, _ => by simp [sameLenSegs] at h
  | _ :: _, _ :: _, [], _, hlen, _ => by simp at hlen
  | (W1, L1) :: r1, (W2, L2) :: r2, n :: ns, ⟨hW, hL, hRest⟩, hlen, hdiff => by
      simp only [diffSegs, Bool.or_eq_true, decide_eq_true_eq] at hdiff
      intro heq
      simp only [evalSegs] at heq
      have hlen1 : (rp W1 n).length = (rp W2 n).length := by simp [length_rp, hW]
      have h2 := (List.append_inj heq hlen1).2
      have h3 := List.append_inj h2 hL
      rcases hdiff with hLne | hRdiff
      · exact hLne h3.1
      · exact evalSegs_ne_of_diffSegs r1 r2 ns hRest (by simpa using hlen) hRdiff h3.2

theorem evalSegs_appendLastSegs (v : Nat) :
    ∀ (segs : List (List Nat × List Nat)) (ns : List Nat),
      segs ≠ [] → ns.length = segs.length →
      evalSegs (appendLastSegs v segs) ns = evalSegs segs ns ++ [v]
  | [], _, hne, _ => absurd rfl hne
  | [(_, _)], [n], _, _ => by simp [appendLastSegs, evalSegs, List.append_assoc]
  | [(_, _)], [], _, hlen => by simp at hlen
  | [(_, _)], _ :: _ :: _, _, hlen => by simp at hlen
  | (W, L) :: s2 :: rest, n :: ns, _, hlen => by
      simp only [appendLastSegs, evalSegs]
      have ih := evalSegs_appendLastSegs v (s2 :: rest) ns (by simp) (by simpa using hlen)
      rw [ih]; simp [List.append_assoc]
  | _ :: _ :: _, [], _, hlen => by simp at hlen

theorem evalHalf_appendEnd (st : MState) (v : Nat) (ns : List Nat)
    (hlen : ns.length = st.segs.length) :
    evalHalf (appendEnd st v) ns = evalHalf st ns ++ [v] := by
  unfold appendEnd evalHalf
  cases hsegs : st.segs with
  | nil =>
      simp only [hsegs, List.length_nil] at hlen ⊢
      simp [evalSegs]
  | cons s rest =>
      simp only [hsegs, List.length_cons] at hlen ⊢
      rw [evalSegs_appendLastSegs v (s :: rest) ns (by simp) hlen, List.append_assoc]

/-! ## Exact step and non-palindromicity theorems -/

/-- Exact normalization of `evalTmpl st rs` for every counter vector `rs`. -/
theorem norm_evalTmpl (b : Nat) (st : MState) (rs : List Nat)
    (hL : (normSegsL b st.segs (norm b st.head 0).2).2.2 = true)
    (hH : (normSegsH b st.segs
      (match st.mid with
        | none => (normSegsL b st.segs (norm b st.head 0).2).2.1
        | some x => (x + (normSegsL b st.segs (norm b st.head 0).2).2.1) / b)).2.2 = true)
    (hlen : rs.length = st.segs.length) :
    let rH0 := norm b st.head 0
    let resL := normSegsL b st.segs rH0.2
    let dMid := match st.mid with | none => none | some x => some ((x + resL.2.1) % b)
    let cHi0 := match st.mid with | none => resL.2.1 | some x => (x + resL.2.1) / b
    let resH := normSegsH b st.segs cHi0
    let rHR0 := norm b st.head.reverse resH.2.1
    norm b (evalTmpl st rs) 0 =
      ((rH0.1 ++ evalSegs resL.1 rs) ++ (optList dMid ++ (rHR0.1.reverse ++ evalSegs resH.1 rs).reverse),
       rHR0.2) := by
  dsimp only
  unfold evalTmpl evalHalf
  rw [List.reverse_append, norm_append, norm_append, norm_append, norm_append]
  rw [norm_evalSegsL b st.segs (norm b st.head 0).2 rs hL hlen]
  have hmid : norm b (optList st.mid) (normSegsL b st.segs (norm b st.head 0).2).2.1 =
      (optList (match st.mid with
        | none => none
        | some x => some ((x + (normSegsL b st.segs (norm b st.head 0).2).2.1) % b)),
       match st.mid with
        | none => (normSegsL b st.segs (norm b st.head 0).2).2.1
        | some x => (x + (normSegsL b st.segs (norm b st.head 0).2).2.1) / b) := by
    cases st.mid with
    | none => simp [optList]
    | some x => simp [optList, norm_cons]
  rw [hmid]
  simp only
  rw [norm_evalSegs_reverse b st.segs _ rs hH hlen]
  simp [List.reverse_append, List.append_assoc]

theorem stepAlignedAux_okLH {rH0_1 : List Nat} {dSegsL : List (List Nat × List Nat)} {okL : Bool}
    {dMid : Option Nat} {dSegsH : List (List Nat × List Nat)} {okH : Bool}
    {rh0 : List Nat} {gam : Nat}
    (hok : (stepAlignedAux rH0_1 dSegsL okL dMid dSegsH okH rh0 gam).alignedOK = true) :
    okL = true ∧ okH = true := by
  unfold stepAlignedAux at hok
  split at hok
  · simp only [Bool.and_eq_true] at hok; exact hok
  · cases dMid <;> simp only [Bool.and_eq_true] at hok <;> exact hok.1

theorem stepAlignedAux_pairs_and_np {b : Nat} {rH0_1 rh0 : List Nat}
    {dSegsL dSegsH : List (List Nat × List Nat)} {okL okH : Bool} {dMid : Option Nat}
    {gam : Nat} {N : Nat} {rs : List Nat}
    (hb : 2 ≤ b)
    (hSL : sameLenSegs dSegsL dSegsH)
    (hlenH0 : rH0_1.length = rh0.length)
    (hlenL : rs.length = dSegsL.length)
    (hlenH : rs.length = dSegsH.length)
    (hdig : digits b N =
      if gam = 0 then (rH0_1 ++ evalSegs dSegsL rs) ++ (optList dMid ++ (rh0 ++ evalSegs dSegsH rs).reverse)
      else ((rH0_1 ++ evalSegs dSegsL rs) ++ (optList dMid ++ (rh0 ++ evalSegs dSegsH rs).reverse)) ++ [1])
    (hok : (stepAlignedAux rH0_1 dSegsL okL dMid dSegsH okH rh0 gam).alignedOK = true)
    (hnp : (stepAlignedAux rH0_1 dSegsL okL dMid dSegsH okH rh0 gam).nonPalOK = true) :
    ¬ IsPal b N ∧
      step b N = val b (evalTmpl (stepAlignedAux rH0_1 dSegsL okL dMid dSegsH okH rh0 gam).nextSt rs) := by
  let halfL := rH0_1 ++ evalSegs dSegsL rs
  let halfR := rh0 ++ evalSegs dSegsH rs
  have hlenHalf : halfL.length = halfR.length := by
    simp only [halfL, halfR, List.length_append]
    rw [hlenH0, length_evalSegs_eq dSegsL dSegsH rs hSL hlenL]
  unfold stepAlignedAux at hok hnp ⊢
  by_cases hg : gam = 0
  · simp only [hg, if_true] at hdig hok hnp ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnp
    have hrev0 : (halfL ++ (optList dMid ++ halfR.reverse)).reverse =
        halfR ++ (optList dMid ++ halfL.reverse) := by
      cases dMid <;> simp [optList, List.reverse_append, List.append_assoc]
    have hLneR : halfL ≠ halfR := by
      intro heq
      have hsplit := List.append_inj heq hlenH0
      rcases hnp with hne0 | hdiff
      · exact hne0 hsplit.1
      · exact evalSegs_ne_of_diffSegs dSegsL dSegsH rs hSL hlenL hdiff hsplit.2
    refine ⟨?_, ?_⟩
    · unfold IsPal
      rw [hdig, hrev0]
      intro hpal
      exact hLneR (List.append_inj hpal hlenHalf).1
    · rw [step_eq_val_pairs b hb, hdig]
      congr 1
      unfold pairs
      rw [hrev0, List.zipWith_append hlenHalf, List.zipWith_append (rfl : (optList dMid).length = (optList dMid).length)]
      have hzipHalf : List.zipWith (· + ·) halfL halfR =
          List.zipWith (· + ·) rH0_1 rh0 ++ evalSegs (zipSegs dSegsL dSegsH) rs := by
        simp only [halfL, halfR]
        rw [List.zipWith_append hlenH0, zipWith_add_evalSegs dSegsL dSegsH rs hSL hlenL]
      have hzipSwap : List.zipWith (· + ·) halfR.reverse halfL.reverse =
          (List.zipWith (· + ·) halfL halfR).reverse :=
        zipWith_add_reverse_swap halfL halfR hlenHalf
      have hzipMid : List.zipWith (· + ·) (optList dMid) (optList dMid) =
          optList (dMid.map (fun d => 2 * d)) := by
        cases dMid with
        | none => rfl
        | some dm => simp [optList]; omega
      rw [hzipSwap, hzipHalf, hzipMid]
      rfl
  · simp only [hg, if_false] at hdig hok hnp ⊢
    let sh0 := (shift1 1 rh0).1
    let z0 := (shift1 1 rh0).2
    let sSegsH := (shiftSegs z0 dSegsH).1
    let zEnd := (shiftSegs z0 dSegsH).2.1
    let okSh := (shiftSegs z0 dSegsH).2.2
    have hokSh : okSh = true := by
      cases dMid <;> simp only [Bool.and_eq_true] at hok <;> exact hok.2
    let sHalfR := sh0 ++ evalSegs sSegsH rs
    have hshift : 1 :: halfR = sHalfR ++ [zEnd] := by
      have h1 := shift1_spec 1 rh0
      have h2 := shift_evalSegs z0 dSegsH rs hokSh hlenH
      calc 1 :: (rh0 ++ evalSegs dSegsH rs)
          = (1 :: rh0) ++ evalSegs dSegsH rs := rfl
        _ = (sh0 ++ [z0]) ++ evalSegs dSegsH rs := by rw [h1]
        _ = sh0 ++ (z0 :: evalSegs dSegsH rs) := by simp [List.append_assoc]
        _ = sh0 ++ (evalSegs sSegsH rs ++ [zEnd]) := by rw [h2]
        _ = (sh0 ++ evalSegs sSegsH rs) ++ [zEnd] := by simp [List.append_assoc]
    have hrevHalf : halfR.reverse ++ [1] = zEnd :: sHalfR.reverse := by
      have h := congrArg List.reverse hshift
      simpa [List.reverse_append] using h
    have hSLs : sameLenSegs dSegsL sSegsH := sameLen_shiftSegs z0 dSegsL dSegsH hSL
    have hlenSh0 : rH0_1.length = sh0.length := by rw [hlenH0, shift1_length]
    have hlenSHalf : halfL.length = sHalfR.length := by
      simp only [halfL, sHalfR, List.length_append]
      rw [hlenSh0, length_evalSegs_eq dSegsL sSegsH rs hSLs hlenL]
    have hzipHalf : List.zipWith (· + ·) halfL sHalfR =
        List.zipWith (· + ·) rH0_1 sh0 ++ evalSegs (zipSegs dSegsL sSegsH) rs := by
      simp only [halfL, sHalfR]
      rw [List.zipWith_append hlenSh0, zipWith_add_evalSegs dSegsL sSegsH rs hSLs hlenL]
    have hzipSwap : List.zipWith (· + ·) sHalfR.reverse halfL.reverse =
        (List.zipWith (· + ·) halfL sHalfR).reverse :=
      zipWith_add_reverse_swap halfL sHalfR hlenSHalf
    cases dMid with
    | none =>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hnp
        have hD : digits b N = halfL ++ ([zEnd] ++ sHalfR.reverse) := by
          rw [hdig]
          simp only [optList, List.nil_append, List.append_assoc]
          rw [hrevHalf]; simp [halfL, List.append_assoc]
        have hDrev : (halfL ++ ([zEnd] ++ sHalfR.reverse)).reverse =
            sHalfR ++ ([zEnd] ++ halfL.reverse) := by
          simp [List.reverse_append, List.append_assoc]
        have hLneS : halfL ≠ sHalfR := by
          intro heq
          have hsplit := List.append_inj heq hlenSh0
          rcases hnp with hne0 | hdiff
          · exact hne0 hsplit.1
          · exact evalSegs_ne_of_diffSegs dSegsL sSegsH rs hSLs hlenL hdiff hsplit.2
        refine ⟨?_, ?_⟩
        · unfold IsPal
          rw [hD, hDrev]
          intro hpal
          exact hLneS (List.append_inj hpal hlenSHalf).1
        · rw [step_eq_val_pairs b hb, hD]
          congr 1
          unfold pairs
          rw [hDrev, List.zipWith_append hlenSHalf, List.zipWith_append (by simp : [zEnd].length = [zEnd].length)]
          rw [hzipSwap, hzipHalf]
          have h2z : List.zipWith (· + ·) [zEnd] [zEnd] = [2 * zEnd] := by simp; omega
          rw [h2z]
          rfl
    | some dm =>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hnp
        have hD : digits b N = (halfL ++ [dm]) ++ (zEnd :: sHalfR.reverse) := by
          rw [hdig]
          simp only [optList, List.append_assoc]
          change rH0_1 ++ (evalSegs dSegsL rs ++ ([dm] ++ (halfR.reverse ++ [1]))) = _
          rw [hrevHalf]
          simp [halfL, List.append_assoc]
        have hDrev : ((halfL ++ [dm]) ++ (zEnd :: sHalfR.reverse)).reverse =
            (sHalfR ++ [zEnd]) ++ (dm :: halfL.reverse) := by
          simp [List.reverse_append, List.append_assoc]
        have hLneS : halfL ++ [dm] ≠ sHalfR ++ [zEnd] := by
          intro heq
          have hsp := List.append_inj heq hlenSHalf
          rcases hnp with (hne0 | hdiff) | hdm
          · exact hne0 (List.append_inj hsp.1 hlenSh0).1
          · exact evalSegs_ne_of_diffSegs dSegsL sSegsH rs hSLs hlenL hdiff
              (List.append_inj hsp.1 hlenSh0).2
          · exact hdm (by simpa using hsp.2)
        refine ⟨?_, ?_⟩
        · unfold IsPal
          rw [hD, hDrev]
          intro hpal
          exact hLneS (List.append_inj hpal (by simp [hlenSHalf])).1
        · rw [step_eq_val_pairs b hb, hD]
          congr 1
          unfold pairs
          rw [hDrev, List.zipWith_append (by simp [hlenSHalf])]
          have hfront : List.zipWith (· + ·) (halfL ++ [dm]) (sHalfR ++ [zEnd]) =
              List.zipWith (· + ·) halfL sHalfR ++ [dm + zEnd] := by
            rw [List.zipWith_append hlenSHalf]; simp
          have hback : List.zipWith (· + ·) (zEnd :: sHalfR.reverse) (dm :: halfL.reverse) =
              (List.zipWith (· + ·) halfL sHalfR ++ [dm + zEnd]).reverse := by
            simp only [List.zipWith_cons_cons, List.reverse_append]
            rw [hzipSwap, Nat.add_comm zEnd dm]
            simp
          rw [hfront, hback, hzipHalf]
          have hlenZip : rs.length = (zipSegs dSegsL sSegsH).length := by
            have hzlen : ∀ (a b : List (List Nat × List Nat)), sameLenSegs a b → (zipSegs a b).length = a.length := by
              intro a b
              induction a generalizing b with
              | nil => cases b <;> simp [sameLenSegs, zipSegs]
              | cons p a ih =>
                  cases b with
                  | nil => simp [sameLenSegs]
                  | cons q b =>
                      intro ⟨_, _, hr⟩
                      simp [zipSegs, ih b hr]
            rw [hzlen dSegsL sSegsH hSLs, hlenL]
          let baseSt : MState := ⟨List.zipWith (· + ·) rH0_1 sh0, zipSegs dSegsL sSegsH, none⟩
          have happ := evalHalf_appendEnd baseSt (dm + zEnd) rs hlenZip
          have hmidNone : (appendEnd baseSt (dm + zEnd)).mid = none := by
            unfold appendEnd; cases baseSt.segs <;> rfl
          unfold evalTmpl
          rw [hmidNone, optList, List.nil_append, happ]
          rfl

/-- Exact one-step reverse-and-add and non-palindromicity for an aligned `MState`. -/
theorem stepAligned_sound {b : Nat} {st : MState}
    (hb : 2 ≤ b)
    (hbnd : stateBound b st = true)
    (hne : st.head ≠ [])
    (hext : st.head.head? ≠ some 0)
    (hok : (stepAligned b st).alignedOK = true)
    (hnp : (stepAligned b st).nonPalOK = true)
    (rs : List Nat) (hlen : rs.length = st.segs.length) :
    ¬ IsPal b (val b (evalTmpl st rs)) ∧
      step b (val b (evalTmpl st rs)) = val b (evalTmpl (stepAligned b st).nextSt rs) := by
  unfold stepAligned at hok hnp ⊢
  dsimp only at hok hnp ⊢
  have hokLH := stepAlignedAux_okLH hok
  have hnorm := norm_evalTmpl b st rs hokLH.1 hokLH.2 hlen
  dsimp only at hnorm
  have hgam_le : (norm b st.head.reverse (normSegsH b st.segs
      (match st.mid with
        | none => (normSegsL b st.segs (norm b st.head 0).2).2.1
        | some x => (x + (normSegsL b st.segs (norm b st.head 0).2).2.1) / b)).2.1).2 ≤ 1 := by
    have h1 := norm_carry_le_one b (by omega) (evalTmpl st rs) 0 (evalTmpl_bound hbnd rs) (by omega)
    rw [hnorm] at h1; exact h1
  have hlast : (norm b st.head.reverse (normSegsH b st.segs
      (match st.mid with
        | none => (normSegsL b st.segs (norm b st.head 0).2).2.1
        | some x => (x + (normSegsL b st.segs (norm b st.head 0).2).2.1) / b)).2.1).2 = 0 →
      (((norm b st.head 0).1 ++ evalSegs (normSegsL b st.segs (norm b st.head 0).2).1 rs) ++
        (optList (match st.mid with
            | none => none
            | some x => some ((x + (normSegsL b st.segs (norm b st.head 0).2).2.1) % b)) ++
          ((norm b st.head.reverse (normSegsH b st.segs
              (match st.mid with
                | none => (normSegsL b st.segs (norm b st.head 0).2).2.1
                | some x => (x + (normSegsL b st.segs (norm b st.head 0).2).2.1) / b)).2.1).1.reverse ++
            evalSegs (normSegsH b st.segs
              (match st.mid with
                | none => (normSegsL b st.segs (norm b st.head 0).2).2.1
                | some x => (x + (normSegsL b st.segs (norm b st.head 0).2).2.1) / b)).1 rs).reverse)).getLast? ≠ some 0 := by
    intro hg0
    obtain ⟨a, ha⟩ : ∃ a, st.head.head? = some a := by
      cases hst : st.head with
      | nil => exact absurd hst hne
      | cons x xs => exact ⟨x, rfl⟩
    have ha0 : a ≠ 0 := by intro h; subst h; exact hext ha
    have hra : st.head.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact ha
    obtain ⟨d, hd, had⟩ := norm_getLast?_ge b (by omega) st.head.reverse _ a hra hg0
    simp only [List.reverse_append, List.reverse_reverse, List.getLast?_append, hd, Option.some_or]
    intro hd0
    simp only [Option.some.injEq] at hd0
    omega
  have hdig := digits_of_norm b hb (evalTmpl st rs) _ _ hnorm hgam_le hlast
  exact stepAlignedAux_pairs_and_np hb
    (sameLen_normSegs b st.segs _ _)
    (by simp [norm_length])
    (by rw [hlen, length_normSegsL])
    (by rw [hlen, length_normSegsH])
    hdig hok hnp

end MultiCounterJunction

#print axioms MultiCounterJunction.stepAligned_sound
