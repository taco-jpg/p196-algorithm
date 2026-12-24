import P196.Bands.MovingWall.Norm
import P196.Bands.Lattice.Pairs

/-!
# Soundness of Moving-Front Trie Certificates for Base-10 9-Wires

This module proves the exact connection between genuine base-10 reverse-and-add orbits
(`Agent120.Neutral.orbit 10 n t`) sustaining a periodic neutral 9-wire `(G, E)` and walks
in the moving-front relaxation graph `G_K`.

A finite 19-ary trie certificate (`WTrie`) partitions all `(tau, w)` states of depth `≤ K`
into:
* `dead r` — forward-dead states with finite rank `r` (every transition leads only to dead
  subtrees of strictly smaller rank), and
* `live p` — forward-live states with shifted nonnegative integer potential `p ∈ [0, M]`
  satisfying `p + num ≤ den * dx + minLive(sub)` along every transition `(dx, pref)`.

Because every genuine orbit sustaining the 9-wire induces an infinite forward walk in `G_K`,
no state along the orbit can ever be `dead`, and telescoping the potential inequality yields
`den * (x T - x 0) + M ≥ num * T` for all `T : Nat`.
* When `num / den > fold_speed = S / (2 * D)` (as for `p11` at `K = 5`, `3/11 > 2/11`),
  this contradicts `x T + K ≤ h_T` for large `T`: no infinite orbit can sustain the 9-wire.
* When `num / den = fold_speed` (as for `p12` at `K = 3`, `1/8 = 1/8`), the gap `h_T - x_T`
  is uniformly bounded for all `T`, excluding every moving wall with growing inner region
  (`β > 0`).
-/

namespace MovingWall.NineWire

open Agent120.Neutral LatticeBand

/-! ## 1. Computable 1-step moving-front transition (`wireStep`) -/

/-- Primitive structural list lookup (avoids `List.length` + `Decidable` overhead in Lean kernel). -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

theorem listGet?_eq {α : Type} : ∀ (l : List α) (n : Nat), listGet? l n = l[n]?
  | [], _ => by simp [listGet?]
  | x :: _, 0 => by simp [listGet?]
  | _ :: xs, n + 1 => by simp [listGet?, listGet?_eq xs n]

/-- Valid first off-9 cell for wire carry `e ∈ {0, 1}` in base 10. -/
def validW0 (e w0 : Nat) : Bool :=
  if e == 0 then Nat.ble 10 w0 && Nat.ble w0 18 else Nat.ble w0 8

/-- Downward (left-to-right) low digits along a window `w` with incoming carry `al`. -/
def loDigits : List Nat → Nat → List Nat
  | [], _ => []
  | v :: vs, al => (v + al) % 10 :: loDigits vs ((v + al) / 10)

/-- Upward (right-to-left) high digits along a window `w` with incoming top carry `bK`,
returning `(hi_digits, carry_out_left)`. -/
def hiDigits : List Nat → Nat → List Nat × Nat
  | [], bK => ([], bK)
  | v :: vs, bK =>
      let r := hiDigits vs bK
      ((v + r.2) % 10 :: r.1, (v + r.2) / 10)

theorem length_loDigits : ∀ (w : List Nat) (al : Nat), (loDigits w al).length = w.length
  | [], _ => rfl
  | _ :: vs, al => by simp [loDigits, length_loDigits vs]

theorem length_hiDigits : ∀ (w : List Nat) (bK : Nat), (hiDigits w bK).1.length = w.length
  | [], _ => rfl
  | _ :: vs, bK => by simp [hiDigits, length_hiDigits vs]

/-- Next pair-word row over the `K`-cell window for overflow `g ∈ {0, 1}` and wire carry `e`. -/
def wireNextRow (g e : Nat) (lo hi : List Nat) : List Nat :=
  if g == 0 then
    List.zipWith (· + ·) lo hi
  else
    List.zipWith (· + ·) lo ((9 * e) :: hi.dropLast)

/-- Strip leading `9`s, returning `(count_stripped, remaining_suffix)`. -/
def stripNines : List Nat → Nat × List Nat
  | [] => (0, [])
  | v :: vs =>
      if v == 9 then
        let r := stripNines vs
        (r.1 + 1, r.2)
      else
        (0, v :: vs)

theorem stripNines_len : ∀ (l : List Nat),
    (stripNines l).1 + (stripNines l).2.length = l.length
  | [] => rfl
  | v :: vs => by
      unfold stripNines
      split
      · have ih := stripNines_len vs
        simp only [List.length_cons]
        omega
      · simp

/-- Core 1-step transition with pre-fetched `(e, g, en)` (avoids indexing `G, E` per leaf). -/
def wireStepCore (e g en : Nat) (w : List Nat) : List (Nat × List Nat) :=
  match w with
  | [] => [(0, [])]
  | w0 :: _ =>
      if !validW0 e w0 then []
      else
        let lo := loDigits w e
        ([0, 1].filterMap fun bK =>
          let hr := hiDigits w bK
          if hr.2 == 1 - e then
            let nxt := wireNextRow g e lo hr.1
            let sr := stripNines nxt
            match sr.2 with
            | [] => some (w.length, [])
            | w0n :: rest =>
                if validW0 en w0n then some (sr.1, w0n :: rest) else none
          else none)

/-- One-step outputs `(dx, prefix)` of `G_K` from `(tau, w)`.
When `dx = w.length`, `prefix = []` (representing a jump of at least `K`). -/
def wireStep (G E : List Nat) (tau : Nat) (w : List Nat) : List (Nat × List Nat) :=
  let D := G.length
  wireStepCore (E[tau]?.getD 0) (G[tau]?.getD 0) (E[(tau + 1) % D]?.getD 0) w

theorem wireStep_cons_valid (G E : List Nat) (tau w0 : Nat) (ws : List Nat)
    (hval : validW0 (E[tau]?.getD 0) w0 = true) :
    wireStep G E tau (w0 :: ws) =
      let D := G.length
      let e := E[tau]?.getD 0
      let g := G[tau]?.getD 0
      let ntau := (tau + 1) % D
      let en := E[ntau]?.getD 0
      let lo := loDigits (w0 :: ws) e
      ([0, 1].filterMap fun bK =>
        let hr := hiDigits (w0 :: ws) bK
        if hr.2 == 1 - e then
          let nxt := wireNextRow g e lo hr.1
          let sr := stripNines nxt
          match sr.2 with
          | [] => some ((w0 :: ws).length, [])
          | w0n :: rest =>
              if validW0 en w0n then some (sr.1, w0n :: rest) else none
        else none) := by
  unfold wireStep wireStepCore
  simp only [hval, Bool.not_true, Bool.false_eq_true, ite_false]

/-! ## 2. 19-ary Trie Certificate & Soundness -/

/-- A 19-ary decision trie assigning either `dead rank` or `live shiftedPotential` to every
word in `{0..18}^K`.  Internal nodes cache `(hasLive, maxDeadRank, minLivePot)` over their
subtree so prefix queries run in `O(K)` kernel steps. -/
inductive WTrie where
  | dead (rank : Nat)
  | live (pot : Nat)
  | node (hasLive : Bool) (maxRank : Nat) (minPot : Nat) (kids : List WTrie)
  deriving Repr

def WTrie.hasLive : WTrie → Bool
  | .dead _ => false
  | .live _ => true
  | .node hl _ _ _ => hl

def WTrie.maxRank : WTrie → Nat
  | .dead r => r
  | .live _ => 0
  | .node _ mr _ _ => mr

def WTrie.minPot : WTrie → Nat
  | .dead _ => 0
  | .live p => p
  | .node _ _ mp _ => mp

/-- Walk a prefix `pref` down a trie; stops early if a leaf (`dead` or `live`) is reached. -/
def lookupPrefix : WTrie → List Nat → WTrie
  | t, [] => t
  | .dead r, _ :: _ => .dead r
  | .live p, _ :: _ => .live p
  | .node _ _ _ kids, x :: xs =>
      match listGet? kids x with
      | some child => lookupPrefix child xs
      | none => .dead 0

-- Check that cached subtree summaries (`hasLive`, `maxRank`, `minPot`) are sound over all
-- children, and every internal node has length 19.
mutual
def summaryOK : WTrie → Bool
  | .dead _ => true
  | .live _ => true
  | .node hl mr mp kids =>
      (kids.length == 19) && summaryOKList hl mr mp kids

def summaryOKList (hl : Bool) (mr mp : Nat) : List WTrie → Bool
  | [] => true
  | k :: ks =>
      summaryOK k &&
      (if k.hasLive then hl && Nat.ble mp k.minPot
       else (if hl then true else Nat.ble k.maxRank mr)) &&
      summaryOKList hl mr mp ks
end

theorem summaryOKList_mem {hl : Bool} {mr mp : Nat} :
    ∀ {kids : List WTrie}, summaryOKList hl mr mp kids = true →
      ∀ k ∈ kids,
        summaryOK k = true ∧
        (if k.hasLive then hl && Nat.ble mp k.minPot
         else (if hl then true else Nat.ble k.maxRank mr)) = true
  | [], _, _, h => by cases h
  | a :: ks, hok, k, hmem => by
      simp only [summaryOKList, Bool.and_eq_true] at hok
      cases hmem with
      | head => exact hok.1
      | tail _ ht => exact summaryOKList_mem hok.2 k ht

theorem lookupPrefix_dead (r : Nat) (pref : List Nat) : lookupPrefix (.dead r) pref = .dead r := by
  cases pref <;> rfl

theorem lookupPrefix_live (p : Nat) (pref : List Nat) : lookupPrefix (.live p) pref = .live p := by
  cases pref <;> rfl

theorem lookupPrefix_sound : ∀ (t : WTrie) (pref : List Nat),
    summaryOK t = true →
    (∀ x ∈ pref, x < 19) →
    let s := lookupPrefix t pref
    (s.hasLive = true → t.hasLive = true ∧ t.minPot ≤ s.minPot) ∧
    (t.hasLive = false → s.hasLive = false ∧ s.maxRank ≤ t.maxRank)
  | .dead r, [], _, _ => by simp [lookupPrefix, WTrie.hasLive, WTrie.maxRank]
  | .dead r, _ :: _, _, _ => by simp [lookupPrefix, WTrie.hasLive, WTrie.maxRank]
  | .live p, [], _, _ => by simp [lookupPrefix, WTrie.hasLive, WTrie.minPot]
  | .live p, _ :: _, _, _ => by simp [lookupPrefix, WTrie.hasLive, WTrie.minPot]
  | .node hl mr mp kids, [], _, _ => by
      simp [lookupPrefix, WTrie.hasLive, WTrie.minPot, WTrie.maxRank]
  | .node hl mr mp kids, x :: xs, hok, hlt => by
      simp only [summaryOK, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hlen, hkids⟩ := hok
      have hx : x < 19 := hlt x List.mem_cons_self
      have hx' : x < kids.length := by omega
      have hget : listGet? kids x = some kids[x] := by rw [listGet?_eq]; exact List.getElem?_eq_getElem hx'
      have hmem : kids[x] ∈ kids := List.getElem_mem hx'
      obtain ⟨hsum_k, hrel_k⟩ := summaryOKList_mem hkids kids[x] hmem
      have hxs : ∀ y ∈ xs, y < 19 := fun y hy => hlt y (List.mem_cons_of_mem x hy)
      have ih := lookupPrefix_sound kids[x] xs hsum_k hxs
      simp only [lookupPrefix, hget, WTrie.hasLive, WTrie.minPot, WTrie.maxRank]
      refine ⟨?_, ?_⟩
      · intro hsl
        have ⟨hkl, hmp_le⟩ := ih.1 hsl
        rw [hkl] at hrel_k
        simp only [ite_true, Bool.and_eq_true, Nat.ble_eq] at hrel_k
        exact ⟨hrel_k.1, Nat.le_trans hrel_k.2 hmp_le⟩
      · intro hhl
        cases hkl : kids[x].hasLive
        · rw [hkl, hhl] at hrel_k
          simp only [Bool.false_eq_true, ite_false, Nat.ble_eq] at hrel_k
          have ⟨hsl, hmr_le⟩ := ih.2 hkl
          exact ⟨hsl, Nat.le_trans hmr_le hrel_k⟩
        · rw [hkl] at hrel_k
          simp only [ite_true, Bool.and_eq_true, Nat.ble_eq] at hrel_k
          rw [hhl] at hrel_k
          exact absurd hrel_k.1 Bool.false_ne_true

-- Maximum potential bound across all live leaves in a trie.
mutual
def maxPotOK (M : Nat) : WTrie → Bool
  | .dead _ => true
  | .live p => Nat.ble p M
  | .node _ _ _ kids => maxPotOKList M kids

def maxPotOKList (M : Nat) : List WTrie → Bool
  | [] => true
  | k :: ks => maxPotOK M k && maxPotOKList M ks
end

theorem maxPotOKList_mem {M : Nat} :
    ∀ {kids : List WTrie}, maxPotOKList M kids = true → ∀ k ∈ kids, maxPotOK M k = true
  | [], _, _, h => by cases h
  | a :: ks, hok, k, hmem => by
      simp only [maxPotOKList, Bool.and_eq_true] at hok
      cases hmem with
      | head => exact hok.1
      | tail _ ht => exact maxPotOKList_mem hok.2 k ht

theorem lookupPrefix_maxPot : ∀ (t : WTrie) (M : Nat) (pref : List Nat),
    maxPotOK M t = true → (∀ x ∈ pref, x < 19) →
    ∀ p, lookupPrefix t pref = .live p → p ≤ M
  | .dead _, _, [], _, _, _, h => by simp [lookupPrefix] at h
  | .dead _, _, _ :: _, _, _, _, h => by simp [lookupPrefix] at h
  | .live q, M, [], hok, _, p, h => by
      simp [lookupPrefix] at h; subst h
      simpa [maxPotOK, Nat.ble_eq] using hok
  | .live q, M, _ :: _, hok, _, p, h => by
      simp [lookupPrefix] at h; subst h
      simpa [maxPotOK, Nat.ble_eq] using hok
  | .node _ _ _ _, _, [], _, _, _, h => by simp [lookupPrefix] at h
  | .node _ _ _ kids, M, x :: xs, hok, hlt, p, h => by
      simp only [maxPotOK] at hok
      simp only [lookupPrefix] at h
      cases hget : listGet? kids x with
      | none => rw [hget] at h; simp at h
      | some ch =>
          rw [hget] at h
          rw [listGet?_eq] at hget
          have hmem : ch ∈ kids := List.mem_of_getElem? hget
          exact lookupPrefix_maxPot ch M xs (maxPotOKList_mem hok ch hmem)
            (fun y hy => hlt y (List.mem_cons_of_mem x hy)) p h

/-- Check one transition `(dx, pref)` from a leaf at phase `tau` against the target trie `tNext`. -/
def edgeCheck (num den : Nat) (tNext : WTrie) (src : WTrie) (out : Nat × List Nat) : Bool :=
  let sub := lookupPrefix tNext out.2
  match src with
  | .dead r => !sub.hasLive && Nat.blt sub.maxRank r
  | .live p => if sub.hasLive then Nat.ble (p + num) (den * out.1 + sub.minPot) else true
  | .node _ _ _ _ => false

/-- Recursively check every leaf in `t` with pre-fetched `(e, g, en)`. -/
def checkLeavesCore (e g en num den : Nat) (tNext : WTrie) : WTrie → List Nat → Bool
  | .dead r, revW =>
      (wireStepCore e g en revW.reverse).all (edgeCheck num den tNext (.dead r))
  | .live p, revW =>
      (wireStepCore e g en revW.reverse).all (edgeCheck num den tNext (.live p))
  | .node _ _ _ kids, revW =>
      let rec go : List WTrie → Nat → Bool
        | [], _ => true
        | k :: ks, idx => checkLeavesCore e g en num den tNext k (idx :: revW) && go ks (idx + 1)
      go kids 0

/-- Wrapper taking `(G, E, tau)` and pre-fetching `(e, g, en)` once. -/
def checkLeaves (G E : List Nat) (num den : Nat) (tau : Nat) (tNext : WTrie)
    (t : WTrie) (revW : List Nat) : Bool :=
  checkLeavesCore (E[tau]?.getD 0) (G[tau]?.getD 0) (E[(tau + 1) % G.length]?.getD 0) num den tNext t revW

theorem checkLeavesCore_go_sound (e g en num den : Nat) (tNext : WTrie) (revW : List Nat) :
    ∀ (kids : List WTrie) (base : Nat),
      checkLeavesCore.go e g en num den tNext revW kids base = true →
      ∀ (i : Nat) (hi : i < kids.length),
        checkLeavesCore e g en num den tNext kids[i] ((base + i) :: revW) = true
  | [], _, _, i, hi => by simp at hi
  | k :: ks, base, h, 0, _ => by
      simp only [checkLeavesCore.go, Bool.and_eq_true] at h
      simpa using h.1
  | k :: ks, base, h, i + 1, hi => by
      simp only [checkLeavesCore.go, Bool.and_eq_true] at h
      have ih := checkLeavesCore_go_sound e g en num den tNext revW ks (base + 1) h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

/-- If `lookupPrefix t w` reaches a leaf, then there is a prefix `w1` of `w` such that every
output of `wireStep G E tau (revW.reverse ++ w1)` passes `edgeCheck` for that leaf. -/
theorem checkLeaves_leaf_sound (G E : List Nat) (num den tau : Nat) (tNext : WTrie) :
    ∀ (t : WTrie) (revW w : List Nat),
      checkLeaves G E num den tau tNext t revW = true →
      summaryOK t = true →
      (∀ x ∈ w, x < 19) →
      (∀ r, lookupPrefix t w = .dead r →
        ∃ w1, w1 <+: w ∧
          ∀ out ∈ wireStep G E tau (revW.reverse ++ w1),
            edgeCheck num den tNext (.dead r) out = true) ∧
      (∀ p, lookupPrefix t w = .live p →
        ∃ w1, w1 <+: w ∧
          ∀ out ∈ wireStep G E tau (revW.reverse ++ w1),
            edgeCheck num den tNext (.live p) out = true)
  | .dead r0, revW, w, hchk, _, _ => by
      rw [lookupPrefix_dead]
      simp only [checkLeaves, checkLeavesCore, List.all_eq_true] at hchk
      refine ⟨fun r hr => ?_, fun p hp => by cases hp⟩
      cases hr
      exact ⟨[], List.nil_prefix, by simpa [wireStep] using hchk⟩
  | .live p0, revW, w, hchk, _, _ => by
      rw [lookupPrefix_live]
      simp only [checkLeaves, checkLeavesCore, List.all_eq_true] at hchk
      refine ⟨fun r hr => (by cases hr), fun p hp => ?_⟩
      cases hp
      exact ⟨[], List.nil_prefix, by simpa [wireStep] using hchk⟩
  | .node hl mr mp kids, revW, [], _, _, _ => by
      simp [lookupPrefix]
  | .node hl mr mp kids, revW, x :: xs, hchk, hsum, hlt => by
      simp only [summaryOK, Bool.and_eq_true, beq_iff_eq] at hsum
      obtain ⟨hlen, hksum⟩ := hsum
      have hx : x < 19 := hlt x List.mem_cons_self
      have hx' : x < kids.length := by omega
      have hget : listGet? kids x = some kids[x] := by rw [listGet?_eq]; exact List.getElem?_eq_getElem hx'
      have hchk_x : checkLeaves G E num den tau tNext kids[x] (x :: revW) = true := by
        have h0 := checkLeavesCore_go_sound (E[tau]?.getD 0) (G[tau]?.getD 0)
          (E[(tau + 1) % G.length]?.getD 0) num den tNext revW kids 0 hchk x hx'
        simpa [checkLeaves] using h0
      have hsum_x := (summaryOKList_mem hksum kids[x] (List.getElem_mem hx')).1
      have hxs : ∀ y ∈ xs, y < 19 := fun y hy => hlt y (List.mem_cons_of_mem x hy)
      have ih := checkLeaves_leaf_sound G E num den tau tNext kids[x] (x :: revW) xs hchk_x hsum_x hxs
      have hrev : (x :: revW).reverse = revW.reverse ++ [x] := by simp
      simp only [lookupPrefix, hget]
      refine ⟨fun r hr => ?_, fun p hp => ?_⟩
      · obtain ⟨w1, hpref, hout⟩ := ih.1 r hr
        refine ⟨x :: w1, List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, ?_⟩
        intro out ho
        apply hout
        simpa [hrev, List.append_assoc] using ho
      · obtain ⟨w1, hpref, hout⟩ := ih.2 p hp
        refine ⟨x :: w1, List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, ?_⟩
        intro out ho
        apply hout
        simpa [hrev, List.append_assoc] using ho

/-- Check that every branch terminates at depth `≤ K`, so `lookupPrefix t w` on any word `w` of
length `K` is guaranteed to be a leaf (`dead` or `live`). -/
def depthOK : Nat → WTrie → Bool
  | _, .dead _ => true
  | _, .live _ => true
  | 0, .node _ _ _ _ => false
  | d + 1, .node _ _ _ kids => kids.all (depthOK d)

theorem lookupPrefix_is_leaf : ∀ (K : Nat) (t : WTrie) (w : List Nat),
    depthOK K t = true → summaryOK t = true → w.length = K → (∀ x ∈ w, x < 19) →
    (∃ r, lookupPrefix t w = .dead r) ∨ (∃ p, lookupPrefix t w = .live p)
  | _, .dead r, w, _, _, _, _ => Or.inl ⟨r, lookupPrefix_dead r w⟩
  | _, .live p, w, _, _, _, _ => Or.inr ⟨p, lookupPrefix_live p w⟩
  | 0, .node _ _ _ _, _, hd, _, _, _ => by simp [depthOK] at hd
  | d + 1, .node hl mr mp kids, [], _, _, hlen, _ => by simp at hlen
  | d + 1, .node hl mr mp kids, x :: xs, hd, hsum, hlen, hlt => by
      simp only [depthOK, List.all_eq_true] at hd
      simp only [summaryOK, Bool.and_eq_true, beq_iff_eq] at hsum
      have hx : x < kids.length := by have := hlt x List.mem_cons_self; omega
      have hget : listGet? kids x = some kids[x] := by rw [listGet?_eq]; exact List.getElem?_eq_getElem hx
      simp only [lookupPrefix, hget]
      exact lookupPrefix_is_leaf d kids[x] xs (hd kids[x] (List.getElem_mem hx))
        (summaryOKList_mem hsum.2 kids[x] (List.getElem_mem hx)).1 (by simpa using hlen)
        (fun y hy => hlt y (List.mem_cons_of_mem x hy))

/-- Full executable checker for a `K`-depth moving-front trie certificate `roots` (one trie per
phase `tau ∈ 0..D-1`). -/
def wireCertOK (G E : List Nat) (K M num den : Nat) (roots : List WTrie) : Bool :=
  let D := G.length
  decide (0 < D) && decide (E.length = D) && decide (roots.length = D) &&
  (List.range D).all fun tau =>
    let t := roots[tau]?.getD (.dead 0)
    let tNext := roots[(tau + 1) % D]?.getD (.dead 0)
    summaryOK t && depthOK K t && maxPotOK M t && checkLeaves G E num den tau tNext t []

/-! ## 3. Abstract Walk Soundness (Zero SCCs, Pure Induction!) -/

/-- A step of a genuine `9`-wire orbit projected to windows of every length `1 ≤ L ≤ K`:
at step `t`, the front moves by `stepDx t : Nat`, and for EVERY prefix length `L` with
`1 ≤ L ≤ K`, the `L`-cell window `w_t.take L` produces an output `(dx, pref) ∈ wireStep` with
`dx ≤ stepDx t` and `pref <+: w_{t+1}`!  (For `dx < L`, `dx = stepDx t`; for `dx = L`,
`L ≤ stepDx t` and `pref = [] <+: w_{t+1}`.) -/
structure WireWalk (G E : List Nat) (K : Nat) where
  tau : Nat → Nat
  w : Nat → List Nat
  stepDx : Nat → Nat
  tau_lt : ∀ t, tau t < G.length
  tau_next : ∀ t, tau (t + 1) = (tau t + 1) % G.length
  w_len : ∀ t, (w t).length = K
  w_bound : ∀ t, ∀ x ∈ w t, x < 19
  step_prefix : ∀ t (w1 : List Nat), w1 <+: w t →
    ∃ out ∈ wireStep G E (tau t) w1, out.1 ≤ stepDx t ∧ out.2 <+: w (t + 1)

theorem lookupPrefix_append : ∀ (a b : List Nat) (tr : WTrie),
    lookupPrefix tr (a ++ b) = lookupPrefix (lookupPrefix tr a) b
  | [], _, tr => by cases tr <;> rfl
  | x :: xs, b, .dead r => by simp [lookupPrefix_dead]
  | x :: xs, b, .live p => by simp [lookupPrefix_live]
  | x :: xs, b, .node _ _ _ kids => by
      simp only [List.cons_append, lookupPrefix]
      cases listGet? kids x with
      | none => simp [lookupPrefix_dead]
      | some ch => exact lookupPrefix_append xs b ch

theorem summaryOK_lookupPrefix : ∀ (a : List Nat) (tr : WTrie),
    summaryOK tr = true → (∀ x ∈ a, x < 19) → summaryOK (lookupPrefix tr a) = true
  | [], tr, hs, _ => by cases tr <;> exact hs
  | _ :: _, .dead _, hs, _ => hs
  | _ :: _, .live _, hs, _ => hs
  | x :: xs, .node _ _ _ kids, hs, hlt => by
      simp only [summaryOK, Bool.and_eq_true, beq_iff_eq] at hs
      have hx : x < kids.length := by have := hlt x List.mem_cons_self; omega
      have hget : listGet? kids x = some kids[x] := by rw [listGet?_eq]; exact List.getElem?_eq_getElem hx
      simp only [lookupPrefix, hget]
      exact summaryOK_lookupPrefix xs kids[x]
        (summaryOKList_mem hs.2 kids[x] (List.getElem_mem hx)).1
        (fun y hy => hlt y (List.mem_cons_of_mem x hy))

theorem WireWalk.never_dead {G E : List Nat} {K M num den : Nat} {roots : List WTrie}
    (hcert : wireCertOK G E K M num den roots = true) (wk : WireWalk G E K) :
    ∀ r t, lookupPrefix (roots[wk.tau t]?.getD (.dead 0)) (wk.w t) ≠ .dead r := by
  intro r
  refine Nat.strongRecOn r (fun r ih => ?_)
  intro t hdead
  simp only [wireCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨⟨⟨hD, hE⟩, hR⟩, hall⟩ := hcert
  have htau := wk.tau_lt t
  have hspec := hall (wk.tau t) (List.mem_range.mpr htau)
  simp only [Bool.and_eq_true] at hspec
  obtain ⟨⟨⟨hsum, hdep⟩, hmax⟩, hchk⟩ := hspec
  have hntau : (wk.tau t + 1) % G.length < G.length := Nat.mod_lt _ hD
  have hspecN := hall ((wk.tau t + 1) % G.length) (List.mem_range.mpr hntau)
  simp only [Bool.and_eq_true] at hspecN
  obtain ⟨⟨⟨hsumN, hdepN⟩, _⟩, _⟩ := hspecN
  let tCur := roots[wk.tau t]?.getD (.dead 0)
  let tNext := roots[(wk.tau t + 1) % G.length]?.getD (.dead 0)
  have hleaf := (checkLeaves_leaf_sound G E num den (wk.tau t) tNext tCur [] (wk.w t)
    hchk hsum (wk.w_bound t)).1 r hdead
  obtain ⟨w1, hw1p, hedge⟩ := hleaf
  obtain ⟨out, hout_mem, _, hout_pref⟩ := wk.step_prefix t w1 hw1p
  have hec := hedge out (by simpa using hout_mem)
  simp only [edgeCheck, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hec
  obtain ⟨hsub_hl, hsub_mr⟩ := hec
  obtain ⟨rest, hrest⟩ := hout_pref
  have hout2_lt : ∀ x ∈ out.2, x < 19 := fun x hx =>
    wk.w_bound (t + 1) x (by rw [← hrest]; exact List.mem_append_left rest hx)
  have hrest_lt : ∀ x ∈ rest, x < 19 := fun x hx =>
    wk.w_bound (t + 1) x (by rw [← hrest]; exact List.mem_append_right out.2 hx)
  have hsub_s := summaryOK_lookupPrefix out.2 tNext hsumN hout2_lt
  have hnext_sound := (lookupPrefix_sound (lookupPrefix tNext out.2) rest hsub_s hrest_lt).2 hsub_hl
  have hnext_eq : lookupPrefix tNext (wk.w (t + 1)) = lookupPrefix (lookupPrefix tNext out.2) rest := by
    rw [← hrest, lookupPrefix_append]
  have hnext_leaf := lookupPrefix_is_leaf K tNext (wk.w (t + 1)) hdepN hsumN
    (wk.w_len (t + 1)) (wk.w_bound (t + 1))
  rcases hnext_leaf with ⟨r', hr'⟩ | ⟨p', hp'⟩
  · have hmr' : r' ≤ (lookupPrefix tNext out.2).maxRank := by
      have := hnext_sound.2
      rw [← hnext_eq, hr'] at this
      simpa [WTrie.maxRank] using this
    have hlt_r : r' < r := Nat.lt_of_le_of_lt hmr' hsub_mr
    have hEqT : roots[wk.tau (t + 1)]?.getD (.dead 0) = tNext := by
      simp only [tNext, wk.tau_next t]
    rw [← hEqT] at hr'
    exact ih r' hlt_r (t + 1) hr'
  · have hhl' := hnext_sound.1
    rw [← hnext_eq, hp'] at hhl'
    simp [WTrie.hasLive] at hhl'

/-- Sum of `stepDx` over `0..T-1`. -/
def sumDx (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => sumDx f T + f T

/-- Main abstract bound: every infinite `WireWalk` on a checked trie satisfies
`num * T ≤ den * sumDx wk.stepDx T + M` for all `T : Nat`. -/
theorem WireWalk.lower_bound {G E : List Nat} {K M num den : Nat} {roots : List WTrie}
    (hcert : wireCertOK G E K M num den roots = true) (wk : WireWalk G E K) :
    ∀ T : Nat, num * T ≤ den * sumDx wk.stepDx T + M := by
  have hcert0 := hcert
  simp only [wireCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨⟨⟨hD, _⟩, _⟩, hall⟩ := hcert
  have hlive : ∀ t, ∃ p, p ≤ M ∧ lookupPrefix (roots[wk.tau t]?.getD (.dead 0)) (wk.w t) = .live p := by
    intro t
    have hspec := hall (wk.tau t) (List.mem_range.mpr (wk.tau_lt t))
    simp only [Bool.and_eq_true] at hspec
    obtain ⟨⟨⟨hsum, hdep⟩, hmax⟩, _⟩ := hspec
    rcases lookupPrefix_is_leaf K _ (wk.w t) hdep hsum (wk.w_len t) (wk.w_bound t) with ⟨r, hr⟩ | ⟨p, hp⟩
    · exact absurd hr (wk.never_dead hcert0 r t)
    · exact ⟨p, lookupPrefix_maxPot _ M (wk.w t) hmax (wk.w_bound t) p hp, hp⟩
  have hstep : ∀ t p p',
      lookupPrefix (roots[wk.tau t]?.getD (.dead 0)) (wk.w t) = .live p →
      lookupPrefix (roots[wk.tau (t + 1)]?.getD (.dead 0)) (wk.w (t + 1)) = .live p' →
      p + num ≤ den * wk.stepDx t + p' := by
    intro t p p' hp hp'
    have hspec := hall (wk.tau t) (List.mem_range.mpr (wk.tau_lt t))
    simp only [Bool.and_eq_true] at hspec
    obtain ⟨⟨⟨hsum, _⟩, _⟩, hchk⟩ := hspec
    have hspecN := hall ((wk.tau t + 1) % G.length) (List.mem_range.mpr (Nat.mod_lt _ hD))
    simp only [Bool.and_eq_true] at hspecN
    obtain ⟨⟨⟨hsumN, _⟩, _⟩, _⟩ := hspecN
    let tCur := roots[wk.tau t]?.getD (.dead 0)
    let tNext := roots[(wk.tau t + 1) % G.length]?.getD (.dead 0)
    have hleaf := (checkLeaves_leaf_sound G E num den (wk.tau t) tNext tCur [] (wk.w t)
      hchk hsum (wk.w_bound t)).2 p hp
    obtain ⟨w1, hw1p, hedge⟩ := hleaf
    obtain ⟨out, hout_mem, hdx_le, hout_pref⟩ := wk.step_prefix t w1 hw1p
    have hec := hedge out (by simpa using hout_mem)
    obtain ⟨rest, hrest⟩ := hout_pref
    have hout2_lt : ∀ x ∈ out.2, x < 19 := fun x hx =>
      wk.w_bound (t + 1) x (by rw [← hrest]; exact List.mem_append_left rest hx)
    have hrest_lt : ∀ x ∈ rest, x < 19 := fun x hx =>
      wk.w_bound (t + 1) x (by rw [← hrest]; exact List.mem_append_right out.2 hx)
    have hnext_eq : lookupPrefix (lookupPrefix tNext out.2) rest = .live p' := by
      rw [← lookupPrefix_append, hrest]
      simpa [tNext, wk.tau_next t] using hp'
    have hsub_s := summaryOK_lookupPrefix out.2 tNext hsumN hout2_lt
    have hsnd := (lookupPrefix_sound (lookupPrefix tNext out.2) rest hsub_s hrest_lt).1
      (by rw [hnext_eq]; rfl)
    have hsub_live : (lookupPrefix tNext out.2).hasLive = true := hsnd.1
    have hmin_le : (lookupPrefix tNext out.2).minPot ≤ p' := by
      simpa [hnext_eq, WTrie.minPot] using hsnd.2
    simp only [edgeCheck, hsub_live, ite_true, Nat.ble_eq] at hec
    have hmul : den * out.1 ≤ den * wk.stepDx t := Nat.mul_le_mul_left den hdx_le
    omega
  -- Telescope by induction on T
  have htel : ∀ T p0 pT,
      lookupPrefix (roots[wk.tau 0]?.getD (.dead 0)) (wk.w 0) = .live p0 →
      lookupPrefix (roots[wk.tau T]?.getD (.dead 0)) (wk.w T) = .live pT →
      p0 + num * T ≤ den * sumDx wk.stepDx T + pT := by
    intro T
    induction T with
    | zero =>
        intro p0 pT h0 hT
        rw [h0] at hT; cases hT
        simp [sumDx]
    | succ T ih =>
        intro p0 pS h0 hS
        obtain ⟨pT, _, hT⟩ := hlive T
        have h1 := ih p0 pT h0 hT
        have h2 := hstep T pT pS hT hS
        simp only [sumDx, Nat.mul_add, Nat.mul_one]
        omega
  intro T
  obtain ⟨p0, _, h0⟩ := hlive 0
  obtain ⟨pT, hpT, hT⟩ := hlive T
  have h1 := htel T p0 pT h0 hT
  omega

/-! ## 4. Exact Bridge from Genuine Base-10 Reverse-and-Add `orbit 10 n t` -/

/-- Local carry entering column `i` during `norm 10 P 0`. -/
def carryAt (P : List Nat) (i : Nat) : Nat := (norm 10 (P.take i) 0).2

theorem carryAt_zero (P : List Nat) : carryAt P 0 = 0 := rfl

theorem norm_take_succ (P : List Nat) (i : Nat) (hi : i < P.length) :
    norm 10 (P.take (i + 1)) 0 =
      ((norm 10 (P.take i) 0).1 ++ [(P[i] + carryAt P i) % 10],
       (P[i] + carryAt P i) / 10) := by
  have htake : P.take (i + 1) = P.take i ++ [P[i]] := List.take_succ_eq_append_getElem hi
  rw [htake, norm_append]
  simp [norm, carryAt]

theorem carryAt_succ (P : List Nat) (i : Nat) (hi : i < P.length) :
    carryAt P (i + 1) = (P[i] + carryAt P i) / 10 := by
  simp only [carryAt, norm_take_succ P i hi]

theorem norm_getElem (P : List Nat) (i : Nat) (hi : i < P.length) :
    (norm 10 P 0).1[i]? = some ((P[i] + carryAt P i) % 10) := by
  have hsplit : (norm 10 P 0).1[i]? = (norm 10 (P.take (i + 1) ++ P.drop (i + 1)) 0).1[i]? :=
    congrArg (fun l => (norm 10 l 0).1[i]?) (List.take_append_drop (i + 1) P).symm
  rw [hsplit, norm_append, norm_take_succ P i hi]
  have hlen1 : (norm 10 (P.take i) 0).1.length = i := by
    rw [norm_length, List.length_take]; omega
  rw [List.getElem?_append_left (by simp [hlen1]),
      List.getElem?_append_right (by omega)]
  simp [hlen1]

theorem carryAt_le_one (P : List Nat) (hP : ∀ v ∈ P, v ≤ 18) :
    ∀ i, i ≤ P.length → carryAt P i ≤ 1 := by
  intro i
  induction i with
  | zero => intro _; simp [carryAt]
  | succ i ih =>
      intro hi
      rw [carryAt_succ P i (by omega)]
      have hc := ih (by omega)
      have hv := hP P[i] (List.getElem_mem (by omega))
      omega

/-- High carry entering column `L - i` in the mirrored half of `P`. -/
def beAt (P : List Nat) (i : Nat) : Nat := carryAt P (P.length - i)

theorem beAt_le_one (P : List Nat) (hP : ∀ v ∈ P, v ≤ 18) (i : Nat) (hi : i ≤ P.length) :
    beAt P i ≤ 1 :=
  carryAt_le_one P hP (P.length - i) (by omega)

theorem getElem_mirror (P : List Nat) (hrev : P.reverse = P) (i : Nat) (hi : i < P.length) :
    P[P.length - 1 - i] = P[i] := by
  have h1 : P.reverse[i]? = P[i]? := congrArg (fun l => l[i]?) hrev
  rw [List.getElem?_reverse hi, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

theorem beAt_step (P : List Nat) (hrev : P.reverse = P) (i : Nat) (hi : i < P.length) :
    beAt P i = (P[i] + beAt P (i + 1)) / 10 := by
  unfold beAt
  have heq : P.length - i = (P.length - 1 - i) + 1 := by omega
  have heq2 : P.length - (i + 1) = P.length - 1 - i := by omega
  rw [heq, heq2, carryAt_succ P (P.length - 1 - i) (by omega), getElem_mirror P hrev i hi]

/-- Contiguous length-`L` slice starting at index `x`. -/
def slice (P : List Nat) (x L : Nat) : List Nat := (P.drop x).take L

theorem length_slice (P : List Nat) (x L : Nat) (h : x + L ≤ P.length) :
    (slice P x L).length = L := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem slice_zero (P : List Nat) (x : Nat) : slice P x 0 = [] := by
  simp [slice]

theorem slice_succ (P : List Nat) (x L : Nat) (h : x + (L + 1) ≤ P.length) :
    slice P x (L + 1) = P[x] :: slice P (x + 1) L := by
  unfold slice
  have hx : x < P.length := by omega
  rw [List.drop_eq_getElem_cons hx, List.take_succ_cons]

theorem slice_prefix (P : List Nat) (x L1 L2 : Nat) (h : L1 ≤ L2) :
    slice P x L1 <+: slice P x L2 := by
  unfold slice
  have heq : (P.drop x).take L1 = ((P.drop x).take L2).take L1 := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [heq]
  exact List.take_prefix L1 ((P.drop x).take L2)

theorem getElem?_slice (P : List Nat) (x L j : Nat) (hj : j < L) :
    (slice P x L)[j]? = P[x + j]? := by
  simp only [slice, List.getElem?_take, if_pos hj, List.getElem?_drop]

theorem slice_dropLast (P : List Nat) (x L : Nat) (h : x + (L + 1) ≤ P.length) :
    (slice P x (L + 1)).dropLast = slice P x L := by
  apply List.ext_getElem?
  intro j
  have hlen : (slice P x (L + 1)).length = L + 1 := length_slice P x (L + 1) h
  have hlen2 : (slice P x L).length = L := length_slice P x L (by omega)
  rw [List.dropLast_eq_take, hlen]
  simp only [Nat.add_sub_cancel, List.getElem?_take]
  by_cases hj : j < L
  · rw [if_pos hj, getElem?_slice P x (L + 1) j (by omega), getElem?_slice P x L j hj]
  · rw [if_neg hj, List.getElem?_eq_none (by omega)]

theorem loDigits_slice (P : List Nat) (x L : Nat) (h : x + L ≤ P.length) :
    loDigits (slice P x L) (carryAt P x) = slice (norm 10 P 0).1 x L := by
  induction L generalizing x with
  | zero => simp [slice_zero, loDigits]
  | succ L ih =>
      have hlenQ : (norm 10 P 0).1.length = P.length := norm_length 10 P 0
      rw [slice_succ P x L h, loDigits, ← carryAt_succ P x (by omega),
          ih (x + 1) (by omega), slice_succ (norm 10 P 0).1 x L (by omega)]
      congr 1
      have hq := norm_getElem P x (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at hq
      exact (Option.some.inj hq).symm

theorem hiDigits_slice (P : List Nat) (hrev : P.reverse = P) (x L : Nat) (h : x + L ≤ P.length) :
    hiDigits (slice P x L) (beAt P (x + L)) =
      (slice (norm 10 P 0).1.reverse x L, beAt P x) := by
  induction L generalizing x with
  | zero => simp [slice_zero, hiDigits]
  | succ L ih =>
      have hlenQ : (norm 10 P 0).1.length = P.length := norm_length 10 P 0
      have hlenR : (norm 10 P 0).1.reverse.length = P.length := by simp [hlenQ]
      rw [slice_succ P x L h, hiDigits,
          show x + (L + 1) = (x + 1) + L by omega, ih (x + 1) (by omega)]
      simp only [Prod.mk.injEq]
      refine ⟨?_, (beAt_step P hrev x (by omega)).symm⟩
      rw [slice_succ (norm 10 P 0).1.reverse x L (by omega)]
      congr 1
      have hqr : (norm 10 P 0).1.reverse[x]? = (norm 10 P 0).1[P.length - 1 - x]? := by
        rw [List.getElem?_reverse (by omega), hlenQ]
      rw [norm_getElem P (P.length - 1 - x) (by omega), getElem_mirror P hrev x (by omega),
          List.getElem?_eq_getElem (by omega)] at hqr
      have heq : P.length - 1 - x = P.length - (x + 1) := by omega
      rw [heq] at hqr
      exact (Option.some.inj hqr).symm

theorem pairs_bound (D : List Nat) (hD : ∀ d ∈ D, d < 10) : ∀ v ∈ pairs D, v ≤ 18 := by
  intro v hv
  unfold pairs at hv
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hv
  have hlen : (List.zipWith (· + ·) D D.reverse).length = D.length := by simp
  have hi' : i < D.length := by omega
  have h1 := hD _ (List.getElem_mem hi')
  have h2 := hD _ (List.mem_reverse.mp (List.getElem_mem (by simpa using hi')))
  have hv_eq : D[i] + D.reverse[i]'(by simpa using hi') = v := by simpa using hget
  omega

theorem digitsAux_canonical (b : Nat) (hb : 2 ≤ b) :
    ∀ (fuel N : Nat), N ≤ fuel → Canonical b (digitsAux b fuel N)
  | 0, N, h => by
      have : N = 0 := by omega
      subst this; exact ⟨by simp [digitsAux], by simp [digitsAux]⟩
  | fuel + 1, N, h => by
      unfold digitsAux
      by_cases hN : N = 0
      · subst hN; exact ⟨by simp, by simp⟩
      · simp only [hN, if_false]
        have hdiv : N / b ≤ fuel := by
          have : N / b < N := Nat.div_lt_self (by omega) (by omega)
          omega
        have ih := digitsAux_canonical b hb fuel (N / b) hdiv
        refine ⟨?_, ?_⟩
        · intro d hd
          cases hd with
          | head => exact Nat.mod_lt N (by omega)
          | tail _ ht => exact ih.1 d ht
        · by_cases hq : digitsAux b fuel (N / b) = []
          · rw [hq]
            have hdiv0 : N / b = 0 := by
              have hv := val_digitsAux b hb fuel (N / b) hdiv
              rw [hq] at hv
              simpa [val] using hv.symm
            have hmod_pos : 0 < N % b := by
              have := Nat.div_add_mod N b
              rw [hdiv0] at this; omega
            simp; omega
          · rw [getLast?_cons_of_ne_nil hq]; exact ih.2

theorem digits_canonical (b : Nat) (hb : 2 ≤ b) (N : Nat) : Canonical b (digits b N) :=
  digitsAux_canonical b hb N N (Nat.le_refl N)

/-- `norm` on `pairs (digits 10 m)` for `m > 0` computes `digits 10 (step 10 m)`. -/
theorem digits_step_of_pos (m : Nat) (hm : 0 < m) :
    let P := pairs (digits 10 m)
    let Q := (norm 10 P 0).1
    let g := (norm 10 P 0).2
    digits 10 (step 10 m) = if g = 0 then Q else Q ++ [1] := by
  intro P Q g
  rw [step_eq_val_pairs 10 (by omega) m]
  have hcan := digits_canonical 10 (by omega) m
  have hne : digits 10 m ≠ [] := by
    intro h0
    have := val_digits 10 (by omega) m
    rw [h0] at this
    simp [val] at this
    omega
  have hPbound : ∀ v ∈ P, v ≤ 18 := pairs_bound (digits 10 m) hcan.1
  have hg : g ≤ 1 := norm_carry_le_one 10 (by omega) P 0 hPbound (by omega)
  have hlast : g = 0 → Q.getLast? ≠ some 0 := by
    intro hg0
    have hDlast : (digits 10 m).getLast? ≠ some 0 := hcan.2
    have hlast_idx : (digits 10 m).length - 1 < (digits 10 m).length := by
      have := List.length_pos_iff.mpr hne; omega
    let d := (digits 10 m)[(digits 10 m).length - 1]'hlast_idx
    have hd : (digits 10 m).getLast? = some d := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_idx]
    have hd_pos : 0 < d := by
      have : d ≠ 0 := fun h0 => hDlast (h0 ▸ hd); omega
    have hPlast : ∃ a, P.getLast? = some a ∧ 0 < a := by
      have hPlen : P.length = (digits 10 m).length := length_pairs _
      rw [List.getLast?_eq_getElem?, hPlen]
      have hgP := getElem?_pairs (digits 10 m) ((digits 10 m).length - 1) hlast_idx
      rw [hgP]
      have hd' : (digits 10 m)[(digits 10 m).length - 1]? = some d :=
        List.getElem?_eq_getElem hlast_idx
      refine ⟨_, rfl, ?_⟩
      rw [hd']
      simp; omega
    obtain ⟨a, ha, ha_pos⟩ := hPlast
    obtain ⟨q, hq, hqa⟩ := norm_getLast?_ge 10 (by omega) P 0 a ha hg0
    rw [hq]
    intro h0
    have := Option.some.inj h0
    omega
  exact digits_of_norm 10 (by omega) P Q g rfl hg hlast

theorem orbit_pos (n : Nat) (hn : 0 < n) : ∀ t, 0 < orbit 10 n t
  | 0 => hn
  | t + 1 => by
      rw [orbit_succ]
      unfold step
      have := orbit_pos n hn t
      omega

theorem slice_pairs_next (P : List Nat) (hrev : P.reverse = P) (hP : ∀ v ∈ P, v ≤ 18)
    (x L e : Nat) (he : e ≤ 1) (hxL : x + L ≤ P.length) (hL : 1 ≤ L)
    (hal : carryAt P x = e) (hbe : beAt P x = 1 - e) :
    let Q := (norm 10 P 0).1
    let g := (norm 10 P 0).2
    let D' := if g = 0 then Q else Q ++ [1]
    (g = 1 → 0 < x ∧ P[x - 1]? = some 9) →
    slice (pairs D') x L =
      wireNextRow g e (loDigits (slice P x L) e) (hiDigits (slice P x L) (beAt P (x + L))).1 := by
  intro Q g D' hprev
  have hg_le : g ≤ 1 := norm_carry_le_one 10 (by omega) P 0 hP (by omega)
  have hlenQ : Q.length = P.length := norm_length 10 P 0
  have hlo : loDigits (slice P x L) e = slice Q x L := by
    rw [← hal]; exact loDigits_slice P x L hxL
  have hhi : (hiDigits (slice P x L) (beAt P (x + L))).1 = slice Q.reverse x L := by
    rw [hiDigits_slice P hrev x L hxL]
  rw [hlo, hhi]
  have hslice_zip : ∀ (A B : List Nat) (s k : Nat),
      slice (List.zipWith (· + ·) A B) s k = List.zipWith (· + ·) (slice A s k) (slice B s k) := by
    intro A B s k
    apply List.ext_getElem?
    intro j
    by_cases hj : j < k
    · simp only [getElem?_slice _ s k j hj, List.getElem?_zipWith']
    · have h1 : (slice (List.zipWith (· + ·) A B) s k).length ≤ j := by
        simp only [slice, List.length_take]; omega
      have h2 : (List.zipWith (· + ·) (slice A s k) (slice B s k)).length ≤ j := by
        simp only [List.length_zipWith, slice, List.length_take]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  rcases (by omega : g = 0 ∨ g = 1) with hg0 | hg1
  · simp only [D', hg0, ite_true, pairs, wireNextRow, beq_self_eq_true]
    exact hslice_zip Q Q.reverse x L
  · obtain ⟨hx_pos, hPprev⟩ := hprev hg1
    have hrevQ1 : (Q ++ [1]).reverse = 1 :: Q.reverse := by simp
    simp only [D', hg1, Nat.one_ne_zero, ite_false, pairs, wireNextRow]
    rw [hrevQ1, hslice_zip (Q ++ [1]) (1 :: Q.reverse) x L]
    have hQ1 : slice (Q ++ [1]) x L = slice Q x L := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < L
      · rw [getElem?_slice _ x L j hj, getElem?_slice _ x L j hj,
            List.getElem?_append_left (by omega)]
      · have h1 : (slice (Q ++ [1]) x L).length ≤ j := by simp only [slice, List.length_take]; omega
        have h2 : (slice Q x L).length ≤ j := by simp only [slice, List.length_take]; omega
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hQr : slice (1 :: Q.reverse) x (L' + 1) = (9 * e) :: (slice Q.reverse x (L' + 1)).dropLast := by
      rw [slice_dropLast Q.reverse x L' (by simp [hlenQ]; omega)]
      have hdrop : (1 :: Q.reverse).drop x = Q.reverse.drop (x - 1) := by
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        simp
      have hsub : slice (1 :: Q.reverse) x (L' + 1) = slice Q.reverse (x - 1) (L' + 1) := by
        unfold slice; rw [hdrop]
      rw [hsub, slice_succ Q.reverse (x - 1) L' (by simp [hlenQ]; omega),
          show (x - 1) + 1 = x by omega]
      congr 1
      have hqprev : Q.reverse[x - 1]? = Q[P.length - 1 - (x - 1)]? := by
        rw [List.getElem?_reverse (by simp [hlenQ]; omega), hlenQ]
      have hidx : P.length - 1 - (x - 1) < P.length := by omega
      rw [norm_getElem P (P.length - 1 - (x - 1)) hidx,
          getElem_mirror P hrev (x - 1) (by omega),
          List.getElem?_eq_getElem (by simp [hlenQ]; omega)] at hqprev
      have hP9 : P[x - 1] = 9 := by
        rw [List.getElem?_eq_getElem (by omega)] at hPprev
        exact Option.some.inj hPprev
      have hbe_eq : carryAt P (P.length - 1 - (x - 1)) = 1 - e := by
        have : P.length - 1 - (x - 1) = P.length - x := by omega
        rw [this]; exact hbe
      rw [hP9, hbe_eq] at hqprev
      have hv := Option.some.inj hqprev
      rw [hv]
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> decide
    rw [hQ1, hQr]
    rfl

theorem stripNines_eq_of_prefix_nines (l : List Nat) (k : Nat) (hk : k ≤ l.length)
    (h9 : ∀ j < k, l[j]? = some 9)
    (hstop : ∀ (hk' : k < l.length), l[k] ≠ 9) :
    stripNines l = (k, l.drop k) := by
  induction k generalizing l with
  | zero =>
      cases l with
      | nil => rfl
      | cons v vs =>
          unfold stripNines
          have hne : v ≠ 9 := hstop (by simp)
          simp [hne]
  | succ k ih =>
      cases l with
      | nil => simp at hk
      | cons v vs =>
          have hv : v = 9 := by
            have h0 := h9 0 (by omega)
            simpa using h0
          subst hv
          unfold stripNines
          simp only [beq_self_eq_true, ite_true]
          have hih := ih vs (by simpa using hk)
            (fun j hj => by simpa using h9 (j + 1) (by omega))
            (fun hk' => by simpa using hstop (by simpa using hk'))
          rw [hih]
          simp

/-- Valid first off-9 cell follows automatically from `beAt P x = 1 - e` and `P[x] ≠ 9`. -/
theorem validW0_of_beAt (P : List Nat) (hrev : P.reverse = P) (hP : ∀ v ∈ P, v ≤ 18)
    (x e : Nat) (hx : x < P.length) (he : e ≤ 1)
    (hbe : beAt P x = 1 - e) (hne9 : P[x] ≠ 9) :
    validW0 e P[x] = true := by
  have hstep := beAt_step P hrev x hx
  have hbe1 := beAt_le_one P hP (x + 1) (by omega)
  have hvle := hP P[x] (List.getElem_mem hx)
  rw [hbe] at hstep
  unfold validW0
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · simp [Nat.ble_eq]; omega
  · simp [Nat.ble_eq]; omega

/-- Sum of entries of a list. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append (a b : List Nat) : sumList (a ++ b) = sumList a + sumList b := by
  induction a with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

/-- Sum of periodic overflow clock `G` over `T` steps starting at `tau0`. -/
def clockSum (G : List Nat) (tau0 : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => clockSum G tau0 T + G[(tau0 + T) % G.length]?.getD 0

theorem clockSum_add (G : List Nat) (tau0 a b : Nat) :
    clockSum G tau0 (a + b) = clockSum G tau0 a + clockSum G (tau0 + a) b := by
  induction b with
  | zero => simp [clockSum]
  | succ b ih =>
      rw [← Nat.add_assoc, clockSum, clockSum, ih]
      simp [Nat.add_assoc]

theorem clockSum_mod (G : List Nat) (tau0 T : Nat) :
    clockSum G (tau0 % G.length) T = clockSum G tau0 T := by
  induction T with
  | zero => rfl
  | succ T ih =>
      simp only [clockSum, ih]
      have hmod : (tau0 % G.length + T) % G.length = (tau0 + T) % G.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod]

theorem clockSum_drop_take (G : List Nat) (r k : Nat) (h : r + k ≤ G.length) :
    clockSum G r k = sumList ((G.drop r).take k) := by
  induction k with
  | zero => simp [clockSum, sumList]
  | succ k ih =>
      rw [clockSum, ih (by omega)]
      have hidx : r + k < G.length := by omega
      have hmod : (r + k) % G.length = r + k := Nat.mod_eq_of_lt hidx
      rw [hmod, List.getElem?_eq_getElem hidx]
      have hlen : k < (G.drop r).length := by simp; omega
      have htake : (G.drop r).take (k + 1) = (G.drop r).take k ++ [(G.drop r)[k]] :=
        List.take_succ_eq_append_getElem hlen
      rw [htake, sumList_append]
      simp [sumList]

theorem clockSum_period (G : List Nat) (hD : 0 < G.length) (tau0 : Nat) :
    clockSum G tau0 G.length = sumList G := by
  let r := tau0 % G.length
  have hr : r < G.length := Nat.mod_lt tau0 hD
  have hsplit : clockSum G r G.length = clockSum G r ((G.length - r) + r) :=
    congrArg (clockSum G r) (by omega)
  rw [← clockSum_mod G tau0 G.length, hsplit, clockSum_add, clockSum_drop_take G r (G.length - r) (by omega)]
  have h1 : (G.drop r).take (G.length - r) = G.drop r := by
    apply List.take_of_length_le; simp
  have h2 : r + (G.length - r) = G.length := by omega
  rw [h1, h2, ← clockSum_mod G G.length r, Nat.mod_self, clockSum_drop_take G 0 r (by omega)]
  simp only [List.drop_zero]
  have h3 := congrArg sumList (List.take_append_drop r G)
  rw [sumList_append] at h3
  omega

theorem clockSum_mul (G : List Nat) (hD : 0 < G.length) (tau0 q : Nat) :
    clockSum G tau0 (q * G.length) = q * sumList G := by
  induction q with
  | zero => simp [clockSum]
  | succ q ih =>
      rw [Nat.succ_mul, clockSum_add, ih, clockSum_period G hD, Nat.succ_mul]

theorem clockSum_le_period (G : List Nat) (hD : 0 < G.length) (tau0 k : Nat) (hk : k ≤ G.length) :
    clockSum G tau0 k ≤ sumList G := by
  have h := clockSum_period G hD tau0
  have hsplit : G.length = k + (G.length - k) := by omega
  rw [hsplit, clockSum_add] at h
  omega

theorem clockSum_upper (G : List Nat) (hD : 0 < G.length) (tau0 T : Nat) :
    G.length * clockSum G tau0 T ≤ T * sumList G + G.length * sumList G := by
  let q := T / G.length
  let r := T % G.length
  have hT : T = q * G.length + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod T G.length).symm
  have hr : r < G.length := Nat.mod_lt T hD
  have hcs : clockSum G tau0 T = q * sumList G + clockSum G (tau0 + q * G.length) r := by
    have he := congrArg (clockSum G tau0) hT
    rw [he, clockSum_add, clockSum_mul G hD]
  have hrem : clockSum G (tau0 + q * G.length) r ≤ sumList G :=
    clockSum_le_period G hD _ r (by omega)
  have hqD : q * G.length ≤ T := by omega
  have hmul1 : G.length * (q * sumList G) = (q * G.length) * sumList G := by
    rw [← Nat.mul_assoc, Nat.mul_comm G.length q]
  have hmul2 : (q * G.length) * sumList G ≤ T * sumList G := Nat.mul_le_mul_right _ hqD
  have hmul3 : G.length * clockSum G (tau0 + q * G.length) r ≤ G.length * sumList G :=
    Nat.mul_le_mul_left _ hrem
  rw [hcs, Nat.mul_add, hmul1]
  omega

/-- A genuine base-10 reverse-and-add orbit `orbit 10 n t` sustaining a periodic neutral 9-wire
`(G, E)` from initial phase `tau0` with nondecreasing front `x t` and window depth `K ≥ 1`. -/
structure SustainsNineWire (G E : List Nat) (K n tau0 : Nat) (x : Nat → Nat) : Prop where
  pos : 0 < n
  D_pos : 0 < G.length
  E_len : E.length = G.length
  K_pos : 1 ≤ K
  E_bit : ∀ tau < G.length, E[tau]?.getD 0 ≤ 1
  G_bit : ∀ tau < G.length, G[tau]?.getD 0 ≤ 1
  window_fits : ∀ t, x t + K ≤ (pairs (digits 10 (orbit 10 n t))).length
  overflow_eq : ∀ t, carryAt (pairs (digits 10 (orbit 10 n t)))
      (pairs (digits 10 (orbit 10 n t))).length = G[(tau0 + t) % G.length]?.getD 0
  wire_low : ∀ t, carryAt (pairs (digits 10 (orbit 10 n t))) (x t) =
      E[(tau0 + t) % G.length]?.getD 0
  wire_high : ∀ t, beAt (pairs (digits 10 (orbit 10 n t))) (x t) =
      1 - E[(tau0 + t) % G.length]?.getD 0
  prev_nine : ∀ t, G[(tau0 + t) % G.length]?.getD 0 = 1 →
      0 < x t ∧ (pairs (digits 10 (orbit 10 n t)))[x t - 1]? = some 9
  front_ne9 : ∀ t, (pairs (digits 10 (orbit 10 n t)))[x t]?.getD 0 ≠ 9
  front_mono : ∀ t, x t ≤ x (t + 1)
  front_nines : ∀ t j, j < x (t + 1) - x t →
      (pairs (digits 10 (orbit 10 n (t + 1))))[x t + j]? = some 9

theorem SustainsNineWire.digits_len_eq {G E : List Nat} {K n tau0 : Nat} {x : Nat → Nat}
    (h : SustainsNineWire G E K n tau0 x) :
    ∀ T, (digits 10 (orbit 10 n T)).length = (digits 10 n).length + clockSum G tau0 T := by
  intro T
  induction T with
  | zero => simp [orbit, clockSum]
  | succ T ih =>
      rw [orbit_succ, digits_step_of_pos _ (orbit_pos n h.pos T)]
      have hlenQ : (norm 10 (pairs (digits 10 (orbit 10 n T))) 0).1.length =
          (digits 10 (orbit 10 n T)).length := by
        rw [norm_length, length_pairs]
      have hg : (norm 10 (pairs (digits 10 (orbit 10 n T))) 0).2 =
          G[(tau0 + T) % G.length]?.getD 0 := by
        have := h.overflow_eq T
        unfold carryAt at this
        simpa [List.take_length] using this
      have hgb : G[(tau0 + T) % G.length]?.getD 0 ≤ 1 := h.G_bit _ (Nat.mod_lt _ h.D_pos)
      rw [hg, clockSum]
      rcases (by omega : G[(tau0 + T) % G.length]?.getD 0 = 0 ∨
          G[(tau0 + T) % G.length]?.getD 0 = 1) with h0 | h1
      · simp [h0, hlenQ, ih]
      · simp [h1, hlenQ, ih, Nat.add_assoc]

theorem SustainsNineWire.sumDx_eq {G E : List Nat} {K n tau0 : Nat} {x : Nat → Nat}
    (h : SustainsNineWire G E K n tau0 x) :
    ∀ T, x 0 + sumDx (fun t => x (t + 1) - x t) T = x T := by
  intro T
  induction T with
  | zero => simp [sumDx]
  | succ T ih =>
      rw [sumDx]
      have hmono := h.front_mono T
      omega

/-- Exact projection of a genuine sustained 9-wire orbit to a `WireWalk G E K`. -/
noncomputable def SustainsNineWire.toWireWalk {G E : List Nat} {K n tau0 : Nat} {x : Nat → Nat}
    (h : SustainsNineWire G E K n tau0 x) : WireWalk G E K where
  tau t := (tau0 + t) % G.length
  w t := slice (pairs (digits 10 (orbit 10 n t))) (x t) K
  stepDx t := x (t + 1) - x t
  tau_lt t := Nat.mod_lt _ h.D_pos
  tau_next t := by
    have h1 : tau0 + (t + 1) = (tau0 + t) + 1 := by omega
    rw [h1, Nat.mod_add_mod]
  w_len t := length_slice _ (x t) K (h.window_fits t)
  w_bound t v hv := by
    have hmem : v ∈ pairs (digits 10 (orbit 10 n t)) :=
      List.mem_of_mem_drop (List.mem_of_mem_take hv)
    have hcan := digits_canonical 10 (by omega) (orbit 10 n t)
    have hle := pairs_bound _ hcan.1 v hmem
    omega
  step_prefix t w1 hw1p := by
    let Pt := pairs (digits 10 (orbit 10 n t))
    let Pt1 := pairs (digits 10 (orbit 10 n (t + 1)))
    let tau := (tau0 + t) % G.length
    let ntau := (tau + 1) % G.length
    have hntau_eq : ntau = (tau0 + (t + 1)) % G.length := by
      have h1 : tau0 + (t + 1) = (tau0 + t) + 1 := by omega
      simp only [ntau, tau]
      rw [h1, Nat.mod_add_mod]
    have hPt_rev : Pt.reverse = Pt := pairs_reverse _
    have hPt1_rev : Pt1.reverse = Pt1 := pairs_reverse _
    have hPt_bound : ∀ v ∈ Pt, v ≤ 18 := pairs_bound _ (digits_canonical 10 (by omega) _).1
    have hPt1_bound : ∀ v ∈ Pt1, v ≤ 18 := pairs_bound _ (digits_canonical 10 (by omega) _).1
    have hfit_t : x t + K ≤ Pt.length := h.window_fits t
    have hfit_t1 : x (t + 1) + K ≤ Pt1.length := h.window_fits (t + 1)
    have hL_le_K : w1.length ≤ K := by
      have := List.IsPrefix.length_le hw1p
      rwa [length_slice Pt (x t) K hfit_t] at this
    have hw1_eq : w1 = slice Pt (x t) w1.length := by
      obtain ⟨rest, hrest⟩ := hw1p
      have htake := congrArg (List.take w1.length) hrest
      rw [List.take_left] at htake
      calc w1 = List.take w1.length (slice Pt (x t) K) := htake
        _ = slice Pt (x t) w1.length := by
            unfold slice; rw [List.take_take, Nat.min_eq_left hL_le_K]
    -- Case w1 = [] is trivial: (0, []) ∈ wireStep G E tau []
    by_cases hL0 : w1.length = 0
    · have hw1_nil : w1 = [] := List.eq_nil_of_length_eq_zero hL0
      subst hw1_nil
      exact ⟨(0, []), by simp [wireStep, wireStepCore], Nat.zero_le _, List.nil_prefix⟩
    -- Main case: 1 ≤ L ≤ K
    have hL_pos : 1 ≤ w1.length := by omega
    have hxL : x t + w1.length ≤ Pt.length := by omega
    have hw1_cons : ∃ w0 ws, w1 = w0 :: ws ∧ validW0 (E[tau]?.getD 0) w0 = true := by
      obtain ⟨L', hL'⟩ : ∃ L', w1.length = L' + 1 := ⟨w1.length - 1, by omega⟩
      have hsc : w1 = Pt[x t]'(by omega) :: slice Pt (x t + 1) L' :=
        hw1_eq.trans (by rw [hL']; exact slice_succ Pt (x t) L' (by omega))
      refine ⟨Pt[x t]'(by omega), slice Pt (x t + 1) L', hsc, ?_⟩
      apply validW0_of_beAt Pt hPt_rev hPt_bound (x t) (E[tau]?.getD 0) (by omega)
        (h.E_bit tau (Nat.mod_lt _ h.D_pos)) (h.wire_high t)
      have hne := h.front_ne9 t
      have hlt0 : x t < Pt.length := by omega
      change Pt[x t]?.getD 0 ≠ 9 at hne
      rw [List.getElem?_eq_getElem hlt0] at hne
      simpa using hne
    obtain ⟨w0_cur, ws_cur, hw1_eq_cons, hval_cur⟩ := hw1_cons
    let bL := beAt Pt (x t + w1.length)
    have hbL_le : bL ≤ 1 := beAt_le_one Pt hPt_bound (x t + w1.length) hxL
    have hhi_eq := hiDigits_slice Pt hPt_rev (x t) w1.length hxL
    have hD1 : digits 10 (orbit 10 n (t + 1)) =
        if (norm 10 Pt 0).2 = 0 then (norm 10 Pt 0).1 else (norm 10 Pt 0).1 ++ [1] :=
      digits_step_of_pos (orbit 10 n t) (orbit_pos n h.pos t)
    have hg_eq : (norm 10 Pt 0).2 = G[tau]?.getD 0 := by
      have := h.overflow_eq t
      unfold carryAt at this
      simpa [Pt, tau, List.take_length] using this
    have hnext_slice : slice Pt1 (x t) w1.length =
        wireNextRow (G[tau]?.getD 0) (E[tau]?.getD 0)
          (loDigits w1 (E[tau]?.getD 0)) (hiDigits w1 bL).1 := by
      have hsp := slice_pairs_next Pt hPt_rev hPt_bound (x t) w1.length (E[tau]?.getD 0)
        (h.E_bit tau (Nat.mod_lt _ h.D_pos)) hxL hL_pos (h.wire_low t) (h.wire_high t)
        (fun hg1 => h.prev_nine t (hg_eq ▸ hg1))
      rw [← hD1, hg_eq, ← hw1_eq] at hsp
      exact hsp
    have hlen_Pt1 : x t + w1.length ≤ Pt1.length := by
      have hg_le : (norm 10 Pt 0).2 ≤ 1 := norm_carry_le_one 10 (by omega) Pt 0 hPt_bound (by omega)
      have hlen_D1 : Pt.length ≤ Pt1.length := by
        simp only [Pt1, Pt, length_pairs, hD1]
        split
        · simp [norm_length, length_pairs]
        · simp [norm_length, length_pairs]
      omega
    have hlen_nxt : (slice Pt1 (x t) w1.length).length = w1.length :=
      length_slice Pt1 (x t) w1.length hlen_Pt1
    let dx := x (t + 1) - x t
    by_cases hdx : dx < w1.length
    · -- Front stays inside the L-cell window: stripNines yields (dx, slice Pt1 (x (t+1)) (L - dx))
      have hstrip : stripNines (slice Pt1 (x t) w1.length) =
          (dx, (slice Pt1 (x t) w1.length).drop dx) := by
        apply stripNines_eq_of_prefix_nines _ dx (by omega)
        · intro j hj
          rw [getElem?_slice Pt1 (x t) w1.length j (by omega)]
          exact h.front_nines t j hj
        · intro hlt
          have hget : (slice Pt1 (x t) w1.length)[dx]? = Pt1[x (t + 1)]? := by
            rw [getElem?_slice Pt1 (x t) w1.length dx hdx]
            have : x t + dx = x (t + 1) := by have := h.front_mono t; omega
            rw [this]
          have hx1_lt : x (t + 1) < Pt1.length := by have := h.K_pos; omega
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hx1_lt] at hget
          have hne := h.front_ne9 (t + 1)
          rw [List.getElem?_eq_getElem hx1_lt] at hne
          have hv := Option.some.inj hget
          simpa [Pt1, hv] using hne
      have hdrop_eq : (slice Pt1 (x t) w1.length).drop dx = slice Pt1 (x (t + 1)) (w1.length - dx) := by
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_drop]
        by_cases hj : j < w1.length - dx
        · rw [getElem?_slice Pt1 (x t) w1.length (dx + j) (by omega),
              getElem?_slice Pt1 (x (t + 1)) (w1.length - dx) j hj]
          have : x t + (dx + j) = x (t + 1) + j := by have := h.front_mono t; omega
          rw [this]
        · have h1 : (slice Pt1 (x t) w1.length).length ≤ dx + j := by omega
          have h2 : (slice Pt1 (x (t + 1)) (w1.length - dx)).length ≤ j := by
            simp only [slice, List.length_take]; omega
          rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
      have hx1_fit : x (t + 1) + (w1.length - dx) ≤ Pt1.length := by omega
      obtain ⟨r, hr⟩ : ∃ r, w1.length - dx = r + 1 := ⟨w1.length - dx - 1, by omega⟩
      have hcons : slice Pt1 (x (t + 1)) (w1.length - dx) =
          Pt1[x (t + 1)]'(by omega) :: slice Pt1 (x (t + 1) + 1) r := by
        rw [hr]; exact slice_succ Pt1 (x (t + 1)) r (by omega)
      have hval0 : validW0 (E[ntau]?.getD 0) (Pt1[x (t + 1)]'(by omega)) = true := by
        apply validW0_of_beAt Pt1 hPt1_rev hPt1_bound (x (t + 1)) (E[ntau]?.getD 0) (by omega)
          (h.E_bit ntau (Nat.mod_lt _ h.D_pos))
        · rw [hntau_eq]; exact h.wire_high (t + 1)
        · have hne := h.front_ne9 (t + 1)
          have hlt1 : x (t + 1) < Pt1.length := by omega
          change Pt1[x (t + 1)]?.getD 0 ≠ 9 at hne
          rw [List.getElem?_eq_getElem hlt1] at hne
          simpa using hne
      refine ⟨(dx, slice Pt1 (x (t + 1)) (w1.length - dx)), ?_, Nat.le_refl _,
              slice_prefix Pt1 (x (t + 1)) (w1.length - dx) K (by omega)⟩
      have hws : wireStep G E tau w1 =
          ([0, 1].filterMap fun bK =>
            let hr := hiDigits w1 bK
            if hr.2 == 1 - E[tau]?.getD 0 then
              let nxt := wireNextRow (G[tau]?.getD 0) (E[tau]?.getD 0) (loDigits w1 (E[tau]?.getD 0)) hr.1
              let sr := stripNines nxt
              match sr.2 with
              | [] => some (w1.length, [])
              | w0n :: rest =>
                  if validW0 (E[ntau]?.getD 0) w0n then some (sr.1, w0n :: rest) else none
            else none) := by
        have hv := wireStep_cons_valid G E tau w0_cur ws_cur hval_cur
        simpa only [← hw1_eq_cons] using hv
      change (dx, slice Pt1 (x (t + 1)) (w1.length - dx)) ∈ wireStep G E tau w1
      rw [hws]
      simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨bL, by omega, ?_⟩
      have hhr2 : (hiDigits w1 bL).2 = 1 - E[tau]?.getD 0 := by
        rw [hw1_eq, hhi_eq]; exact h.wire_high t
      have hstep_eval :
          (if (hiDigits w1 bL).2 == 1 - E[tau]?.getD 0 then
            let sr := stripNines (wireNextRow (G[tau]?.getD 0) (E[tau]?.getD 0)
                (loDigits w1 (E[tau]?.getD 0)) (hiDigits w1 bL).1)
            match sr.2 with
            | [] => some (w1.length, [])
            | w0n :: rest =>
                if validW0 (E[ntau]?.getD 0) w0n then some (sr.1, w0n :: rest) else none
          else none) = some (dx, slice Pt1 (x (t + 1)) (w1.length - dx)) := by
        rw [hhr2, beq_self_eq_true]
        simp only [ite_true]
        rw [← hnext_slice, hstrip, hdrop_eq, hcons]
        simp only [hval0, ite_true, Option.some.injEq, Prod.mk.injEq, true_and]
      exact hstep_eval
    · -- Front jumps past the L-cell window: all L cells of nxt are 9, so stripNines = (L, [])
      have hstrip : stripNines (slice Pt1 (x t) w1.length) = (w1.length, []) := by
        have hs := stripNines_eq_of_prefix_nines (slice Pt1 (x t) w1.length) w1.length (by omega)
          (fun j hj => by
            rw [getElem?_slice Pt1 (x t) w1.length j hj]
            exact h.front_nines t j (by omega))
          (fun hlt => by omega)
        rw [hs, List.drop_eq_nil_of_le (by omega)]
      refine ⟨(w1.length, []), ?_, by omega, List.nil_prefix⟩
      have hws : wireStep G E tau w1 =
          ([0, 1].filterMap fun bK =>
            let hr := hiDigits w1 bK
            if hr.2 == 1 - E[tau]?.getD 0 then
              let nxt := wireNextRow (G[tau]?.getD 0) (E[tau]?.getD 0) (loDigits w1 (E[tau]?.getD 0)) hr.1
              let sr := stripNines nxt
              match sr.2 with
              | [] => some (w1.length, [])
              | w0n :: rest =>
                  if validW0 (E[ntau]?.getD 0) w0n then some (sr.1, w0n :: rest) else none
            else none) := by
        have hv := wireStep_cons_valid G E tau w0_cur ws_cur hval_cur
        simpa only [← hw1_eq_cons] using hv
      change (w1.length, []) ∈ wireStep G E tau w1
      rw [hws]
      simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨bL, by omega, ?_⟩
      have hhr2 : (hiDigits w1 bL).2 = 1 - E[tau]?.getD 0 := by
        rw [hw1_eq, hhi_eq]; exact h.wire_high t
      have hstep_eval :
          (if (hiDigits w1 bL).2 == 1 - E[tau]?.getD 0 then
            let sr := stripNines (wireNextRow (G[tau]?.getD 0) (E[tau]?.getD 0)
                (loDigits w1 (E[tau]?.getD 0)) (hiDigits w1 bL).1)
            match sr.2 with
            | [] => some (w1.length, [])
            | w0n :: rest =>
                if validW0 (E[ntau]?.getD 0) w0n then some (sr.1, w0n :: rest) else none
          else none) = some (w1.length, []) := by
        rw [hhr2, beq_self_eq_true]
        simp only [ite_true]
        rw [← hnext_slice, hstrip]
      exact hstep_eval

/-- **All-Time Strict Impossibility Theorem:** If a checked depth-`K` moving-front trie
certificate has ratio `num / den` strictly exceeding the half-fold speed `sumList G / (2 * D)`,
then NO base-10 integer `n > 0` can sustain the 9-wire `(G, E)` for all time with the front
staying inside the left half `x t + K ≤ (digits 10 (orbit 10 n t)).length / 2`. -/
theorem no_sustained_wire_of_strict {G E : List Nat} {K M num den : Nat} {roots : List WTrie}
    (hcert : wireCertOK G E K M num den roots = true)
    (hstrict : den * sumList G < 2 * G.length * num)
    {n tau0 : Nat} {x : Nat → Nat} (h : SustainsNineWire G E K n tau0 x)
    (hhalf : ∀ t, 2 * x t ≤ (digits 10 (orbit 10 n t)).length) : False := by
  have hlb := (h.toWireWalk).lower_bound hcert
  have hD := h.D_pos
  generalize hD_eq : G.length = D at hstrict hD
  generalize hS_eq : sumList G = S at hstrict
  generalize hL0_eq : (digits 10 n).length = L0
  generalize hT_eq : den * (D * L0 + D * S) + 2 * D * M + 1 = T
  have h1 : num * T ≤ den * x T + M := by
    have hsum := h.sumDx_eq T
    have h0 := hlb T
    dsimp only [SustainsNineWire.toWireWalk] at h0
    have hsub : sumDx (fun t => x (t + 1) - x t) T = x T - x 0 := by omega
    rw [hsub] at h0
    have : den * (x T - x 0) ≤ den * x T := Nat.mul_le_mul_left den (Nat.sub_le _ _)
    omega
  have h2 : 2 * x T ≤ L0 + clockSum G tau0 T := by
    have := hhalf T
    rw [h.digits_len_eq T, hL0_eq] at this
    exact this
  have h3 : D * clockSum G tau0 T ≤ T * S + D * S := by
    rw [← hD_eq, ← hS_eq]; exact clockSum_upper G (by omega) tau0 T
  have h4 : 2 * D * x T ≤ D * L0 + T * S + D * S := by
    have hm : D * (2 * x T) ≤ D * (L0 + clockSum G tau0 T) := Nat.mul_le_mul_left D h2
    rw [Nat.mul_add] at hm
    have heq : 2 * D * x T = D * (2 * x T) := by rw [Nat.mul_comm 2 D, Nat.mul_assoc]
    omega
  have h5 : (2 * D * num) * T ≤ den * (2 * D * x T) + 2 * D * M := by
    have hm := Nat.mul_le_mul_left (2 * D) h1
    rw [Nat.mul_add] at hm
    have e1 : 2 * D * (num * T) = (2 * D * num) * T := (Nat.mul_assoc _ _ _).symm
    have e2 : 2 * D * (den * x T) = den * (2 * D * x T) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * D) den, Nat.mul_assoc]
    rw [e1, e2] at hm
    exact hm
  have h7 : den * (2 * D * x T) ≤ (den * S) * T + den * (D * L0 + D * S) := by
    have hm := Nat.mul_le_mul_left den h4
    have e2 : den * (D * L0 + T * S + D * S) = (den * S) * T + den * (D * L0 + D * S) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have : den * (T * S) = (den * S) * T := by rw [Nat.mul_comm T S, Nat.mul_assoc]
      omega
    rw [e2] at hm
    exact hm
  have hgap : (den * S + 1) * T ≤ (2 * D * num) * T :=
    Nat.mul_le_mul_right T (by omega : den * S + 1 ≤ 2 * D * num)
  rw [Nat.add_mul, Nat.one_mul] at hgap
  omega

/-- **All-Time Bounded-Gap Theorem:** If a checked depth-`K` moving-front trie certificate has
ratio `num / den = sumList G / (2 * D)` equal to the half-fold speed, then for EVERY genuine
base-10 orbit sustaining `(G, E)`, the distance from the front `x T` to the centre
`(digits 10 (orbit 10 n T)).length / 2` is uniformly bounded above for all `T : Nat`!
In particular, no moving wall with a growing inner band (`β > 0`) can exist on `(G, E)`. -/
theorem wire_half_gap_bounded_of_eq {G E : List Nat} {K M num den : Nat} {roots : List WTrie}
    (hcert : wireCertOK G E K M num den roots = true)
    (heq : den * sumList G = 2 * G.length * num)
    {n tau0 : Nat} {x : Nat → Nat} (h : SustainsNineWire G E K n tau0 x) :
    ∀ T : Nat,
      den * (G.length * (digits 10 (orbit 10 n T)).length) ≤
        den * (2 * G.length * x T) +
          den * G.length * ((digits 10 n).length + sumList G) + 2 * G.length * M := by
  intro T
  have hlb := (h.toWireWalk).lower_bound hcert T
  dsimp only [SustainsNineWire.toWireWalk] at hlb
  have hsum := h.sumDx_eq T
  have hsub : sumDx (fun t => x (t + 1) - x t) T = x T - x 0 := by omega
  rw [hsub] at hlb
  have hlen := h.digits_len_eq T
  have hcs := clockSum_upper G h.D_pos tau0 T
  rw [hlen]
  generalize G.length = D at heq hcs ⊢
  generalize sumList G = S at heq hcs ⊢
  generalize (digits 10 n).length = L0
  have h1 : num * T ≤ den * x T + M := by
    have : den * (x T - x 0) ≤ den * x T := Nat.mul_le_mul_left den (Nat.sub_le _ _)
    omega
  have h2 : (2 * D * num) * T ≤ den * (2 * D * x T) + 2 * D * M := by
    have hm := Nat.mul_le_mul_left (2 * D) h1
    rw [Nat.mul_add] at hm
    have e1 : 2 * D * (num * T) = (2 * D * num) * T := (Nat.mul_assoc _ _ _).symm
    have e2 : 2 * D * (den * x T) = den * (2 * D * x T) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * D) den, Nat.mul_assoc]
    rw [e1, e2] at hm
    exact hm
  have h3 : den * (D * (L0 + clockSum G tau0 T)) ≤ den * (D * L0 + T * S + D * S) := by
    apply Nat.mul_le_mul_left den
    rw [Nat.mul_add]
    omega
  have e3 : den * (D * L0 + T * S + D * S) = (den * S) * T + den * D * (L0 + S) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have ea : den * (T * S) = (den * S) * T := by rw [Nat.mul_comm T S, Nat.mul_assoc]
    have eb : den * (D * L0) = den * D * L0 := (Nat.mul_assoc _ _ _).symm
    have ec : den * (D * S) = den * D * S := (Nat.mul_assoc _ _ _).symm
    omega
  rw [e3, heq] at h3
  omega

end MovingWall.NineWire


