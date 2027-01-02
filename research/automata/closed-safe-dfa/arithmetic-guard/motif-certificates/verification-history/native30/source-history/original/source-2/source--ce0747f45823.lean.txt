import P196.OriginalMotifScalarGrowthDebt

/-!
Exact flat-step stock loss and full returned-path alias debt.

All counts refer to maximal literal suffixes of the original finite
left caps. The flat proof keeps both carry coordinates at every
original PairPath state; no common-strip or free scalar recurrence is
assumed. A flat step preserves K or loses one stock coefficient.

Combining the flat law with the existing growth debt gives an exact
returned-path balance: the total growth alias gain equals the number
of growth steps plus the sum of flat losses. Every alias gain is kept
literal. No uniform bound on those gains or scalar-cycle exclusion is
claimed.

The generic path and suffix adapters are literal from GrowthDebt
613616. The scalar target adapter is literal from Seam c1c44 and uses
only the original admitted carry-budget and motif-length interfaces.
No private declaration is imported. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarFlatDebt

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget
open P196.OriginalMotifScalarGrowthDebt

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem path_snoc {s u : State} {xs ys : List Nat} {a b : Nat}
    (hp : PairPath s (xs ++ [a]) (ys ++ [b]) u)
    (hlen : xs.length = ys.length) :
    ∃ t : State, PairPath s xs ys t ∧ Transition t a u ∧
      emit t a u.high = b := by
  induction xs generalizing s ys with
  | nil =>
    have hn : ys = [] := List.length_eq_zero.mp (by
      simp only [List.length_nil] at hlen
      omega)
    subst ys
    cases hp with
    | cons he ht =>
      cases ht
      exact ⟨s, PairPath.nil s, he, rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons y ys =>
      have hlen' : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      cases hp with
      | cons he ht =>
        obtain ⟨v, hp', hf, hem⟩ := ih ht hlen'
        exact ⟨v, PairPath.cons he hp', hf, hem⟩

private theorem last_decompose (xs : List Nat) (hne : xs ≠ []) :
    xs = xs.dropLast ++ [xs.getLastD 0] := by
  have he : xs.getLastD 0 = xs.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne]
    rfl
  rw [he]
  exact (List.dropLast_concat_getLast hne).symm

private theorem singleton_loop_data {s : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys s) :
    Transition s q s ∧ ys = [emit s q s.high] := by
  cases hp with
  | cons hst htail =>
    cases htail
    exact ⟨hst, rfl⟩

private def suffixCount (p : Nat → Bool) (xs : List Nat) : Nat :=
  (xs.reverse.takeWhile p).length

private def stockCount (q : Nat) (xs : List Nat) : Nat :=
  suffixCount (fun x => decide (x = q)) xs

private theorem suffix_snoc_true (p : Nat → Bool)
    (xs : List Nat) (x : Nat) (hp : p x = true) :
    suffixCount p (xs ++ [x]) = suffixCount p xs + 1 := by
  unfold suffixCount
  rw [List.reverse_concat]
  simp only [List.takeWhile, hp, List.length_cons, Nat.add_comm]

private theorem suffix_snoc_false (p : Nat → Bool)
    (xs : List Nat) (x : Nat) (hp : p x = false) :
    suffixCount p (xs ++ [x]) = 0 := by
  unfold suffixCount
  rw [List.reverse_concat]
  simp only [List.takeWhile, hp, List.length_nil]

private theorem initial_path_low {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s) :
    s.low ≤ 1 := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget hp (by exact Nat.zero_le 1)
  exact hl

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]


private theorem flat_path_counts (q : Nat) (hq : q = 6 ∨ q = 12)
    (n : Nat) :
    ∀ (xs ys : List Nat) (t : State), xs.length = n →
      PairPath (initial 0) xs ys t →
      (0 < stockCount q xs → t.low = q / 10) ∧
      (t.low = q / 10 → t.high = q / 10 →
        stockCount (18-q) ys ≤ stockCount q xs ∧
        stockCount q xs ≤ stockCount (18-q) ys + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs ys t hn hp
    by_cases hx : xs = []
    · subst xs
      have hlen := path_length hp
      have hy : ys = [] := List.length_eq_zero.mp (by
        simpa only [List.length_nil] using hlen)
      subst ys
      refine ⟨?_, ?_⟩
      · intro h
        change 0 < 0 at h
        omega
      · intro _ _
        change 0 ≤ 0 ∧ 0 ≤ 0 + 1
        constructor <;> omega
    · have hxs : 0 < xs.length := by
        cases xs with
        | nil => exact False.elim (hx rfl)
        | cons x xs => simp only [List.length_cons]; omega
      have hlen := path_length hp
      have hy : ys ≠ [] := by
        intro hz
        rw [hz] at hlen
        simp only [List.length_nil] at hlen
        omega
      have hX := last_decompose xs hx
      have hY := last_decompose ys hy
      have hp' := hp
      rw [hX, hY] at hp'
      have hlen' : xs.dropLast.length = ys.dropLast.length := by
        simp only [List.length_dropLast]
        omega
      obtain ⟨u, hu, he, hem⟩ := path_snoc hp' hlen'
      have hsmall : xs.dropLast.length < n := by
        simp only [List.length_dropLast]
        omega
      have hi := ih xs.dropLast.length hsmall
        xs.dropLast ys.dropLast u rfl hu
      have hl := initial_path_low hu
      have ho := path_overflow hu
      change u.overflow = 0 at ho
      have hrange := he.1
      have hlow := congrArg State.low he.2.2.2.2
      change t.low = (xs.getLastD 0 + u.low) / 10 at hlow
      have hhigh := he.2.2.2.1
      have hem' : ys.getLastD 0 =
          (xs.getLastD 0 + u.low) % 10 +
          (xs.getLastD 0 + t.high) % 10 := by
        calc
          ys.getLastD 0 = emit u (xs.getLastD 0) t.high := hem.symm
          _ = (xs.getLastD 0 + u.low) % 10 +
              (xs.getLastD 0 + t.high) % 10 := by
            simp only [emit, ho, if_pos rfl, ite_true]
      by_cases hr : xs.getLastD 0 = q
      · have hK : stockCount q xs = stockCount q xs.dropLast + 1 := by
          calc
            stockCount q xs =
                stockCount q (xs.dropLast ++ [xs.getLastD 0]) :=
              congrArg (stockCount q) hX
            _ = stockCount q xs.dropLast + 1 :=
              suffix_snoc_true (fun x => decide (x = q))
                xs.dropLast (xs.getLastD 0) (decide_eq_true hr)
        have htlow : t.low = q / 10 := by
          rcases hq with rfl | rfl <;> omega
        refine ⟨fun _ => htlow, ?_⟩
        intro _ hthi
        have huhigh : u.high = q / 10 := by
          rw [hr, hthi] at hhigh
          rcases hq with rfl | rfl <;> omega
        by_cases hulow : u.low = q / 10
        · have hout : ys.getLastD 0 = 18-q := by
            rcases hq with rfl | rfl <;> omega
          have hS : stockCount (18-q) ys =
              stockCount (18-q) ys.dropLast + 1 := by
            calc
              stockCount (18-q) ys =
                  stockCount (18-q) (ys.dropLast ++ [ys.getLastD 0]) :=
                congrArg (stockCount (18-q)) hY
              _ = stockCount (18-q) ys.dropLast + 1 :=
                suffix_snoc_true (fun x => decide (x = 18-q))
                  ys.dropLast (ys.getLastD 0) (decide_eq_true hout)
          have hprev := hi.2 hulow huhigh
          rw [hS, hK]
          omega
        · have hout : ys.getLastD 0 ≠ 18-q := by
            intro hbad
            rcases hq with rfl | rfl <;> omega
          have hS : stockCount (18-q) ys = 0 := by
            calc
              stockCount (18-q) ys =
                  stockCount (18-q) (ys.dropLast ++ [ys.getLastD 0]) :=
                congrArg (stockCount (18-q)) hY
              _ = 0 := suffix_snoc_false (fun x => decide (x = 18-q))
                ys.dropLast (ys.getLastD 0) (decide_eq_false hout)
          have hKprev : stockCount q xs.dropLast = 0 := by
            by_cases hpos : 0 < stockCount q xs.dropLast
            · exact False.elim (hulow (hi.1 hpos))
            · omega
          rw [hS, hK, hKprev]
          constructor <;> omega
      · have hK : stockCount q xs = 0 := by
          calc
            stockCount q xs =
                stockCount q (xs.dropLast ++ [xs.getLastD 0]) :=
              congrArg (stockCount q) hX
            _ = 0 := suffix_snoc_false (fun x => decide (x = q))
              xs.dropLast (xs.getLastD 0) (decide_eq_false hr)
        refine ⟨?_, ?_⟩
        · intro h
          rw [hK] at h
          omega
        · intro htlo hthi
          have hout : ys.getLastD 0 ≠ 18-q := by
            intro hbad
            rcases hq with rfl | rfl <;> omega
          have hS : stockCount (18-q) ys = 0 := by
            calc
              stockCount (18-q) ys =
                  stockCount (18-q) (ys.dropLast ++ [ys.getLastD 0]) :=
                congrArg (stockCount (18-q)) hY
              _ = 0 := suffix_snoc_false (fun x => decide (x = 18-q))
                ys.dropLast (ys.getLastD 0) (decide_eq_false hout)
          rw [hS, hK]
          constructor <;> omega

private theorem edge_scalar_carries {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port.low = q / 10 ∧ e.port.high = q / 10 := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  obtain ⟨he, _⟩ := singleton_loop_data hp
  have hl := initial_path_low e.prefixPath
  have hlo := congrArg State.low he.2.2.2.2
  change e.port.low = (q + e.port.low) / 10 at hlo
  have hhi := he.2.2.1
  have hhigh := he.2.2.2.1
  rcases hq with rfl | rfl <;> constructor <;> omega


/-- A complete flat original edge loses at most one final scalar stock and cannot create an additional matched stock coefficient. -/
theorem scalar_flat_suffix_loss {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : a.motif = [q]) (hf : e.overflow = 0) :
    let K := (a.left.reverse.takeWhile (fun x => decide (x = q))).length
    let Kout := (e.outLeft.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    Kout ≤ K ∧ K ≤ Kout + 1 := by
  have hp : PairPath (initial 0) a.left e.outLeft e.port := by
    simpa only [hf] using e.prefixPath
  have hc := edge_scalar_carries e q hq hm
  exact (flat_path_counts q hq a.left.length
    a.left e.outLeft e.port rfl hp).2 hc.1 hc.2

/-- Exact full Frame return supplies the original target-cap alignment; right caps, true centers, ports and the entire calendar stay in the given edges. -/
theorem returned_scalar_flat_loss
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) (j : Nat) (hj : j < p)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : (f j).motif = [q]) (hf : (e j hj).overflow = 0) :
    let K := ((f j).left.reverse.takeWhile (fun x => decide (x = q))).length
    let Knext := ((f (j+1)).left.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    Knext ≤ K ∧ K ≤ Knext + 1 := by
  have hr := returning_cycle_rigid_left p f e hreturn j hj
  have hne : (f (j+1)).motif ≠ [] := by
    intro hn
    have hlen := edge_motif_length (e j hj)
    rw [hm, hn] at hlen
    simp only [List.length_nil, List.length_cons] at hlen
    omega
  have hgain := hr.2.2.1 hne
  have halign := (e j hj).left_layout
  rw [hgain, hr.2.1] at halign
  have hout : (e j hj).outLeft = (f (j+1)).left := by
    simpa only [motifPower, List.append_nil] using halign
  simpa only [hout] using scalar_flat_suffix_loss (e j hj) q hq hm hf

/-- Exact full-return accounting with every literal alias contribution retained. The empty path is allowed; no positivity or cycle-exclusion assumption is inserted. -/
theorem returned_scalar_alias_debt
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    let q : Nat → Nat := fun j => (f j).motif.getD 0 0
    let K : Nat → Nat := fun j =>
      ((f j).left.reverse.takeWhile (fun x => decide (x = q j))).length
    let z : Nat → Nat := fun j =>
      ((f j).left.reverse.takeWhile
        (fun x => decide (x % 9 = q j % 9))).length - K j
    let o : Nat → Nat := fun j => if hj : j < p then (e j hj).overflow else 0
    let losses : Nat → Nat := fun j => if o j = 0 then K j - K (j+1) else 0
    budgetSum (fun j => if o j = 1 then z j else 0) p =
      budgetSum o p + budgetSum losses p ∧
      ∀ j, j < p → losses j ≤ 1 := by
  classical
  let q : Nat → Nat := fun j => (f j).motif.getD 0 0
  let K : Nat → Nat := fun j => stockCount (q j) (f j).left
  let z : Nat → Nat := fun j =>
    ((f j).left.reverse.takeWhile
      (fun x => decide (x % 9 = q j % 9))).length - K j
  let o : Nat → Nat := fun j => if hj : j < p then (e j hj).overflow else 0
  let losses : Nat → Nat := fun j => if o j = 0 then K j - K (j+1) else 0
  let gains : Nat → Nat := fun j => if o j = 1 then z j else 0
  change budgetSum gains p = budgetSum o p + budgetSum losses p ∧
    ∀ j, j < p → losses j ≤ 1
  have hm : ∀ j, j ≤ p →
      (f j).motif = [6] ∨ (f j).motif = [12] := by
    intro j
    induction j with
    | zero => exact fun _ => hinitial
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h6 | h12
      · exact Or.inr (edge_scalar_target (e j (by omega))
          6 (Or.inl rfl) h6)
      · exact Or.inl (edge_scalar_target (e j (by omega))
          12 (Or.inr rfl) h12)
  have hq : ∀ j, j ≤ p → q j = 6 ∨ q j = 12 := by
    intro j hj
    change (f j).motif.getD 0 0 = 6 ∨ (f j).motif.getD 0 0 = 12
    rcases hm j hj with hh | hh
    · rw [hh]
      exact Or.inl rfl
    · rw [hh]
      exact Or.inr rfl
  have hmq : ∀ j, j ≤ p → (f j).motif = [q j] := by
    intro j hj
    change (f j).motif = [(f j).motif.getD 0 0]
    rcases hm j hj with hh | hh <;> rw [hh] <;> rfl
  have hnext : ∀ j, j < p → q (j+1) = 18-q j := by
    intro j hj
    have hs := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    have he := congrArg (fun B : List Nat => B.getD 0 0) hs
    exact he
  have hKreturn : K p = K 0 := by
    have hleft := congrArg Frame.left hreturn
    have hqreturn : q p = q 0 :=
      congrArg (fun a : Frame => a.motif.getD 0 0) hreturn
    change stockCount (q p) (f p).left = stockCount (q 0) (f 0).left
    rw [hqreturn, hleft]
  have hlocal : ∀ j, j < p →
      K (j+1) + o j + losses j = K j + gains j ∧ losses j ≤ 1 := by
    intro j hj
    have ho : o j ≤ 1 := by
      simpa only [o, dif_pos hj] using (e j hj).start_valid
    have hphase : K (j+1) = stockCount (18-q j) (f (j+1)).left := by
      change stockCount (q (j+1)) (f (j+1)).left =
        stockCount (18-q j) (f (j+1)).left
      rw [hnext j hj]
    by_cases hzero : o j = 0
    · have hf : (e j hj).overflow = 0 := by
        simpa only [o, dif_pos hj] using hzero
      have hb := returned_scalar_flat_loss p f e hreturn j hj
        (q j) (hq j (by omega)) (hmq j (by omega)) hf
      change stockCount (18-q j) (f (j+1)).left ≤ K j ∧
        K j ≤ stockCount (18-q j) (f (j+1)).left + 1 at hb
      rw [← hphase] at hb
      have hL : losses j = K j - K (j+1) := by
        exact if_pos hzero
      have hG : gains j = 0 := by
        exact if_neg (by omega)
      rw [hL, hG, hzero]
      omega
    · have hone : o j = 1 := by omega
      have hg : (e j hj).overflow = 1 := by
        simpa only [o, dif_pos hj] using hone
      have hd := returned_scalar_growth_debt p f e hreturn j hj
        (q j) (hq j (by omega)) (hmq j (by omega)) hg
      have heq := hd.2.1
      change stockCount (18-q j) (f (j+1)).left + 1 = K j + z j at heq
      rw [← hphase] at heq
      have hL : losses j = 0 := by
        exact if_neg hzero
      have hG : gains j = z j := by
        exact if_pos hone
      rw [hL, hG, hone]
      omega
  have htel : ∀ r, r ≤ p →
      K r + budgetSum o r + budgetSum losses r =
        K 0 + budgetSum gains r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [budgetSum, Nat.add_zero]
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep := (hlocal r (by omega)).1
      simp only [budgetSum]
      omega
  have hfull := htel p (Nat.le_refl p)
  rw [hKreturn] at hfull
  exact ⟨by omega, fun j hj => (hlocal j hj).2⟩

#print axioms P196.OriginalMotifScalarFlatDebt.scalar_flat_suffix_loss
#print axioms P196.OriginalMotifScalarFlatDebt.returned_scalar_flat_loss
#print axioms P196.OriginalMotifScalarFlatDebt.returned_scalar_alias_debt

end P196.OriginalMotifScalarFlatDebt
