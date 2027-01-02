import P196.OriginalMotifCarryBudget
import P196.OriginalMotifCycleBudget

/-!
Exact growth frontier debt for complete original scalar-six/twelve edges.

The final congruence-run length is kept as a natural number. Its excess
over the exact stock suffix is the literal alias debt z. A growth edge
satisfies Kout + 1 = Kin + z. The equivalent finite-frontier equation is
retained, and full Frame return supplies the literal target-cap alignment.

This formalizes the growth part of the arbitrary-calendar frontier-debt
paper at checkpoint6649c913, using the original PairPath carry equations.
The five generic path adapters are literal from the reviewed
OriginalMotifSixTwelveAliasPredecessors packet; singleton_loop_data is
literal from the qualified NineRightDefect adapter retained in
NineReturnSigns. No private declaration is imported.

No bound on the sum of alias debts, no full-cycle exclusion, and no
actual196 witness is asserted. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarGrowthDebt

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget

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

private theorem path_nil_end {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : t = s := by
  cases hp
  rfl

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

private def classCount (d : Nat) (xs : List Nat) : Nat :=
  suffixCount (fun x => decide (x % 9 = d)) xs

private def GrowthCharge (d : Nat) (s : State) : Prop :=
  s.delay.toNat + s.low = d + s.high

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

private theorem suffix_count_le_length (p : Nat → Bool) (xs : List Nat) :
    suffixCount p xs ≤ xs.length := by
  have h := congrArg List.length
    (List.takeWhile_append_dropWhile (p := p) (l := xs.reverse))
  simp only [List.length_append, List.length_reverse] at h
  change (xs.reverse.takeWhile p).length ≤ xs.length
  omega

private theorem suffix_count_mono (p r : Nat → Bool)
    (hpr : ∀ x, p x = true → r x = true) (xs : List Nat) :
    suffixCount p xs ≤ suffixCount r xs := by
  have h : ∀ ys : List Nat,
      (ys.takeWhile p).length ≤ (ys.takeWhile r).length := by
    intro ys
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons x ys ih =>
      cases hp : p x with
      | false =>
        simp only [List.takeWhile, hp, List.length_nil]
        exact Nat.zero_le _
      | true =>
        have hr := hpr x hp
        simpa only [List.takeWhile, hp, hr, List.length_cons] using
          Nat.succ_le_succ ih
  exact h xs.reverse

private theorem stock_count_le_class (q : Nat) (xs : List Nat) :
    stockCount q xs ≤ classCount (q % 9) xs := by
  apply suffix_count_mono
  intro x hx
  have he : x = q := of_decide_eq_true hx
  exact decide_eq_true (congrArg (fun n : Nat => n % 9) he)

private theorem initial_path_low {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s) :
    s.low ≤ 1 := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget hp (by exact Nat.zero_le 1)
  exact hl

private theorem growth_charge_input {s t : State} {r d : Nat}
    (he : Transition s r t) (hl : s.low ≤ 1)
    (ho : s.overflow = 1) (hd : d = 3 ∨ d = 6) :
    GrowthCharge d t ↔ r % 9 = d := by
  have hr := he.1
  have hh := he.2.2.1
  have hlow := congrArg State.low he.2.2.2.2
  change t.low = (r + s.low) / 10 at hlow
  have hdelay := congrArg State.delay he.2.2.2.2
  change t.delay =
    (if s.overflow = 0 then -1 else Int.ofNat ((r + t.high) % 10))
      at hdelay
  rw [ho, if_neg (by decide : ¬ (1 : Nat) = 0)] at hdelay
  have hdn := congrArg Int.toNat hdelay
  change t.delay.toNat = (r + t.high) % 10 at hdn
  unfold GrowthCharge
  rw [hdn, hlow]
  rcases hd with rfl | rfl <;> omega

private theorem growth_charge_output {s t : State} {r d : Nat}
    (he : Transition s r t) (hl : s.low ≤ 1)
    (ho : s.overflow = 1) (hd : d = 3 ∨ d = 6)
    (ht : GrowthCharge d t) :
    emit s r t.high = 2*d ↔ GrowthCharge d s := by
  have hr := he.1
  have hh := he.2.2.1
  have hhigh := he.2.2.2.1
  have hlow := congrArg State.low he.2.2.2.2
  change t.low = (r + s.low) / 10 at hlow
  have hdelay := congrArg State.delay he.2.2.2.2
  change t.delay =
    (if s.overflow = 0 then -1 else Int.ofNat ((r + t.high) % 10))
      at hdelay
  rw [ho, if_neg (by decide : ¬ (1 : Nat) = 0)] at hdelay
  have hdn := congrArg Int.toNat hdelay
  change t.delay.toNat = (r + t.high) % 10 at hdn
  change t.delay.toNat + t.low = d + t.high at ht
  have hsame : t.low = s.high := by
    rcases hd with rfl | rfl <;> omega
  have hmlo := Nat.mod_add_div (r + s.low) 10
  have hmhi := Nat.mod_add_div (r + t.high) 10
  rw [← hlow] at hmlo
  rw [hhigh, ← hdn] at hmhi
  have hem : emit s r t.high = (r + s.low) % 10 + s.delay.toNat := by
    simp only [emit, ho, if_neg (by decide : ¬ (1 : Nat) = 0)]
  change emit s r t.high = 2*d ↔ s.delay.toNat + s.low = d + s.high
  rw [hem]
  omega

private theorem growth_path_counts (d : Nat) (hd : d = 3 ∨ d = 6)
    (n : Nat) :
    ∀ (xs ys : List Nat) (t : State), xs.length = n →
      PairPath (initial 1) xs ys t →
      (GrowthCharge d t ↔ 0 < classCount d xs) ∧
      (GrowthCharge d t →
        stockCount (2*d) ys + 1 = classCount d xs) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs ys t hn hp
    by_cases hx : xs = []
    · subst xs
      have ht := path_nil_end hp
      subst t
      have hnot : ¬ GrowthCharge d (initial 1) := by
        change ¬ (1 + 0 = d + 1)
        rcases hd with rfl | rfl <;> decide
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h
        exact False.elim (hnot h)
      · intro h
        change 0 < 0 at h
        omega
      · intro h
        exact False.elim (hnot h)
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
      change u.overflow = 1 at ho
      have hc := growth_charge_input he hl ho hd
      by_cases hr : xs.getLastD 0 % 9 = d
      · have ht : GrowthCharge d t := hc.mpr hr
        have hC : classCount d xs = classCount d xs.dropLast + 1 := by
          calc
            classCount d xs =
                classCount d (xs.dropLast ++ [xs.getLastD 0]) :=
              congrArg (classCount d) hX
            _ = classCount d xs.dropLast + 1 :=
              suffix_snoc_true (fun x => decide (x % 9 = d))
                xs.dropLast (xs.getLastD 0) (decide_eq_true hr)
        have hpos : 0 < classCount d xs := by rw [hC]; omega
        refine ⟨⟨fun _ => hpos, fun _ => ht⟩, ?_⟩
        intro _
        have hout := growth_charge_output he hl ho hd ht
        by_cases huCharge : GrowthCharge d u
        · have hz : ys.getLastD 0 = 2*d := hem.symm.trans (hout.mpr huCharge)
          have hS : stockCount (2*d) ys =
              stockCount (2*d) ys.dropLast + 1 := by
            calc
              stockCount (2*d) ys =
                  stockCount (2*d) (ys.dropLast ++ [ys.getLastD 0]) :=
                congrArg (stockCount (2*d)) hY
              _ = stockCount (2*d) ys.dropLast + 1 :=
                suffix_snoc_true (fun x => decide (x = 2*d))
                  ys.dropLast (ys.getLastD 0) (decide_eq_true hz)
          have hprev := hi.2 huCharge
          rw [hS, hC]
          omega
        · have hz : ys.getLastD 0 ≠ 2*d := by
            intro hz
            exact huCharge (hout.mp (hem.trans hz))
          have hS : stockCount (2*d) ys = 0 := by
            calc
              stockCount (2*d) ys =
                  stockCount (2*d) (ys.dropLast ++ [ys.getLastD 0]) :=
                congrArg (stockCount (2*d)) hY
              _ = 0 := suffix_snoc_false (fun x => decide (x = 2*d))
                ys.dropLast (ys.getLastD 0) (decide_eq_false hz)
          have hCprev : classCount d xs.dropLast = 0 := by
            have hnpos : ¬ 0 < classCount d xs.dropLast := by
              intro h
              exact huCharge (hi.1.mpr h)
            omega
          rw [hS, hC, hCprev]
      · have ht : ¬ GrowthCharge d t := by
          intro h
          exact hr (hc.mp h)
        have hC : classCount d xs = 0 := by
          calc
            classCount d xs =
                classCount d (xs.dropLast ++ [xs.getLastD 0]) :=
              congrArg (classCount d) hX
            _ = 0 := suffix_snoc_false (fun x => decide (x % 9 = d))
              xs.dropLast (xs.getLastD 0) (decide_eq_false hr)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro h
          exact False.elim (ht h)
        · intro h
          rw [hC] at h
          omega
        · intro h
          exact False.elim (ht h)

private theorem edge_growth_charge {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : a.motif = [q]) (hg : e.overflow = 1) :
    GrowthCharge (q % 9) e.port := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  obtain ⟨he, _⟩ := singleton_loop_data hp
  have hl := initial_path_low e.prefixPath
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  rw [hg] at ho
  have hd : q % 9 = 3 ∨ q % 9 = 6 := by
    rcases hq with rfl | rfl <;> decide
  exact (growth_charge_input he hl ho hd).mpr rfl

/-- Exact growth debt in the original finite prefix. C is the maximal
final congruence run, K the maximal final stock run, and z=C-K retains
every alias coefficient. The output is the literal original prefixPath
output; no target-cap alignment or infinite completion is assumed. -/
theorem scalar_growth_suffix_debt {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : a.motif = [q]) (hg : e.overflow = 1) :
    let K := (a.left.reverse.takeWhile (fun x => decide (x = q))).length
    let C := (a.left.reverse.takeWhile
      (fun x => decide (x % 9 = q % 9))).length
    let Kout := (e.outLeft.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    let z := C-K
    K ≤ C ∧ Kout + 1 = K + z ∧
      (e.outLeft.length - Kout) + z = (a.left.length - K) + 1 := by
  let d := q % 9
  have hd : d = 3 ∨ d = 6 := by
    rcases hq with rfl | rfl <;> decide
  have hphase : 18-q = 2*d := by
    rcases hq with rfl | rfl <;> decide
  have hp : PairPath (initial 1) a.left e.outLeft e.port := by
    simpa only [hg] using e.prefixPath
  have hc := edge_growth_charge e q hq hm hg
  have hcounts := growth_path_counts d hd a.left.length
    a.left e.outLeft e.port rfl hp
  have heq := hcounts.2 hc
  rw [← hphase] at heq
  have hle := stock_count_le_class q a.left
  have hbound := suffix_count_le_length
    (fun x => decide (x % 9 = q % 9)) a.left
  have hlen := path_length hp
  change stockCount q a.left ≤ classCount (q % 9) a.left ∧
    stockCount (18-q) e.outLeft + 1 =
      stockCount q a.left + (classCount (q % 9) a.left - stockCount q a.left) ∧
    (e.outLeft.length - stockCount (18-q) e.outLeft) +
        (classCount (q % 9) a.left - stockCount q a.left) =
      (a.left.length - stockCount q a.left) + 1
  change classCount (q % 9) a.left ≤ a.left.length at hbound
  change stockCount (18-q) e.outLeft + 1 = classCount (q % 9) a.left at heq
  omega

/-- Full returned paths supply the exact target left cap through the
qualified rigid-left theorem. The original right cap, true center,
complete ports, and arbitrary calendar remain fields of the given path.
The literal alias debt is retained; no uniform debt bound is asserted. -/
theorem returned_scalar_growth_debt
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) (j : Nat) (hj : j < p)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : (f j).motif = [q]) (hg : (e j hj).overflow = 1) :
    let K := ((f j).left.reverse.takeWhile (fun x => decide (x = q))).length
    let C := ((f j).left.reverse.takeWhile
      (fun x => decide (x % 9 = q % 9))).length
    let Knext := ((f (j+1)).left.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    let z := C-K
    K ≤ C ∧ Knext + 1 = K + z ∧
      ((f (j+1)).left.length - Knext) + z =
        ((f j).left.length - K) + 1 := by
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
  simpa only [hout] using scalar_growth_suffix_debt (e j hj) q hq hm hg

#print axioms P196.OriginalMotifScalarGrowthDebt.scalar_growth_suffix_debt
#print axioms P196.OriginalMotifScalarGrowthDebt.returned_scalar_growth_debt

end P196.OriginalMotifScalarGrowthDebt
