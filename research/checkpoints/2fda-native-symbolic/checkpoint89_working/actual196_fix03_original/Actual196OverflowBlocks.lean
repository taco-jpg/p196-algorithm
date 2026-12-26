import P196.Actual196OverflowImage

/-!
# A complete spatial block language at the overflow-palindrome frontier

A genuine source whose next complete coefficient word is0/11 has one
physical carry walk through its entire width. That walk returns to its
initial spatial state and decomposes the complete source coefficient word
into zeros, [5,10,5], and [5,15]++9^m++[15,5].

The word is the actual mirrored coefficient word at the same ordinary
orbit index. The walk is spatial: no ordinary-time return, repeated cap,
or actual196 entry into a periodic exterior is inferred.

SOURCE ONLY: independent review and strict verification pending.
-/

namespace OverflowPalindromeBlocks

open DecimalDigits FoldedDecimal OverflowPalindromeImage

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

inductive Phase where
  | quiet
  | rise
  | hold
  | fall
  deriving DecidableEq

/-- The two coordinates are consecutive genuine carry bits. -/
def phaseOf (u d : Nat) : Phase :=
  if u = 0 then
    if d = 0 then Phase.quiet else Phase.rise
  else
    if d = 0 then Phase.fall else Phase.hold

/-- The seven possible local source-coefficient transitions. -/
inductive Edge : Phase → Nat → Phase → Prop where
  | quiet_zero : Edge Phase.quiet 0 Phase.quiet
  | quiet_five : Edge Phase.quiet 5 Phase.rise
  | rise_ten : Edge Phase.rise 10 Phase.fall
  | rise_fifteen : Edge Phase.rise 15 Phase.hold
  | hold_nine : Edge Phase.hold 9 Phase.hold
  | hold_fifteen : Edge Phase.hold 15 Phase.fall
  | fall_five : Edge Phase.fall 5 Phase.quiet

inductive Walk : Phase → List Nat → Phase → Prop where
  | nil (s : Phase) : Walk s [] s
  | cons {s t u : Phase} {a : Nat} {xs : List Nat} :
      Edge s a t → Walk t xs u → Walk s (a :: xs) u

/-- A whole-word factorization. The exponent in each long block is free
and local to that block; no bound on width or number of blocks is imposed. -/
inductive Blocks : List Nat → Prop where
  | nil : Blocks []
  | zero {xs : List Nat} : Blocks xs → Blocks (0 :: xs)
  | short {xs : List Nat} : Blocks xs → Blocks (5 :: 10 :: 5 :: xs)
  | long (m : Nat) {xs : List Nat} :
      Blocks xs → Blocks (5 :: 15 :: (List.replicate m 9 ++ 15 :: 5 :: xs))

/-- The complete finite coefficient word, starting at an explicit index. -/
def word (q : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 => q i :: word q (i + 1) n

private theorem fall_finish (xs : List Nat)
    (h : Walk Phase.fall xs Phase.quiet) :
    ∃ ys, xs = 5 :: ys ∧ Walk Phase.quiet ys Phase.quiet := by
  cases h with
  | cons he ht =>
    cases he
    exact ⟨_, rfl, ht⟩

private theorem hold_finish (xs : List Nat)
    (h : Walk Phase.hold xs Phase.quiet) :
    ∃ m ys, xs = List.replicate m 9 ++ 15 :: 5 :: ys ∧
      Walk Phase.quiet ys Phase.quiet := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    cases h with
    | cons he ht =>
      cases he with
      | hold_nine =>
        obtain ⟨m, ys, hword, htail⟩ := ih ht
        refine ⟨m + 1, ys, ?_, htail⟩
        simp only [List.replicate_succ, List.cons_append]
        exact congrArg (fun zs => 9 :: zs) hword
      | hold_fifteen =>
        obtain ⟨ys, hword, htail⟩ := fall_finish xs ht
        refine ⟨0, ys, ?_, htail⟩
        simpa only [List.replicate_zero, List.nil_append] using
          congrArg (fun zs => 15 :: zs) hword

private theorem closed_walk_blocks (xs : List Nat)
    (h : Walk Phase.quiet xs Phase.quiet) : Blocks xs := by
  have go : ∀ n (ys : List Nat), ys.length = n →
      Walk Phase.quiet ys Phase.quiet → Blocks ys := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen hw
      cases ys with
      | nil => exact Blocks.nil
      | cons a tail =>
        cases hw with
        | cons he ht =>
          cases he with
          | quiet_zero =>
            apply Blocks.zero
            exact ih tail.length (by simp only [List.length_cons] at hlen; omega)
              tail rfl ht
          | quiet_five =>
            cases tail with
            | nil => cases ht
            | cons b rest =>
              cases ht with
              | cons he2 ht2 =>
                cases he2 with
                | rise_ten =>
                  obtain ⟨zs, hword, htail⟩ := fall_finish rest ht2
                  subst rest
                  apply Blocks.short
                  exact ih zs.length
                    (by simp only [List.length_cons] at hlen; omega)
                    zs rfl htail
                | rise_fifteen =>
                  obtain ⟨m, zs, hword, htail⟩ := hold_finish rest ht2
                  subst rest
                  apply Blocks.long m
                  exact ih zs.length
                    (by simp only [List.length_cons, List.length_append,
                      List.length_replicate] at hlen; omega)
                    zs rfl htail
  exact go xs.length xs rfl h

private theorem hold_nines (m : Nat) (xs : List Nat)
    (h : Walk Phase.hold xs Phase.quiet) :
    Walk Phase.hold (List.replicate m 9 ++ xs) Phase.quiet := by
  induction m with
  | zero => simpa only [List.replicate_zero, List.nil_append] using h
  | succ m ih =>
    simpa only [List.replicate_succ, List.cons_append] using
      Walk.cons Edge.hold_nine ih

private theorem blocks_closed_walk (xs : List Nat) (h : Blocks xs) :
    Walk Phase.quiet xs Phase.quiet := by
  induction h with
  | nil => exact Walk.nil Phase.quiet
  | zero _ ih => exact Walk.cons Edge.quiet_zero ih
  | short _ ih =>
    exact Walk.cons Edge.quiet_five
      (Walk.cons Edge.rise_ten (Walk.cons Edge.fall_five ih))
  | long m _ ih =>
    exact Walk.cons Edge.quiet_five (Walk.cons Edge.rise_fifteen
      (hold_nines m _ (Walk.cons Edge.hold_fifteen
        (Walk.cons Edge.fall_five ih))))

/-- Exact complete-word grammar of the seven-edge spatial walk. -/
theorem blocks_iff_closed_walk (xs : List Nat) :
    Blocks xs ↔ Walk Phase.quiet xs Phase.quiet :=
  ⟨blocks_closed_walk xs, closed_walk_blocks xs⟩

private theorem zero_transition (a u d e : Nat)
    (hu : u ≤ 1) (hd : d ≤ 1)
    (hq : a + u = 10 * d) (horder : u ≤ d) (he : e = u) :
    Edge (phaseOf u d) a (phaseOf d e) := by
  have hu' : u = 0 ∨ u = 1 := by omega
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hu' with rfl | rfl
  · rcases hd' with rfl | rfl
    · have ha : a = 0 := by omega
      have he' : e = 0 := by omega
      subst a
      subst e
      exact Edge.quiet_zero
    · have ha : a = 10 := by omega
      have he' : e = 0 := by omega
      subst a
      subst e
      exact Edge.rise_ten
  · rcases hd' with rfl | rfl
    · omega
    · have ha : a = 9 := by omega
      have he' : e = 1 := by omega
      subst a
      subst e
      exact Edge.hold_nine

private theorem eleven_transition (a u d e : Nat)
    (hu : u ≤ 1) (hd : d ≤ 1)
    (hq : a = 5 + 10 * d) (he : u + e = 1) :
    Edge (phaseOf u d) a (phaseOf d e) := by
  have hu' : u = 0 ∨ u = 1 := by omega
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hu' with rfl | rfl
  · rcases hd' with rfl | rfl
    · have ha : a = 5 := by omega
      have he' : e = 1 := by omega
      subst a
      subst e
      exact Edge.quiet_five
    · have ha : a = 15 := by omega
      have he' : e = 1 := by omega
      subst a
      subst e
      exact Edge.rise_fifteen
  · rcases hd' with rfl | rfl
    · have ha : a = 5 := by omega
      have he' : e = 0 := by omega
      subst a
      subst e
      exact Edge.fall_five
    · have ha : a = 15 := by omega
      have he' : e = 0 := by omega
      subst a
      subst e
      exact Edge.hold_fifteen

private theorem root_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    carry q L = 0 ∧ q 0 = 5 ∧ carry q 1 = 0 ∧
      carry q (L - 1) = 1 := by
  obtain ⟨hc, hq, _hr⟩ := (zeroEleven_preimage_iff q L ha).mp hz
  have hfirst : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq, show carry q 0 = 0 by rfl]
  have hzero : carry q 0 = 0 := rfl
  have hp := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  simp only [Nat.zero_add, Nat.sub_zero] at hp
  have hroot := hz.1
  refine ⟨hc, hq, hfirst, ?_⟩
  omega

/-- No value of q beyond its physical width is read. The terminal state
is fixed only after the last genuine transition has been justified. -/
private def physicalState (q : Nat → Nat) (L i : Nat) : Phase :=
  if i < L then phaseOf (carry q i) (carry q (i + 1)) else Phase.quiet

private theorem physical_edge (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L))
    (i : Nat) (hi : i < L) :
    Edge (physicalState q L i) (q i) (physicalState q L (i + 1)) := by
  obtain ⟨hc, hq, _hfirst, hlast⟩ := root_ports q L ha hz
  have hr := ((zeroEleven_preimage_iff q L ha).mp hz).2.2
  by_cases hn : i + 1 < L
  · simp only [physicalState, if_pos hi, if_pos hn]
    change Edge (phaseOf (carry q i) (carry q (i + 1))) (q i)
      (phaseOf (carry q (i + 1)) (carry q (i + 2)))
    have hu := carry_bounded q L ha.2.2.1 i (by omega)
    have hd := carry_bounded q L ha.2.2.1 (i + 1) (by omega)
    have hrow := next_column_no_overflow q L i hi ha.2.2.2.1 hc
    have hsame := (hr i hi).1
    have hnext := spatial_recurrence q L ha hz i hn
    rcases (hr i hi).2 with hzero | heleven
    · obtain ⟨huv, horder, hbalance⟩ := hzero
      have hw : nextColumns q L i = 0 := by omega
      have he : carry q (i + 2) = carry q i := by
        rcases hnext with hz' | he'
        · exact hz'.2
        · omega
      exact zero_transition (q i) (carry q i) (carry q (i + 1))
        (carry q (i + 2)) hu hd (by omega) (by omega) he
    · obtain ⟨huv, hbalance⟩ := heleven
      have hw : nextColumns q L i = 11 := by omega
      have he : carry q i + carry q (i + 2) = 1 := by
        rcases hnext with hz' | he'
        · omega
        · exact he'.2
      exact eleven_transition (q i) (carry q i) (carry q (i + 1))
        (carry q (i + 2)) hu hd (by omega) he
  · have hilast : i = L - 1 := by omega
    have hinext : i + 1 = L := by omega
    have hqi : q i = 5 := by
      have hs := ha.2.2.2.1 0 ha.1
      simp only [Nat.sub_zero] at hs
      rw [hilast]
      omega
    have hu : carry q i = 1 := by simpa only [hilast] using hlast
    have hd : carry q (i + 1) = 0 := by simpa only [hinext] using hc
    simp only [physicalState, if_pos hi, if_neg hn, hu, hd, hqi]
    exact Edge.fall_five

private theorem physical_walk (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    ∀ n i, i + n = L →
      Walk (physicalState q L i) (word q i n) Phase.quiet := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hidx : i = L := by omega
    subst i
    simpa only [word, physicalState, Nat.lt_irrefl, if_false] using
      Walk.nil Phase.quiet
  | succ n ih =>
    intro i hi
    have hiL : i < L := by omega
    exact Walk.cons (physical_edge q L ha hz i hiL)
      (ih (i + 1) (by omega))

/-- Every coefficient of the genuine source belongs to one complete
factorization. No bounded-prefix or finite-width assumption is made. -/
theorem zeroEleven_source_blocks (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    Blocks (word q 0 L) := by
  have hfirst := (root_ports q L ha hz).2.2.1
  have hzero : carry q 0 = 0 := rfl
  have hw := physical_walk q L ha hz L 0 (by omega)
  have hstart : physicalState q L 0 = Phase.quiet := by
    simp only [physicalState, if_pos ha.1, hzero, hfirst, phaseOf, if_true]
  rw [hstart] at hw
  exact closed_walk_blocks _ hw

/-- The complete source word is taken at actual time k, before the two
additions ending at the hypothetical overflowing palindrome at k+2. -/
theorem actual196_overflow_source_blocks (k L : Nat) (d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 k) d L)
    (hpal : Lychrel196.Palindrome (Lychrel196.orbit 196 (k + 2)))
    (hover : carry (nextColumns (columnSum d L) L)
      (nextWidth (columnSum d L) L) = 1) :
    Blocks (word (columnSum d L) 0 L) := by
  let q := columnSum d L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 k) d L hcan
  have hinfo := actual196_overflow_palindrome_source k L d hcan hpal hover
  have hc : carry q L = 0 := hinfo.2.1
  have hw : nextWidth q L = L := by
    simp only [nextWidth, hc, if_true]
  have hz : ZeroEleven (nextWidth q L) (nextColumns q L) := by
    simpa only [hw] using hinfo.1
  exact zeroEleven_source_blocks q L ha hz

#print axioms blocks_iff_closed_walk
#print axioms zeroEleven_source_blocks
#print axioms actual196_overflow_source_blocks

end OverflowPalindromeBlocks
