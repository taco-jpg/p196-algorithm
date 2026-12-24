import P196.Periodic.AffineReturns.AffineDynamics.Finite

/-! The directed graph of an arbitrary nonnegative conserved integer matrix. -/

namespace PaperAffineDynamics

open PaperAffineRuns
open MovingCorridorFlux (prefixSum)

theorem two_terms_le_sum (f : Nat → Int) (r i j : Nat)
    (hn : ∀ k, k < r → 0 ≤ f k) (hi : i < r) (hj : j < r) (hne : i ≠ j) :
    f i + f j ≤ prefixSum f r := by
  induction r with
  | zero => omega
  | succ r ih =>
    have hp := hn r (by omega)
    simp only [prefixSum]
    by_cases hir : i = r
    · subst i
      have ht := term_le_sum f r j (by omega) (fun k hk => hn k (by omega))
      omega
    · by_cases hjr : j = r
      · subst j
        have ht := term_le_sum f r i (by omega) (fun k hk => hn k (by omega))
        omega
      · have ht := ih (fun k hk => hn k (by omega)) (by omega) (by omega)
        omega

structure ConservedGraph (r : Nat) where
  weight : Nat → Int
  matrix : Nat → Nat → Int
  positive : ∀ i, i < r → 0 < weight i
  nonnegative : Nonnegative r matrix
  conserved : Conserves r weight matrix

namespace ConservedGraph

variable {r : Nat} (G : ConservedGraph r)

def Edge (i j : Fin r) : Prop := 0 < G.matrix j.val i.val

def UnitColumn (i j : Fin r) : Prop :=
  G.matrix j.val i.val = 1 ∧
    ∀ k : Fin r, k ≠ j → G.matrix k.val i.val = 0

theorem edge_weight_le (i j : Fin r) (he : G.Edge i j) :
    G.weight j.val ≤ G.weight i.val := by
  have hp := G.positive j.val j.isLt
  have hn : ∀ k, k < r → 0 ≤ G.weight k * G.matrix k i.val := by
    intro k hk
    exact Int.mul_nonneg (Int.le_of_lt (G.positive k hk))
      (G.nonnegative k hk i.val i.isLt)
  have ht := term_le_sum (fun k => G.weight k * G.matrix k i.val) r j.val j.isLt hn
  have hc := G.conserved i.val i.isLt
  change prefixSum (fun k => G.weight k * G.matrix k i.val) r = G.weight i.val at hc
  rw [hc] at ht
  have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ G.matrix j.val i.val by exact he)
    (show 0 ≤ G.weight j.val by omega)
  simp only [Int.mul_one] at hm
  dsimp only at ht
  omega

/-- Equality of endpoint weights consumes the entire conserved column. -/
theorem equal_weight_column (i j : Fin r) (he : G.Edge i j)
    (hw : G.weight j.val = G.weight i.val) : G.UnitColumn i j := by
  have hp := G.positive j.val j.isLt
  have hn : ∀ k, k < r → 0 ≤ G.weight k * G.matrix k i.val := by
    intro k hk
    exact Int.mul_nonneg (Int.le_of_lt (G.positive k hk))
      (G.nonnegative k hk i.val i.isLt)
  have ht := term_le_sum (fun k => G.weight k * G.matrix k i.val) r j.val j.isLt hn
  have hc := G.conserved i.val i.isLt
  change prefixSum (fun k => G.weight k * G.matrix k i.val) r = G.weight i.val at hc
  rw [hc] at ht
  dsimp only at ht
  have hu : G.matrix j.val i.val = 1 := by
    by_cases h : G.matrix j.val i.val = 1
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left
        (show 2 ≤ G.matrix j.val i.val by unfold Edge at he; omega)
        (show 0 ≤ G.weight j.val by omega)
      omega
  refine ⟨hu,?_⟩
  intro k hkj
  have hval : k.val ≠ j.val := by intro h; exact hkj (Fin.ext h)
  have hb := two_terms_le_sum (fun t => G.weight t * G.matrix t i.val)
    r k.val j.val hn k.isLt j.isLt hval
  rw [hc] at hb
  dsimp only at hb
  rw [hu,Int.mul_one,hw] at hb
  have hkn := G.nonnegative k.val k.isLt i.val i.isLt
  by_cases hz : G.matrix k.val i.val = 0
  · exact hz
  · have hm := Int.mul_pos (G.positive k.val k.isLt)
      (show 0 < G.matrix k.val i.val by omega)
    omega

theorem UnitColumn.unique {i j k : Fin r} (hu : G.UnitColumn i j)
    (he : G.Edge i k) : k = j := by
  by_cases h : k = j
  · exact h
  · have hz := hu.2 k h
    unfold Edge at he
    omega

theorem outgoing (i : Fin r) : ∃ j : Fin r, G.Edge i j := by
  obtain ⟨j,hj,hne⟩ := conserved_columns_present r G.weight G.matrix
    G.positive G.conserved i.val i.isLt
  refine ⟨⟨j,hj⟩,?_⟩
  have hn := G.nonnegative j hj i.val i.isLt
  unfold Edge
  dsimp only
  omega

noncomputable def next (i : Fin r) : Fin r := Classical.choose (G.outgoing i)

theorem next_edge (i : Fin r) : G.Edge i (G.next i) := Classical.choose_spec (G.outgoing i)

def Walk (n : Nat) (x : Nat → Fin r) : Prop :=
  ∀ t, t < n → G.Edge (x t) (x (t+1))

theorem walk_weight_mono (n : Nat) (x : Nat → Fin r) (hx : G.Walk n x)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ n) :
    G.weight (x b).val ≤ G.weight (x a).val := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; omega
    · have hp := ih (by omega) (by omega)
      have hs := G.edge_weight_le (x b) (x (b+1)) (hx b (by omega))
      omega

theorem closed_walk_columns (n : Nat) (x : Nat → Fin r) (hx : G.Walk n x)
    (hclose : x n = x 0) (t : Nat) (ht : t < n) :
    G.UnitColumn (x t) (x (t+1)) := by
  apply G.equal_weight_column _ _ (hx t ht)
  have h1 := G.walk_weight_mono n x hx 0 t (by omega) (by omega)
  have h2 := G.walk_weight_mono n x hx (t+1) n (by omega) (by omega)
  have h3 := G.edge_weight_le _ _ (hx t ht)
  rw [hclose] at h2
  omega

def Cyclic (i : Fin r) : Prop := ∃ p, 0 < p ∧ iter G.next i p = i

theorem closed_walk_cyclic (n : Nat) (hn : 0 < n) (x : Nat → Fin r)
    (hx : G.Walk n x) (hclose : x n = x 0) : G.Cyclic (x 0) := by
  have hi : ∀ t, t ≤ n → iter G.next (x 0) t = x t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [iter,ih (by omega)]
      exact UnitColumn.unique G (G.closed_walk_columns n x hx hclose t (by omega))
        (G.next_edge (x t))
  exact ⟨n,hn,(hi n (by omega)).trans hclose⟩

theorem cyclic_column (i : Fin r) (hi : G.Cyclic i) :
    G.UnitColumn i (G.next i) ∧ G.weight (G.next i).val = G.weight i.val := by
  obtain ⟨p,hp,hloop⟩ := hi
  have hx : G.Walk p (iter G.next i) := by intro t ht; exact G.next_edge _
  have hc : iter G.next i p = iter G.next i 0 := hloop
  have hu := G.closed_walk_columns p (iter G.next i) hx hc 0 hp
  change G.UnitColumn i (G.next i) at hu
  refine ⟨hu,?_⟩
  have h1 := G.edge_weight_le i (G.next i) (G.next_edge i)
  have h2 := G.walk_weight_mono p (iter G.next i) hx 1 p hp (by omega)
  rw [hloop] at h2
  change G.weight i.val ≤ G.weight (G.next i).val at h2
  omega

theorem cyclic_next (i : Fin r) (hi : G.Cyclic i) : G.Cyclic (G.next i) := by
  obtain ⟨p,hp,he⟩ := hi
  exact ⟨p,hp,by rw [iter_commute,he]⟩

/-- The chosen successor detects exactly the original graph's directed cycles. -/
theorem cyclic_iff_closed_walk (i : Fin r) : G.Cyclic i ↔
    ∃ n, 0 < n ∧ ∃ x : Nat → Fin r, G.Walk n x ∧ x 0 = i ∧ x n = i := by
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,iter G.next i,by intro t ht; exact G.next_edge _,rfl,he⟩
  · rintro ⟨n,hn,x,hx,h0,he⟩
    have hh := G.closed_walk_cyclic n hn x hx (he.trans h0.symm)
    rwa [h0] at hh

theorem cyclic_next_injective (i j : Fin r) (hi : G.Cyclic i) (hj : G.Cyclic j)
    (he : G.next i = G.next j) : i = j := by
  obtain ⟨a,ha,hia⟩ := hi
  obtain ⟨b,hb,hjb⟩ := hj
  have hp : 0 < a*b := Nat.mul_pos ha hb
  have hip := iter_period_mul G.next i a b hia
  have hjp : iter G.next j (a*b) = j := by
    simpa only [Nat.mul_comm] using iter_period_mul G.next j b a hjb
  have hleft : iter G.next (G.next i) (a*b-1) = i := by
    rw [iter_commute]
    change iter G.next i ((a*b-1)+1) = i
    rwa [show a*b-1+1=a*b by omega]
  have hright : iter G.next (G.next j) (a*b-1) = j := by
    rw [iter_commute]
    change iter G.next j ((a*b-1)+1) = j
    rwa [show a*b-1+1=a*b by omega]
  rw [he] at hleft
  exact hleft.symm.trans hright

theorem cyclic_next_surjective (i : Fin r) (hi : G.Cyclic i) :
    ∃ j : Fin r, G.Cyclic j ∧ G.next j = i := by
  obtain ⟨p,hp,he⟩ := hi
  have hc : ∀ t, G.Cyclic (iter G.next i t) := by
    intro t
    induction t with
    | zero => exact ⟨p,hp,he⟩
    | succ t ih => exact G.cyclic_next _ ih
  refine ⟨iter G.next i (p-1),hc (p-1),?_⟩
  change iter G.next i ((p-1)+1) = i
  rwa [show p-1+1=p by omega]

/-- No directed edge can leave a cycle; the outgoing coefficient is one. -/
theorem cyclic_edge_closed (i j : Fin r) (hi : G.Cyclic i) (he : G.Edge i j) :
    j = G.next i ∧ G.Cyclic j := by
  have hj := UnitColumn.unique G (G.cyclic_column i hi).1 he
  exact ⟨hj,by rw [hj]; exact G.cyclic_next i hi⟩

theorem walk_cyclic_propagates (n : Nat) (x : Nat → Fin r) (hx : G.Walk n x)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ n) (ha : G.Cyclic (x a)) :
    G.Cyclic (x b) := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact ha
  | succ b ih =>
    by_cases he : a = b+1
    · simpa only [he] using ha
    · have hp := ih (by omega) (by omega)
      exact (G.cyclic_edge_closed _ _ hp (hx b (by omega))).2

/-- Every path of r edges ends on a closed permutation component. -/
theorem long_walk_terminal_cyclic (x : Nat → Fin r) (hx : G.Walk r x) :
    G.Cyclic (x r) := by
  obtain ⟨a,b,hab,hbr,he⟩ := finite_repeat r x
  have hwalk : G.Walk (b-a) (fun t => x (a+t)) := by
    intro t ht
    simpa only [Nat.add_assoc] using hx (a+t) (by omega)
  have hclose : x (a+(b-a)) = x (a+0) := by
    simp only [Nat.add_zero,show a+(b-a)=b by omega]
    exact he.symm
  have hc := G.closed_walk_cyclic (b-a) (by omega) (fun t => x (a+t)) hwalk hclose
  change G.Cyclic (x a) at hc
  exact G.walk_cyclic_propagates r x hx a r (by omega) (by omega) hc

noncomputable def cyclePeriod (i : Fin r) : Nat := by
  classical
  exact if h : G.Cyclic i then Classical.choose h else 1

theorem cyclePeriod_positive (i : Fin r) : 0 < G.cyclePeriod i := by
  unfold cyclePeriod
  split
  · exact (Classical.choose_spec (by assumption : G.Cyclic i)).1
  · decide

theorem cyclePeriod_spec (i : Fin r) (hi : G.Cyclic i) :
    iter G.next i (G.cyclePeriod i) = i := by
  unfold cyclePeriod
  rw [dif_pos hi]
  exact (Classical.choose_spec hi).2

noncomputable def periodEntry (i : Nat) : Nat :=
  if h : i < r then G.cyclePeriod ⟨i,h⟩ else 1

noncomputable def commonPeriod : Nat := prefixProduct G.periodEntry r

theorem commonPeriod_positive : 0 < G.commonPeriod := by
  apply product_positive
  intro i hi
  simp only [periodEntry,dif_pos hi]
  exact G.cyclePeriod_positive _

theorem commonPeriod_spec (i : Fin r) (hi : G.Cyclic i) :
    iter G.next i G.commonPeriod = i := by
  have hd := term_dvd_product G.periodEntry r i.val i.isLt
  change G.periodEntry i.val ∣ G.commonPeriod at hd
  have he : G.periodEntry i.val = G.cyclePeriod i := by simp [periodEntry,i.isLt]
  rw [he] at hd
  obtain ⟨k,hk⟩ := hd
  rw [hk]
  exact iter_period_mul G.next i (G.cyclePeriod i) k (G.cyclePeriod_spec i hi)

end ConservedGraph
end PaperAffineDynamics
