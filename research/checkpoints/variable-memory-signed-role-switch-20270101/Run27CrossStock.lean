import P196.Foundations.LychrelDigitSums

/-!
Source-only draft for independent Lean 4.19 qualification.
Uses the repository's actual decimal carry, width, canonical representation,
and original orbit. No replacement reverse-add operation.
The explicit Run27 word's initial stock identities are paper/BigInt evidence;
the theorems here are general physical stock transport and return consumers.
-/
namespace Run27CrossStock

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization (iterPairs iterPairs_representation)

/-- Half-open actual LSD-indexed interval. -/
def Stock (q : Nat → Nat) (a b x : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → q i = x

def Neutral (x : Nat) : Prop := x = 0 ∨ x = 9 ∨ x = 18

def Phase (x : Nat) : Prop :=
  x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 10 ∨ x = 14 ∨ x = 16

def advance (x : Nat) : Nat := 2*x - 18*(x/10)

def flatBit (q : Nat → Nat) (L : Nat) : Nat :=
  if carry q L = 0 then 1 else 0

private theorem carry_lock_local (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    (x + (x+c)/10)/10 = (x+c)/10 := by omega

theorem carry_locked (q : Nat → Nat) (L a b x : Nat)
    (hq : ∀ i, i < L → q i ≤ 18)
    (hab : a < b) (hb : b ≤ L) (hu : Stock q a b x) :
    ∀ i, a ≤ i → i < b → carry q (i+1) = carry q (a+1) := by
  have hx : x ≤ 18 := by
    rw [← hu a (Nat.le_refl a) hab]
    exact hq a (by omega)
  intro i
  induction i with
  | zero =>
    intro ha _
    have he : a = 0 := by omega
    rw [he]
  | succ j ih =>
    intro haj hjb
    by_cases he : j+1 = a
    · change carry q (j+1+1) = carry q (a+1)
      rw [he]
    · have haj' : a ≤ j := by omega
      have hj : j < b := by omega
      have h1 := hu j haj' hj
      have h2 := hu (j+1) haj hjb
      have hc := carry_bounded q L hq j (by omega)
      have hs : carry q (j+1+1) = carry q (j+1) := by
        simp only [carry, h1, h2]
        exact carry_lock_local x (carry q j) hx hc
      change carry q (j+1+1) = carry q (a+1)
      rw [hs, ih haj' hj]

theorem reflected_stock (q : Nat → Nat) (L a b x : Nat)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hb : b ≤ L) (hu : Stock q a b x) :
    Stock q (L-b) (L-a) x := by
  intro i hi hj
  have hL : i < L := by omega
  rw [hs i hL]
  exact hu (L-1-i) (by omega) (by omega)

theorem forced_carry (q : Nat → Nat) (L i : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hi : i < L) (hne : q i ≠ 9) :
    carry q (i+1) = q i/10 := by
  have hc := carry_bounded q L hq i (by omega)
  have hv := hq i hi
  simp only [carry]
  omega

/-- Exact equation on the surviving interior, without assuming the two
    physical carry ports are equal. A G erodes only the lower end. -/
theorem transport_equation (q : Nat → Nat) (L a b x i : Nat)
    (ha : Admissible L q) (hab : a < b) (hb : b ≤ L)
    (hu : Stock q a b x)
    (hai : a+1 ≤ i) (hib : i < b)
    (hF : carry q L = 0 → i+1 < b) :
    nextColumns q L i +
      9*(carry q (a+1) + carry q (L-b+1)) = 2*x := by
  have hq := ha.2.2.1
  have hs := ha.2.2.2.1
  have hrf := reflected_stock q L a b x hs hb hu
  have hlo := carry_locked q L a b x hq hab hb hu
  have hhi := carry_locked q L (L-b) (L-a) x hq
    (by omega) (by omega) hrf
  have hlow0 := hlo (i-1) (by omega) (by omega)
  have hlow1 := hlo i (by omega) hib
  have hlidx : i-1+1=i := by omega
  rw [hlidx] at hlow0
  have hhigh0 := hhi (L-1-i) (by omega) (by omega)
  have hhidx : L-1-i+1=L-i := by omega
  rw [hhidx] at hhigh0
  by_cases hflat : carry q L = 0
  · have hstep := hF hflat
    -- The right-neighbour condition is needed before selecting this carry.
    have hhigh1' := hhi (L-2-i) (by omega) (by omega)
    have heq : L-2-i+1=L-1-i := by omega
    rw [heq] at hhigh1'
    have he := next_column_no_overflow q L i (by omega) hs hflat
    rw [hu i (by omega) hib, hlow0, hlow1, hhigh0, hhigh1'] at he
    omega
  · have hcb := carry_bounded q L hq L (Nat.le_refl L)
    have hg : carry q L = 1 := by omega
    have hhigh1 := hhi (L-i) (by omega) (by omega)
    have he := next_column_overflow_interior q L i (by omega) (by omega) hs hg
    rw [hu i (by omega) hib, hu (i-1) (by omega) (by omega),
      hlow0, hlow1, hhigh0, hhigh1] at he
    omega

theorem stock_transport (q : Nat → Nat) (L a b x : Nat)
    (ha : Admissible L q) (hab : a < b) (hb : b ≤ L)
    (hu : Stock q a b x) :
    Stock (nextColumns q L) (a+1) (b-flatBit q L)
      (2*x-9*(carry q (a+1)+carry q (L-b+1))) := by
  intro i hai hib
  have hib' : i < b := by omega
  have hF : carry q L = 0 → i+1 < b := by
    intro hf
    have hbit : flatBit q L = 1 := by simp [flatBit,hf]
    rw [hbit] at hib
    omega
  have he := transport_equation q L a b x i ha hab hb hu hai hib' hF
  omega

theorem equal_forced_ports (q : Nat → Nat) (L a b x : Nat)
    (ha : Admissible L q) (hab : a < b) (hb : b ≤ L)
    (hu : Stock q a b x) (hx : x ≠ 9) :
    carry q (a+1) = x/10 ∧ carry q (L-b+1) = x/10 := by
  have hq := ha.2.2.1
  have hs := ha.2.2.2.1
  have hrf := reflected_stock q L a b x hs hb hu
  have h1 := hu a (Nat.le_refl a) hab
  have h2 := hrf (L-b) (Nat.le_refl _) (by omega)
  have hcl := forced_carry q L a hq (by omega) (by simpa only [h1] using hx)
  have hcr := forced_carry q L (L-b) hq (by omega) (by simpa only [h2] using hx)
  exact ⟨by simpa only [h1] using hcl, by simpa only [h2] using hcr⟩

theorem phase_bounds (x : Nat) (hx : Phase x) :
    2 ≤ x ∧ x ≤ 16 ∧ x ≠ 9 := by
  unfold Phase at hx
  omega

theorem phase_table (x : Nat) (hx : Phase x) :
    Phase (18-x) ∧ Phase (advance x) ∧
      advance x + advance (18-x) = 18 := by
  rcases hx with h|h|h|h|h|h <;> subst x <;> decide

theorem phase_transport (q : Nat → Nat) (L a b x : Nat)
    (ha : Admissible L q) (hab : a < b) (hb : b ≤ L)
    (hx : Phase x) (hu : Stock q a b x) :
    Stock (nextColumns q L) (a+1) (b-flatBit q L) (advance x) := by
  have hp := equal_forced_ports q L a b x ha hab hb hu (phase_bounds x hx).2.2
  have ht := stock_transport q L a b x ha hab hb hu
  rw [hp.1,hp.2] at ht
  have he : 2*x-9*(x/10+x/10) = advance x := by
    unfold advance
    omega
  rwa [he] at ht

theorem neutral_transport (q : Nat → Nat) (L a b x : Nat)
    (ha : Admissible L q) (hab : a < b) (hb : b ≤ L)
    (hx : Neutral x) (hu : Stock q a b x) :
    ∃ y, Neutral y ∧ Stock (nextColumns q L) (a+1) (b-flatBit q L) y := by
  let y := 2*x-9*(carry q (a+1)+carry q (L-b+1))
  refine ⟨y, ?_, stock_transport q L a b x ha hab hb hu⟩
  have hq := ha.2.2.1
  have hcl := carry_bounded q L hq (a+1) (by omega)
  have hcr := carry_bounded q L hq (L-b+1) (by omega)
  rcases hx with h|h|h
  · unfold Neutral
    dsimp [y]
    omega
  · unfold Neutral
    dsimp [y]
    omega
  · have hp := equal_forced_ports q L a b x ha hab hb hu (by omega)
    unfold Neutral
    dsimp [y]
    omega

def flats (q : Nat → Nat) (L t : Nat) : Nat :=
  CarryHistory.noOverflowCount (fun j => (iterPairs q L j).2)
    (fun j => (iterPairs q L j).1) t

theorem flats_succ (q : Nat → Nat) (L t : Nat) :
    flats q L (t+1) = flats q L t +
      flatBit (iterPairs q L t).2 (iterPairs q L t).1 := rfl

theorem width_ge (q : Nat → Nat) (L t : Nat) :
    L ≤ (iterPairs q L t).1 := by
  induction t with
  | zero => exact Nat.le_refl L
  | succ t ih =>
    change L ≤ nextWidth (iterPairs q L t).2 (iterPairs q L t).1
    unfold nextWidth
    split <;> omega

def phaseAt (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => advance (phaseAt x t)

theorem phaseAt_closed (x t : Nat) (hx : Phase x) : Phase (phaseAt x t) := by
  induction t with
  | zero => exact hx
  | succ t ih => exact (phase_table _ ih).2.1

theorem phaseAt_pair (x t : Nat) (hx : Phase x) :
    Phase (phaseAt x t) ∧ Phase (phaseAt (18-x) t) ∧
      phaseAt x t + phaseAt (18-x) t = 18 := by
  induction t with
  | zero =>
    change Phase x ∧ Phase (18-x) ∧ x+(18-x)=18
    exact ⟨hx,(phase_table x hx).1,by have h := phase_bounds x hx; omega⟩
  | succ t ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    have he : phaseAt (18-x) t = 18-phaseAt x t := by omega
    change Phase (advance (phaseAt x t)) ∧
      Phase (advance (phaseAt (18-x) t)) ∧
      advance (phaseAt x t)+advance (phaseAt (18-x) t)=18
    exact ⟨(phase_table _ ha).2.1,(phase_table _ hb).2.1,
      by rw [he]; exact (phase_table _ ha).2.2⟩

/-- Arbitrary-calendar induction: one low-end cell per clock, one
    additional high-end cell per F. -/
theorem phase_survives (q : Nat → Nat) (L a b x : Nat)
    (ha : Admissible L q) (hb : b ≤ L) (hx : Phase x)
    (hu : Stock q a b x) :
    ∀ t, a+t < b-flats q L t →
      Stock (iterPairs q L t).2 (a+t) (b-flats q L t) (phaseAt x t) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa [flats,CarryHistory.noOverflowCount,iterPairs,phaseAt] using hu
  | succ t ih =>
    intro ht
    let r := (iterPairs q L t).2
    let W := (iterPairs q L t).1
    let f := flats q L t
    have hf : flats q L (t+1) = f+flatBit r W := rfl
    rw [hf] at ht
    have hp : a+t < b-f := by omega
    have hW := width_ge q L t
    have hcur := CarryHistory.iterPairs_admissible q L t ha
    have hs := phase_transport r W (a+t) (b-f) (phaseAt x t)
      hcur hp (by omega) (phaseAt_closed x t hx) (ih hp)
    change Stock (nextColumns r W) (a+t+1) (b-flats q L (t+1)) (advance (phaseAt x t))
    rw [hf, ← Nat.sub_sub]
    exact hs

theorem neutral_survives (q : Nat → Nat) (L a b x : Nat)
    (ha : Admissible L q) (hb : b ≤ L) (hx : Neutral x)
    (hu : Stock q a b x) :
    ∀ t, a+t < b-flats q L t →
      ∃ y, Neutral y ∧ Stock (iterPairs q L t).2 (a+t) (b-flats q L t) y := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨x,hx,by simpa [flats,CarryHistory.noOverflowCount,iterPairs] using hu⟩
  | succ t ih =>
    intro ht
    let r := (iterPairs q L t).2
    let W := (iterPairs q L t).1
    let f := flats q L t
    have hf : flats q L (t+1) = f+flatBit r W := rfl
    rw [hf] at ht
    have hp : a+t < b-f := by omega
    have hW := width_ge q L t
    have hcur := CarryHistory.iterPairs_admissible q L t ha
    obtain ⟨y,hy,hs⟩ := ih hp
    obtain ⟨z,hz,hzS⟩ := neutral_transport r W (a+t) (b-f) y
      hcur hp (by omega) hy hs
    refine ⟨z,hz,?_⟩
    change Stock (nextColumns r W) (a+t+1) (b-flats q L (t+1)) z
    rw [hf, ← Nat.sub_sub]
    exact hzS

theorem pair_excludes_bad (q : Nat → Nat) (L i j x y : Nat)
    (hi : i < L) (hj : j < L) (hx : Phase x) (hy : Phase y)
    (hs : x+y=18) (hxi : q i=x) (hyj : q j=y) :
    ¬ BadWord L q := by
  intro h
  rcases h with hlo | ⟨_,hv⟩
  · have h1 := hlo i hi
    have h2 := hlo j hj
    unfold Phase at hx hy
    omega
  · have h1 := hv i hi
    unfold Phase at hx
    omega

/-- Actual numeric adapter: safety of the next ORIGINAL iterate, not
    just of a symbolic model, for every time with both stocks surviving. -/
theorem numeric_pair_safety (n : Nat) (digits q : Nat → Nat)
    (L a b c d x : Nat)
    (hcan : Canonical n digits L)
    (hrep : ∀ i, i < L → columnSum digits L i = q i)
    (ha : Admissible L q) (hb : b ≤ L) (hd : d ≤ L)
    (hx : Phase x) (hu : Stock q a b x) (hv : Stock q c d (18-x)) :
    ∀ t, a+t < b-flats q L t → c+t < d-flats q L t →
      ¬ Palindrome (orbit n (t+1)) := by
  intro t h1 h2
  let r := (iterPairs q L t).2
  let W := (iterPairs q L t).1
  have hp := phase_survives q L a b x ha hb hx hu t h1
  have hq := phase_survives q L c d (18-x) ha hd (phase_table x hx).1 hv t h2
  obtain ⟨hx',hy',hs⟩ := phaseAt_pair x t hx
  have hW := width_ge q L t
  have hbad : ¬ BadWord W r := pair_excludes_bad r W (a+t) (c+t)
    (phaseAt x t) (phaseAt (18-x) t) (by omega) (by omega) hx' hy' hs
    (hp (a+t) (Nat.le_refl _) h1) (hq (c+t) (Nat.le_refl _) h2)
  obtain ⟨e,he,her⟩ := iterPairs_representation n digits q L t hcan hrep
  have hmem : RepresentedBy (fun W r => ¬ BadWord W r) (orbit n t) :=
    ⟨W,r,e,he,her,hbad⟩
  exact representedBy_next_not_palindrome (fun W r => ¬ BadWord W r)
    (fun _ _ h => h) (orbit n t) hmem

/-- The first-G Run27 neutral stock occupies [53+8k,52+12k).
    For a return to rank k+d the target third stock must be nonneutral.
    The following consumer needs no assumption about the intervening calendar. -/
theorem return_requires_contact (q : Nat → Nat) (L k d t : Nat)
    (ha : Admissible L q) (hL : L=131+24*k)
    (hwidth : (iterPairs q L t).1=130+24*(k+d))
    (hstock : Stock q (53+8*k) (52+12*k) 9)
    (hTarget : ∀ i, 52+8*(k+d) ≤ i → i < 52+12*(k+d) →
      ¬ Neutral ((iterPairs q L t).2 i)) :
    4*k ≤ t+1+flats q L t := by
  have hc := DecimalWidthGrowth.width_count_identity q L t
  change (iterPairs q L t).1+flats q L t=L+t at hc
  have hclock : 24*d ≤ t+1 := by omega
  by_contra hnot
  have halive : 53+8*k+t < 52+12*k-flats q L t := by omega
  obtain ⟨z,hz,hS⟩ := neutral_survives q L (53+8*k) (52+12*k) 9
    ha (by omega) (Or.inr (Or.inl rfl)) hstock t halive
  let i := 53+8*k+t
  have hzi := hS i (Nat.le_refl _) halive
  have hforbid := hTarget i (by dsimp [i]; omega) (by dsimp [i]; omega)
  exact hforbid (by rw [hzi]; exact hz)

theorem return_rank_budget (q : Nat → Nat) (L k d t : Nat)
    (ha : Admissible L q) (hL : L=131+24*k)
    (hwidth : (iterPairs q L t).1=130+24*(k+d))
    (hstock : Stock q (53+8*k) (52+12*k) 9)
    (hTarget : ∀ i, 52+8*(k+d) ≤ i → i < 52+12*(k+d) →
      ¬ Neutral ((iterPairs q L t).2 i)) :
    k ≤ 42*d := by
  have hdead := return_requires_contact q L k d t ha hL hwidth hstock hTarget
  have hc := DecimalWidthGrowth.width_count_identity q L t
  change (iterPairs q L t).1+flats q L t=L+t at hc
  have hw := DecimalWidthGrowth.width_lower_bound q L t ha
  omega

#print axioms carry_locked
#print axioms transport_equation
#print axioms stock_transport
#print axioms phase_survives
#print axioms neutral_survives
#print axioms numeric_pair_safety
#print axioms return_requires_contact
#print axioms return_rank_budget

end Run27CrossStock
