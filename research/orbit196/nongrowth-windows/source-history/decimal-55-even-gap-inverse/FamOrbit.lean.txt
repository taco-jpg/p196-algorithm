import FamTables
import P196.Drafts.Agent103ResidualFive.ResidualFiveShape

/-! The original ordinary orbit, with no first-hit or width hypothesis. -/
set_option autoImplicit false
namespace DecimalFam5
open Agent107.FoldedTransducer FoldedDecimal DecimalDigits Lychrel196
open Agent119.EightFamilies Agent103.ResidualFive

def atTime (t : Nat) : Word := foldPrefix (V t).1 (V t).2

theorem earlier {m n : Machine} {rs : List Row} (hc : checked m n rs = true)
    {t : Nat} (h : m.accepts (atTime (t+1))) : n.accepts (atTime t) := by
  unfold atTime at h
  rw [V_succ_fst, V_succ_snd] at h
  exact backward hc (V_adm t) h

private theorem nines (r : Nat) : m2.read 3 (List.replicate r 9) none = true := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [List.replicate_succ, Machine.read]
      exact ih

private theorem toSecond (s r : Nat) (hs : 3 ≤ s) (hr : 1 ≤ r)
    (h : orbit 196 (s+2) = fam 5 r) :
    m2.accepts (atTime s) := by
  have hc1 : carry (V (s+1)).2 (V (s+1)).1 = 0 := by
    have hb := V_carry_le (s+1)
    apply Classical.byContradiction
    intro hh
    have hx := last_step_overflow (s+1) 5 r (by decide) (by decide) hr h (by omega)
    have := hx.1
    omega
  obtain ⟨hw,hq⟩ := last_step_no_overflow (s+1) 5 r (by decide) (by decide) h hc1
  have hc : carry (V s).2 (V s).1 = 0 := by
    have hb := V_carry_le s
    apply Classical.byContradiction
    intro hh
    have hx := middle_overflow s 5 r (by decide) (by decide) hr hs hw hq (by omega)
    have := hx.1
    omega
  have profile := (middle_no_overflow_five s r hw hq hc).1
  have hwidth : (V s).1 = 2*r+4 := by
    rw [V_succ_fst] at hw
    simpa [nextWidth, hc] using hw
  have pairs : (atTime s).pairs = 2 :: 12 :: List.replicate r 9 := by
    change letters ((V s).1 / 2) (V s).2 = _
    rw [hwidth, show (2*r+4)/2 = r+2 by omega]
    unfold letters
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add]
    rw [profile 0 (by omega), profile 1 (by omega), fiveSourceDigit_zero, fiveSourceDigit_one]
    congr 2
    apply List.ext_getElem
    · simp
    intro i hi _
    simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_replicate]
    exact (profile (i+2) (by omega)).trans (fiveSourceDigit_mid r (i+2) (by omega) (by omega))
  have cen : (atTime s).center = none := by
    simp [atTime, foldPrefix, inputCenter, hwidth, show (2*r+4)%2 = 0 by omega]
  unfold Machine.accepts
  rw [pairs,cen]
  exact nines r

/-- Every residual occurrence in the actual decimal orbit forces all three
full inverse languages, including each center condition. -/
theorem orbit_inverse (t r : Nat) (h : orbit 196 t = fam 5 r) :
    5 ≤ t ∧ m3.accepts (atTime (t-3)) ∧ m4.accepts (atTime (t-4)) ∧
      m5.accepts (atTime (t-5)) := by
  obtain ⟨ht,hr⟩ := early_or_short 5 r t (by decide) (by decide) h
  obtain ⟨s, he⟩ : ∃ s, t = s+5 := ⟨t-5,by omega⟩
  subst t
  have h2 := toSecond (s+3) r (by omega) hr h
  have h3 := earlier check3 (t := s+2) h2
  have h4 := earlier check4 (t := s+1) h3
  have h5 := earlier check5 (t := s) h4
  exact ⟨ht,h3,h4,h5⟩

private theorem center5 (i : Nat) (l : List Nat) (c : Option Nat)
    (h : m5.read i l c = true) :
    c = some 2 ∨ c = some 6 ∨ c = some 12 ∨ c = some 16 := by
  induction l generalizing i with
  | nil =>
      let f : Nat → Option Nat → Bool := fun j d => match j,d with
        | 4,some 12 => true | 8,some 6 => true
        | 14,some 2 => true | 15,some 16 => true
        | _,_ => false
      change f i c = true at h
      unfold f at h
      split at h <;> simp_all
  | cons a l ih =>
      rw [Machine.read] at h
      exact ih _ (Bool.and_eq_true_iff.mp h).2

private theorem first5 (i v : Nat) (hi : (i,v) = (1,5) ∨ (i,v) = (2,7) ∨ (i,v) = (3,4))
    (l : List Nat) (c : Option Nat) (h : m5.read i l c = true) (hb : ∀ a ∈ l, a ≤ 18) :
    ∃ tail, l = v :: tail ∧ m5.read (i+1) tail c = true ∧ (∀ a ∈ tail, a ≤ 18) := by
  have noend : m5.final i c = false := by
    rcases hi with h'|h'|h' <;> rw [(Prod.mk.inj h').1] <;> rfl
  have next : ∀ a : Fin 19, m5.edge i a.val ≠ 0 → a.val = v ∧ m5.edge i a.val = i+1 := by
    rcases hi with h'|h'|h' <;> rw [(Prod.mk.inj h').1, (Prod.mk.inj h').2] <;> decide +kernel
  cases l with
  | nil => change m5.final i c = true at h; rw [noend] at h; contradiction
  | cons a as =>
      rw [Machine.read] at h
      obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp h
      have ha := hb a (by simp)
      obtain ⟨hx,hy⟩ := next ⟨a,by omega⟩ (bne_iff_ne.mp he)
      change a = v at hx
      change m5.edge i a = i+1 at hy
      rw [hy] at hr
      exact ⟨as,by rw [hx],hr,fun b hh => hb b (List.mem_cons_of_mem _ hh)⟩

/-- Five steps before a hit the three outer pair sums must be exactly 5,7,4.
The center is present, with one of only four even values. -/
theorem orbit_five (t r : Nat) (h : orbit 196 t = 55 * (10^(2*r+2)+1)) :
    (∃ rest, (atTime (t-5)).pairs = 5 :: 7 :: 4 :: rest) ∧
    ((atTime (t-5)).center = some 2 ∨ (atTime (t-5)).center = some 6 ∨
     (atTime (t-5)).center = some 12 ∨ (atTime (t-5)).center = some 16) := by
  have hp := (orbit_inverse t r h).2.2.2
  have hb : ∀ a ∈ (atTime (t-5)).pairs, a ≤ 18 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (V_adm (t-5)).2.2.1 _ (by have := i.isLt; omega)
  obtain ⟨l, hl, h1, b1⟩ := first5 1 5 (by decide) _ _ hp hb
  obtain ⟨k, hk, h2, b2⟩ := first5 2 7 (by decide) _ _ h1 b1
  obtain ⟨p, hp', h3, _⟩ := first5 3 4 (by decide) _ _ h2 b2
  exact ⟨⟨p, by rw [hl,hk,hp']⟩,center5 _ _ _ h3⟩

#print axioms orbit_inverse
#print axioms orbit_five
end DecimalFam5
