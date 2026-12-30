import P196.RegularInvariantLanguages.RegularFamilies.Orbit
import P196.BoundaryProfiles.PureProfiles.Escape

/-! The reset condition is necessary for the actual ordinary step.
Every non-power base has a first strict overshoot outside all four
displayed regular phase families, at its derived threshold time. -/

namespace PaperRegularFamily

open Agent120.Neutral

def RegularWord (b : Nat) (D : List Nat) : Prop :=
  (∃ k, 2≤k ∧ D=W b k) ∨ (∃ k, 1≤k ∧ D=Wt b k) ∨
    (∃ a r, 1≤a ∧ a<b ∧ D=P b a r) ∨ (∃ a r, 1≤a ∧ a<b ∧ D=Q b a r)

def RegularInteger (b n : Nat) : Prop := ∃ D, RegularWord b D ∧ n=val b D

theorem regular_canonical (b : Nat) (hb : 2≤b) (D : List Nat)
    (hD : RegularWord b D) : Canonical b D := by
  rcases hD with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨a,r,ha,hab,rfl⟩ | ⟨a,r,ha,hab,rfl⟩
  · exact W_canonical b k hb
  · exact Wt_canonical b k hb
  · exact P_canonical b a r ha hab
  · exact Q_canonical b a r ha hab

theorem W_prefix (b k : Nat) : (W b k).reverse.take 2=[1,0] := by simp [W]
theorem Wt_prefix (b k : Nat) : (Wt b k).reverse.take 2=[1,0] := by simp [Wt,W]
theorem P_prefix (b a r : Nat) : (P b a r).reverse.take 2=[a,a] := by simp [P,band]
theorem Q_prefix (b a r : Nat) : (Q b a r).reverse.take 2=[a,a] := by simp [Q,band]

theorem regular_prefix (b : Nat) (D : List Nat) (hD : RegularWord b D) :
    D.reverse.take 2=[1,0] ∨ ∃ a,D.reverse.take 2=[a,a] := by
  rcases hD with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨a,r,_,_,rfl⟩ | ⟨a,r,_,_,rfl⟩
  · exact Or.inl (W_prefix b k)
  · exact Or.inl (Wt_prefix b k)
  · exact Or.inr ⟨a,P_prefix b a r⟩
  · exact Or.inr ⟨a,Q_prefix b a r⟩

theorem nonregular_of_prefix (b z : Nat) (D : List Nat) (hz : 0<z)
    (hp : D.reverse.take 2=[1,z+1]) : ¬ RegularWord b D := by
  intro hD
  rcases regular_prefix b D hD with h | ⟨a,h⟩ <;> rw [hp] at h <;> simp at h <;> omega

theorem pOvershoot_nonregular (b a r : Nat) (hh : b<2*a) :
    ¬ RegularWord b (pOvershoot b a r) := by
  apply nonregular_of_prefix b (2*a-b) _ (by omega)
  simp [pOvershoot,band]

theorem qOvershoot_nonregular (b a r : Nat) (hh : b<2*a) :
    ¬ RegularWord b (qOvershoot b a r) := by
  apply nonregular_of_prefix b (2*a-b) _ (by omega)
  simp [qOvershoot,band]

theorem fullNorm_one_canonical (b : Nat) (q D : List Nat) (hb : 2≤b)
    (hn : norm b q 0=(D,1)) : Canonical b (fullNorm b q) := by
  rw [fullNorm_of_one b q D hn]
  constructor
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · have h := norm_digit_lt b (by omega) q 0 d
      rw [hn] at h
      exact h hd
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      omega
  · rw [List.getLast?_append]
    change (some 1 : Option Nat)≠some 0
    decide

theorem pOvershoot_canonical (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    Canonical b (pOvershoot b a r) := by
  have hc := fullNorm_one_canonical b _ _ (by omega) (norm_P_overshoot b a r ha hab hh)
  change Canonical b (wordStep b (P b a r)) at hc
  rwa [word_P_overshoot b a r ha hab hh] at hc

theorem qOvershoot_canonical (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    Canonical b (qOvershoot b a r) := by
  have hc := fullNorm_one_canonical b _ _ (by omega) (norm_Q_overshoot b a r ha hab hh)
  change Canonical b (wordStep b (Q b a r)) at hc
  rwa [word_Q_overshoot b a r ha hab hh] at hc

theorem nonregular_integer (b : Nat) (hb : 2≤b) (D : List Nat)
    (hc : Canonical b D) (hn : ¬ RegularWord b D) : ¬ RegularInteger b (val b D) := by
  rintro ⟨E,hE,he⟩
  have hd := congrArg (digits b) he
  rw [digits_val b hb D hc,digits_val b hb E (regular_canonical b hb E hE)] at hd
  apply hn
  rwa [hd]

theorem ordinary_P_overshoot_nonregular (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    ¬ RegularInteger b (step b (val b (P b a r))) := by
  rw [ordinary_P_overshoot b a r ha hab hh]
  exact nonregular_integer b (by omega) _ (pOvershoot_canonical b a r ha hab hh)
    (pOvershoot_nonregular b a r hh)

theorem ordinary_Q_overshoot_nonregular (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b<2*a) :
    ¬ RegularInteger b (step b (val b (Q b a r))) := by
  rw [ordinary_Q_overshoot b a r ha hab hh]
  exact nonregular_integer b (by omega) _ (qOvershoot_canonical b a r ha hab hh)
    (qOvershoot_nonregular b a r hh)

theorem ordinary_P_reset_iff (b a r : Nat) (ha : 1≤a) (hab : a<b) :
    step b (val b (P b a r))=val b (Wt b (r+2)) ↔ 2*a=b := by
  constructor
  · intro he
    by_cases hl : 2*a<b
    · rw [ordinary_P_low b a r ha hl] at he
      have hd := congrArg (digits b) he
      rw [digits_val b (by omega) _ (P_canonical b (2*a) r (by omega) hl),
        digits_val b (by omega) _ (Wt_canonical b (r+2) (by omega))] at hd
      have hu := congrArg List.head? hd
      change (some (2*a) : Option Nat)=some 0 at hu
      simp only [Option.some.injEq] at hu
      omega
    · by_cases hh : b<2*a
      · exact False.elim (ordinary_P_overshoot_nonregular b a r ha hab hh
          ⟨Wt b (r+2),Or.inr (Or.inl ⟨r+2,by omega,rfl⟩),he⟩)
      · omega
  · exact ordinary_P_reset b a r ha

theorem ordinary_Q_reset_iff (b a r : Nat) (ha : 1≤a) (hab : a<b) :
    step b (val b (Q b a r))=val b (W b (r+2)) ↔ 2*a=b := by
  constructor
  · intro he
    by_cases hl : 2*a<b
    · rw [ordinary_Q_low b a r ha hl] at he
      have hd := congrArg (digits b) he
      rw [digits_val b (by omega) _ (Q_canonical b (2*a) r (by omega) hl),
        digits_val b (by omega) _ (W_canonical b (r+2) (by omega)),W_shape] at hd
      have hu := congrArg List.head? hd
      change (some (2*a) : Option Nat)=some 0 at hu
      simp only [Option.some.injEq] at hu
      omega
    · by_cases hh : b<2*a
      · exact False.elim (ordinary_Q_overshoot_nonregular b a r ha hab hh
          ⟨W b (r+2),Or.inl ⟨r+2,by omega,rfl⟩,he⟩)
      · omega
  · exact ordinary_Q_reset b a r ha

/-- A clean reset along the actual doubling phase chain is possible
exactly in a power-of-two base. This does not exclude later excursions. -/
theorem clean_reset_iff_power_two (b r : Nat) (hb : 2≤b) :
    (∃ j,2^j<b ∧ orbit b (val b (W b (r+2))) (j+2)=val b (Wt b (r+2))) ↔
      ∃ ell,1≤ell ∧ b=2^ell := by
  constructor
  · rintro ⟨j,hj,he⟩
    rw [orbit_succ,first_phase b r j hb hj] at he
    have hr := (ordinary_P_reset_iff b (2^j) r (Nat.pow_pos (by decide)) hj).mp he
    refine ⟨j+1,by omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm]
    exact hr.symm
  · rintro ⟨ell,hell,rfl⟩
    refine ⟨ell-1,Nat.pow_lt_pow_of_lt (by decide) (by omega),?_⟩
    rw [show ell-1+2=ell+1 by omega]
    exact first_reset ell r hell

def threshold (b : Nat) : Nat := PaperPureProfiles.ceilingLog2 b

theorem threshold_data (b : Nat) (hb : 2≤b) :
    0<threshold b ∧ 2^(threshold b-1)<b ∧ b≤2*(2^(threshold b-1)) := by
  have ht : 0<threshold b := by unfold threshold PaperPureProfiles.ceilingLog2; omega
  have hs := PaperPureProfiles.ceilingLog2_spec b hb
  have he : 2*(2^(threshold b-1))=2^threshold b := by
    rw [Nat.mul_comm,← Nat.pow_succ]
    congr 1 <;> omega
  exact ⟨ht,hs.2 (threshold b-1) (by change threshold b-1<threshold b; omega),
    by rw [he]; exact hs.1⟩

theorem nonpower_first_overshoot (b r : Nat) (hb : 2≤b)
    (hn : ¬ ∃ ell,1≤ell ∧ b=2^ell) :
    orbit b (val b (W b (r+2))) (threshold b+1)=
      val b (pOvershoot b (2^(threshold b-1)) r) ∧
    ¬ RegularInteger b (orbit b (val b (W b (r+2))) (threshold b+1)) := by
  obtain ⟨ht,hprev,hnext⟩ := threshold_data b hb
  have hpow : 0<2^(threshold b-1) := Nat.pow_pos (by decide)
  have hh : b<2*(2^(threshold b-1)) := by
    by_cases he : b=2*(2^(threshold b-1))
    · apply False.elim
      apply hn
      refine ⟨threshold b,by omega,?_⟩
      calc
        b=2*(2^(threshold b-1)) := he
        _=2^threshold b := by
          rw [Nat.mul_comm,← Nat.pow_succ]
          congr 1 <;> omega
    · omega
  have hp := first_phase b r (threshold b-1) hb hprev
  rw [show threshold b-1+1=threshold b by omega] at hp
  rw [orbit_succ,hp]
  exact ⟨ordinary_P_overshoot b _ r (by omega) hprev hh,
    ordinary_P_overshoot_nonregular b _ r (by omega) hprev hh⟩

theorem regular_prefix_before_threshold (b r t : Nat) (hb : 2≤b) (ht : t≤threshold b) :
    RegularInteger b (orbit b (val b (W b (r+2))) t) ∧
      ¬ IsPal b (orbit b (val b (W b (r+2))) t) := by
  cases t with
  | zero => exact ⟨⟨W b (r+2),Or.inl ⟨r+2,by omega,rfl⟩,rfl⟩,W_nonpal b (r+2) hb (by omega)⟩
  | succ j =>
    have hj : 2^j<b := (PaperPureProfiles.ceilingLog2_spec b hb).2 j (by exact ht)
    rw [first_phase b r j hb hj]
    have hp : 1≤2^j := Nat.pow_pos (by decide)
    exact ⟨⟨P b (2^j) r,Or.inr (Or.inr (Or.inl ⟨2^j,r,hp,hj,rfl⟩)),rfl⟩,
      P_nonpal b (2^j) r hp hj⟩

end PaperRegularFamily
