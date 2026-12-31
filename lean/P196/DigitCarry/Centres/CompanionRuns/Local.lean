import P196.DigitCarry.Centres.CompanionRuns.Centered

namespace PaperCompanionRuns

open DecimalDigits FoldedDecimal PaperLowCenters RunAncestry

def kap (s : Nat) : Nat := if 10 ≤ s then 1 else 0
def base (s : Nat) : Nat := s-9*kap s
def F (s : Nat) : Nat := 2*base s
def Companion (a x : Nat) : Prop := x=a ∨ x=a+9

theorem kap_bit (s : Nat) : kap s ≤ 1 := by unfold kap; split <;> omega

theorem base_range (s : Nat) (hlo : 1≤s) (hhi : s≤17) (hn : s≠9) :
    1≤base s ∧ base s≤8 := by
  unfold base kap
  split <;> omega

theorem own_companion (s : Nat) (hs : s≤18) :
    (hn : s≠9) →
    (Companion (base s) s) := fun _hn => by
  unfold Companion base kap
  split <;> omega

theorem reset_arithmetic (s u : Nat) (hs : s≤18) (hn : s≠9) (hu : u≤1) :
    (s+u)/10=kap s := by
  unfold kap
  split <;> omega

theorem reset_pair_iff (s u v : Nat) (hs : s≤18) :
    (hn : s≠9) →
    (hu : u≤1) →
    (hv : v≤1) →
    ((s+u)%10+(s+v)%10=F s ↔ u=kap s ∧ v=kap s) := fun _hn hu hv => by
  unfold F base kap
  split <;> omega

theorem outside_no_overflow (s t u : Nat) (hs : s≤18) :
    (hn : s≠9) →
    (ht : t≤18) →
    (hu : u≤1) →
    (hd : (t+u)/10=kap s) →
    (hne : t≠s) →
    ((t+u)%10+(t+kap s)%10 ≠ F s) := fun _hn _ht hu hd hne => by
  by_cases hk : 10≤s
  · simp only [F,base,kap,hk,if_true] at hd ⊢
    omega
  · simp only [F,base,kap,hk,if_false] at hd ⊢
    omega

theorem companion_pair (a x y : Nat) (ha : 1≤a) (hb : a≤8)
    (hx : Companion a x) (hy : Companion a y) :
    (x+kap y)%10+(y+kap x)%10=2*a := by
  have hlo : ¬10≤a := by omega
  have hhi : 10≤a+9 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rw [hx,hy] <;> simp only [kap,hlo,hhi,if_false,if_true] <;> omega

theorem companion_boundary (a x t u : Nat) (ha : 1≤a) (hb : a≤8)
    (hx : Companion a x) (ht : t≤18) (hu : u≤1) (hne : ¬Companion a t) :
    (x+(t+u)/10)%10+(t+kap x)%10 ≠ 2*a := by
  have hna : t≠a := fun h => hne (Or.inl h)
  have hnb : t≠a+9 := fun h => hne (Or.inr h)
  have hlo : ¬10≤a := by omega
  have hhi : 10≤a+9 := by omega
  by_cases htlo : t≤8
  · have hdiv : (t+u)/10=0 := by omega
    rcases hx with hx | hx <;> rw [hx,hdiv] <;>
      simp only [kap,hlo,hhi,if_false,if_true] <;> omega
  · by_cases hnine : t=9
    · have hdiv : (t+u)/10=u := by omega
      rcases hx with hx | hx <;> rw [hx,hdiv,hnine] <;>
        simp only [kap,hlo,hhi,if_false,if_true] <;> omega
    · have hdiv : (t+u)/10=1 := by omega
      rcases hx with hx | hx <;> rw [hx,hdiv] <;>
        simp only [kap,hlo,hhi,if_false,if_true] <;> omega

theorem carry_reset (q : Nat → Nat) (L s i : Nat) (ha : Admissible L q)
    (hi : i<L) (hq : q i=s) (hn : s≠9) : carry q (i+1)=kap s := by
  have hs := ha.2.2.1 i hi
  have hc := carry_bounded q L ha.2.2.1 i (by omega)
  change (q i+carry q i)/10=kap s
  rw [hq]
  exact reset_arithmetic s _ (by omega) hn hc

theorem run_carry (q : Nat → Nat) (L s a i : Nat) (ha : Admissible L q)
    (hr : Run q L s a) (hn : s≠9) (hi : a<i) (hj : i≤L-a) :
    carry q i=kap s := by
  have he : i-1+1=i := by omega
  rw [←he]
  exact carry_reset q L s (i-1) ha (by omega)
    (hr.2.1 _ (by omega) (by omega)) hn

theorem companion_reset (q : Nat → Nat) (L a i : Nat) (ha : Admissible L q)
    (hal : 1≤a) (hah : a≤8) (hi : i<L) (hq : Companion a (q i)) :
    carry q (i+1)=kap (q i) :=
  carry_reset q L (q i) i ha hi rfl (by rcases hq with hq | hq <;> omega)

theorem companion_interior (q : Nat → Nat) (L a u i : Nat) (ha : Admissible L q)
    (hal : 1≤a) (hah : a≤8) (hb : MaxBlock q L (Companion a) u)
    (hov : carry q L=1) (hi : u<i) (hj : i<L-u) :
    nextColumns q L i=2*a := by
  have hsize := hb.1
  have hx := hb.2.1 i (by omega) hj
  have hy := hb.2.1 (i-1) (by omega) (by omega)
  have hl : carry q i=kap (q (i-1)) := by
    have h := companion_reset q L a (i-1) ha hal hah (by omega) hy
    simpa only [show i-1+1=i by omega] using h
  have hr : carry q (L-i)=kap (q i) := by
    have hs := ha.2.2.2.1 i (by omega)
    have h := companion_reset q L a (L-1-i) ha hal hah (by omega)
      (by rw [←hs]; exact hx)
    simpa only [show L-1-i+1=L-i by omega,←hs] using h
  rw [next_overflow_pos q L i ha hov (by omega) (by omega),hl,hr]
  exact companion_pair a _ _ hal hah hx hy

theorem companion_outer (q : Nat → Nat) (L a u : Nat) (ha : Admissible L q)
    (hal : 1≤a) (hah : a≤8) (hb : MaxBlock q L (Companion a) u)
    (hov : carry q L=1) : nextColumns q L u ≠ 2*a := by
  have hsize := hb.1
  have hx := hb.2.1 u (by omega) (by omega)
  by_cases hu : u=0
  · subst u
    rw [next_overflow_zero q L ha hov]
    have ht := carry_top q L ha
    have hc := carry_bounded q L ha.2.2.1 (L-1) (by omega)
    rw [hov] at ht
    rcases hx with hx | hx <;> rw [hx] at ht ⊢ <;> omega
  · have ht := ha.2.2.1 (u-1) (by omega)
    have hc := carry_bounded q L ha.2.2.1 (u-1) (by omega)
    have hlo : carry q u=(q (u-1)+carry q (u-1))/10 := carry_pred q u (by omega)
    have hhi : carry q (L-u)=kap (q u) := by
      have hs := ha.2.2.2.1 u (by omega)
      have h := companion_reset q L a (L-1-u) ha hal hah (by omega)
        (by rw [←hs]; exact hx)
      simpa only [show L-1-u+1=L-u by omega,←hs] using h
    rw [next_overflow_pos q L u ha hov (by omega) (by omega),hlo,hhi]
    exact companion_boundary a _ _ _ hal hah hx ht hc
      (hb.2.2.resolve_left hu)

end PaperCompanionRuns
