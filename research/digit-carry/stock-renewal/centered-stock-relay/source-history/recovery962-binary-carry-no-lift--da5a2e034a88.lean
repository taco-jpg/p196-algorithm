import P196.Foundations.LychrelDigitSums
namespace Recovery962BinaryCarryNoLift
open FoldedDecimal DecimalDigits
def shadow (q : Nat) : Nat := if q % 2 = 1 then 1 else if q < 10 then 0 else 2
theorem shadow_forced (q b c : Nat) (hq : q ≤ 18) (hb : b ≤ 2) (hc : c ≤ 1)
    (hp : q % 2 = b % 2) (he : (q+c)/10 = (b+c)/2) : b = shadow q := by
  unfold shadow
  split
  · omega
  · split <;> omega
def lo (a : Nat) : Nat := a/10
def hi (x h : Nat) : Nat := (x+h)/10
def grow (a x h : Nat) : Nat := (a+hi x h)/10
def Compat (a x h : Nat) : Prop :=
  0<a ∧ a≤18 ∧ x≤18 ∧ h≤1 ∧ 0<shadow a ∧
  lo a = shadow a/2 ∧
  hi x h = (shadow x+h)/2 ∧
  grow a x h = (shadow a+hi x h)/2 ∧
  (x+lo a)/10 = (shadow x+lo a)/2
instance (a x h : Nat) : Decidable (Compat a x h) := by
  unfold Compat
  infer_instance
def next (a x h : Nat) : Nat × Nat :=
  if grow a x h = 0 then
    (a%10+(a+hi x h)%10,(x+lo a)%10+(x+h)%10)
  else
    (a%10+1,(x+lo a)%10+(a+hi x h)%10)
def alive : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, a, x =>
    (decide (Compat a x 0) && alive n (next a x 0).1 (next a x 0).2) ||
    (decide (Compat a x 1) && alive n (next a x 1).1 (next a x 1).2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gate : ∀ a x : Fin 19, alive 8 a.val x.val = false := by decide
inductive Walk : Nat → Nat → Nat → Prop
  | nil (a x) : Walk 0 a x
  | cons {n a x h} : Compat a x h →
      Walk n (next a x h).1 (next a x h).2 → Walk (n+1) a x
theorem walk_alive {n a x} (w : Walk n a x) : alive n a x = true := by
  induction w with
  | nil => rfl
  | @cons n a x h hc w ih =>
    have hh : h=0 ∨ h=1 := by have := hc.2.2.2.1; omega
    rcases hh with rfl|rfl
    · simp [alive,hc,ih]
    · simp [alive,hc,ih]
theorem no_walk (a x : Nat) (ha:a≤18) (hx:x≤18) : ¬ Walk 8 a x := by
  intro hw
  have h := gate ⟨a,by omega⟩ ⟨x,by omega⟩
  have hp := walk_alive hw
  simp only at h
  rw [h] at hp
  contradiction
-- Both digits in each reflected pair have the binary parity shadow;
-- the true incoming/outgoing carry bits agree in bases 2 and 10.
theorem compat_from_bits (a x h A X : Nat)
    (ha : 0<a) (ha' : a≤18) (hx : x≤18) (hh : h≤1)
    (hA : 0<A) (hA' : A≤2) (hX : X≤2)
    (hpa : a%2=A%2) (hpx : x%2=X%2)
    (hl : a/10=A/2)
    (hr : (x+h)/10=(X+h)/2)
    (hg : (a+(x+h)/10)/10=(A+(x+h)/10)/2)
    (hf : (x+a/10)/10=(X+a/10)/2) : Compat a x h := by
  have hsa : A=shadow a := shadow_forced a A 0 ha' hA' (by decide) hpa (by simpa using hl)
  have hsx : X=shadow x := shadow_forced x X h hx hX hh hpx hr
  subst A
  subst X
  exact ⟨ha,ha',hx,hh,hA,hl,hr,hg,hf⟩
theorem original_next (q : Nat→Nat) (L : Nat) (hL:4≤L) (ha:Admissible L q) :
    (nextColumns q L 0,nextColumns q L 1) =
      next (q 0) (q 1) (carry q (L-2)) := by
  have hsym := ha.2.2.2.1
  have h0 := folded_carry_transition q L 0 (by omega) hsym
  have h1 := folded_carry_transition q L 1 (by omega) hsym
  have h0l : carry q 1 = lo (q 0) := by simp [lo,carry]
  have h1r : carry q (L-1) = hi (q 1) (carry q (L-2)) := by
    simpa [hi] using h1.2
  have hclock : carry q L = grow (q 0) (q 1) (carry q (L-2)) := by
    simpa [grow,h1r] using h0.2
  have hb := carry_bounded q L ha.2.2.1 L (by omega)
  rcases show carry q L=0 ∨ carry q L=1 by omega with hf|hg
  · have e0 := folded_emission_no_overflow q L 0 (by omega) hsym hf
    have e1 := folded_emission_no_overflow q L 1 (by omega) hsym hf
    simp only [next, ← hclock,hf,ite_true]
    have he : L-1-1=L-2 := by omega
    simp only [e0,e1,h0l,Nat.sub_zero,h1r,carry,Nat.add_zero,Nat.zero_add,Prod.mk.injEq]
    simp [he,lo]
  · have e0 := folded_emission_overflow q L 0 (by omega) hg
    have e1 := folded_emission_overflow q L 1 (by omega) hg
    have hd := folded_delay_update q L 0 (by omega) hsym
    simp only [next, ← hclock,hg,Nat.one_ne_zero,ite_false]
    have ed : extended q L (L-1) = (q 0 + hi (q 1) (carry q (L-2))) % 10 := by simpa [h1r] using hd
    have ez : extended q L L = 1 := by simp [extended,hg]
    simp only [e0,e1,Nat.sub_zero,ez,ed,h0l,carry,Nat.add_zero,Nat.zero_add]
    rfl
def binaryCarry (b : Nat→Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (b i + binaryCarry b i)/2
def ShadowInput (L : Nat) (q b : Nat→Nat) : Prop :=
  0 < b 0 ∧ (∀i, i<L → b i≤2) ∧
  (∀i, i<L → b i=b (L-1-i)) ∧
  (∀i, i<L → q i % 2 = b i % 2) ∧
  (∀i, i≤L → carry q i=binaryCarry b i)
theorem original_compatible (L : Nat) (q b : Nat→Nat) (hL:4≤L)
    (hq:Admissible L q) (hb:ShadowInput L q b) :
    Compat (q 0) (q 1) (carry q (L-2)) := by
  rcases hb with ⟨hb0,hbd,hbs,hbp,hbc⟩
  have hsym := hq.2.2.2.1
  have h0 := folded_carry_transition q L 0 (by omega) hsym
  have h1 := folded_carry_transition q L 1 (by omega) hsym
  have hc := carry_bounded q L hq.2.2.1
  have hL1 : L-1<L := by omega
  have hL2 : L-2<L := by omega
  have e1 : L-1=(L-2)+1 := by omega
  have e0 : L=(L-1)+1 := by omega
  have hbl : b (L-1)=b 0 := by
    rw [hbs 0 (by omega)]
    simp
  have hbr : b (L-2)=b 1 := by
    have h := hbs 1 (by omega)
    have he:L-1-1=L-2 := by omega
    rw [he] at h
    exact h.symm
  have hl : q 0/10=b 0/2 := by
    simpa [carry,binaryCarry] using hbc 1 (by omega)
  have hr : (q 1 + carry q (L-2))/10=(b 1+carry q (L-2))/2 := by
    have hh := hbc (L-1) (by omega)
    conv at hh => rhs; rw [e1,binaryCarry,hbr,← hbc (L-2) (by omega)]
    have h1r := h1.2
    have he:L-1-1=L-2 := by omega
    rw [he] at h1r
    omega
  have hg : (q 0+(q 1+carry q (L-2))/10)/10 =
      (b 0+(q 1+carry q (L-2))/10)/2 := by
    have hh := hbc L (by omega)
    conv at hh => rhs; rw [e0,binaryCarry,hbl,← hbc (L-1) (by omega)]
    have h0r := h0.2
    simp only [Nat.sub_zero] at h0r
    have h1r := h1.2
    have he:L-1-1=L-2 := by omega
    rw [he] at h1r
    rw [← h1r]
    exact h0r.symm.trans hh
  have hf : (q 1+q 0/10)/10=(b 1+q 0/10)/2 := by
    have hh := hbc 2 (by omega)
    simpa [carry,binaryCarry,← hl] using hh
  exact compat_from_bits _ _ _ _ _ hq.2.1 (hq.2.2.1 0 (by omega))
    (hq.2.2.1 1 (by omega)) (hc (L-2) (by omega)) hb0
    (hbd 0 (by omega)) (hbd 1 (by omega)) (hbp 0 (by omega)) (hbp 1 (by omega))
    hl hr hg hf
theorem no_eight_original
    (L : Nat→Nat) (q b : Nat→Nat→Nat)
    (hL : ∀t, t<8 → 4≤L t)
    (hq : ∀t, t<8 → Admissible (L t) (q t))
    (hb : ∀t, t<8 → ShadowInput (L t) (q t) (b t))
    (hn : ∀t, t<8 → ∀ i, i<2 → q (t+1) i=nextColumns (q t) (L t) i) : False := by
  have hw : ∀n t, t+n≤8 → Walk n (q t 0) (q t 1) := by
    intro n
    induction n with
    | zero => intro t ht; exact Walk.nil _ _
    | succ n ih =>
      intro t ht
      have hs : t<8 := by omega
      have hc := original_compatible (L t) (q t) (b t) (hL t hs) (hq t hs) (hb t hs)
      have hp := original_next (q t) (L t) (hL t hs) (hq t hs)
      have he : (q (t+1) 0,q (t+1) 1) =
          next (q t 0) (q t 1) (carry (q t) (L t-2)) := by
        rw [hn t hs 0 (by omega),hn t hs 1 (by omega),hp]
      have hrec := ih (t+1) (by omega)
      have ha := congrArg Prod.fst he
      have hx := congrArg Prod.snd he
      simp only at ha hx
      rw [ha,hx] at hrec
      exact Walk.cons hc hrec
  exact no_walk _ _ ((hq 0 (by omega)).2.2.1 0 (by have := hL 0 (by omega); omega))
    ((hq 0 (by omega)).2.2.1 1 (by have := hL 0 (by omega); omega)) (hw 8 0 (by omega))
#print axioms original_compatible
#print axioms no_eight_original
#print axioms shadow_forced
#print axioms gate
#print axioms no_walk
#print axioms compat_from_bits
#print axioms original_next
end Recovery962BinaryCarryNoLift
