import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Fusion196.ScalarPortCone

/-- Port code is 20*l + 10*h + d.  In F the delayed digit is zero. -/
def ports (lowF g : Bool) : List Nat :=
  if lowF then (if g then [14,33] else [0])
  else (if g then [6,25] else [30])

structure Edge where
  q : Nat
  r : Nat
  left : Nat
  deriving DecidableEq, Repr

def edge (g : Bool) (p q l d : Nat) : Option Edge :=
  let L := p / 20
  let b := (p / 10) % 2
  let D := p % 10
  let h := (q+b)/10
  let hi := (q+b)%10
  if (q+l)/10 = L ∧ (if g then hi = D else d = 0) then
    some ⟨q, (q+l)%10 + (if g then d else hi), 20*l+10*h+d⟩
  else none

def edges (lowF g : Bool) : List Edge :=
  (ports lowF g).flatMap fun p =>
    (List.range 19).flatMap fun q =>
      (List.range 2).flatMap fun l =>
        (List.range 10).filterMap fun d => edge g p q l d

def good (lowF g : Bool) (e : Edge) : Bool :=
  decide (0 < e.q) && (ports lowF g).contains e.left

def past2 (lowF g : Bool) (q : Nat) : Bool :=
  (edges lowF g).any fun a =>
    (edges lowF (!g)).any fun b => a.r == b.q && b.r == q

def future2 (lowF g : Bool) (q : Nat) : Bool :=
  (edges lowF (!g)).any fun a =>
    (edges lowF g).any fun b => q == a.q && a.r == b.q

def table (lowF g : Bool) : Bool :=
  (edges lowF g).all fun e =>
    !(past2 lowF g e.q && future2 lowF g e.r) || good lowF g e

theorem table_true (lowF g : Bool) : table lowF g = true := by
  cases lowF <;> cases g <;> decide

theorem middle_gate (lowF g : Bool) (e : Edge)
    (he : e ∈ edges lowF g) (hp : past2 lowF g e.q = true)
    (hf : future2 lowF g e.r = true) : good lowF g e = true := by
  have ht := table_true lowF g
  unfold table at ht
  have h := (List.all_eq_true.mp ht) e he
  simpa [hp,hf] using h

theorem past_of_edges (lowF g : Bool) (a b : Edge)
    (ha : a ∈ edges lowF g) (hb : b ∈ edges lowF (!g))
    (hab : a.r = b.q) : past2 lowF g b.r = true := by
  unfold past2
  apply List.any_eq_true.mpr
  refine ⟨a,ha,?_⟩
  apply List.any_eq_true.mpr
  exact ⟨b,hb,by simp [hab]⟩

theorem future_of_edges (lowF g : Bool) (a b : Edge)
    (ha : a ∈ edges lowF (!g)) (hb : b ∈ edges lowF g)
    (hab : a.r = b.q) : future2 lowF g a.q = true := by
  unfold future2
  apply List.any_eq_true.mpr
  refine ⟨a,ha,?_⟩
  apply List.any_eq_true.mpr
  exact ⟨b,hb,by simp [hab]⟩

/-- Five good right-port clocks force the middle left-port clock good. -/
theorem five (lowF g : Bool) (a b e c d : Edge)
    (ha : a ∈ edges lowF g) (hb : b ∈ edges lowF (!g))
    (he : e ∈ edges lowF g) (hc : c ∈ edges lowF (!g))
    (hd : d ∈ edges lowF g)
    (hab : a.r = b.q) (hbe : b.r = e.q)
    (hec : e.r = c.q) (hcd : c.r = d.q) : good lowF g e = true := by
  apply middle_gate lowF g e he
  · rw [←hbe]
    exact past_of_edges lowF g a b ha hb hab
  · rw [hec]
    exact future_of_edges lowF g c d hc hd hcd

/-- A forbidden-port path spreading at most two clocks per spatial column
cannot remain inside a halfwidth growing only one pair per four clocks.
Time is relative to the start of the presumed strict-FG tail regime. -/
theorem finite_cone (m : Nat → Nat) (Bad : Nat → Nat → Prop) (M t0 : Nat)
    (hm : ∀ t, m t ≤ M + t/4 + 1)
    (hfit : ∀ i t, Bad i t → i+3 ≤ m t)
    (hprop : ∀ i t, 2 ≤ t → Bad i t →
      ∃ u, t ≤ u+2 ∧ u ≤ t+2 ∧ Bad (i+1) u)
    (ht0 : 2*M+6 ≤ t0) : ¬ Bad 0 t0 := by
  intro hb
  have path : ∀ i, ∃ t, 2 ≤ t ∧ t ≤ t0+2*i ∧ t0 ≤ t+2*i ∧ Bad i t := by
    intro i
    induction i with
    | zero => exact ⟨t0, by omega, by omega, by omega, hb⟩
    | succ i ih =>
      obtain ⟨t,ht,htA,htB,hbt⟩ := ih
      obtain ⟨u,huA,huB,hbu⟩ := hprop i t ht hbt
      have hfit' := hfit (i+1) u hbu
      have hm' := hm u
      have hu : 2 ≤ u := by omega
      exact ⟨u,hu,by omega,by omega,hbu⟩
  obtain ⟨t,_,ht,_,hbt⟩ := path (4*M+t0+1)
  have hf := hfit _ _ hbt
  have hw := hm t
  omega

#print axioms table_true
#print axioms five
#print axioms finite_cone
end Fusion196.ScalarPortCone
