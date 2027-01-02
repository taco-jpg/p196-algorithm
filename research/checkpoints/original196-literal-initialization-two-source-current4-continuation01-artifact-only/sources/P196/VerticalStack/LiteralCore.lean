import P196.Agent107FoldedTransducer.Agent107TransducerOutput

namespace Fusion196.VerticalStack

open Agent107.FoldedTransducer DecimalDigits FoldedDecimal

/-- One spatial column through the whole temporal stack, with every age still active. -/
inductive Column : List State → Nat → List State → Nat → Prop
| nil (a : Nat) : Column [] a [] a
| cons {p r : State} {ps rs : List State} {a b : Nat} :
    Transition p a r → Column ps (emit p a r.high) rs b →
    Column (p::ps) a (r::rs) b

/-- A complete single row with a prescribed incoming carry state. -/
inductive Row : State → List Nat → Option Nat → List Nat → Option Nat → Prop
| done {p : State} {c : Option Nat} :
    Terminal p c →
    Row p [] c (terminalExtra p c).toList (terminalCenter p c)
| cons {p r : State} {a : Nat} {xs ys : List Nat} {c d : Option Nat} :
    Transition p a r → Row r xs c ys d →
    Row p (a::xs) c (emit p a r.high::ys) d

/-- Spatial-first evaluation. A terminal removes the oldest remaining port.
A growth terminal can immediately supply the next pair to the shorter stack. -/
inductive Vertical : List State → List Nat → Option Nat → List Nat → Option Nat → Prop
| end (c : Option Nat) : Vertical [] [] c [] c
| pair {ps rs : List State} {a b : Nat} {xs ys : List Nat} {c d : Option Nat} :
    Column ps a rs b → Vertical rs xs c ys d →
    Vertical ps (a::xs) c (b::ys) d
| terminal {p : State} {ps : List State} {c : Option Nat} {ys : List Nat} {d : Option Nat} :
    Terminal p c → Vertical ps (terminalExtra p c).toList (terminalCenter p c) ys d →
    Vertical (p::ps) [] c ys d

theorem vertical_nil (xs : List Nat) (c : Option Nat) (ys : List Nat) (d : Option Nat) :
    Vertical [] xs c ys d ↔ xs = ys ∧ c = d := by
  constructor
  · intro h
    induction xs generalizing ys d with
    | nil => cases h; exact ⟨rfl,rfl⟩
    | cons a xs ih =>
      cases h with
      | pair hcol hrest =>
        cases hcol
        obtain ⟨rfl,rfl⟩ := ih _ _ hrest
        exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    induction xs with
    | nil => exact Vertical.end c
    | cons a xs ih => exact Vertical.pair (Column.nil a) ih

theorem vertical_cons_forward (p : State) (ps : List State) (xs : List Nat)
    (c : Option Nat) (ys : List Nat) (d : Option Nat)
    (h : Vertical (p::ps) xs c ys d) :
    ∃ zs e, Row p xs c zs e ∧ Vertical ps zs e ys d := by
  induction xs generalizing p ps ys d with
  | nil =>
    cases h with
    | terminal ht hv => exact ⟨_,_,Row.done ht,hv⟩
  | cons a xs ih =>
    cases h with
    | pair hc hv =>
      cases hc with
      | cons ht hs =>
        obtain ⟨zs,e,hr,hv'⟩ := ih _ _ _ _ hv
        exact ⟨_,_,Row.cons ht hr,Vertical.pair hs hv'⟩

theorem vertical_cons_backward {p : State} {xs zs : List Nat} {c e : Option Nat}
    (hr : Row p xs c zs e) (ps : List State) (ys : List Nat) (d : Option Nat)
    (hv : Vertical ps zs e ys d) :
    Vertical (p::ps) xs c ys d := by
  induction hr generalizing ps ys d with
  | done ht => exact Vertical.terminal ht hv
  | cons ht hr ih =>
    cases hv with
    | pair hc hv' =>
      exact Vertical.pair (Column.cons ht hc) (ih _ _ _ hv')

theorem vertical_cons_iff (p : State) (ps : List State) (xs : List Nat)
    (c : Option Nat) (ys : List Nat) (d : Option Nat) :
    Vertical (p::ps) xs c ys d ↔
      ∃ zs e, Row p xs c zs e ∧ Vertical ps zs e ys d := by
  constructor
  · exact vertical_cons_forward p ps xs c ys d
  · rintro ⟨zs,e,hr,hv⟩
    exact vertical_cons_backward hr ps ys d hv

/-- Two complete rows with the same input and incoming low bit have the same
incoming reflected high bit, by propagation from their true terminal. -/
theorem row_high_unique {xs : List Nat} {c : Option Nat}
    {p r : State} {ys zs : List Nat} {d e : Option Nat}
    (hp : Row p xs c ys d) (hr : Row r xs c zs e) (hl : p.low = r.low) :
    p.high = r.high := by
  induction xs generalizing p r ys zs d e with
  | nil =>
    cases hp with
    | done hp =>
      cases hr with
      | done hr =>
        rcases hp with ⟨_,hp⟩
        rcases hr with ⟨_,hr⟩
        cases c with
        | none => simp at hp hr; omega
        | some a => simp at hp hr; rw [← hp.2.2,← hr.2.2,hl]
  | cons a xs ih =>
    cases hp with
    | cons ht hp =>
      cases hr with
      | cons hu hr =>
        have hlow : _ := congrArg State.low ht.2.2.2.2
        have hlow' : _ := congrArg State.low hu.2.2.2.2
        simp only [nextState] at hlow hlow'
        have hl' : _ := hlow.trans (by rw [hl,← hlow'])
        have hh := ih hp hr hl'
        rw [← ht.2.2.2.1,← hu.2.2.2.1,hh]

theorem row_output_unique {xs : List Nat} {c : Option Nat}
    {p : State} {ys zs : List Nat} {d e : Option Nat}
    (hp : Row p xs c ys d) (hr : Row p xs c zs e) : ys = zs ∧ d = e := by
  induction xs generalizing p ys zs d e with
  | nil =>
    cases hp with
    | done hp =>
      cases hr with
      | done hr => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases hp with
    | cons ht hp =>
      cases hr with
      | cons hu hr =>
        have hlow : _ := congrArg State.low ht.2.2.2.2
        have hlow' : _ := congrArg State.low hu.2.2.2.2
        simp only [nextState] at hlow hlow'
        have hh := row_high_unique hp hr (hlow.trans hlow'.symm)
        have he : _ := ht.2.2.2.2.trans (by rw [hh,← hu.2.2.2.2])
        cases he
        obtain ⟨rfl,rfl⟩ := ih hp hr
        exact ⟨rfl,rfl⟩

theorem actual_row_from (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (k i : Nat) (hi : i+k=L/2) :
    Row (actualState L q i) (List.ofFn (fun j : Fin k => q (i+j.val))) (inputCenter L q)
      ((List.ofFn (fun j : Fin k => emit (actualState L q (i+j.val)) (q (i+j.val))
        (actualState L q (i+j.val+1)).high)) ++
        (terminalExtra (actualState L q (L/2)) (inputCenter L q)).toList)
      (terminalCenter (actualState L q (L/2)) (inputCenter L q)) := by
  induction k generalizing i with
  | zero =>
    have he : i=L/2 := by omega
    subst i
    simpa using Row.done (actual_terminal L q ha)
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.cons_append]
    have hr := ih (i+1) (by omega)
    have h := Row.cons (actual_transition L q ha i (by omega)) hr
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem actual_row (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    Row (initial (carry q L)) (foldPrefix L q).pairs (foldPrefix L q).center
      (foldPrefix (nextWidth q L) (nextColumns q L)).pairs
      (foldPrefix (nextWidth q L) (nextColumns q L)).center := by
  rw [← actual_output L q ha]
  have h := actual_row_from L q ha (L/2) 0 (by omega)
  simpa [foldPrefix,pathOutput,actual_initial L q ha] using h

theorem row_actual_unique (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (g : Nat) (ys : List Nat) (c : Option Nat)
    (h : Row (initial g) (foldPrefix L q).pairs (foldPrefix L q).center ys c) :
    ys = (foldPrefix (nextWidth q L) (nextColumns q L)).pairs ∧
    c = (foldPrefix (nextWidth q L) (nextColumns q L)).center := by
  have ht := actual_row L q ha
  have hh := row_high_unique h ht (by simp [initial])
  have hg : g = carry q L := by simpa [initial] using hh
  subst g
  exact row_output_unique h ht

def initStack (ps : List State) : Prop :=
  ∀ p ∈ ps, ∃ g : Nat, g≤1 ∧ p = initial g

def iterateWord : Nat → Nat → (Nat → Nat) → Word
| 0,L,q => foldPrefix L q
| n+1,L,q => iterateWord n (nextWidth q L) (nextColumns q L)

theorem vertical_actual (ps : List State) (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (hp : initStack ps) (ys : List Nat) (c : Option Nat)
    (hv : Vertical ps (foldPrefix L q).pairs (foldPrefix L q).center ys c) :
    ys = (iterateWord ps.length L q).pairs ∧ c = (iterateWord ps.length L q).center := by
  induction ps generalizing L q ys c with
  | nil =>
    obtain ⟨h1,h2⟩ := (vertical_nil _ _ _ _).mp hv
    exact ⟨h1.symm,h2.symm⟩
  | cons p ps ih =>
    obtain ⟨g,hg,rfl⟩ := hp p (by simp)
    obtain ⟨zs,e,hr,hv'⟩ := (vertical_cons_iff _ _ _ _ _ _).mp hv
    obtain ⟨rfl,rfl⟩ := row_actual_unique L q ha g zs e hr
    have hp' : initStack ps := by
      intro a ha'; exact hp a (by simp [ha'])
    exact ih _ _ (NormalizationBridge.admissible_next q L ha) hp' _ _ hv'

theorem vertical_complete (n L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    ∃ ps, ps.length = n ∧ initStack ps ∧
      Vertical ps (foldPrefix L q).pairs (foldPrefix L q).center
        (iterateWord n L q).pairs (iterateWord n L q).center := by
  induction n generalizing L q with
  | zero =>
    refine ⟨[],rfl,?_,(vertical_nil _ _ _ _).mpr ⟨rfl,rfl⟩⟩
    simp [initStack]
  | succ n ih =>
    obtain ⟨ps,hlen,hp,hv⟩ := ih _ _ (NormalizationBridge.admissible_next q L ha)
    let g := carry q L
    refine ⟨initial g::ps,by simp [hlen],?_,?_⟩
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl|hm
      · exact ⟨g,carry_bounded q L ha.2.2.1 L (Nat.le_refl L),rfl⟩
      · exact hp p hm
    · exact vertical_cons_backward (actual_row L q ha) ps _ _ hv

#print axioms vertical_cons_iff
#print axioms row_actual_unique
#print axioms vertical_actual
#print axioms vertical_complete

end Fusion196.VerticalStack
