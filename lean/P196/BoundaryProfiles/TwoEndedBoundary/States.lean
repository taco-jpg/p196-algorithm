import P196.BoundaryProfiles.TwoEndedBoundary.Carry

namespace PaperTwoEndedBoundary

open DecimalDigits Lychrel196 PaperSaturatedReturn

structure State where
  low : Nat → Nat
  high : Nat → Nat
  low_digit : ∀ i,low i≤9
  high_digit : ∀ i,high i≤9
  leading : 0<high 0

theorem state_ext (s t : State) (hl : s.low=t.low) (hh : s.high=t.high) : s=t := by
  cases s
  cases t
  cases hl
  cases hh
  rfl

def columns (s : State) (i : Nat) : Nat := s.low i+s.high i

theorem columns_bounded (s : State) (i : Nat) : columns s i≤18 := by
  have hl:=s.low_digit i
  have hh:=s.high_digit i
  dsimp [columns]
  omega

theorem columns_positive (s : State) : 0<columns s 0 := by
  have hh:=s.leading
  dsimp [columns]
  omega

def Prefix (s t : State) (K : Nat) : Prop :=
  ∀ i,i<K → s.low i=t.low i ∧ s.high i=t.high i

theorem prefix_refl (s : State) (K : Nat) : Prefix s s K := fun _ _=>⟨rfl,rfl⟩
theorem prefix_symm (s t : State) (K : Nat) (h : Prefix s t K) : Prefix t s K :=
  fun i hi=>⟨(h i hi).1.symm,(h i hi).2.symm⟩
theorem prefix_trans (s t u : State) (K : Nat) (h1 : Prefix s t K) (h2 : Prefix t u K) :
    Prefix s u K := fun i hi=>⟨(h1 i hi).1.trans (h2 i hi).1,(h1 i hi).2.trans (h2 i hi).2⟩
theorem prefix_shrink (s t : State) (K J : Nat) (h : Prefix s t J) (hK : K≤J) :
    Prefix s t K := fun i hi=>h i (by omega)
theorem prefix_columns (s t : State) (K : Nat) (h : Prefix s t K) :
    ∀ i,i<K → columns s i=columns t i := by
  intro i hi
  simp only [columns,(h i hi).1,(h i hi).2]
theorem all_prefix_eq (s t : State) (h : ∀ K,Prefix s t K) : s=t := by
  apply state_ext
  · funext i; exact (h (i+1) i (by omega)).1
  · funext i; exact (h (i+1) i (by omega)).2

def highOutput (q r : Nat → Nat) (i : Nat) : Nat :=
  if r 0=0 then (q i+r (i+1))%10
  else if i=0 then 1 else (q (i-1)+r i)%10

theorem highOutput_bound (q r : Nat → Nat) (i : Nat) : highOutput q r i≤9 := by
  unfold highOutput
  split
  · omega
  · split <;> omega

theorem highOutput_positive (s : State) (r : Nat → Nat) (hr : High (columns s) r) :
    0<highOutput (columns s) r 0 := by
  have hp:=columns_positive s
  have he:=hr.2 0
  have hb:=hr.1 1
  have hq:=columns_bounded s 0
  by_cases hz : r 0=0
  · simp only [highOutput,hz,if_true]
    rw [hz] at he
    omega
  · simp [highOutput,hz]

def emit (s : State) (r : Nat → Nat) (hr : High (columns s) r) : State where
  low:=output (columns s)
  high:=highOutput (columns s) r
  low_digit:=fun i=>output_bounded _ i
  high_digit:=highOutput_bound _ _
  leading:=highOutput_positive s r hr

noncomputable def branch (s : State) (tau : Nat) (ht : tau≤1) : State :=
  emit s (highCarry (columns s) tau) (highCarry_valid _ tau (columns_bounded s) ht)

theorem highOutput_agree (q p r u : Nat → Nat) (K : Nat)
    (hq : ∀ i,i<K → q i=p i) (hr : ∀ i,i≤K → r i=u i) :
    ∀ i,i<K → highOutput q r i=highOutput p u i := by
  intro i hi
  simp only [highOutput,hr 0 (by omega)]
  by_cases hz : u 0=0
  · simp only [hz,if_true,hq i hi,hr (i+1) (by omega)]
  · simp only [hz,if_false]
    by_cases hi0 : i=0
    · simp only [hi0,if_true]
    · simp only [hi0,if_false,hq (i-1) (by omega),hr i (by omega)]

theorem emit_prefix (s t : State) (r u : Nat → Nat) (K : Nat)
    (hr : High (columns s) r) (hu : High (columns t) u)
    (hp : Prefix s t K) (hc : ∀ i,i≤K → r i=u i) :
    Prefix (emit s r hr) (emit t u hu) K := by
  have hq:=prefix_columns s t K hp
  intro i hi
  exact ⟨output_agree _ _ K hq i hi,highOutput_agree _ _ _ _ K hq hc i hi⟩

def embedWord (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : State where
  low:=fun i=>if i<L then d i else 0
  high:=fun i=>if i<L then d (L-1-i) else 0
  low_digit:=by
    intro i
    split
    · exact hc.2.1 i (by assumption)
    · omega
  high_digit:=by
    intro i
    split
    · exact hc.2.1 _ (by omega)
    · omega
  leading:=by simpa only [if_pos hc.1,Nat.sub_zero] using hc.2.2.1

def Embedded (n : Nat) (s : State) : Prop :=
  ∃ d L, ∃ hc : Canonical n d L, embedWord n d L hc=s

theorem embedded_unique (n : Nat) (s t : State) (hs : Embedded n s) (ht : Embedded n t) : s=t := by
  obtain ⟨d,L,hd,rfl⟩:=hs
  obtain ⟨e,J,he,rfl⟩:=ht
  obtain ⟨hw,hi⟩:=canonical_unique n d e L J hd he
  subst J
  apply state_ext
  · funext i
    dsimp [embedWord]
    split
    · exact hi i (by assumption)
    · rfl
  · funext i
    dsimp [embedWord]
    split
    · exact hi _ (by omega)
    · rfl

theorem embedded_exists (n : Nat) (hn : 0<n) : ∃ s,Embedded n s := by
  obtain ⟨d,L,hc⟩:=canonical_exists n hn
  exact ⟨embedWord n d L hc,d,L,hc,rfl⟩

noncomputable def embed (n : Nat) (hn : 0<n) : State := Classical.choose (embedded_exists n hn)
theorem embed_spec (n : Nat) (hn : 0<n) : Embedded n (embed n hn) :=
  Classical.choose_spec (embedded_exists n hn)
theorem embedWord_eq (n : Nat) (hn : 0<n) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) :
    embedWord n d L hc=embed n hn :=
  embedded_unique n _ _ ⟨d,L,hc,rfl⟩ (embed_spec n hn)

def Boundary (s : State) : Prop := ∃ J,∀ i,J≤i → columns s i=9
def Regular (s : State) : Prop := ∀ i,HasReset (columns s) i

theorem regular_iff (s : State) : Regular s ↔ ¬Boundary s := by
  classical
  constructor
  · intro hr ⟨J,hJ⟩
    obtain ⟨i,hi,hn⟩:=hr J
    exact hn (hJ i hi)
  · intro hn i
    apply Classical.byContradiction
    intro hh
    apply hn
    refine ⟨i,?_⟩
    intro j hj
    apply Classical.byContradiction
    intro hq
    exact hh ⟨j,hj,hq⟩

theorem embedded_regular (n : Nat) (s : State) (hs : Embedded n s) : Regular s := by
  obtain ⟨d,L,hd,rfl⟩:=hs
  intro i
  refine ⟨max i L,Nat.le_max_left _ _,?_⟩
  have hL : ¬max i L<L := by have := Nat.le_max_right i L; omega
  simp only [columns,embedWord,if_neg hL,Nat.zero_add]
  decide

end PaperTwoEndedBoundary
