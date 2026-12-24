import Std

namespace N152CarrySeparation
set_option Elab.async false

-- Both the initial carry and the final exit are retained.
def trace : List Nat → Nat → List Nat
  | [], c => [c]
  | a :: A, c => c :: trace A ((a+c)/10)

def digits : List Nat → Nat → List Nat
  | [], _ => []
  | a :: A, c => (a+c)%10 :: digits A ((a+c)/10)

def delta (A B : List Nat) : List Int :=
  List.zipWith (fun (a b : Nat) => (a : Int) - (b : Int)) A B

def divisible (m : Int) (D : List Int) : Prop := ∀ d ∈ D, m ∣ d

theorem digits_length (A : List Nat) (c : Nat) : (digits A c).length = A.length := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih => simp [digits, ih]

theorem trace_head (A : List Nat) (c : Nat) : (trace A c).headD 0 = c := by
  cases A <;> rfl

theorem trace_length (A : List Nat) (c : Nat) : (trace A c).length = A.length + 1 := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih => simp [trace, ih]

theorem trace_difference (A B : List Nat) (c d : Nat)
    (h : trace A c = trace B d) : delta (digits A c) (digits B d) = delta A B := by
  induction A generalizing B c d with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B =>
      have hlen := congrArg List.length h
      simp [trace_length] at hlen
  | cons a A ih =>
    cases B with
    | nil =>
      have hlen := congrArg List.length h
      simp [trace_length] at hlen
    | cons b B =>
      simp only [trace, List.cons.injEq] at h
      obtain ⟨hc, ht⟩ := h
      have hn := congrArg (fun xs : List Nat => xs.headD 0) ht
      simp only [trace_head] at hn
      have hh : (((a+c)%10 : Nat) : Int) - (((b+d)%10 : Nat) : Int) = (a : Int) - (b : Int) := by omega
      simp only [digits, delta, List.zipWith_cons_cons]
      congr 1
      exact ih B _ _ ht

theorem delta_append (A B C D : List Nat) (h : A.length = B.length) :
    delta (A++C) (B++D) = delta A B ++ delta C D := by
  exact List.zipWith_append h

theorem delta_reverse (A B : List Nat) (h : A.length = B.length) :
    delta A.reverse B.reverse = (delta A B).reverse := by
  induction A generalizing B with
  | nil => cases B <;> simp_all [delta]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      have hl : A.length = B.length := by simpa using h
      rw [List.reverse_cons, List.reverse_cons, delta_append _ _ _ _ (by simpa using hl), ih B hl]
      simp [delta, List.reverse_cons]

theorem delta_zip (A B C D : List Nat) (hAB : A.length = B.length)
    (hCD : C.length = D.length) :
    delta (List.zipWith (·+·) A C) (List.zipWith (·+·) B D) =
      List.zipWith (·+·) (delta A B) (delta C D) := by
  induction A generalizing B C D with
  | nil => simp [delta]
  | cons a A ih =>
    cases B with
    | nil => simp at hAB
    | cons b B =>
      cases C with
      | nil => simp [delta]
      | cons c C =>
        cases D with
        | nil => simp at hCD
        | cons d D =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hAB hCD
          simp only [delta, List.zipWith_cons_cons, Int.natCast_add]
          congr 1
          · omega
          · exact ih B C D hAB hCD

theorem divisible_append (m : Int) (A B : List Int) (hA : divisible m A) (hB : divisible m B) :
    divisible m (A++B) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact hA x h
  · exact hB x h

theorem divisible_zip (m : Int) (A B : List Int) (hA : divisible m A) (hB : divisible m B) :
    divisible m (List.zipWith (·+·) A B) := by
  induction A generalizing B with
  | nil => simp [divisible]
  | cons a A ih =>
    cases B with
    | nil => simp [divisible]
    | cons b B =>
      intro x hx
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact Int.dvd_add (hA a (by simp)) (hB b (by simp))
      · apply ih B (fun y hy => hA y (by simp [hy])) (fun y hy => hB y (by simp [hy])) x hx

theorem divisible_crop (m : Int) (D : List Int) (k n : Nat) (h : divisible m D) :
    divisible m ((D.drop k).take n) := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  apply h x
  rw [← he, List.getElem_take, List.getElem_drop]
  exact List.getElem_mem _

theorem delta_crop (A B : List Nat) (k n : Nat) :
    delta ((A.drop k).take n) ((B.drop k).take n) = ((delta A B).drop k).take n := by
  simp [delta, List.take_zipWith, List.drop_zipWith]

theorem delta_same (A : List Nat) : delta A A = List.replicate A.length 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change ((a : Int) - a) :: delta A A = List.replicate (A.length + 1) 0
    rw [ih, Int.sub_self, List.replicate_succ]

theorem divisible_zeros (m : Int) (n : Nat) : divisible m (List.replicate n 0) := by
  intro x hx
  have he := (List.mem_replicate.mp hx).2
  rw [he]
  exact Int.dvd_zero m

theorem double_dvd (m x : Int) (h : m ∣ x) : 2*m ∣ x+x := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq, ← Int.add_mul, show m+m=2*m by omega]

theorem divisible_double (m : Int) (A : List Int) (h : divisible m A) :
    divisible (2*m) (List.zipWith (·+·) A A) := by
  rw [List.zipWith_self]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact double_dvd m y (h y hy)

-- A complete local splice: low normalization followed by L; high
-- normalization, reversed back, preceded by H and followed by R.
def window (Q : List Nat) (li hi : Nat) (L H R : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Q li ++ L) (H ++ ((digits Q.reverse hi).reverse ++ R))

theorem window_delta (A B : List Nat) (li hi : Nat) (L H R : List Nat)
    (hLen : A.length = B.length)
    (hLo : trace A li = trace B li)
    (hHi : trace A.reverse hi = trace B.reverse hi) :
    delta (window A li hi L H R) (window B li hi L H R) =
      List.zipWith (·+·) (delta A B ++ List.replicate L.length 0)
        (List.replicate H.length 0 ++ (delta A B ++ List.replicate R.length 0)) := by
  have hl : (digits A li).length = (digits B li).length := by simp [digits_length, hLen]
  have hh : (digits A.reverse hi).length = (digits B.reverse hi).length := by simp [digits_length, hLen]
  have hr : A.reverse.length = B.reverse.length := by simpa using hLen
  have hd : delta (digits A.reverse hi).reverse (digits B.reverse hi).reverse = delta A B := by
    rw [delta_reverse _ _ hh, trace_difference _ _ _ _ hHi, delta_reverse _ _ hLen, List.reverse_reverse]
  unfold window
  rw [delta_zip _ _ _ _ (by simp [hl]) (by simp [hh])]
  rw [delta_append _ _ _ _ hl, trace_difference _ _ _ _ hLo, delta_same]
  rw [delta_append _ _ _ _ rfl, delta_same, delta_append _ _ _ _ (by simpa using hh), hd, delta_same]

-- Matching carry histories preserve the difference modulus in any frame.
theorem window_preserves (A B : List Nat) (li hi k n : Nat) (L H R : List Nat) (m : Int)
    (hLen : A.length = B.length) (hLo : trace A li = trace B li)
    (hHi : trace A.reverse hi = trace B.reverse hi) (hD : divisible m (delta A B)) :
    divisible m (delta (((window A li hi L H R).drop k).take n)
      (((window B li hi L H R).drop k).take n)) := by
  rw [delta_crop, window_delta _ _ _ _ _ _ _ hLen hLo hHi]
  exact divisible_crop _ _ _ _ (divisible_zip _ _ _
    (divisible_append _ _ _ hD (divisible_zeros _ _))
    (divisible_append _ _ _ (divisible_zeros _ _) (divisible_append _ _ _ hD (divisible_zeros _ _))))

-- Odd actual frames have H=[] and both L,R of length one.  Thus both
-- normalized differences align on every column, including the fixed tail.
theorem aligned_doubles (A B : List Nat) (li hi k n : Nat) (L R : List Nat) (m : Int)
    (hLen : A.length = B.length) (hLo : trace A li = trace B li)
    (hHi : trace A.reverse hi = trace B.reverse hi) (hLR : L.length = R.length)
    (hD : divisible m (delta A B)) :
    divisible (2*m) (delta (((window A li hi L [] R).drop k).take n)
      (((window B li hi L [] R).drop k).take n)) := by
  rw [delta_crop, window_delta _ _ _ _ _ _ _ hLen hLo hHi]
  simp only [List.length_nil, List.replicate_zero, List.nil_append, hLR]
  exact divisible_crop _ _ _ _ (divisible_double _ _ (divisible_append _ _ _ hD (divisible_zeros _ _)))

-- The bounded alphabet forces equality once the coordinate modulus is 32.
theorem collapse32 (A B : List Nat) (hLen : A.length = B.length)
    (hA : ∀ a ∈ A, a ≤ 18) (hB : ∀ b ∈ B, b ≤ 18)
    (h : divisible 32 (delta A B)) : A = B := by
  apply List.ext_getElem hLen
  intro i hi hj
  have hidx : i < (delta A B).length := by simp [delta, List.length_zipWith, hLen, hj]
  have hd := h _ (List.getElem_mem hidx)
  change 32 ∣ (delta A B)[i] at hd
  unfold delta at hd
  rw [List.getElem_zipWith] at hd
  have ha := hA _ (List.getElem_mem hi)
  have hb := hB _ (List.getElem_mem hj)
  obtain ⟨q,hq⟩ := hd
  omega

-- The endpoint of a paired step is the actual cropped window.  This
-- interface retains all the source-normalization carries, not just exits.
structure Frame where
  li : Nat
  hi : Nat
  cut : Nat
  lowTail : List Nat
  highPrefix : List Nat
  highTail : List Nat

def aligned (f : Frame) : Prop :=
  f.highPrefix = [] ∧ f.lowTail.length = f.highTail.length

def next (f : Frame) (A : List Nat) : List Nat :=
  ((window A f.li f.hi f.lowTail f.highPrefix f.highTail).drop f.cut).take A.length

def Paired (f : Frame) (A B X Y : List Nat) : Prop :=
  A.length = B.length ∧ trace A f.li = trace B f.li ∧
  trace A.reverse f.hi = trace B.reverse f.hi ∧ X = next f A ∧ Y = next f B

theorem paired_preserves (f : Frame) (A B X Y : List Nat) (m : Int)
    (hp : Paired f A B X Y) (hd : divisible m (delta A B)) :
    divisible m (delta X Y) := by
  obtain ⟨hl, hlo, hhi, rfl, rfl⟩ := hp
  unfold next
  rw [← hl]
  exact window_preserves _ _ _ _ _ _ _ _ _ _ hl hlo hhi hd

theorem paired_doubles (f : Frame) (A B X Y : List Nat) (m : Int)
    (hp : Paired f A B X Y) (hf : aligned f) (hd : divisible m (delta A B)) :
    divisible (2*m) (delta X Y) := by
  obtain ⟨hl, hlo, hhi, rfl, rfl⟩ := hp
  obtain ⟨hprefix, htail⟩ := hf
  unfold next
  rw [hprefix, ← hl]
  exact aligned_doubles _ _ _ _ _ _ _ _ _ hl hlo hhi htail hd

theorem two_steps_double (f g : Frame) (A B X Y U V : List Nat) (m : Int)
    (h1 : Paired f A B X Y) (h2 : Paired g X Y U V)
    (ha : aligned f ∨ aligned g) (hd : divisible m (delta A B)) :
    divisible (2*m) (delta U V) := by
  rcases ha with hf|hg
  · exact paired_preserves _ _ _ _ _ _ h2 (paired_doubles _ _ _ _ _ _ h1 hf hd)
  · exact paired_doubles _ _ _ _ _ _ h2 hg (paired_preserves _ _ _ _ _ _ h1 hd)

/-- Five aligned stages among ten steps force complete equality, without a
fixed width.  No source-cycle assumption is used in this local theorem. -/
theorem ten_steps_coalesce (F : Nat → Frame) (A B : Nat → List Nat)
    (hstep : ∀ t, t < 10 → Paired (F t) (A t) (B t) (A (t+1)) (B (t+1)))
    (hshape : ∀ j, j < 5 → aligned (F (2*j)) ∨ aligned (F (2*j+1)))
    (hlen : (A 10).length = (B 10).length)
    (hA : ∀ a ∈ A 10, a ≤ 18) (hB : ∀ b ∈ B 10, b ≤ 18) : A 10 = B 10 := by
  have hpair : ∀ j, j < 5 → ∀ m : Int, divisible m (delta (A (2*j)) (B (2*j))) →
      divisible (2*m) (delta (A (2*j+2)) (B (2*j+2))) := by
    intro j hj m hm
    have h1 := hstep (2*j) (by omega)
    have h2 := hstep (2*j+1) (by omega)
    exact two_steps_double _ _ _ _ _ _ _ _ _ h1 h2 (hshape j hj) hm
  have h0 : divisible 1 (delta (A 0) (B 0)) := by
    intro d hd
    exact ⟨d, by simp⟩
  have h2 : divisible 2 (delta (A 2) (B 2)) := hpair 0 (by decide) 1 h0
  have h4 : divisible 4 (delta (A 4) (B 4)) := hpair 1 (by decide) 2 h2
  have h6 : divisible 8 (delta (A 6) (B 6)) := hpair 2 (by decide) 4 h4
  have h8 : divisible 16 (delta (A 8) (B 8)) := hpair 3 (by decide) 8 h6
  have h10 : divisible 32 (delta (A 10) (B 10)) := hpair 4 (by decide) 16 h8
  exact collapse32 _ _ hlen hA hB h10

#print axioms trace_difference
#print axioms window_delta
#print axioms window_preserves
#print axioms aligned_doubles
#print axioms collapse32
#print axioms paired_preserves
#print axioms paired_doubles
#print axioms two_steps_double
#print axioms ten_steps_coalesce

end N152CarrySeparation

namespace N152CarrySeparation

/-- On a two-lap periodic seam, coalescence in any ten-step window
propagates to equality of the two roots via deterministic successors. -/
theorem root_eq_of_window (F : Nat → Frame) (A B : Nat → List Nat) (s : Nat)
    (hs : s + 10 ≤ 76)
    (hstep : ∀ t, t < 10 → Paired (F (s+t)) (A (s+t)) (B (s+t))
      (A (s+t+1)) (B (s+t+1)))
    (hshape : ∀ j, j < 5 → aligned (F (s+2*j)) ∨ aligned (F (s+2*j+1)))
    (hlen : (A (s+10)).length = (B (s+10)).length)
    (hA : ∀ a ∈ A (s+10), a ≤ 18) (hB : ∀ b ∈ B (s+10), b ≤ 18)
    (hdet : ∀ t, t < 76 → A t = B t → A (t+1) = B (t+1))
    (hwrapA : A 76 = B 0) (hwrapB : B 76 = A 0) : A 0 = B 0 := by
  have he := ten_steps_coalesce (fun t => F (s+t)) (fun t => A (s+t))
    (fun t => B (s+t)) (by
      intro t ht
      simpa only [Nat.add_assoc] using hstep t ht) (by
      intro j hj
      simpa only [Nat.add_assoc] using hshape j hj) hlen hA hB
  have hp : ∀ n, s+10+n ≤ 76 → A (s+10+n) = B (s+10+n) := by
    intro n
    induction n with
    | zero => intro h; simpa using he
    | succ n ih =>
      intro h
      have hprev := ih (by omega)
      have hnext := hdet (s+10+n) (by omega) hprev
      simpa only [Nat.add_assoc] using hnext
  have hf := hp (76-(s+10)) (by omega)
  have hx : s+10+(76-(s+10)) = 76 := by omega
  rw [hx, hwrapA, hwrapB] at hf
  exact hf.symm

#print axioms root_eq_of_window
end N152CarrySeparation
