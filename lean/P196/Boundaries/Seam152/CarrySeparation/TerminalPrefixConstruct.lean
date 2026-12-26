import P196.Boundaries.Seam152.CarrySeparation.TerminalPrefixProduct

/-! Converse to the synchronized-column projection: a complete finite path
with the genuine terminal carry and discarded-border constraints reconstructs
all five raw-window equations, not just a prefix over-approximation. -/
namespace N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
set_option Elab.async false

structure EndGuard (s : JointState) : Prop where
  h0 : s.p0.hi = 1
  h1 : s.p1.hi = 0
  h2 : s.p2.hi = 1
  h3 : s.p3.hi = 0
  h4 : s.p4.hi = 0
  e0 : s.p0.lo + s.p0.prev = 5
  e1 : s.p1.lo = 0
  e2 : s.p2.lo + s.p2.prev = 2
  e3 : s.p3.lo = 0
  e4 : 4 + s.p4.lo + s.p4.prev = 5

theorem end_linked {s : JointState} (h : EndGuard s) : Linked s [] [] [] [] [] [] := by
  refine ⟨?_,?_,?_,?_,?_,h.h0,h.h1,h.h2,h.h3,h.h4,?_,?_,?_,?_,?_⟩
  all_goals try simp
  · simpa [emit,window,digits,exitCarry,Nat.add_comm] using h.e0
  · rfl
  · simpa [emit,window,digits,exitCarry,Nat.add_comm] using h.e2
  · rfl
  · simpa [emit,window,digits,exitCarry,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.e4

-- A column consumes the actual reverse carry of its suffix and reconstructs
-- both the source bound and the complete next window.
theorem column_reverse {odd : Bool} {k h x g y : Nat} {s t : Port}
    {A B : List Nat} (hc : column odd s x g = some (t,y))
    (ht : t.hi = exitCarry A.reverse h)
    (hw : emit odd k t h A = B) :
    x ≤ 18 ∧ s.hi = exitCarry (x::A).reverse h ∧
      emit odd k s h (x::A) = y::B := by
  unfold column at hc
  split at hc
  next hh =>
    have he := Option.some.inj hc
    have ht' : advance odd s x g = t := congrArg Prod.fst he
    have hy : value odd s x g = y := congrArg Prod.snd he
    have hg : g = exitCarry A.reverse h := by
      rw [← ht'] at ht
      exact ht
    refine ⟨hh.1,?_,?_⟩
    · rw [high_cons,←hg]; exact hh.2.symm
    · rw [emit_cons,←hg,ht',hy,hw]
  next hh => contradiction

structure ColumnPath (s t : JointState) (a b c d e f : Nat) : Prop where
  c0 : column false s.p0 a t.p0.hi = some (t.p0,b)
  c1 : column true s.p1 b t.p1.hi = some (t.p1,c)
  c2 : column false s.p2 c t.p2.hi = some (t.p2,d)
  c3 : column true s.p3 d t.p3.hi = some (t.p3,e)
  c4 : column false s.p4 e t.p4.hi = some (t.p4,f)

theorem prepend_linked {s t : JointState} {a b c d e f : Nat} {A B C D E F : List Nat}
    (hc : ColumnPath s t a b c d e f) (ht : Linked t A B C D E F) :
    Linked s (a::A) (b::B) (c::C) (d::D) (e::E) (f::F) := by
  have r0 := column_reverse hc.c0 ht.h0 ht.w0
  have r1 := column_reverse hc.c1 ht.h1 ht.w1
  have r2 := column_reverse hc.c2 ht.h2 ht.w2
  have r3 := column_reverse hc.c3 ht.h3 ht.w3
  have r4 := column_reverse hc.c4 ht.h4 ht.w4
  refine ⟨?_,?_,?_,?_,?_,r0.2.1,r1.2.1,r2.2.1,r3.2.1,r4.2.1,r0.2.2,r1.2.2,r2.2.2,r3.2.2,r4.2.2⟩
  all_goals simp only [List.mem_cons]; intro x hx; rcases hx with rfl|hx
  · exact r0.1
  · exact ht.b0 x hx
  · exact r1.1
  · exact ht.b1 x hx
  · exact r2.1
  · exact ht.b2 x hx
  · exact r3.1
  · exact ht.b3 x hx
  · exact r4.1
  · exact ht.b4 x hx

inductive CompletePath : JointState → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Prop where
  | end_ {s} (h : EndGuard s) : CompletePath s [] [] [] [] [] []
  | cons {s t a b c d e f A B C D E F} (h : ColumnPath s t a b c d e f)
      (r : CompletePath t A B C D E F) : CompletePath s (a::A) (b::B) (c::C) (d::D) (e::E) (f::F)

theorem complete_path_sound {s A B C D E F} (h : CompletePath s A B C D E F) : Linked s A B C D E F := by
  induction h with
  | end_ h => exact end_linked h
  | cons h _ ih => exact prepend_linked h ih

-- The odd aligned maps omit their genuine last border; both odd low
-- exits must be zero to recover those borders. These are paid at the
-- terminal state, not assumed in a prefix traversal.
theorem column_low_exit {odd : Bool} {s t : Port} {x y : Nat} {A : List Nat}
    (hc : column odd s x t.hi = some (t,y)) :
    exitCarry (x::A) s.lo = exitCarry A t.lo := by
  unfold column at hc
  split at hc
  next hh =>
    have he := congrArg Prod.fst (Option.some.inj hc)
    have hl := congrArg Port.lo he
    simpa [advance,exitCarry] using congrArg (exitCarry A) hl
  next hh => contradiction

theorem complete_path_odd_exits {s A B C D E F} (h : CompletePath s A B C D E F) :
    exitCarry B s.p1.lo = 0 ∧ exitCarry D s.p3.lo = 0 := by
  induction h with
  | end_ h => exact ⟨h.e1,h.e3⟩
  | cons h _ ih =>
    exact ⟨(column_low_exit h.c1).trans ih.1,(column_low_exit h.c3).trans ih.2⟩

/-- Restore all five actual complete windows from a path with the genuine
initial carry/previous-digit constraints and all terminal guards. -/
theorem complete_path_windows (a c e : Nat) {A B C D E F : List Nat}
    (h : CompletePath (⟨⟨1,a,3+a⟩,⟨1,1,0⟩,⟨0,c,4+c⟩,⟨1,1,0⟩,⟨0,e,1+e⟩⟩ : JointState) A B C D E F) :
    (∀ x∈A,x≤18) ∧ (∀ x∈B,x≤18) ∧ (∀ x∈C,x≤18) ∧ (∀ x∈D,x≤18) ∧ (∀ x∈E,x≤18) ∧
    exitCarry B.reverse 0=1 ∧ exitCarry D.reverse 0=1 ∧
    window A 1 1 [exitCarry A 1] [3+exitCarry A.reverse 1] []=B++[5] ∧
    window B 1 0 [5+exitCarry B 1] [] [5]=C++[10] ∧
    window C 0 1 [exitCarry C 0] [4+exitCarry C.reverse 1] []=D++[2] ∧
    window D 1 0 [2+exitCarry D 1] [] [2]=E++[4] ∧
    window E 0 0 [4+exitCarry E 0] [1+exitCarry E.reverse 0] []=F++[5] := by
  have hl := complete_path_sound h
  have he := complete_path_odd_exits h
  refine ⟨hl.b0,hl.b1,hl.b2,hl.b3,hl.b4,hl.h1.symm,hl.h3.symm,?_,?_,?_,?_,?_⟩
  · simpa [emit,←hl.h0] using hl.w0
  · rw [odd_window,he.1]
    simpa [emit] using hl.w1
  · simpa [emit,←hl.h2] using hl.w2
  · rw [odd_window,he.2]
    simpa [emit] using hl.w3
  · simpa [emit,←hl.h4] using hl.w4

/-- Every full linked solution with the two odd low exits has a complete
path; in particular there is no hidden freedom in reverse carry guesses. -/
theorem complete_path_complete {s A B C D E F} (h : Linked s A B C D E F)
    (he1 : exitCarry B s.p1.lo = 0) (he3 : exitCarry D s.p3.lo = 0) :
    CompletePath s A B C D E F := by
  induction A generalizing s B C D E F with
  | nil =>
    have hlen := linked_lengths h
    have hb : B = [] := List.length_eq_zero_iff.mp hlen.1.symm
    subst B
    have hc : C = [] := List.length_eq_zero_iff.mp hlen.2.1.symm
    subst C
    have hd : D = [] := List.length_eq_zero_iff.mp hlen.2.2.1.symm
    subst D
    have he : E = [] := List.length_eq_zero_iff.mp hlen.2.2.2.1.symm
    subst E
    have hf : F = [] := List.length_eq_zero_iff.mp hlen.2.2.2.2.symm
    subst F
    apply CompletePath.end_
    refine ⟨h.h0,h.h1,h.h2,h.h3,h.h4,?_,he1,?_,he3,?_⟩
    · simpa [emit,window,digits,exitCarry,Nat.add_comm] using h.w0
    · simpa [emit,window,digits,exitCarry,Nat.add_comm] using h.w2
    · simpa [emit,window,digits,exitCarry,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.w4
  | cons a A ih =>
    obtain ⟨h0,h1,h2,h3,h4⟩ := linked_lengths h
    simp only [List.length_cons] at h0
    have nb : 0 < B.length := by omega
    have nc : 0 < C.length := by omega
    have nd : 0 < D.length := by omega
    have ne : 0 < E.length := by omega
    have nf : 0 < F.length := by omega
    have hB : B ≠ [] := by intro he; simpa [he] using nb
    have hC : C ≠ [] := by intro he; simpa [he] using nc
    have hD : D ≠ [] := by intro he; simpa [he] using nd
    have hE : E ≠ [] := by intro he; simpa [he] using ne
    have hF : F ≠ [] := by intro he; simpa [he] using nf
    obtain ⟨b,B,rfl⟩ := List.exists_cons_of_ne_nil hB
    obtain ⟨c,C,rfl⟩ := List.exists_cons_of_ne_nil hC
    obtain ⟨d,D,rfl⟩ := List.exists_cons_of_ne_nil hD
    obtain ⟨e,E,rfl⟩ := List.exists_cons_of_ne_nil hE
    obtain ⟨f,F,rfl⟩ := List.exists_cons_of_ne_nil hF
    let g0 := exitCarry A.reverse 1
    let g1 := exitCarry B.reverse 0
    let g2 := exitCarry C.reverse 1
    let g3 := exitCarry D.reverse 0
    let g4 := exitCarry E.reverse 0
    let t : JointState := ⟨advance false s.p0 a g0,advance true s.p1 b g1,
      advance false s.p2 c g2,advance true s.p3 d g3,advance false s.p4 e g4⟩
    have hw0 := h.w0
    have hw1 := h.w1
    have hw2 := h.w2
    have hw3 := h.w3
    have hw4 := h.w4
    rw [emit_cons] at hw0 hw1 hw2 hw3 hw4
    simp only [List.cons_append,List.cons.injEq] at hw0 hw1 hw2 hw3 hw4
    have c0 := column_actual false s.p0 a A 1 (h.b0 a (by simp)) h.h0
    have c1 := column_actual true s.p1 b B 0 (h.b1 b (by simp)) h.h1
    have c2 := column_actual false s.p2 c C 1 (h.b2 c (by simp)) h.h2
    have c3 := column_actual true s.p3 d D 0 (h.b3 d (by simp)) h.h3
    have c4 := column_actual false s.p4 e E 0 (h.b4 e (by simp)) h.h4
    have cp : ColumnPath s t a b c d e f := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · simpa [t,advance,g0,hw0.1] using c0
      · simpa [t,advance,g1,hw1.1] using c1
      · simpa [t,advance,g2,hw2.1] using c2
      · simpa [t,advance,g3,hw3.1] using c3
      · simpa [t,advance,g4,hw4.1] using c4
    apply CompletePath.cons cp
    apply ih (s:=t) ?_ ((column_low_exit cp.c1).symm.trans he1) ((column_low_exit cp.c3).symm.trans he3)
    refine ⟨?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,hw0.2,hw1.2,hw2.2,hw3.2,hw4.2⟩
    · exact fun x hx => h.b0 x (by simp [hx])
    · exact fun x hx => h.b1 x (by simp [hx])
    · exact fun x hx => h.b2 x (by simp [hx])
    · exact fun x hx => h.b3 x (by simp [hx])
    · exact fun x hx => h.b4 x (by simp [hx])

theorem complete_path_iff {s A B C D E F} :
    CompletePath s A B C D E F ↔
      Linked s A B C D E F ∧ exitCarry B s.p1.lo = 0 ∧ exitCarry D s.p3.lo = 0 := by
  constructor
  · intro h; exact ⟨complete_path_sound h,complete_path_odd_exits h⟩
  · intro h; exact complete_path_complete h.1 h.2.1 h.2.2

/-- Extract both the aligned image and the exact odd low exit from the
full raw window, including its last discarded coefficient. -/
theorem odd_window_inverse (A B : List Nat) (k : Nat)
    (h : window A 1 0 [k+exitCarry A 1] [] [k]=B++[2*k]) :
    NeutralRunInverse.aligned A 1 0=B ∧ exitCarry A 1=0 := by
  rw [odd_window] at h
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at h
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) h
  simp at hlast
  have hz : exitCarry A 1=0 := by omega
  refine ⟨?_,hz⟩
  have ha : NeutralRunInverse.aligned A 1 0++[2*k]=B++[2*k] := by
    simpa [hz,Nat.two_mul] using h
  exact List.append_cancel_right ha

/-- Exact complete raw-window predicate for the five frames. -/
structure RawFive (A B C D E F : List Nat) : Prop where
  b0 : ∀ x∈A,x≤18
  b1 : ∀ x∈B,x≤18
  b2 : ∀ x∈C,x≤18
  b3 : ∀ x∈D,x≤18
  b4 : ∀ x∈E,x≤18
  h1 : exitCarry B.reverse 0=1
  h3 : exitCarry D.reverse 0=1
  w0 : window A 1 1 [exitCarry A 1] [3+exitCarry A.reverse 1] []=B++[5]
  w1 : window B 1 0 [5+exitCarry B 1] [] [5]=C++[10]
  w2 : window C 0 1 [exitCarry C 0] [4+exitCarry C.reverse 1] []=D++[2]
  w3 : window D 1 0 [2+exitCarry D 1] [] [2]=E++[4]
  w4 : window E 0 0 [4+exitCarry E 0] [1+exitCarry E.reverse 0] []=F++[5]

def initial (a c e : Nat) : JointState :=
  ⟨⟨1,a,3+a⟩,⟨1,1,0⟩,⟨0,c,4+c⟩,⟨1,1,0⟩,⟨0,e,1+e⟩⟩

theorem raw_five_iff_path (A B C D E F : List Nat) : RawFive A B C D E F ↔
    ∃ a c e : Nat, a≤1 ∧ c≤1 ∧ e≤1 ∧ CompletePath (initial a c e) A B C D E F := by
  constructor
  · intro h
    let a := exitCarry A.reverse 1
    let c := exitCarry C.reverse 1
    let e := exitCarry E.reverse 0
    have ha : a≤1 := exit_bound _ _ (by decide) (by simpa using h.b0)
    have hc : c≤1 := exit_bound _ _ (by decide) (by simpa using h.b2)
    have he : e≤1 := exit_bound _ _ (by decide) (by simpa using h.b4)
    have ho1 := odd_window_inverse B C 5 h.w1
    have ho3 := odd_window_inverse D E 2 h.w3
    refine ⟨a,c,e,ha,hc,he,complete_path_complete ?_ ho1.2 ho3.2⟩
    exact ⟨h.b0,h.b1,h.b2,h.b3,h.b4,rfl,h.h1.symm,rfl,h.h3.symm,rfl,
      by simpa [initial,emit,a] using h.w0,ho1.1,
      by simpa [initial,emit,c] using h.w2,ho3.1,
      by simpa [initial,emit,e] using h.w4⟩
  · rintro ⟨a,c,e,_,_,_,h⟩
    obtain ⟨b0,b1,b2,b3,b4,h1,h3,w0,w1,w2,w3,w4⟩ := complete_path_windows a c e h
    exact ⟨b0,b1,b2,b3,b4,h1,h3,w0,w1,w2,w3,w4⟩

#print axioms odd_window_inverse
#print axioms raw_five_iff_path
#print axioms complete_path_complete
#print axioms complete_path_iff
#print axioms column_low_exit
#print axioms complete_path_odd_exits
#print axioms complete_path_windows
#print axioms end_linked
#print axioms column_reverse
#print axioms prepend_linked
#print axioms complete_path_sound
end N152CarrySeparation.TerminalPrefixProduct
