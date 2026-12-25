import P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileNormalization

/-! Quotient the native rows only after incoming-profile normalization. -/
namespace Agent104.DFASafety.NativeVendor.IncomingProfile.Quotient
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Retraction (rep : Nat → Nat) : Prop where
  bounded : ∀ i, i < 45 → rep i < 45
  idempotent : ∀ i, i < 45 → rep (rep i) = rep i

def qSourceSet (rep : Nat → Nat) (target letter out : Nat) : List Nat :=
  ((SourceUnion.sourceSet target letter out).map rep).eraseDups

def Triple (rep : Nat → Nat) (target letter out : Nat) : Prop :=
  target < 45 ∧ rep target = target ∧ letter < 19 ∧
    ∃ i, i < 45 ∧ (target, out) ∈ stepRows i letter

def Application (rep : Nat → Nat) (sources : List Nat) (out : Nat) : Prop :=
  ∃ target letter, Triple rep target letter out ∧
    sources = qSourceSet rep target letter out

def ActiveGroup (rep : Nat → Nat) (sources : List Nat) : Prop :=
  ∃ out, Application rep sources out

def TargetInput (rep : Nat → Nat) (target letter : Nat) : Prop :=
  ∃ out, Triple rep target letter out

structure Rows {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (qrc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) : Prop where
  initial : qrc (rep 0) M.start M.start
  collect_sources : ∀ sources, ActiveGroup rep sources → ∀ i, i ∈ sources →
    ∀ a b : Fin N, qrc i a b → group sources a b
  output : ∀ sources out, Application rep sources out → ∀ a b p' : Fin N,
    group sources a b → M.step b out = p' → z sources out a p'
  route : ∀ target letter out, Triple rep target letter out → ∀ a p' : Fin N,
    z (qSourceSet rep target letter out) out a p' → y target letter a p'
  input : ∀ target letter, TargetInput rep target letter → ∀ a p p' : Fin N,
    y target letter a p' → M.step a letter = p → qrc target p p'
  short : ∀ i, i < 45 → ∀ slot, slot < 11 →
    ∀ row ∈ finishRows i slot, row.extra = none → ∀ a b : Fin N,
      qrc (rep i) a b → M.final a (slotCenter slot) = true →
        M.final b (slotCenter row.slot) = true
  long : ∀ i, i < 45 → ∀ slot, slot < 11 →
    ∀ row ∈ finishRows i slot, ∀ out, row.extra = some out → ∀ a b : Fin N,
      qrc (rep i) a b → M.final a (slotCenter slot) = true → last out row.slot b
  last_output : ∀ out slot, Factored.LongTarget out slot → ∀ b p : Fin N,
    last out slot b → M.step b out = p → M.final p (slotCenter slot) = true

/- The private membership proof is reused from the accepted finite table source. -/
private theorem eraseDups_loop_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    (x : α) (xs acc : List α) :
    x ∈ List.eraseDups.loop xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons y ys ih =>
      cases h : acc.elem y with
      | false =>
          simp only [List.eraseDups.loop, h, ih, List.mem_cons]
          simp only [or_assoc, or_left_comm, or_comm]
      | true =>
          have hy : y ∈ acc := List.mem_of_elem_eq_true h
          simp only [List.eraseDups.loop, h, ih, List.mem_cons]
          constructor
          · intro hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hx
          · intro hx
            rcases hx with (hxy | hx) | hx
            · subst x
              exact Or.inr hy
            · exact Or.inl hx
            · exact Or.inr hx

private theorem eraseDups_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    (x : α) (xs : List α) : x ∈ xs.eraseDups ↔ x ∈ xs := by
  simpa [List.eraseDups] using eraseDups_loop_mem_iff x xs []

theorem qSourceSet_mem_iff (rep : Nat → Nat) (i target letter out : Nat) :
    i ∈ qSourceSet rep target letter out ↔
      ∃ j, j < 45 ∧ (target, out) ∈ stepRows j letter ∧ rep j = i := by
  simp only [qSourceSet, eraseDups_mem_iff, List.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨hj45, hrow⟩ := (SourceUnion.sourceSet_mem_iff j target letter out).1 hj
    exact ⟨j, hj45, hrow, he⟩
  · rintro ⟨j, hj, hrow, he⟩
    exact ⟨j, (SourceUnion.sourceSet_mem_iff j target letter out).2 ⟨hj, hrow⟩, he⟩

theorem direct_of_rows {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (hp : Compatible rep) (hr : Retraction rep)
    (qrc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : Rows M rep qrc group z y last) :
    DirectRows M (fun i => qrc (rep i)) last := by
  refine ⟨h.initial, ?_, h.short, h.long, h.last_output⟩
  intro i hi letter hl row hrow a b p p' hrc hin hout
  rcases row with ⟨target, out⟩
  have ht : target < 45 :=
    (native_step_rows_sound i letter hi hl (target, out) hrow).1.2
  have hrt : rep target < 45 := hr.bounded target ht
  have hfixed : rep (rep target) = rep target := hr.idempotent target ht
  have hrow' : (rep target, out) ∈ stepRows i letter :=
    (hp.incoming i hi letter hl target (rep target) ht hrt hfixed.symm out).1 hrow
  have htr : Triple rep (rep target) letter out :=
    ⟨hrt, hfixed, hl, i, hi, hrow'⟩
  have hm : rep i ∈ qSourceSet rep (rep target) letter out :=
    (qSourceSet_mem_iff rep (rep i) (rep target) letter out).2 ⟨i, hi, hrow', rfl⟩
  have happ : Application rep (qSourceSet rep (rep target) letter out) out :=
    ⟨rep target, letter, htr, rfl⟩
  have hg := h.collect_sources _ ⟨out, happ⟩ (rep i) hm a b hrc
  have hz := h.output _ out happ a b p' hg hout
  have hy := h.route (rep target) letter out htr a p' hz
  exact h.input (rep target) letter ⟨out, htr⟩ a p p' hy hin

theorem source_union_of_rows {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (hp : Compatible rep) (hr : Retraction rep)
    (qrc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : Rows M rep qrc group z y last) :
    ∃ oldGroup : List Nat → Fin N → Fin N → Prop,
    ∃ oldZ : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ oldY : Nat → Nat → Fin N → Fin N → Prop,
      SourceUnion.Rows M (fun i => qrc (rep i)) oldGroup oldZ oldY last := by
  exact source_union_of_direct M (fun i => qrc (rep i)) last
    (direct_of_rows M rep hp hr qrc group z y last h)

def routesFromZ {N : Nat} (rep : Nat → Nat)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (target letter : Nat) (a p' : Fin N) : Prop :=
  ∃ out, Triple rep target letter out ∧
    z (qSourceSet rep target letter out) out a p'

theorem rows_of_direct {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (qrc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : DirectRows M (fun i => qrc (rep i)) last) :
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
      Rows M rep qrc (SourceUnion.groupFromRc qrc) z (routesFromZ rep z) last := by
  let z : List Nat → Nat → Fin N → Fin N → Prop := fun sources out a p' =>
    ∃ i ∈ sources, ∃ b : Fin N, qrc i a b ∧ M.step b out = p'
  refine ⟨z, h.initial, ?_, ?_, ?_, ?_, h.short, h.long, h.last_output⟩
  · intro sources hactive i hi a b hrc
    exact ⟨i, hi, hrc⟩
  · intro sources out happ a b p' hg hd
    rcases hg with ⟨i, hi, hrc⟩
    exact ⟨i, hi, b, hrc, hd⟩
  · intro target letter out htr a p' hz
    exact ⟨out, htr, hz⟩
  · intro target letter htarget a p p' hy hin
    rcases hy with ⟨out, htr, hz⟩
    rcases htr with ⟨ht, hfixed, hl, j, hj, hrow⟩
    rcases hz with ⟨i, hi, b, hrc, hout⟩
    obtain ⟨k, hk, hkr, hki⟩ := (qSourceSet_mem_iff rep i target letter out).1 hi
    have hrc' : qrc (rep k) a b := by
      rw [hki]
      exact hrc
    have hnext := h.step k hk letter hl (target, out) hkr a b p p' hrc' hin hout
    change qrc (rep target) p p' at hnext
    rw [hfixed] at hnext
    exact hnext

theorem canonical_collectors {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (qrc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : Rows M rep qrc group z y last) :
    Rows M rep qrc (SourceUnion.groupFromRc qrc) z (routesFromZ rep z) last := by
  refine ⟨h.initial, ?_, ?_, ?_, ?_, h.short, h.long, h.last_output⟩
  · intro sources hactive i hi a b hrc
    exact ⟨i, hi, hrc⟩
  · intro sources out happ a b p' hg hd
    rcases hg with ⟨i, hi, hrc⟩
    have hg' := h.collect_sources sources ⟨out, happ⟩ i hi a b hrc
    exact h.output sources out happ a b p' hg' hd
  · intro target letter out htr a p' hz
    exact ⟨out, htr, hz⟩
  · intro target letter htarget a p p' hy hin
    rcases hy with ⟨out, htr, hz⟩
    have hy' := h.route target letter out htr a p' hz
    exact h.input target letter htarget a p p' hy' hin

theorem normalized_rows {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (hp : Compatible rep) (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : SourceUnion.Rows M rc group z y last) :
    ∃ qrc : Nat → Fin N → Fin N → Prop,
    ∃ qz : List Nat → Nat → Fin N → Fin N → Prop,
      Rows M rep qrc (SourceUnion.groupFromRc qrc) qz (routesFromZ rep qz) last := by
  let qrc : Nat → Fin N → Fin N → Prop := fun k a b =>
    ∀ j, j < 45 → rep j = k → rc j a b
  have hd := direct_of_source_union M rc group z y last h
  have hn := normalize_direct M rep hp rc last hd
  have hq : DirectRows M (fun i => qrc (rep i)) last := hn
  obtain ⟨qz, hrows⟩ := rows_of_direct M rep qrc last hq
  exact ⟨qrc, qz, hrows⟩

theorem closed_witness {N : Nat} (M : DFA N) (hc : Closed M)
    (rep : Nat → Nat) (hp : Compatible rep) :
    ∃ qrc : Nat → Fin N → Fin N → Prop,
    ∃ qz : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
      Rows M rep qrc (SourceUnion.groupFromRc qrc) qz (routesFromZ rep qz) last := by
  obtain ⟨rc, group, z, y, last, h⟩ := SourceUnion.closed_source_union_witness M hc
  obtain ⟨qrc, qz, hrows⟩ := normalized_rows M rep hp rc group z y last h
  exact ⟨qrc, qz, last, hrows⟩

#print axioms qSourceSet_mem_iff
#print axioms direct_of_rows
#print axioms source_union_of_rows
#print axioms rows_of_direct
#print axioms canonical_collectors
#print axioms normalized_rows
#print axioms closed_witness
end Agent104.DFASafety.NativeVendor.IncomingProfile.Quotient
