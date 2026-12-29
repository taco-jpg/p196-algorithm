import FirstTarget
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {R L K : Nat}
def arrStep (h : 0<L) (tr : Array (Array Nat)) (empty : Fin L) (i : Fin L) (q : Nat) : Fin L :=
  if q<19 then ⟨tr[i.val]![q]!%L,Nat.mod_lt _ h⟩ else empty
def arrFinal (tab : Array (Array Bool)) (a : Fin L) (c : Option Nat) : Bool :=
  if CenterValid c then tab[a.val]![centerCode c]! else true
def arrDFA (h : 0<L) (tr : Array (Array Nat)) (tab : Array (Array Bool)) (empty : Fin L) : DFA L where
  positive := h
  step := arrStep h tr empty
  final := arrFinal tab
def arrMap (h : 0<L) (mp : Array Nat) (i : Fin R) : Fin L :=
  ⟨mp[i.val]!%L,Nat.mod_lt _ h⟩
def tableOfArrays (P : DFA K) (h : 0<R) (rows : Fin R → List (PreCell K))
    (step : Fin R → Nat → Fin R) (empty : Fin R)
    (h0 : rows ⟨0,h⟩ = [init P])
    (he : rows empty = [])
    (hs : ∀ i : Fin R, ∀ q : Fin 19, rows (step i q.val) = nextSet P (rows i) q.val)
    (hi : ∀ i q, ¬q<19 → step i q = empty) : TableCert P R where
  pos := h
  rows := rows
  step := step
  initial := h0
  exact := by
    intro i q
    by_cases hq : q<19
    · exact hs i ⟨q,hq⟩
    · have hn : (rows i).flatMap (fun a => preMove P a q) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro a ha
        simp [preMove,hq]
      rw [hi i q hq,he,nextSet,hn]
      rfl
structure SelectorQuotient (D : DFA R) (E : DFA L) where
  map : Fin R → Fin L
  initial : map D.start = E.start
  step : ∀ a q, map (D.step a q) = E.step (map a) q
  final : ∀ a c, D.final a c = E.final (map a) c
theorem quotient_run (D : DFA R) (E : DFA L) (Q : SelectorQuotient D E) (a : Fin R) (xs : List Nat) :
    Q.map (D.run a xs) = E.run (Q.map a) xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,ih,Q.step]
theorem quotient_accepts (D : DFA R) (E : DFA L) (Q : SelectorQuotient D E) (w : Word) :
    D.accepts w ↔ E.accepts w := by
  unfold DFA.accepts
  rw [Q.final,quotient_run D E Q,Q.initial]
theorem filter_invalid_final (P : DFA K) (T : TableCert P R) (a : Fin R) (c : Option Nat)
    (hc : ¬ CenterValid c) : (filter P T).final a c = true := by
  change (! (T.rows a).any (fun b => preFinal P b c)) = true
  have h (xs : List (PreCell K)) : xs.any (fun b => preFinal P b c) = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [preFinal,hc,ih]
  rw [h]
  rfl
def quotientOfTables (P : DFA K) (T : TableCert P R) (E : DFA L) (mp : Fin R → Fin L)
    (h0 : mp (filter P T).start = E.start)
    (hs : ∀ a : Fin R, ∀ q : Fin 19, mp ((filter P T).step a q.val) = E.step (mp a) q.val)
    (hi : ∀ a q, ¬q<19 → mp ((filter P T).step a q) = E.step (mp a) q)
    (hf : ∀ a : Fin R, ∀ z : Fin 11, (filter P T).final a (slotCenter z.val) = E.final (mp a) (slotCenter z.val))
    (hfi : ∀ a c, ¬CenterValid c → E.final a c = true) :
    SelectorQuotient (filter P T) E where
  map := mp
  initial := h0
  step a q := by
    by_cases h : q<19
    · exact hs a ⟨q,h⟩
    · exact hi a q h
  final a c := by
    by_cases h : CenterValid c
    · have he := hf a ⟨centerCode c,centerCode_lt c h⟩
      simpa only [slot_code c h] using he
    · rw [filter_invalid_final P T a c h,hfi _ _ h]
theorem quotient_filter_exact (P : DFA K) (T : TableCert P R) (E : DFA L)
    (Q : SelectorQuotient (filter P T) E) (w : Word) :
    E.accepts w ↔ ∀ v, Link w v → P.accepts v :=
  (quotient_accepts _ _ Q w).symm.trans (filter_accepts_iff P T w)
#print axioms quotient_run
#print axioms quotient_accepts
#print axioms filter_invalid_final
#print axioms quotientOfTables
#print axioms quotient_filter_exact
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
