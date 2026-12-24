import P196.NeutralNineForwardSearch.Reuse

/-! Exact finite rectangular phase0 rejection. Every member must fail the
original forward-edge/return check. This generic consumer asserts no
particular search-box exhaustion and no cap or P196 verdict. -/
namespace NeutralNineForwardSearch
open NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def boxWords : List (List Nat) → List (List Nat)
  | [] => [[]]
  | D::Ds => D.flatMap (fun x => (boxWords Ds).map (fun Q => x::Q))

def FitsBox : List Nat → List (List Nat) → Prop
  | [], [] => True
  | x::Q, D::Ds => x∈D ∧ FitsBox Q Ds
  | _, _ => False

theorem mem_boxWords (Q : List Nat) (Ds : List (List Nat)) :
    Q∈boxWords Ds ↔ FitsBox Q Ds := by
  induction Ds generalizing Q with
  | nil => cases Q <;> simp [boxWords,FitsBox]
  | cons D Ds ih =>
    cases Q with
    | nil => simp [boxWords,FitsBox]
    | cons x Q =>
      change x::Q∈D.flatMap (fun y => (boxWords Ds).map (fun R => y::R)) ↔
        x∈D ∧ FitsBox Q Ds
      simp only [List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨y,hy,R,hR,he⟩
        have hh : y=x ∧ R=Q := List.cons.inj he
        rcases hh with ⟨hyx,hRQ⟩
        exact ⟨hyx ▸ hy,(ih Q).mp (hRQ ▸ hR)⟩
      · rintro ⟨hx,hQ⟩
        exact ⟨x,hx,Q,(ih Q).mpr hQ,rfl⟩

def boxRejected (Ds : List (List Nat)) : Bool :=
  (boxWords Ds).all (fun Q => !(returns228 Q))

/-- A successful complete Boolean rejection contradicts every actual cap
whose phase0 word belongs to the box. No fixed carry pattern is assumed. -/
theorem no_cap_of_boxRejected (Ds : List (List Nat))
    (hreject : boxRejected Ds=true) (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) Ds) : False := by
  have hm : P 0∈boxWords Ds := (mem_boxWords (P 0) Ds).mpr hbox
  have hb : (!(returns228 (P 0))) = true :=
    (List.all_eq_true.mp hreject) (P 0) hm
  have ht := returns228_of_cap P hw hL
  rw [ht] at hb
  cases hb

#print axioms mem_boxWords
#print axioms no_cap_of_boxRejected
end NeutralNineForwardSearch
