## LEAN-VERIFIED: actual root heads from four opening edges

# Original four-edge root-head domain

LEAN-VERIFIED. For original `N228Construction.First228 Q`, every independent root `k : Fin 3`, every natural coefficient `a`, 和 arbitrary remaining tail `T`,

`Q (76*k.val) = a::T` implies `a=8 ∨ a=17 ∨ a=18`.

The original opening edges0,1,2,3 already suffice. The premise explicitly supplies a nonempty root. There is no fixed width, closing-pair premise, selected mass class, uniform bulk, or equality of different lap words.

The proof reuses `ShortRenewalGate.transfer` with the actual reverse carry of each uninspected suffix. The16 excluded initial heads pass through checked prefix sets of sizes16,9,5,5,0; every transition preserves the same successive words. Accepted-source boundedness gives the finite0..18 coefficient domain. The actual original-checker adapter 和 independent0,76,152 adapter are included.

Strict Lean4.19.0 build passed in110.157752s; fresh official lean4checker replay passed in23.108956s, CPU6. All three endpoint audits contain only propext, Classical.choice, Quot.sound. The source contains no sorry, admit, native_decide, or new axiom.

This is a necessary construction restriction. It provides no returned witness, no nonexistence theorem for all seams, 和 no P196 verdict. The separate27-pair closing/opening analysis remains unpublished as a mathematical result until its own complete proof gates pass.

Complete checked source and registry fragment for the existing canonical publisher follow. Targeted gates are complete; no main-branch integration is claimed here.

### `lean/P196/N228ReturningRootPairs/OpeningHeads.lean`

```lean
import P196.N152CarrySeparation.ShortRenewalGate
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228ReturningRootPairs.OpeningHeads
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

def bad0 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[9],[10],[11],[12],[13],[14],[15],[16]]
def bad1 : List (List Nat) := [[3],[4],[5],[6],[7],[8],[9],[10],[11]]
def bad2 : List (List Nat) := [[0],[1],[2],[3],[4]]
def bad3 : List (List Nat) := [[4],[5],[6],[7],[8]]
def bad4 : List (List Nat) := []

theorem bad_head_checked : ∀ a : Fin 19,
    a.val≠8 → a.val≠17 → a.val≠18 → [a.val]∈bad0 := by decide +kernel

theorem check0 : stepCheck f0 bad0 bad1=true := by decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept f0 Q Z)
    (hp : HasPrefix bad0 Q) : HasPrefix bad1 Z :=
  transfer f0 bad0 bad1 Q Z (by decide) (by decide) (by decide) check0 hp hE

theorem check1 : stepCheck f1 bad1 bad2=true := by decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept f1 Q Z)
    (hp : HasPrefix bad1 Q) : HasPrefix bad2 Z :=
  transfer f1 bad1 bad2 Q Z (by decide) (by decide) (by decide) check1 hp hE

theorem check2 : stepCheck f2 bad2 bad3=true := by decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept f2 Q Z)
    (hp : HasPrefix bad2 Q) : HasPrefix bad3 Z :=
  transfer f2 bad2 bad3 Q Z (by decide) (by decide) (by decide) check2 hp hE

theorem check3 : stepCheck f3 bad3 bad4=true := by decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept f3 Q Z)
    (hp : HasPrefix bad3 Q) : HasPrefix bad4 Z :=
  transfer f3 bad3 bad4 Q Z (by decide) (by decide) (by decide) check3 hp hE

/-- Four original opening edges already restrict every nonempty root head.
The arbitrary tail contributes its actual bounded reverse carry at each edge. -/
theorem literal_four_head (Q : Nat → List Nat) (a : Nat) (T : List Nat)
    (hroot : Q 0=a::T)
    (hE : ∀ t, t<4 → Accept (tableFrame t) (Q t) (Q (t+1))) :
    a=8 ∨ a=17 ∨ a=18 := by
  apply Classical.byContradiction
  intro hn
  have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
  have ha8 : a≠8 := fun he => hn (Or.inl he)
  have ha17 : a≠17 := fun he => hn (Or.inr (Or.inl he))
  have ha18 : a≠18 := fun he => hn (Or.inr (Or.inr he))
  have hm := bad_head_checked ⟨a,by omega⟩ ha8 ha17 ha18
  have h0 : HasPrefix bad0 (Q 0) := ⟨[a],hm,T,hroot⟩
  have h1 := step0 (Q 0) (Q 1) (by simpa only [frame0_eq] using hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (by simpa only [frame1_eq] using hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (by simpa only [frame2_eq] using hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (by simpa only [frame3_eq] using hE 3 (by decide)) h3
  obtain ⟨S,hS,_,_⟩ := h4
  exact List.not_mem_nil hS

theorem original_four_head (Q : Nat → List Nat) (a : Nat) (T : List Nat)
    (hroot : Q 0=a::T)
    (hE : ∀ t, t<4 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    a=8 ∨ a=17 ∨ a=18 := by
  apply literal_four_head Q a T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Independent original lap roots; no closing or equal-width premise. -/
theorem first228_root_head (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (a : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=a::T) : a=8 ∨ a=17 ∨ a=18 := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_four_head (fun i => Q (76*k.val+i)) a T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have ht' : 76*k.val+i+1<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms literal_four_head
#print axioms original_four_head
#print axioms first228_root_head
end N228ReturningRootPairs.OpeningHeads
```

### `lean/registry.d/N228OpeningHeads.json`

```json
{
  "N228OpeningHeads": {
    "id": "N228OpeningHeads",
    "title": "Actual root-head domain from four original opening edges",
    "scope": "For arbitrary nonempty root a::T, four actual original opening edges force a in{8,17,18}. The First228 endpoint holds at all3 independently indexed lap roots with arbitrary tail and width. Necessary condition only; no P196 resolution.",
    "roots": [
      "P196.N228ReturningRootPairs.OpeningHeads"
    ],
    "modules": [
      "P196.N228ReturningRootPairs.OpeningHeads"
    ],
    "endpoints": [
      "N228ReturningRootPairs.OpeningHeads.literal_four_head",
      "N228ReturningRootPairs.OpeningHeads.original_four_head",
      "N228ReturningRootPairs.OpeningHeads.first228_root_head"
    ],
    "endpoint_modules": {
      "N228ReturningRootPairs.OpeningHeads.literal_four_head": "P196.N228ReturningRootPairs.OpeningHeads",
      "N228ReturningRootPairs.OpeningHeads.original_four_head": "P196.N228ReturningRootPairs.OpeningHeads",
      "N228ReturningRootPairs.OpeningHeads.first228_root_head": "P196.N228ReturningRootPairs.OpeningHeads"
    }
  }
}
```

Source SHA256: `8d3e1d0799ca8d4af78d52b20c1948ad8a6d91145e17e0d7122fef7c5ce52aa0`. Frozen manifest SHA256: `09eef51191c3045e02d40c1cdea0dacb16a2ca518323893eeb5c3bb87585c5e3`.


Independent semantic review PASS, exact source hash bound: `0dd8b6c6139ceb24e1416a2742bb88a63650031a6de12bebed991abe9591c3ea`. Review checks the actual shared original edge chain 和 all three independent roots; no duplicate proof execution.
