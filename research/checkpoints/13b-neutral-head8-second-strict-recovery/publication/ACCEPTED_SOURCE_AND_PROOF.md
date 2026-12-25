# ACCEPTED: actual neutral head8 forces second coefficient ≥ 5

For `LeftCaps228 P`, an independent `k : Fin 3`, 和 `P (76*k.val) = 8 :: y :: T`, the accepted endpoint proves **`5 ≤ y`**. The finite tail `T` may be empty; the width remains arbitrary under this displayed prefix. The same actual incoming phase74/75 pair retains both true forward carries 和 the original `226 → 227 → 0` closing edge. The roots0/76/152 remain independent.

**P196 remains unresolved.** This is a necessary prefix bound. No production cursor or runtime was changed by this publication.

## Original accepted evidence

| Record | Exact binding |
|---|---|
| Accepted source commit | `518360813b50a7798eb4cd385e2db4ea9fe504d0` |
| Source SHA-256 | `9ff25964fae36e7266f1093d2ceca7b7ac4c1f8e7e19a49ef8c934b2f034137f` |
| Actual run / job | [51697985326](https://github.com/taco-jpg/p196-algorithm/actions/runs/51697985326) / `159812265091` |
| Official mathematical gate | Four phases PASS, `21.409288065s` |
| Actual object SHA-256 | `ae93e0caefb312473d9af0d367a14ae06582028d83e59ea430f0171b08229e25` (`1730592` bytes) |
| Fresh kernel replay | `93fa3a09851d24f25de7205326d5cfd2fec31e3fc518d94d494369f14e3628a6` |
| Endpoint audits | Two; both exactly `propext`, `Classical.choice`, `Quot.sound` |
| Original ZIP | Artifact `17812943731`, `1177528` bytes, `149` members, SHA-256 `e56c79f4d1c21f00f40a6283c54af083a2644ad867206a5a454c6bcaea2b8d27` |
| Source closure | `129` selected import identities; `128` accepted parent identities unchanged |
| Actual byte intake | `41e71b58fc1c4ab54a6f3aa9a9e629118ca4da2cd876b0ee83d6619610ad1410` |
| Final independent review | `6c16b0d1329e37a03101aa8c13bca02cae2c850bd68c8bd3df41f72a5e70a67b` |
| Final PROOF.json | `4c45adbc57e79a8d2d204eaa17329694b9522af60f80806724b8f5fb8eea5e52` |

[Complete acceptance records](https://github.com/taco-jpg/p196-algorithm/tree/63b5e0b2572c9d2b53a6775cc609ad2f6c89b707/research/checkpoints/13b-neutral-head8-second-strict-recovery/acceptance) · [Final PROOF.json](https://github.com/taco-jpg/p196-algorithm/blob/aa4dfd6338618da265b778e483aa558d6e45fcdc/research/checkpoints/13b-neutral-head8-second-strict-recovery/acceptance/PROOF.json) · [Independent final review](https://github.com/taco-jpg/p196-algorithm/blob/275972b3c4da96dbb6d37436135befd4bf9f0f98/research/checkpoints/13b-neutral-head8-second-strict-recovery/acceptance/cap_search_semantic_final_review.json).

The first source failed two local `omega` goals, with no accepted object or replay. That complete failure history remains at `858efbe1bc52fe3dc5ac9166dbe534ea83a360c7`. Repair02 changes only the private `hbcase` proof; the public statements, imports 和 accepted parents remain unchanged.

The host outage occurred before the first complete byte intake. The existing cloud ZIP was materialized after recovery; the original GitHub download was not repeated. The completed intake checked149 original/extracted members,129 selected sources, the actual nonempty object 和 the original replay/audit records. The full original report remains in the ZIP; its selected projection explicitly scopes129 identities from the wider6688-entry repository index.

The whole workflow later failed because `tools/audit_checkpoints.py` was missing. The earlier official mathematical gate 和 tooling checks succeeded; no whole-workflow success is claimed. The verifier, six protected policy files, runner 和 resource limits are unchanged. No exploratory query, compiler run, or previously completed byte intake was repeated.

## Complete accepted Lean source

Path: `lean/P196/NeutralNineLeftOpening/Prefix8SecondStrict.lean`

```lean
import P196.NeutralNineLeftOpening.Prefix17413EvenStrict
import P196.N228ClosingPrefix.Core
import Lean

/-!
Actual neutral head-eight constraint. The original three-column prefix
certificate supplies a lower bound, while its equality case retains the
same incoming suffix and both genuine carry equations. The complementary
zero latch then makes the bound strict. No old closing-border premise or
fixed reverse inlet is transferred.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem head8_geometry :
    ∀ C : Nat, Geometry (leftFrameAt 74 C) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_geometry
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_prefix :
    ∀ (A B Z : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) (A++B) Z →
      prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
        (Z++[9]).take A.length := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_prefix
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_cut :
    ∀ (Q Z : List Nat) (C : Nat), C≤1 →
      Accept (leftFrameAt 75 C) Q Z →
      ∃ A, Q=6::A ∧ bounded A ∧ exitCarry A.reverse (1-C)=0 ∧
        Z=NeutralRunInverse.aligned A 0 (1-C)++[9] := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral75_cut
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_head_preimage :
    ∀ (a k : Nat), a≤18 → k≤1 →
      prefixFrame closingEven [a] k=[6] → a=1 ∨ a=10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.Core
      `N228ClosingPrefix174.head_preimage
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

-- These two aliases reuse the accepted original arithmetic certificate
-- and prefix identity; no finite table is evaluated again.
private theorem head8_first_two :
    ∀ (a b e : Nat), a≤18 → b≤18 → e≤1 →
      a%10+(5+(a+(b+e)/10)/10)=6 →
      (b+a/10)%10+(a+(b+e)/10)%10=4 →
      2≤(b+e)%10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix.Core
      `N228ClosingPrefix.first_two_arithmetic
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_formula :
    ∀ (a b c k : Nat), a≤18 → b≤18 → c≤18 → k≤1 →
      prefixFrame closingEven [a,b,c] k =
        [a%10+(5+(a+(b+(c+k)/10)/10)/10),
         (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
         (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix.Core
      `N228ClosingPrefix.prefix74_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem neutral74_prefix64_lower (P T : List Nat) (C c : Nat)
    (h : Accept (leftFrameAt 74 C) P (6::4::c::T)) : 2≤c := by
  have hlen := accepted_length (leftFrameAt 74 C) P (6::4::c::T)
    (head8_geometry C) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hd := h.1 d (by simp)
        have hk : exitCarry A.reverse (1-C)≤1 :=
          exit_bound _ (1-C) (by omega)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp : prefixFrame closingEven [a,b,d]
            (exitCarry A.reverse (1-C))=[6,4,c] := by
          simpa using head8_prefix [a,b,d] A (6::4::c::T) C h
        rw [head8_formula a b d _ ha hb hd hk] at hp
        simp only [List.cons.injEq] at hp
        have he : (d+exitCarry A.reverse (1-C))/10≤1 := by omega
        have hn := head8_first_two a b _ ha hb he hp.1 hp.2.1
        omega

private theorem head8_minimal_source (a b d k : Nat)
    (ha : a=1 ∨ a=10) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (h1 : (b+a/10)%10+(a+(b+(d+k)/10)/10)%10=4)
    (h2 : (d+(b+a/10)/10)%10+(b+(d+k)/10)%10=2) :
    b=12 ∧ d=9 ∧ k=0 := by
  have ha10 : a≤10 := by rcases ha with ha|ha <;> omega
  have he : (d+k)/10≤1 := by omega
  have hq : (b+(d+k)/10)/10≤1 := by omega
  have hbcase : b=3 ∨ b=12 := by
    clear h2
    rcases ha with rfl|rfl
    · simp only [Nat.reduceDiv,Nat.add_zero] at h1
      have hr : (1+(b+(d+k)/10)/10)%10=1+(b+(d+k)/10)/10 := by omega
      rw [hr] at h1
      by_cases hb10 : b<10
      · have hrb : b%10=b := Nat.mod_eq_of_lt hb10
        rw [hrb] at h1
        have hb3 : b≤3 := by omega
        have hq0 : (b+(d+k)/10)/10=0 := by omega
        rw [hq0] at h1
        exact Or.inl (by omega)
      · have hq1 : (b+(d+k)/10)/10=1 := by omega
        have hrb : b%10=b-10 := by omega
        rw [hq1,hrb] at h1
        exact Or.inr (by omega)
    · simp only [Nat.reduceDiv] at h1
      have hr : (10+(b+(d+k)/10)/10)%10=(b+(d+k)/10)/10 := by omega
      rw [hr] at h1
      by_cases hb9 : b<9
      · have hrb : (b+1)%10=b+1 := by omega
        rw [hrb] at h1
        have hb3 : b≤3 := by omega
        have hq0 : (b+(d+k)/10)/10=0 := by omega
        rw [hq0] at h1
        exact Or.inl (by omega)
      · by_cases hb_eq : b=9
        · subst b
          simp only [Nat.reduceAdd,Nat.reduceMod] at h1
          omega
        · have hq1 : (b+(d+k)/10)/10=1 := by omega
          have hrb : (b+1)%10=b-9 := by omega
          rw [hq1,hrb] at h1
          exact Or.inr (by omega)
  rcases hbcase with rfl|rfl
  · have hl : (3+a/10)/10=0 := by omega
    have hr : (3+(d+k)/10)%10=3+(d+k)/10 := by omega
    rw [hl,hr] at h2
    omega
  · have hl : (12+a/10)/10=1 := by omega
    have hr : (12+(d+k)/10)%10=2+(d+k)/10 := by omega
    rw [hl,hr] at h2
    have he0 : (d+k)/10=0 := by omega
    have hd9 : d=9 := by omega
    exact ⟨rfl,hd9,by omega⟩

private theorem head8_drop_three (a b d h L B : Nat) (A : List Nat) :
    (window (a::b::d::A) 0 h [L] [B] []).drop 3 =
      window A ((d+(b+a/10)/10)/10) h [L]
        [(d+exitCarry A.reverse h)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

private theorem neutral74_prefix642_actual_impossible (P T : List Nat)
    (C0 C1 : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hactual0 : exitCarry P 0=C0)
    (hactual1 : exitCarry (6::4::2::T) 1=C1)
    (hT : exitCarry T.reverse (1-C1)=0)
    (h74 : Accept (leftFrameAt 74 C0) P (6::4::2::T)) : False := by
  have hlen := accepted_length (leftFrameAt 74 C0) P (6::4::2::T)
    (head8_geometry C0) h74
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha : a≤18 := h74.1 a (by simp)
        have hb : b≤18 := h74.1 b (by simp)
        have hd : d≤18 := h74.1 d (by simp)
        have hA : bounded A := fun x hx => h74.1 x (by simp [hx])
        have hk : exitCarry A.reverse (1-C0)≤1 :=
          exit_bound _ (1-C0) (by omega) (by simpa [bounded] using hA)
        have hk1 : exitCarry (b::d::A).reverse (1-C0)≤1 :=
          exit_bound _ (1-C0) (by omega)
            (fun x hx => h74.1 x (by simp [List.mem_reverse.mp hx]))
        have hp1 : prefixFrame closingEven [a]
            (exitCarry (b::d::A).reverse (1-C0))=[6] := by
          simpa using head8_prefix [a] (b::d::A) (6::4::2::T) C0 h74
        have hacase := head8_head_preimage a _ ha hk1 hp1
        have hp : prefixFrame closingEven [a,b,d]
            (exitCarry A.reverse (1-C0))=[6,4,2] := by
          simpa using head8_prefix [a,b,d] A (6::4::2::T) C0 h74
        rw [head8_formula a b d _ ha hb hd hk] at hp
        simp only [List.cons.injEq] at hp
        obtain ⟨hb12,hd9,hk0⟩ := head8_minimal_source a b d
          (exitCarry A.reverse (1-C0)) hacase hb hd hk hp.2.1 hp.2.2.1
        have hbc : (b+a/10)/10=1 := by omega
        let B : Nat := if exitCarry (a::b::d::A).reverse (1-C0)=0
          then 5 else 6
        have hsingleton (n : Nat) :
            (if n=0 then ([5] : List Nat) else [6]) =
              [if n=0 then 5 else 6] := by
          by_cases hn : n=0 <;> simp [hn]
        have hwin : window (a::b::d::A) 0 (1-C0)
            [9*(1-C0)] [B] [] = (6::4::2::T)++[9] := by
          have hw := h74.2.2.1
          by_cases hg : exitCarry (a::b::d::A).reverse (1-C0)=0
          all_goals simpa [leftFrameAt,table74,frameWindow,
            PeriodicCapGluing.leftFrame,closingEven,B,hg,hsingleton] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 3) hwin
        change (window (a::b::d::A) 0 (1-C0)
          [9*(1-C0)] [B] []).drop 3 = ((6::4::2::T)++[9]).drop 3 at hdrop
        rw [head8_drop_three] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hbc,hd9,hk0] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        have hsource : exitCarry A 1=C0 := by
          simpa only [exitCarry,Nat.add_zero,hbc,hd9,
            Nat.reduceAdd,Nat.reduceDiv] using hactual0
        have htarget : exitCarry T 0=C1 := by
          simpa only [exitCarry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hactual1
        apply neutral_actual_zero_latch_impossible A C0 C1 hC0 hC1 hA hsource
        · rw [hdrop,exit_append,htarget]
          simp only [exitCarry]
          omega
        · exact hk0
        · rw [hdrop,List.reverse_append,exit_append]
          have hnine : (9+(1-C1))/10=1-C1 := by omega
          simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
            exitCarry,hnine] using hT

/-- The same actual incoming pair rules out the equality case in the
original head-eight second-cell bound. Both real forward exits are kept. -/
theorem neutral_closing_head8_second_strict (P Z T : List Nat)
    (C0 C1 y : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hactual0 : exitCarry P 0=C0) (hactual1 : exitCarry Z 1=C1)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (8::y::T)) : 5≤y := by
  obtain ⟨A,rfl,b,g,w⟩ := head8_cut Z (8::y::T) C1 hC1 h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse (1-C1) (by omega) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse (1-C1)=0 := by omega
    subst a
    have wt : y::T=NeutralRunInverse.aligned A 0 (1-C1)++[9] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil =>
      simp [NeutralRunInverse.aligned,digits] at wt
      omega
    | cons c C =>
      have hc := neutral74_prefix64_lower P C C0 c h74
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse (1-C1) (by omega) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      by_cases hgood : 5≤y
      · exact hgood
      apply False.elim
      have hc2 : c=2 := by omega
      have hgC : exitCarry C.reverse (1-C1)=0 := by omega
      subst c
      exact neutral74_prefix642_actual_impossible P C C0 C1 hC0 hC1
        hactual0 hactual1 hgC h74

/-- At each independent actual lap root, head8 forces second>=5.
The free width and remaining tail are arbitrary, including a nil tail. -/
theorem leftCaps228_head8_second_strict (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (y : Nat) (T : List Nat)
    (hroot : P (76*k.val)=8::y::T) : 5≤y := by
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hL s hs
  have he1 := hL (s+1) hs1
  have hC0 : leftCarry (P s) s≤1 :=
    exit_bound _ _ (low_in_bound s) he0.1
  have hC1 : leftCarry (P (s+1)) (s+1)≤1 :=
    exit_bound _ _ (low_in_bound (s+1)) he1.1
  have hactual0 : exitCarry (P s++[9,9]) 0=leftCarry (P s) s := by
    simp only [leftCarry,hm,table74,closingEven]
  have hactual1 : exitCarry (P (s+1)++[9,9]) 1=
      leftCarry (P (s+1)) (s+1) := by
    simp only [leftCarry,hm1,table75,closingOdd]
  have h74 : Accept (leftFrameAt 74 (leftCarry (P s) s))
      (P s++[9,9]) (P (s+1)++[9,9]) := by
    simpa only [leftFrameAt,hm,Nat.reduceMod,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (P (76*k.val)++[9,9]) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [leftFrameAt,hm1,Nat.reduceMod,ha,hz] using he1
  rw [hroot] at h75
  have h75' : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (8::y::(T++[9,9])) := by
    simpa only [List.cons_append] using h75
  exact neutral_closing_head8_second_strict (P s++[9,9])
    (P (s+1)++[9,9]) (T++[9,9]) (leftCarry (P s) s)
    (leftCarry (P (s+1)) (s+1)) y hC0 hC1 hactual0 hactual1 h74 h75'

#print axioms neutral_closing_head8_second_strict
#print axioms leftCaps228_head8_second_strict
end NeutralNineLeftOpening
```

## Exact selected registry

```json
{
  "NeutralNineHead8SecondStrict": {
    "id": "NeutralNineHead8SecondStrict",
    "title": "Actual neutral head-eight second coefficient strict bound",
    "scope": "LeftCaps228 with arbitrary finite free width/tail and independent roots0/76/152: head8 forces second>=5. Same incoming suffix, both actual carry equations and226->227->0 retained.",
    "roots": [
      "P196.NeutralNineLeftOpening.Prefix8SecondStrict"
    ],
    "modules": [
      "P196.NeutralNineLeftOpening.Prefix8SecondStrict"
    ],
    "endpoints": [
      "NeutralNineLeftOpening.neutral_closing_head8_second_strict",
      "NeutralNineLeftOpening.leftCaps228_head8_second_strict"
    ],
    "endpoint_modules": {
      "NeutralNineLeftOpening.neutral_closing_head8_second_strict": "P196.NeutralNineLeftOpening.Prefix8SecondStrict",
      "NeutralNineLeftOpening.leftCaps228_head8_second_strict": "P196.NeutralNineLeftOpening.Prefix8SecondStrict"
    }
  }
}
```

## Complete final proof binding

```json
{
  "schema": "p196-neutral-head8-second-strict-accepted-proof-v1",
  "status": "COMPILE_REPLAY_AXIOMS_ACTUAL_BYTES_AND_INDEPENDENT_REVIEW_PASS",
  "source_commit": "518360813b50a7798eb4cd385e2db4ea9fe504d0",
  "run_id": 51697985326,
  "job_id": 159812265091,
  "seconds": 21.409288065,
  "scope": {
    "premise": "Actual LeftCaps228 P; k : Fin 3; P (76*k.val)=8::y::T.",
    "necessary_conclusion": "5 <= y.",
    "independent_roots": [
      0,
      76,
      152
    ],
    "width": "Arbitrary under the displayed two-coefficient root prefix.",
    "tail": "Arbitrary finite T, including an empty free tail.",
    "carry_and_closing": "The same actual incoming phase74/75 pair retains both true forward exits, the same source suffix and reverse inlet, and the actual226->227->0 closing pair.",
    "padded_cell": "Existing P(s)++[9,9], P(s+1)++[9,9], and T++[9,9] are retained; no missing coefficient is reconstructed.",
    "no_extra_premises": [
      "RIGHT",
      "fixed carry schedule",
      "fixed width20",
      "original First228 closing-border premise"
    ],
    "cap_existence_or_global_P196_result": false
  },
  "new_source": {
    "path": "lean/P196/NeutralNineLeftOpening/Prefix8SecondStrict.lean",
    "module": "P196.NeutralNineLeftOpening.Prefix8SecondStrict",
    "sha256": "9ff25964fae36e7266f1093d2ceca7b7ac4c1f8e7e19a49ef8c934b2f034137f",
    "object": {
      "source_sha256": "9ff25964fae36e7266f1093d2ceca7b7ac4c1f8e7e19a49ef8c934b2f034137f",
      "object_exists": true,
      "object_sha256": "ae93e0caefb312473d9af0d367a14ae06582028d83e59ea430f0171b08229e25",
      "object_bytes": 1730592,
      "artifact_path": "objects/P196/NeutralNineLeftOpening/Prefix8SecondStrict.olean",
      "replay_key": "93fa3a09851d24f25de7205326d5cfd2fec31e3fc518d94d494369f14e3628a6"
    }
  },
  "source_closure_count": 129,
  "unchanged_accepted_parent_count": 128,
  "new_mathematical_modules": 1,
  "fresh_selected_modules": 1,
  "new_endpoints": [
    "NeutralNineLeftOpening.neutral_closing_head8_second_strict",
    "NeutralNineLeftOpening.leftCaps228_head8_second_strict"
  ],
  "all_endpoint_axioms": {
    "NeutralNineLeftOpening.leftCaps228_head8_second_strict": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "NeutralNineLeftOpening.neutral_closing_head8_second_strict": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ]
  },
  "official_phases": {
    "axioms": {
      "endpoint_entries_checked": 2,
      "errors": [],
      "status": "passed"
    },
    "build": {
      "returncode": 0,
      "selected_module_count": 1,
      "status": "passed"
    },
    "kernel_replay": {
      "accepted_module_keys": {
        "P196.NeutralNineLeftOpening.Prefix8SecondStrict": "93fa3a09851d24f25de7205326d5cfd2fec31e3fc518d94d494369f14e3628a6"
      },
      "accepted_unchanged_count": 0,
      "batch_size": 1,
      "errors": [],
      "incomplete_count": 0,
      "module_count": 1,
      "requested_replay_count": 1,
      "status": "passed"
    },
    "rules": {
      "errors": [],
      "status": "passed"
    }
  },
  "artifact": {
    "id": 17812943731,
    "file_id": "file_000000006d8891f89c25666dc64994b5",
    "file_name": "P196_NeutralHead8_Original_51697985326.zip",
    "sha256": "e56c79f4d1c21f00f40a6283c54af083a2644ad867206a5a454c6bcaea2b8d27",
    "bytes": 1177528,
    "member_count": 149
  },
  "acceptance": {
    "commit": "63b5e0b2572c9d2b53a6775cc609ad2f6c89b707",
    "directory": "research/checkpoints/13b-neutral-head8-second-strict-recovery/acceptance/",
    "manifest_sha256": "e9502869b2d615e3a1bb4af60c9edf65e74a678788217bdb3c22259d85fe384e",
    "actual_byte_intake_sha256": "41e71b58fc1c4ab54a6f3aa9a9e629118ca4da2cd876b0ee83d6619610ad1410",
    "member_inventory": {
      "sha256": "d153fcf5f98933bd403c541af46c5c65b1d29f60e553b33def2766d583581c7b"
    },
    "source_inventory": {
      "sha256": "3fcda9fdf80df3d7ed29df03d30235f5d0a85ac92990b153d80e318518c488e4"
    },
    "original_report": {
      "sha256": "bcee15cf57a4b5e0de4f9c5c0252c2ade8213d7eb7a007780987a42ee3028610",
      "bytes": 774432
    },
    "original_gate_log": {
      "sha256": "28249eb531fd7aa97e7c87b8f34e78f24022f10d69124bedd3ac077df9f0550e",
      "bytes": 5126
    },
    "original_wrapper": {
      "sha256": "6ecaffc79d59549a3ddc582b7dd8a676ecfe21c2f6fca772c256bc4cafdf147b",
      "bytes": 1240
    },
    "original_job_log": {
      "sha256": "a5b4767da219823b44b4e2e7929f0f9d41f064e6986bd9bb580df4d79de8d701",
      "bytes": 74633
    },
    "all149_original_and_extracted_bytes_checked": true,
    "report_projection_scope": "The full original report remains in the original ZIP. REPORT_SELECTED.json explicitly exposes only this target, its 129 selected import identities, four phases and two inventories; the wider report index is not represented as a downloaded source closure."
  },
  "source_review": {
    "commit": "7f0c89839acbd7ae32cc88277a4438282f82f545",
    "sha256": "74649a3e7890d3d63be535ba35325724b8bd99221a0d986a394c2e39d214435d"
  },
  "independent_final_review": {
    "reviewer": "cap_search",
    "commit": "275972b3c4da96dbb6d37436135befd4bf9f0f98",
    "path": "research/checkpoints/13b-neutral-head8-second-strict-recovery/acceptance/cap_search_semantic_final_review.json",
    "sha256": "6c16b0d1329e37a03101aa8c13bca02cae2c850bd68c8bd3df41f72a5e70a67b"
  },
  "publisher_binding": {
    "exact_source_statements_read": true,
    "all129_source_pins_match_frozen_inputs_original_report_and_extracted_bytes": true,
    "all128_accepted_parent_pins_unchanged": true,
    "actual_object_bytes_rehashed": true,
    "both_actual_inventories_visible_in_original_report_and_log": true,
    "gate_or_query_repeated": false
  },
  "protected_policy_binding": {
    "input_sha256": "05cd273b5a6c8a1a3284ef0ec3810c766edd3d097fbc1dba218f310a3c8d112e",
    "aggregate_report_registry_sha256": "07fd10c183b702b7aa342be0825313cc0e5606288e7527e082060fbae87b1686",
    "selected_registry_file_sha256": "28de74d36ad5dad8855c39fd8cc8ea0652955d32c51844808247cada091d0818",
    "verifier_source_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "unchanged_policy_sha256": {
      "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
      "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
      "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
      "lean/lakefile.toml": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647",
      "lean/lake-manifest.json": "93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331",
      "lean/registry.json": "3a28ec38651f5bc7f52d0f16fcd6c70c0438019435dc7143790363c8087c7814"
    },
    "runner_sha256": "e3255cb054c6f8bda4619ef000291220aee969b604cc7f58b9779dd4f7ca40fa",
    "limits": {
      "cpu_affinity_count": 1,
      "virtual_memory_bytes": 8589934592,
      "per_process_cpu_seconds": 1200,
      "per_native_process_wall_seconds": 1210,
      "whole_gate_wall_seconds": 19500
    }
  },
  "prior_failure": {
    "commit": "858efbe1bc52fe3dc5ac9166dbe534ea83a360c7",
    "directory": "research/checkpoints/13b-neutral-head8-second-strict-recovery/attempts/Hosted01/",
    "run_id": 51696376544,
    "job_id": 159806926493,
    "source_sha256": "1299475b954e455b43777972872c8f982b5ef14f18a456fc22759a4d0c830b86",
    "object_exists": false,
    "replay_reached": false,
    "failed_byte_intake_sha256": "282a91874f354dbbab7cede553ace6c8b65abb3cc9ea17dc2c33506320aaeb86"
  },
  "toolchain": "leanprover/lean4:v4.19.0",
  "compiler_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
  "whole_workflow_pass": false,
  "later_workflow_failure": "Missing tools/audit_checkpoints.py; no effect on the previously successful mathematical gate.",
  "preparation_label": {
    "raw": "HOSTED01_FAILED_TWO_OMEGA_GOALS_REPAIR02_UNLAUNCHED",
    "meaning": "The repaired candidate retains its historical preparation label. Actual acceptance is established by the successful original report, object, fresh replay and both axiom inventories."
  },
  "recovery": {
    "host_loss_before_first_full_intake": true,
    "original_GitHub_download_count": 1,
    "existing_cloud_file_materialized_after_host_return": true,
    "first_full_intake_pass": true,
    "completed_gate_or_intake_repeated": false
  },
  "runtime_activation_by_publisher": false,
  "P196_verdict": "UNRESOLVED",
  "prepared_candidate": "ee49a5e65da2276af0688169db6fce973b3d039b",
  "prelaunch_review": {
    "commit": "077bf278f0d6735d8655521750437d46220b10e4",
    "sha256": "a47fe96bd703b2401de08c18fbe0c9dfec5d74b1219aa7b5b0b39b2b170c5d89"
  },
  "proof_only_repair": {
    "candidate": "8b01b2608141dcf0b451c865505b67b20368cd2b",
    "source_delta": {
      "path": "research/checkpoints/13b-neutral-head8-second-strict-recovery/REPAIR02_DELTA.json",
      "sha256": "89c03d0ecf74d8784271831f90ef6bba54634ea55e470240439756d4cae4f616",
      "old_source_sha256": "1299475b954e455b43777972872c8f982b5ef14f18a456fc22759a4d0c830b86",
      "new_source_sha256": "9ff25964fae36e7266f1093d2ceca7b7ac4c1f8e7e19a49ef8c934b2f034137f",
      "scope": "Only the private hbcase proof uses explicit bounded quotient/remainder branches and clears an unused local h2; public statements, imports and 128 accepted parents are unchanged."
    },
    "peer_commit": "518360813b50a7798eb4cd385e2db4ea9fe504d0",
    "peer_sha256": "de82f758ebfa4e8ce89e76d47cba4ee7e5f3de10bcdbf12b185fdcb2843a74b9"
  },
  "upstream_strict_even_proof": {
    "commit": "d5ac5b09dc0706fcb7af681212cd364d5737c33d",
    "path": "research/checkpoints/13b-neutral-prefix17413-even-strict-recovery/acceptance/PROOF.json",
    "sha256": "4cb565b9e69fade3526020b69a2d04ecf3c7ce661132c8d524a7573e73e98590",
    "publication_id": 8051148326
  }
}
```
