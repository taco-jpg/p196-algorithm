> **English reading copy.** The exact frozen original remains at [publication.md](publication.md) (SHA-256 5e270fd66b3dfe9e2c6ce1e54b3a198b08ed5920e9346ca85577d86108b2106f). This line-preserving copy translates only conversational substitutions; all proof code, logs, mathematical scope, and recorded outcomes remain unchanged.

<!-- p196-carry-residual06-local-result-8530a2e2 -->
## Local Lean result: mixed-tail factorization and C14 residual constraints

Status: **LOCAL_KERNEL_CHECKED**. Pinned Lean **4.19.0**. The latest residual invocation completed with exit **0** in **3.535001451 seconds**: **1 fresh leaf, 5 fresh public audits, 5 cached objects, 0 dependency rebuilds**. The Mixed module retains its earlier successful invocation and 2 saved audits.

The 6-source logical closure consists of 4 accepted source dependencies, the previously checked Mixed module, and the new checked residual module. The complete conditional equations remain in the source below. Original-Q final endpoints: **0**. Canonical artifact acceptance and main integration remain separate.

### Evidence

| Record | Git blob | SHA-256 | Bytes |
|---|---|---|---:|
| [Frozen local result](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/8d30cdbb171703a89134bb451853a8dc3f545769) | `8d30cdbb171703a89134bb451853a8dc3f545769` | `16ea83d07d642e978f890b23186e203c1fec4ee66e714b832f9d8d82523d9d6f` | 29867 |
| [Residual outcome](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/8530a2e25a181a77549605e592a971ce2ea2e5e7) | `8530a2e25a181a77549605e592a971ce2ea2e5e7` | `24b024c52e97cecfacfdd53a769c795b2a42520352a28c174eead087be9175ad` | 11114 |
| [Exact 9-record pack](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/834e31206d02fd8c480e22ebeb8d40254c3ad903) | `834e31206d02fd8c480e22ebeb8d40254c3ad903` | `62615b8350afe6f68de569eb3ba6db34497f89ba6c57a3570912c161ad14328d` | 26025 |
| [Fresh result](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/65a863ad024ed71ae0271320f85380385cd9c699) | `65a863ad024ed71ae0271320f85380385cd9c699` | `b83df33a51d3786e69c97f61648e0cac870bc61a29321222554b2560786b9581` | 8305 |
| [Fresh log](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/91d37ef139001bc9b809704922e36b9cad2e8af9) | `91d37ef139001bc9b809704922e36b9cad2e8af9` | `ac99cbb7e9fc869d246386210248f7e051dd67a58daaff1603cdf07c460b6c80` | 875 |
| [Compressed exact object](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/070fb7ceb16fb3cb5185b0a37f7dc9732425abac) | `070fb7ceb16fb3cb5185b0a37f7dc9732425abac` | `2694e22e3053d1e3cb22299096824635db74af11cb8920be4d532e3f68555f20` | 496835 |
| [SOURCE peer](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/ac93211bafc21bfc25ac9b95446690cb737538a2) | `ac93211bafc21bfc25ac9b95446690cb737538a2` | `a5afdff1ce31925ffc2b8577d8e07763f2b0a9a35ec01a80d1ee05c3b920914a` | 9321 |
| [Runtime peer](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/a4aa660eedd6c4880761855460c043ab5437f679) | `a4aa660eedd6c4880761855460c043ab5437f679` | `5e0700f56ebeee2af7be56a41c489022279cf68f515de5daece5aadc43580b63` | 5301 |
| [Root release](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/620cc46fbbe5637c9e9090a3e2329c6fb67661e2) | `620cc46fbbe5637c9e9090a3e2329c6fb67661e2` | `ab1deb274b83ccf0f41e675f98448cfa739b6c1e9c655b59c832f69a40a63c37` | 2482 |

The runtime limits stayed at **8 GiB address space, 1200 seconds CPU/wall per file, 1 compiler**. The 5 fresh audits contain only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears. The residual object is **1103496 bytes**, SHA-256 `1e0ebf289b881f1a01979cb6e3086cde693da8a5bb9f5e12d269c17bf34dc6a5`.

### Preserved failure history

The earlier Mixed/import-layout failures and residual failures remain linked through [checkpoint53](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/987e645fd2ea87a9074ad58c22097b04d242e12a). Residual05 completed with a singleton `digits` goal; [its exact outcome](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/c16e4ed70007dcabd1f267eeaf01c6e623544ae9) remains immutable. Residual06 adds only `digits,` at that proof site, preserving 8 theorem types and 7 other proofs. Before execution, Root also caught 5 stale required-peer/release metadata values; [the exact correction](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/058d7ba1cd7f65e9636e5a109554d56054b626f5) preserves the invalid packet and its corrected successor. No consumed invocation was replayed.

### Exact Mixed source

`lean/P196/N228ClosingPrefix85/MixedTailFactorization.lean` · Git `579cf90b6bdb615d9043a5ace657c2308f748216` · SHA-256 `de1be856dcefa0ed57b591f06e546291d17c742acfe705364adb48c67bce51f5` · 5996 bytes

```lean
import P196.N152CarrySeparation.NeutralRunInverse

/-! Exact ordered separators for a bounded word with mixed carry exits.
The statement concerns arbitrary finite words and retains both physical
scan directions. It does not assume any original orbit or fixed width. -/
namespace N228ClosingPrefix85.MixedTailFactorization
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem reverse_exit_cons (a : Nat) (A : List Nat) (c : Nat) :
    exitCarry (a::A).reverse c = (a+exitCarry A.reverse c)/10 := by
  rw [List.reverse_cons, exit_append]
  rfl

private theorem nines_exit (n c : Nat) (hc : c≤1) :
    exitCarry (List.replicate n 9) c = c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hs : (9+c)/10=c := by omega
    simp only [List.replicate_succ, exitCarry, hs]
    exact ih c hc

private theorem reverse_zero_high_first (F : List Nat) :
    (∀ x ∈ F, x≤18) → exitCarry F.reverse 0=1 →
    ∃ p a A, F=List.replicate p 9++a::A ∧
      10≤a ∧ a≤18 ∧ (∀ x ∈ A, x≤18) := by
  induction F with
  | nil => intro hB h; simp [exitCarry] at h
  | cons a A ih =>
    intro hB h
    have ha : a≤18 := hB a (by simp)
    have bA : ∀ x ∈ A, x≤18 := fun x hx => hB x (by simp [hx])
    have he : exitCarry A.reverse 0≤1 :=
      exit_bound A.reverse 0 (by decide)
        (fun x hx => bA x (List.mem_reverse.mp hx))
    rw [reverse_exit_cons] at h
    by_cases h9 : a=9
    · subst a
      have hA : exitCarry A.reverse 0=1 := by omega
      obtain ⟨p,b,B,hAeq,hb,hb18,bB⟩ := ih bA hA
      refine ⟨p+1,b,B,?_,hb,hb18,bB⟩
      simpa only [List.replicate_succ, List.cons_append] using
        congrArg (List.cons 9) hAeq
    · refine ⟨0,a,A,rfl,?_,ha,bA⟩
      omega

private theorem reverse_one_low_first (F : List Nat) :
    (∀ x ∈ F, x≤18) → exitCarry F.reverse 1=0 →
    ∃ q b B, F=List.replicate q 9++b::B ∧
      b≤8 ∧ (∀ x ∈ B, x≤18) := by
  induction F with
  | nil => intro hB h; simp [exitCarry] at h
  | cons a A ih =>
    intro hB h
    have ha : a≤18 := hB a (by simp)
    have bA : ∀ x ∈ A, x≤18 := fun x hx => hB x (by simp [hx])
    have he : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => bA x (List.mem_reverse.mp hx))
    rw [reverse_exit_cons] at h
    by_cases h9 : a=9
    · subst a
      have hA : exitCarry A.reverse 1=0 := by omega
      obtain ⟨q,b,B,hAeq,hb,bB⟩ := ih bA hA
      refine ⟨q+1,b,B,?_,hb,bB⟩
      simpa only [List.replicate_succ, List.cons_append] using
        congrArg (List.cons 9) hAeq
    · refine ⟨0,a,A,rfl,?_,bA⟩
      omega

/-- The two mixed exits are equivalent to an ordered high separator and
a later low separator, with only nines outside and an arbitrary bounded
middle word. The separator positions are necessarily distinct. -/
theorem mixed_carry_factorization (F : List Nat)
    (hF : ∀ x ∈ F, x≤18) :
    (exitCarry F 1=0 ∧ exitCarry F.reverse 0=1) ↔
      ∃ p q a b M,
        F=List.replicate p 9++a::(M++b::List.replicate q 9) ∧
        10≤a ∧ a≤18 ∧ b≤8 ∧ (∀ x ∈ M, x≤18) := by
  constructor
  · intro ⟨hlo,hhi⟩
    obtain ⟨p,a,A,hFA,ha,ha18,bA⟩ := reverse_zero_high_first F hF hhi
    have haStep : (a+1)/10=1 := by omega
    have hA : exitCarry A 1=0 := by
      rw [hFA, exit_append, nines_exit p 1 (by decide)] at hlo
      simpa only [exitCarry, haStep] using hlo
    have bR : ∀ x ∈ A.reverse, x≤18 :=
      fun x hx => bA x (List.mem_reverse.mp hx)
    have hR : exitCarry A.reverse.reverse 1=0 := by simpa using hA
    obtain ⟨q,b,B,hRB,hb,bB⟩ := reverse_one_low_first A.reverse bR hR
    have hAB : A=B.reverse++b::List.replicate q 9 := by
      have hh := congrArg List.reverse hRB
      simpa only [List.reverse_reverse, List.reverse_append,
        List.reverse_cons, List.reverse_replicate, List.append_assoc,
        List.singleton_append] using hh
    refine ⟨p,q,a,b,B.reverse,?_,ha,ha18,hb,?_⟩
    · rw [hFA,hAB]
    · exact fun x hx => bB x (List.mem_reverse.mp hx)
  · rintro ⟨p,q,a,b,M,rfl,ha,ha18,hb,bM⟩
    have haStep : (a+1)/10=1 := by omega
    have hbStep : b/10=0 := by omega
    have hMl : exitCarry M 1≤1 := exit_bound M 1 (by decide) bM
    have hMh : exitCarry M.reverse 0≤1 :=
      exit_bound M.reverse 0 (by decide)
        (fun x hx => bM x (List.mem_reverse.mp hx))
    have hB : (b+exitCarry M 1)/10=0 := by omega
    have hA : (a+exitCarry M.reverse 0)/10=1 := by omega
    constructor
    · rw [exit_append, nines_exit p 1 (by decide)]
      simp only [exitCarry, haStep]
      rw [exit_append]
      simp only [exitCarry, hB]
      exact nines_exit q 0 (by decide)
    · have hr :
          (List.replicate p 9++a::(M++b::List.replicate q 9)).reverse =
          List.replicate q 9++b::(M.reverse++a::List.replicate p 9) := by
        simp only [List.reverse_append, List.reverse_cons,
          List.reverse_replicate, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
      rw [hr, exit_append, nines_exit q 0 (by decide)]
      simp only [exitCarry, Nat.add_zero, hbStep]
      rw [exit_append]
      simp only [exitCarry, hA]
      exact nines_exit p 1 (by decide)

/-- Mixed physical carry exits force at least two coefficient positions,
regardless of the length of the intervening word or exterior neutral runs. -/
theorem mixed_carry_length_ge_two (F : List Nat)
    (hF : ∀ x ∈ F, x≤18)
    (hlo : exitCarry F 1=0) (hhi : exitCarry F.reverse 0=1) :
    2≤F.length := by
  obtain ⟨p,q,a,b,M,hFM,ha,ha18,hb,bM⟩ :=
    (mixed_carry_factorization F hF).mp ⟨hlo,hhi⟩
  rw [hFM]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

#print axioms mixed_carry_factorization
#print axioms mixed_carry_length_ge_two
end N228ClosingPrefix85.MixedTailFactorization
```

### Exact residual source

`lean/P196/N228ClosingPrefix85/C14ResidualTailConstraints.lean` · Git `4d9bdcb2e5dff305d38f658154b2396cfc654296` · SHA-256 `087c0e6e91133fc0b967e02241317bd599a1ba738631714281255967cc665954` · 15715 bytes

```lean
import P196.N228ClosingPrefix85.MixedTailFactorization
import P196.N152CarrySeparation.NeutralEvenBarrier

/-! Generic constraints on the complete fifth-tail residual.
The input words are arbitrary finite bounded lists. This file does not
assert that any original orbit attains the residual. The terminal 2/6
calculation generalizes the source-reviewed c5 terminal-border argument;
the mixed reverse port and the high-left 8 equation are explicit here. -/
namespace N228ClosingPrefix85.C14ResidualTailConstraints
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.NeutralEvenBarrier
open N228ClosingPrefix85.MixedTailFactorization

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem reverse_exit_cons (a : Nat) (A : List Nat) (c : Nat) :
    exitCarry (a::A).reverse c=(a+exitCarry A.reverse c)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/-- A reverse scan which exits with one has encountered a genuine high
separator. Consequently the two forward inlet bits have merged before
the forward scan exits, even when the word starts with neutral nines. -/
theorem reverse_one_forward_inlets_eq (F : List Nat)
    (bF : ∀ x ∈ F, x≤18) (hrev : exitCarry F.reverse 0=1) :
    exitCarry F 0=exitCarry F 1 := by
  revert bF hrev
  induction F with
  | nil =>
    intro bF hrev
    simp [exitCarry] at hrev
  | cons a A ih =>
    intro bF hrev
    have ha : a≤18 := bF a (by simp)
    have bA : ∀ x ∈ A, x≤18 := fun x hx => bF x (by simp [hx])
    have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => bA x (List.mem_reverse.mp hx))
    have hq : (a+exitCarry A.reverse 0)/10=1 := by
      simpa only [reverse_exit_cons] using hrev
    by_cases h9 : a=9
    · subst a
      have hA : exitCarry A.reverse 0=1 := by omega
      have he := ih bA hA
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using he
    · have ha10 : 10≤a := by omega
      have h0 : (a+0)/10=1 := by omega
      have h1 : (a+1)/10=1 := by omega
      simp only [exitCarry,h0,h1]

/-- The existing ordered-separator factorization also applies to the
physical zero-inlet pair when its reverse exit is one. No middle word
or neutral-run length is bounded beyond the original coefficient bound. -/
theorem mixed_zero_ports_iff (F : List Nat)
    (bF : ∀ x ∈ F, x≤18) :
    (exitCarry F 0=0 ∧ exitCarry F.reverse 0=1) ↔
      ∃ p q a b M,
        F=List.replicate p 9++a::(M++b::List.replicate q 9) ∧
        10≤a ∧ a≤18 ∧ b≤8 ∧ (∀ x ∈ M, x≤18) := by
  constructor
  · rintro ⟨h0,hr⟩
    have hs := reverse_one_forward_inlets_eq F bF hr
    exact (mixed_carry_factorization F bF).mp ⟨hs.symm.trans h0,hr⟩
  · intro h
    obtain ⟨h1,hr⟩ := (mixed_carry_factorization F bF).mpr h
    exact ⟨(reverse_one_forward_inlets_eq F bF hr).trans h1,hr⟩

private theorem aligned_high_first_upper (a k : Nat)
    (ha : a≤18) (hk : k≤1) (hq : (a+k)/10=1) :
    a%10+(a+k)%10≤17 := by
  have qa : a/10=0 ∨ a/10=1 := by omega
  have da := Nat.mod_add_div a 10
  have dk := Nat.mod_add_div (a+k) 10
  rw [hq] at dk
  rcases qa with qa|qa
  all_goals rw [qa] at da
  all_goals omega

/-- The full residual equation and the two reverse exits exclude a
leading neutral nine. This strengthens the generic ordered factorization
by forcing its high separator to occupy the first source position. -/
theorem residual_head_high (X Y Z : List Nat)
    (bX : ∀ x ∈ X, x≤18) (bY : ∀ x ∈ Y, x≤18)
    (bZ : ∀ x ∈ Z, x≤18)
    (hXr : exitCarry X.reverse 0=1)
    (hZr : exitCarry Z.reverse 0=1)
    (hY : Y=aligned X 0 0)
    (hw : window Y 1 1 [exitCarry Y 1]
      [8+exitCarry Y.reverse 1] []=Z++[5]) :
    ∃ a A, X=a::A ∧ 10≤a ∧ a≤18 := by
  cases X with
  | nil => simp [exitCarry] at hXr
  | cons a A =>
    have ha : a≤18 := bX a (by simp)
    have bA : ∀ x ∈ A, x≤18 := fun x hx => bX x (by simp [hx])
    have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => bA x (List.mem_reverse.mp hx))
    have hq : (a+exitCarry A.reverse 0)/10=1 := by
      simpa only [reverse_exit_cons] using hXr
    have hge : 9≤a := by omega
    have hnot : a≠9 := by
      intro h9
      subst a
      have hAr : exitCarry A.reverse 0=1 := by omega
      cases A with
      | nil => simp [exitCarry] at hAr
      | cons a2 A2 =>
        have ha2 : a2≤18 := bA a2 (by simp)
        have bA2 : ∀ x ∈ A2, x≤18 := fun x hx => bA x (by simp [hx])
        have hk2 : exitCarry A2.reverse 0≤1 := exit_bound A2.reverse 0
          (by decide) (fun x hx => bA2 x (List.mem_reverse.mp hx))
        have hq2 : (a2+exitCarry A2.reverse 0)/10=1 := by
          simpa only [reverse_exit_cons] using hAr
        let b : Nat := a2%10+(a2+exitCarry A2.reverse 0)%10
        let D : List Nat := aligned A2 (a2/10) 0
        have hb17 : b≤17 := aligned_high_first_upper a2
          (exitCarry A2.reverse 0) ha2 hk2 hq2
        have hB : aligned (a2::A2) 0 0=b::D := by
          simpa only [Nat.add_zero] using aligned_cons a2 A2 0 0
        have hy : Y=9::b::D := by
          rw [hY,aligned_cons,hAr]
          simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hB]
        have bB : ∀ x ∈ b::D, x≤18 := fun x hx =>
          bY x (by rw [hy]; simp [hx])
        have bD : ∀ x ∈ D, x≤18 := fun x hx => bB x (by simp [hx])
        have hYrBound : exitCarry (9::b::D).reverse 1≤1 := by
          have hh := exit_bound Y.reverse 1 (by decide)
            (fun x hx => bY x (List.mem_reverse.mp hx))
          simpa only [hy] using hh
        cases Z with
        | nil => simp [exitCarry] at hZr
        | cons z C =>
          have bC : ∀ x ∈ C, x≤18 := fun x hx => bZ x (by simp [hx])
          have hcBound : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0
            (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
          have hzq : (z+exitCarry C.reverse 0)/10=1 := by
            simpa only [reverse_exit_cons] using hZr
          have hw0 :
              window (9::b::D) 1 1 [exitCarry (9::b::D) 1]
                [8+exitCarry (9::b::D).reverse 1] []=
                  z::(C++[5]) := by
            simpa only [hy,List.cons_append] using hw
          rw [window_cons] at hw0
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
            Nat.zero_add,List.cons.injEq] at hw0
          have hzhead := hw0.1
          have hc : exitCarry (9::b::D).reverse 1=1 ∧ z=9 := by omega
          have hCr : exitCarry C.reverse 0=1 := by omega
          have hBrBound : exitCarry (b::D).reverse 1≤1 :=
            exit_bound (b::D).reverse 1 (by decide)
              (fun x hx => bB x (List.mem_reverse.mp hx))
          have hBrEq : (9+exitCarry (b::D).reverse 1)/10=1 := by
            rw [← reverse_exit_cons]
            exact hc.1
          have hBr : exitCarry (b::D).reverse 1=1 := by omega
          have htail : window (b::D) 1 1 [exitCarry (b::D) 1] [0] []=
              C++[5] := by
            simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv,hBr,
              Nat.reduceMod] using hw0.2
          have hDrBound : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1
            (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
          have hbq : (b+exitCarry D.reverse 1)/10=1 := by
            simpa only [reverse_exit_cons] using hBr
          have hb9 : 9≤b := by omega
          cases C with
          | nil => simp [exitCarry] at hCr
          | cons c E =>
            have bE : ∀ x ∈ E, x≤18 := fun x hx => bC x (by simp [hx])
            have heBound : exitCarry E.reverse 0≤1 :=
              exit_bound E.reverse 0 (by decide)
                (fun x hx => bE x (List.mem_reverse.mp hx))
            have hcq : (c+exitCarry E.reverse 0)/10=1 := by
              simpa only [reverse_exit_cons] using hCr
            rw [window_cons] at htail
            simp only [Nat.add_zero,List.cons_append,List.cons.injEq] at htail
            have hcell := htail.1
            have hmod : (b+1)%10<10 := Nat.mod_lt _ (by decide)
            have hc9 : c=9 := by omega
            have hbd : (b+1)/10=1 := by omega
            have hd := Nat.mod_add_div (b+1) 10
            rw [hbd] at hd
            omega
    exact ⟨a,A,rfl,by omega,ha⟩

/-- The high-left border is a parameter: only the complete terminal
singleton five enters this scalar last-cell calculation. The proof is
adapted from the source-reviewed c5 phase44 right-end helper. -/
private theorem terminal_five_last (P Z : List Nat) (a H : Nat)
    (bA : ∀ x ∈ P++[a], x≤18)
    (hw : window (P++[a]) 1 1 [exitCarry (P++[a]) 1] [H] []=Z++[5]) :
    (a=4 ∧ exitCarry (P++[a]) 1=0) ∨
    (a=13 ∧ exitCarry (P++[a]) 1=1) := by
  have ha : a≤18 := bA a (by simp)
  have bP : ∀ x ∈ P, x≤18 := fun x hx => bA x (List.mem_append_left [a] hx)
  have hb : exitCarry P 1≤1 := exit_bound P 1 (by decide) bP
  have hlo := exit_bound (P++[a]) 1 (by decide) bA
  have hl : exitCarry (P++[a]) 1=0 ∨ exitCarry (P++[a]) 1=1 := by omega
  have hlast :
      (window (P++[a]) 1 1 [exitCarry (P++[a]) 1] [H] []).getLastD 0=
        exitCarry (P++[a]) 1+(a+1)%10 := by
    unfold window
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,List.append_nil]
    change (List.zipWith (·+·)
      (digits (P++[a]) 1++[exitCarry (P++[a]) 1])
      (([H]++(digits P.reverse ((a+1)/10)).reverse)++[(a+1)%10])).getLastD 0=_
    rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
    simp
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  change (window (P++[a]) 1 1 [exitCarry (P++[a]) 1] [H] []).getLastD 0=
    (Z++[5]).getLastD 0 at he
  rw [hlast,List.getLastD_concat] at he
  have hdiv : exitCarry (P++[a]) 1=(a+exitCarry P 1)/10 := by
    simp only [exit_append,exitCarry]
  have qa : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  rcases hl with hl0|hl1 <;> rcases qa with qa|qa
  all_goals rw [qa] at da
  all_goals omega

/-- The mixed input residual ends in two or six, with the forward carry
of the actual preceding prefix correlated with that choice. Its reverse
exit remains one, so that prefix is nonempty. The aligned image and the
complete residual window remain exact hypotheses. -/
theorem residual_terminal_sources (X Y Z : List Nat)
    (bX : ∀ x ∈ X, x≤18) (bY : ∀ x ∈ Y, x≤18)
    (hXr : exitCarry X.reverse 0=1) (hXl : exitCarry X 0=0)
    (hY : Y=aligned X 0 0)
    (hw : window Y 1 1 [exitCarry Y 1]
      [8+exitCarry Y.reverse 1] []=Z++[5]) :
    ∃ P a, (∀ x ∈ P, x≤18) ∧ (∀ x ∈ aligned P 0 0, x≤18) ∧ P≠[] ∧
      X=P++[a] ∧ Y=aligned P 0 0++[2*a+exitCarry P 0] ∧
      exitCarry P.reverse 0=1 ∧
      ((a=2 ∧ exitCarry P 0=0 ∧ exitCarry Y 1=0) ∨
       (a=6 ∧ exitCarry P 0=1 ∧ exitCarry Y 1=1)) := by
  have hXne : X≠[] := by
    intro h
    simp [h,exitCarry] at hXr
  obtain ⟨P,a,hXlast⟩ : ∃ P a, X=P++[a] := by
    cases hr : X.reverse with
    | nil =>
      have hn : X=[] := by
        have ht := congrArg (fun L : List Nat => L.reverse) hr
        simpa only [List.reverse_reverse,List.reverse_nil] using ht
      exact False.elim (hXne hn)
    | cons a P =>
      refine ⟨P.reverse,a,?_⟩
      have ht := congrArg (fun L : List Nat => L.reverse) hr
      simpa only [List.reverse_reverse,List.reverse_cons] using ht
  have ha : a≤18 := bX a (by rw [hXlast]; simp)
  have bP : ∀ x ∈ P, x≤18 := fun x hx =>
    bX x (by rw [hXlast]; exact List.mem_append_left [a] hx)
  have hu : exitCarry P 0≤1 := exit_bound P 0 (by decide) bP
  have hq : (a+exitCarry P 0)/10=0 := by
    have ht := hXl
    rw [hXlast] at ht
    simpa only [exit_append,exitCarry] using ht
  have hsum : a+exitCarry P 0<10 := by omega
  have hasmall : a<10 := by omega
  have hadiv : a/10=0 := by omega
  have hz : exitCarry [a].reverse 0=0 := by
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry,Nat.add_zero,hadiv]
  have himage : aligned [a] (exitCarry P 0) 0=[2*a+exitCarry P 0] := by
    simp [aligned_cons,NeutralRunInverse.aligned,exitCarry,digits,
      Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hasmall,
      Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  let b : Nat := 2*a+exitCarry P 0
  have hYlast : Y=aligned P 0 0++[b] := by
    rw [hY,hXlast,aligned_append,hz,himage]
  have bS : ∀ x ∈ aligned P 0 0, x≤18 := fun x hx =>
    bY x (by rw [hYlast]; exact List.mem_append_left [b] hx)
  have bYlast : ∀ x ∈ aligned P 0 0++[b], x≤18 := by
    simpa only [hYlast] using bY
  have hwlast :
      window (aligned P 0 0++[b]) 1 1
        [exitCarry (aligned P 0 0++[b]) 1]
        [8+exitCarry Y.reverse 1] []=Z++[5] := by
    simpa only [hYlast] using hw
  have hlast := terminal_five_last (aligned P 0 0) Z b
    (8+exitCarry Y.reverse 1) bYlast hwlast
  have hexit : exitCarry (aligned P 0 0++[b]) 1=exitCarry Y 1 := by
    rw [hYlast]
  rw [hexit] at hlast
  have hcases :
      (a=2 ∧ exitCarry P 0=0 ∧ exitCarry Y 1=0) ∨
      (a=6 ∧ exitCarry P 0=1 ∧ exitCarry Y 1=1) := by
    dsimp [b] at hlast
    omega
  have hPhigh : exitCarry P.reverse 0=1 := by
    have ht := hXr
    rw [hXlast] at ht
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero,hadiv] using ht
  have hPne : P≠[] := by
    intro hp
    simp [hp,exitCarry] at hPhigh
  exact ⟨P,a,bP,bS,hPne,hXlast,hYlast,hPhigh,hcases⟩

/-- Both outer neutral runs disappear in the complete residual: the
source starts at a high separator and ends at a correlated two or six.
The arbitrary bounded middle, aligned image, and both original physical
ports are retained, rather than replaced by independent scalar choices. -/
theorem residual_separator_normal_form (X Y Z : List Nat)
    (bX : ∀ x ∈ X, x≤18) (bY : ∀ x ∈ Y, x≤18)
    (bZ : ∀ x ∈ Z, x≤18)
    (hXr : exitCarry X.reverse 0=1) (hXl : exitCarry X 0=0)
    (hZr : exitCarry Z.reverse 0=1) (hZl : exitCarry Z 0=0)
    (hY : Y=aligned X 0 0)
    (hw : window Y 1 1 [exitCarry Y 1]
      [8+exitCarry Y.reverse 1] []=Z++[5]) :
    ∃ a b M, X=a::(M++[b]) ∧ 10≤a ∧ a≤18 ∧
      (∀ x ∈ M, x≤18) ∧
      Y=aligned (a::M) 0 0++[2*b+exitCarry (a::M) 0] ∧
      exitCarry (a::M).reverse 0=1 ∧ exitCarry X 1=0 ∧
      exitCarry Z 1=0 ∧
      ((b=2 ∧ exitCarry (a::M) 0=0 ∧ exitCarry Y 1=0) ∨
       (b=6 ∧ exitCarry (a::M) 0=1 ∧ exitCarry Y 1=1)) := by
  obtain ⟨P,b,bP,bS,hPne,hXlast,hYlast,hPhigh,hcases⟩ :=
    residual_terminal_sources X Y Z bX bY hXr hXl hY hw
  obtain ⟨a,A,hXfirst,ha10,ha18⟩ :=
    residual_head_high X Y Z bX bY bZ hXr hZr hY hw
  cases P with
  | nil => exact False.elim (hPne rfl)
  | cons c M =>
    have heq : c=a := by
      have hh := hXlast.symm.trans hXfirst
      simp only [List.cons_append,List.cons.injEq] at hh
      exact hh.1
    subst c
    have bM : ∀ x ∈ M, x≤18 := fun x hx => bP x (by simp [hx])
    have hX1 : exitCarry X 1=0 :=
      (reverse_one_forward_inlets_eq X bX hXr).symm.trans hXl
    have hZ1 : exitCarry Z 1=0 :=
      (reverse_one_forward_inlets_eq Z bZ hZr).symm.trans hZl
    refine ⟨a,b,M,?_,ha10,ha18,bM,hYlast,hPhigh,hX1,hZ1,hcases⟩
    simpa only [List.cons_append] using hXlast

#print axioms reverse_one_forward_inlets_eq
#print axioms mixed_zero_ports_iff
#print axioms residual_head_high
#print axioms residual_terminal_sources
#print axioms residual_separator_normal_form
end N228ClosingPrefix85.C14ResidualTailConstraints
```

### Saved fresh audit output

```text
/tmp/d64b-carry-residual6-20261223/repair06/sources/P196/N228ClosingPrefix85/C14ResidualTailConstraints.lean:124:10: warning: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
'N228ClosingPrefix85.C14ResidualTailConstraints.reverse_one_forward_inlets_eq' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14ResidualTailConstraints.mixed_zero_ports_iff' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14ResidualTailConstraints.residual_head_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.C14ResidualTailConstraints.residual_terminal_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.C14ResidualTailConstraints.residual_separator_normal_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
