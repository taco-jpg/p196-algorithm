> **English reading copy.** The exact frozen original remains at [publication.md](publication.md) (SHA-256 0c2e1a34ce1404684c685d5a00cca2829525f3344bcb4de275673c6b9495ad75). This line-preserving copy translates only conversational substitutions; all proof code, logs, mathematical scope, and recorded outcomes remain unchanged.

## C14 conditional two-case reduction: Lean checked

Module: `P196.N228ClosingPrefix85.Phase48FourteenTwoSources`.

The exact 27-declaration leaf completed 1 local Lean 4.19.0 invocation with exit 0 in **32.62400368299859 seconds**. The 9 requested public axiom audits all passed, using only `propext`, `Classical.choice`, `Quot.sound`. Dependency objects reused: **118**; dependency compiler invocations: **0**. The complete graph contains 119 exact sources: 115 accepted sources, 3 separately checked local dependencies, 1 new leaf.

### Checked scope

For the **same** `Q`, `h : N228Construction.First228 Q`, independent `k : Fin 3`, and arbitrary tails `T R`, the hypotheses

```text
Q ((76*k.val+211)%228) = 9::11::T
Q ((76*k.val+202)%228) = 11::12::14::R
```

imply

```text
∃ A, bounded A ∧
  (Q ((76*k.val+200)%228) = 12::3::13::A ∨
   Q ((76*k.val+200)%228) = 12::12::4::A)
```

The leaf preserves 26 selected prior declarations, including their complete types and proof bodies, then adds the two-case consequence using the already checked `no_prefix121213` consumer. The selected support is independent of the failed later C5 halign declaration. The failed Full101 monolith remains failed; only the extracted support and its new consequence are checked here. Source17's separate six-combination fourth-cell statement remains unchanged.

The result is a necessary conditional restriction. Realizability of either remaining case, a whole C14 contradiction, remote canonical artifact acceptance, and P196 resolution are **not established**.

### Exact evidence

| Record | Immutable identity |
|---|---|
| Complete source | `c0c4250bfde945021019455fe7bc2c645d2bf26f` / SHA256 `b0b2e278ce324a1c9de6aa60ecdab7bbb6a639671f253ec626bcf888851e9f13` / 39374 B |
| Complete raw compiler log | `0929c3c720302dc7fcef58bd0b5f7b3cdd162692` / SHA256 `99ade71e5a1d361f82c4969bb1f99680d6401b68332f0210fde0323c134b8368` / 1151 B |
| Actual aggregate result | `a52bc8deadf0c593d6dfce0fe6847e6b9536a960` / SHA256 `220775d0f718abc706cb36cd3020e76f0cb97c8aef8884959573f916ea451c4f` / 180788 B |
| All 124 saved records + post-run source identities | `db30699bd1f2c6f6f6fb773b779c9891de274b60` / SHA256 `719b31a71d40bf4c39fc5f3e34b28c6805399b4990727d85b02d0cd1073d6872` / 467368 B |
| Actual outcome | `fbddb322b43ac5dd8fe2ab5ffad66fd50f665676` / SHA256 `e00955b27234638b1203087ebb90dab789b4f1d1066e687afbc1e3ec37e0107d` / 7026 B |
| Saved actual-record comparison: 620 PASS, 0 failures | `d239242783d50c1a22b3341beefb05172f89f139` / SHA256 `3e2c6d137325a8bde6c8662c0dfc6c750de4adb2def650e31173f55c46acfe29` / 63801 B |
| Independent SOURCE/API peer: 593 PASS | `cfb6c44b35ad767a531eaaaf9073df24ef194cba` / SHA256 `b432397994585cd14b1c7a7f339c545827bdf7adc8f918df4eeccf347e5eda93` / 6066 B |
| Independent runtime release: 513 PASS | `cbf26be6ec2aa19b781f4485951661c46e516fff` / SHA256 `ed7ae8a1239b76796ebbb86696c7101b486a34f4576a71dc53c633771348f325` / 4923 B |

The emitted object is 5565304 B, SHA256 `3bb0e429612024e03e27a71d98010e668f73f4dbf5fa772408b4b686f6bcdeae`. Limits remained 8 GiB address space, 1200 CPU seconds, 1200 wall seconds, 1 thread. Target attempts: 1. Prior compiler failures, original evidence operations, remote refs, and main were unchanged.

Prior checked exclusion: https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8105783885

### Complete exact source

```lean
import P196.N228ClosingPrefix85.Phase48TwelveTwelveThirteenExclusion

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem eleven_twelve_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem eleven_twelve_predecessor_tail
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y z : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::A) (x::y::z::B)) :
    ∃ c C, A=c::C := by
  have hn := accepted_length f (a::b::A) (x::y::z::B) hg h
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons c C => exact ⟨c,C,rfl⟩

private theorem eleven_twelve_phase48_third_lower
    (a b v w : Nat) (A B : List Nat)
    (h48 : Accept closing48 (a::b::v::A) (5::6::w::B))
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12))) :
    2≤w := by
  have hv : v≤18 := h48.1 v (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry A.reverse 1)/10=0 ∨
      (v+exitCarry A.reverse 1)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 w A B rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega
  · rcases hb with rfl|rfl
    all_goals rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega

private theorem eleven_twelve_phase49_third
    (w c : Nat) (B C : List Nat)
    (h49 : Accept closing49 (5::6::w::B) (11::12::c::C))
    (hB : exitCarry (w::B).reverse 0=0) :
    c=2*w+exitCarry B.reverse 0 := by
  have hq : (w+exitCarry B.reverse 0)/10=0 := by
    simpa only [high_cons] using hB
  have hp := eleven_twelve_prefix_three closing49 5 6 w 11 12 c B C rfl h49
  have hd := congrArg (List.drop 2) hp
  have he : w%10+(w+exitCarry B.reverse 0)%10=c := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,hq] using hd
  have hsmall : w+exitCarry B.reverse 0<10 := by omega
  have hw : w<10 := by omega
  rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hsmall] at he
  omega

private theorem eleven_twelve_phase50_third
    (c g : Nat) (C D : List Nat)
    (h50 : Accept closing50 (11::12::c::C) (3::5::g::D)) :
    (c+1)%10+2+(c+exitCarry C.reverse 1)/10=g := by
  have hc : c≤18 := h50.1 c (by simp)
  have bC : bounded C := fun x hx => h50.1 x (by simp [hx])
  have hk : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry C.reverse 1)/10=0 ∨
      (c+exitCarry C.reverse 1)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing50 11 12 c 3 5 g C D rfl h50
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing50,digits,exitCarry,hq,Nat.add_assoc] using hd

private theorem eleven_twelve_phase51_third
    (g u : Nat) (D E : List Nat)
    (h51 : Accept closing51 (3::5::g::D) (6::10::u::E))
    (hD : exitCarry (g::D).reverse 0=0) :
    g%10+(g+exitCarry D.reverse 0)%10=u := by
  have hq : (g+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  have hp := eleven_twelve_prefix_three closing51 3 5 g 6 10 u D E rfl h51
  have hd := congrArg (List.drop 2) hp
  simpa [prefixFrame,closing51,digits,exitCarry,hq] using hd

private theorem eleven_twelve_phase52_third
    (u z : Nat) (E F : List Nat)
    (h52 : Accept closing52 (6::10::u::E) (9::7::z::F)) :
    (u+1)%10+(u+exitCarry E.reverse 0)/10=z := by
  have hu : u≤18 := h52.1 u (by simp)
  have bE : bounded E := fun x hx => h52.1 x (by simp [hx])
  have hk : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have hq : (u+exitCarry E.reverse 0)/10=0 ∨
      (u+exitCarry E.reverse 0)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing52 6 10 u 9 7 z E F rfl h52
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing52,digits,exitCarry,hq] using hd

private theorem eleven_twelve_scalar50_pieces
    (c g k : Nat) (hcmin : 4≤c) (hc : c≤18) (hk : k≤1)
    (h50 : (c+1)%10+2+(c+k)/10=g) :
    (c≤8 ∧ g=c+3) ∨ (c=9 ∧ g=2+k) ∨ (10≤c ∧ c=g+6) := by
  by_cases hlo : c≤8
  · have ha : c+1<10 := by
      clear h50
      omega
    have hb : c+k<10 := by
      clear h50
      omega
    rw [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt hb] at h50
    exact Or.inl ⟨hlo, by omega⟩
  · by_cases hmid : c=9
    · subst c
      have hq : (9+k)/10=k := by
        have hbits : k=0 ∨ k=1 := by omega
        rcases hbits with rfl | rfl <;> decide
      exact Or.inr (Or.inl ⟨rfl, by simpa [hq] using h50.symm⟩)
    · have hhi : 10≤c := by
        clear h50
        omega
      have ha : (c+1)/10=1 := by
        clear h50
        omega
      have hb : (c+k)/10=1 := by
        clear h50
        omega
      have hr := Nat.mod_add_div (c+1) 10
      rw [ha] at hr
      rw [hb] at h50
      exact Or.inr (Or.inr ⟨hhi, by omega⟩)

private theorem eleven_twelve_scalar51_linear
    (g u l : Nat) (hG : (g+l)/10=0)
    (h51 : g%10+(g+l)%10=u) :
    g+(g+l)=u := by
  have hrem : (g+l)%10=g+l := by
    simpa [hG] using Nat.mod_add_div (g+l) 10
  have hgl : g+l<10 := by
    simpa [hrem] using (Nat.mod_lt (g+l) (by decide : 0<10))
  have hg : g<10 := by
    clear hG hrem h51
    omega
  simpa only [Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hgl] using h51

private theorem eleven_twelve_scalar52_values
    (u z m : Nat) (hu : u≤18) (hm : m≤1)
    (h52 : (u+1)%10+(u+m)/10=z)
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8) :
    (u=2 ∧ z=3) ∨ (u=3 ∧ z=4) ∨
    (u=6 ∧ z=7) ∨ (u=7 ∧ z=8) ∨
    (u=11 ∧ z=3) ∨ (u=12 ∧ z=4) ∨
    (u=15 ∧ z=7) ∨ (u=16 ∧ z=8) := by
  by_cases hlo : u≤8
  · have ha : u+1<10 := by
      clear h52 hz
      omega
    have hb : u+m<10 := by
      clear h52 hz
      omega
    rw [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt hb] at h52
    simp only [Nat.add_zero] at h52
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
  · by_cases hmid : u=9
    · subst u
      have hq : (9+m)/10≤1 := by
        clear h52 hz
        omega
      simp only [show (9+1)%10=0 by decide, Nat.zero_add] at h52
      omega
    · have hhi : 10≤u := by
        clear h52 hz
        omega
      have ha : (u+1)/10=1 := by
        clear h52 hz
        omega
      have hb : (u+m)/10=1 := by
        clear h52 hz
        omega
      have hr := Nat.mod_add_div (u+1) 10
      rw [ha] at hr
      rw [hb] at h52
      have hlin : u=z+8 := by
        clear hz
        omega
      clear h52 hr ha hb
      rcases hz with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))))

private theorem eleven_twelve_third_scalar
    (c g u z k l m : Nat)
    (hcmin : 4≤c) (hc : c≤18) (hu : u≤18)
    (hk : k≤1) (hl : l≤1) (hm : m≤1)
    (hG : (g+l)/10=0)
    (h50 : (c+1)%10+2+(c+k)/10=g)
    (h51 : g%10+(g+l)%10=u)
    (h52 : (u+1)%10+(u+m)/10=z)
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8) :
    (c=4 ∧ g=7 ∧ u=15 ∧ z=7 ∧ l=1) ∨
    (c=5 ∧ g=8 ∧ u=16 ∧ z=8 ∧ l=0) ∨
    (c=9 ∧ k=1 ∧ g=3 ∧
      ((u=6 ∧ z=7 ∧ l=0) ∨ (u=7 ∧ z=8 ∧ l=1))) ∨
    (c=11 ∧ g=5 ∧ u=11 ∧ z=3 ∧ l=1) ∨
    (c=12 ∧ g=6 ∧ u=12 ∧ z=4 ∧ l=0) ∨
    (c=13 ∧ g=7 ∧ u=15 ∧ z=7 ∧ l=1) ∨
    (c=14 ∧ g=8 ∧ u=16 ∧ z=8 ∧ l=0) := by
  have hc_cases := eleven_twelve_scalar50_pieces c g k hcmin hc hk h50
  have hlin := eleven_twelve_scalar51_linear g u l hG h51
  have hu_cases := eleven_twelve_scalar52_values u z m hu hm h52 hz
  clear hG h50 h51 h52 hz hc hu hm
  have hgmin : 2≤g := by
    clear hu_cases hlin hl
    rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
  rcases hu_cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · omega
  · omega
  · have hp : g=3 ∧ l=0 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc9 : c=9 ∧ k=1 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc9 with ⟨rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inl
      ⟨rfl,rfl,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩))
  · have hp : g=3 ∧ l=1 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc9 : c=9 ∧ k=1 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc9 with ⟨rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inl
      ⟨rfl,rfl,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩))
  · have hp : g=5 ∧ l=1 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc11 : c=11 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc11 with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)))
  · have hp : g=6 ∧ l=0 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc12 : c=12 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc12 with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩))))
  · have hp : g=7 ∧ l=1 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc47 : c=4 ∨ c=13 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc47 with rfl | rfl
    · exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)))))
  · have hp : g=8 ∧ l=0 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc58 : c=5 ∨ c=14 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc58 with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
    · right; right; right; right; right; right
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem phases48_to52_prefix1112_third_cases
    (a b v w c g u z : Nat) (A B C D E F : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8)
    (h48 : Accept closing48 (a::b::v::A) (5::6::w::B))
    (h49 : Accept closing49 (5::6::w::B) (11::12::c::C))
    (h50 : Accept closing50 (11::12::c::C) (3::5::g::D))
    (h51 : Accept closing51 (3::5::g::D) (6::10::u::E))
    (h52 : Accept closing52 (6::10::u::E) (9::7::z::F))
    (hB : exitCarry (w::B).reverse 0=0)
    (hD : exitCarry (g::D).reverse 0=0) :
    2≤w ∧ c=2*w+exitCarry B.reverse 0 ∧ 4≤c ∧
    ((c=4 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
     (c=5 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0) ∨
     (c=9 ∧ exitCarry C.reverse 1=1 ∧ g=3 ∧
       ((u=6 ∧ z=7 ∧ exitCarry D.reverse 0=0) ∨
        (u=7 ∧ z=8 ∧ exitCarry D.reverse 0=1))) ∨
     (c=11 ∧ g=5 ∧ u=11 ∧ z=3 ∧ exitCarry D.reverse 0=1) ∨
     (c=12 ∧ g=6 ∧ u=12 ∧ z=4 ∧ exitCarry D.reverse 0=0) ∨
     (c=13 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
     (c=14 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0)) := by
  have hw := eleven_twelve_phase48_third_lower a b v w A B h48 hab
  have hcw := eleven_twelve_phase49_third w c B C h49 hB
  have hcmin : 4≤c := by omega
  have hc : c≤18 := h50.1 c (by simp)
  have hu : u≤18 := h52.1 u (by simp)
  have bC : bounded C := fun x hx => h50.1 x (by simp [hx])
  have bD : bounded D := fun x hx => h51.1 x (by simp [hx])
  have bE : bounded E := fun x hx => h52.1 x (by simp [hx])
  have hk : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hl : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have hm : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have hG : (g+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  exact ⟨hw,hcw,hcmin,eleven_twelve_third_scalar c g u z
    (exitCarry C.reverse 1) (exitCarry D.reverse 0) (exitCarry E.reverse 0)
    hcmin hc hu hk hl hm hG
    (eleven_twelve_phase50_third c g C D h50)
    (eleven_twelve_phase51_third g u D E h51 hD)
    (eleven_twelve_phase52_third u z E F h52) hz⟩

theorem first228_phase59_prefix911_prefix1112_third_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T H : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::H) :
    ∃ a b v w c g u z A B C D E F,
      bounded A ∧ bounded B ∧ bounded C ∧
      bounded D ∧ bounded E ∧ bounded F ∧
      Q ((76*k.val+200)%228)=a::b::v::A ∧
      Q ((76*k.val+201)%228)=5::6::w::B ∧
      Q ((76*k.val+202)%228)=11::12::c::C ∧
      Q ((76*k.val+203)%228)=3::5::g::D ∧
      Q ((76*k.val+204)%228)=6::10::u::E ∧
      Q ((76*k.val+205)%228)=9::7::z::F ∧ H=c::C ∧
      ((a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12))) ∧
      exitCarry (w::B).reverse 0=0 ∧
      exitCarry (g::D).reverse 0=0 ∧ exitCarry F 0=0 ∧
      (((z=3 ∨ z=4) ∧ exitCarry F.reverse 0=0) ∨
       ((z=7 ∨ z=8) ∧ exitCarry F.reverse 0=1)) ∧
      Accept closing48 (a::b::v::A) (5::6::w::B) ∧
      Accept closing49 (5::6::w::B) (11::12::c::C) ∧
      Accept closing50 (11::12::c::C) (3::5::g::D) ∧
      Accept closing51 (3::5::g::D) (6::10::u::E) ∧
      Accept closing52 (6::10::u::E) (9::7::z::F) ∧
      2≤w ∧ c=2*w+exitCarry B.reverse 0 ∧ 4≤c ∧
      ((c=4 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
       (c=5 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0) ∨
       (c=9 ∧ exitCarry C.reverse 1=1 ∧ g=3 ∧
         ((u=6 ∧ z=7 ∧ exitCarry D.reverse 0=0) ∨
          (u=7 ∧ z=8 ∧ exitCarry D.reverse 0=1))) ∨
       (c=11 ∧ g=5 ∧ u=11 ∧ z=3 ∧ exitCarry D.reverse 0=1) ∨
       (c=12 ∧ g=6 ∧ u=12 ∧ z=4 ∧ exitCarry D.reverse 0=0) ∨
       (c=13 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
       (c=14 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0)) := by
  obtain ⟨u55,v54,z,J,F,bJ,bF,h55,h54,h53,h53cases,h53rest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  have hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8 := by omega
  have hFcarry :
      ((z=3 ∨ z=4) ∧ exitCarry F.reverse 0=0) ∨
      ((z=7 ∨ z=8) ∧ exitCarry F.reverse 0=1) := by omega
  obtain ⟨E0,D0,H0,a0,b0,bE0,bD0,bH0,hword,hfuture⟩ :=
    first228_phase53_prefix97_phase50_sources Q h k (z::F) h53
  have hab0 : a0=11 ∧ b0=12 := by
    have hw := hword.symm.trans h50word
    simp only [List.cons.injEq] at hw
    exact ⟨hw.1,hw.2.1⟩
  rcases hfuture with ⟨h52word,h51word,hDcarry,ha0,hb0⟩|
      ⟨h52word,h51word,hcarry,ha0,hb0⟩|⟨h52word,h51word,hcarry,hpair⟩
  · obtain ⟨a,b,c49,d49,A0,B0,bA0,bB0,h48word,h49word,e48,e49,hpast⟩ :=
      first228_phase50_remaining_earlier_sources Q h k H 11 12 h50word
        (Or.inl ⟨rfl,rfl⟩)
    rcases hpast with ⟨hx,hy,rfl,rfl,hBcarry,hab⟩|hother|hother
    · let s : Nat := (76*k.val+202)%228
      have hk : k.val<3 := k.isLt
      have hs : s<228 := Nat.mod_lt _ (by decide)
      have hs1 : s+1<228 := by dsimp [s]; omega
      have hs2 : s+2<228 := by dsimp [s]; omega
      have hs3 : s+3<228 := by dsimp [s]; omega
      have hm0 : s%76=50 := by dsimp [s]; omega
      have hm1 : (s+1)%76=51 := by dsimp [s]; omega
      have hm2 : (s+2)%76=52 := by dsimp [s]; omega
      have hr1 : (76*k.val+203)%228=s+1 := by dsimp [s]; omega
      have hr2 : (76*k.val+204)%228=s+2 := by dsimp [s]; omega
      have hr3 : (76*k.val+205)%228=s+3 := by dsimp [s]; omega
      have hn1 : s+1+1=s+2 := by omega
      have hn2 : s+2+1=s+3 := by omega
      have hl := (literal_first228_iff_original Q).mpr h
      have he50 : Accept closing50 (Q s) (Q (s+1)) := by
        simpa only [hm0,table50,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
          using hl s hs
      have he51 : Accept closing51 (Q (s+1)) (Q (s+2)) := by
        simpa only [hm1,table51,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
          using hl (s+1) hs1
      have he52 : Accept closing52 (Q (s+2)) (Q (s+3)) := by
        simpa only [hm2,table52,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
          using hl (s+2) hs2
      have ht50 : Q s=11::12::H := by simpa only [s] using h50word
      have ht51 : Q (s+1)=3::5::D0 := by simpa only [hr1] using h51word
      have ht52 : Q (s+2)=6::10::E0 := by simpa only [hr2] using h52word
      have ht53 : Q (s+3)=9::7::z::F := by simpa only [hr3] using h53
      have e50 : Accept closing50 (11::12::H) (3::5::D0) := by
        simpa only [ht50,ht51] using he50
      have e51 : Accept closing51 (3::5::D0) (6::10::E0) := by
        simpa only [ht51,ht52] using he51
      have e52 : Accept closing52 (6::10::E0) (9::7::z::F) := by
        simpa only [ht52,ht53] using he52
      obtain ⟨u,E,rfl⟩ := eleven_twelve_predecessor_tail
        closing52 6 10 9 7 z E0 F (by decide) e52
      obtain ⟨g,D,rfl⟩ := eleven_twelve_predecessor_tail
        closing51 3 5 6 10 u D0 E (by decide) e51
      obtain ⟨c,C,rfl⟩ := eleven_twelve_predecessor_tail
        closing50 11 12 3 5 g H D (by decide) e50
      obtain ⟨w,B,rfl⟩ := eleven_twelve_predecessor_tail
        closing49 5 6 11 12 c B0 C (by decide) e49
      obtain ⟨v,A,rfl⟩ := eleven_twelve_predecessor_tail
        closing48 a b 5 6 w A0 B (by decide) e48
      have bA : bounded A := fun x hx => e48.1 x (by simp [hx])
      have bB : bounded B := fun x hx => e49.1 x (by simp [hx])
      have bC : bounded C := fun x hx => e50.1 x (by simp [hx])
      have bD : bounded D := fun x hx => e51.1 x (by simp [hx])
      have bE : bounded E := fun x hx => e52.1 x (by simp [hx])
      have hcases := phases48_to52_prefix1112_third_cases
        a b v w c g u z A B C D E F hab hz e48 e49 e50 e51 e52
        hBcarry hDcarry
      exact ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
        h48word,h49word,h50word,h51word,h52word,h53,rfl,hab,
        hBcarry,hDcarry,h53rest.1,hFcarry,e48,e49,e50,e51,e52,
        hcases.1,hcases.2.1,hcases.2.2.1,hcases.2.2.2⟩
    · omega
    · omega
  · omega
  · omega

private theorem fourteen_phase46_115_third_scalar
    (a b c k z : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+k)/10)/10)/10=11)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=5)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=z) :
    z≤11 := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have hm : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  have db := Nat.mod_add_div (b+(a+1)/10) 10
  have hbpair : b=1 ∨ b=10 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hm with hm|hm
    all_goals rw [hl] at da
    all_goals rw [he] at ea
    all_goals rw [hm] at db
    all_goals omega
  rcases hbpair with rfl|rfl
  · have hm0 : (1+(a+1)/10)/10=0 := by omega
    have hbsmall : 1+(c+k)/10<10 := by omega
    rw [hm0,Nat.add_zero,Nat.mod_eq_of_lt hbsmall] at h2
    have hmC : c%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have hm1 : (10+(a+1)/10)/10=1 := by omega
    have hbmod : (10+(c+k)/10)%10=(c+k)/10 := by omega
    rw [hm1,hbmod] at h2
    have hmC : (c+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem fourteen_phase46_prefix115_third_upper
    (A T : List Nat) (z : Nat)
    (h46 : Accept closing46 A (11::5::z::T)) : z≤11 := by
  have hn := accepted_length closing46 A (11::5::z::T) (by decide) h46
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have bF : bounded F := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing46 a b c 11 5 z F T rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[11,5,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,he,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact fourteen_phase46_115_third_scalar a b c (exitCarry F.reverse 0) z
    ha hb hc hk hp1.1 hp1.2.1 hp1.2.2.1

private theorem fourteen_phase47_312_source_scalar
    (a b c k v : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hhi : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=3)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=12)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=v)
    (hv : v=4 ∨ v=13) : a=11 ∧ b=5 ∧ 12≤c := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hhi] at ea
  have ha11 : a=11 ∧ (b+(c+k)/10)/10=0 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at da
    all_goals omega
  obtain ⟨rfl,hr0⟩ := ha11
  have hbsmall : b+(c+k)/10<10 := by omega
  have hbform : (b+1)%10+b+(c+k)/10=12 := by
    simpa [Nat.mod_eq_of_lt hbsmall,Nat.add_assoc] using h1
  have db := Nat.mod_add_div (b+1) 10
  have bl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb5 : b=5 ∧ (c+k)/10=1 := by
    rcases bl with bl|bl
    all_goals rw [bl] at db
    all_goals omega
  obtain ⟨rfl,hq1⟩ := hb5
  have hcform : c%10+(c+k)%10=v := by simpa using h2
  have dc := Nat.mod_add_div c 10
  have ec := Nat.mod_add_div (c+k) 10
  rw [hq1] at ec
  have cq : c/10=0 ∨ c/10=1 := by omega
  refine ⟨rfl,rfl,?_⟩
  rcases cq with cq|cq
  all_goals rw [cq] at dc
  all_goals rcases hv with hv|hv
  all_goals omega

theorem phases46_47_no_prefix312_four_or_thirteen
    (A B T : List Nat) (v : Nat)
    (h46 : Accept closing46 A B)
    (h47 : Accept closing47 B (3::12::v::T))
    (hv : v=4 ∨ v=13) : False := by
  have hn := accepted_length closing47 B (3::12::v::T) (by decide) h47
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, B=a::b::c::F := by
    cases B with
    | nil => simp at hn
    | cons a B =>
      cases B with
      | nil => simp at hn
      | cons b B =>
        cases B with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have hc : c≤18 := h47.1 c (by simp)
  have bF : bounded F := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hh : exitCarry (a::b::c::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => h47.1 x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::F).reverse 0=1 := by
    have hg := h47.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hhigh : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := eleven_twelve_prefix_three closing47 a b c 3 12 v F T rfl h47
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[3,12,v] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨rfl,rfl,hc12⟩ := fourteen_phase47_312_source_scalar
    a b c (exitCarry F.reverse 0) v ha hb hc hk hhigh
    hp1.1 hp1.2.1 hp1.2.2.1 hv
  have hc11 := fourteen_phase46_prefix115_third_upper A F c h46
  omega

theorem first228_phase48_no_prefix312_four_or_thirteen
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (v : Nat)
    (h48 : Q ((76*k.val+200)%228)=3::12::v::T)
    (hv : v=4 ∨ v=13) : False := by
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=3::12::v::T := by simpa only [hr2] using h48
  have he47' : Accept closing47 (Q (s+1)) (3::12::v::T) := by
    simpa only [ht] using he47
  exact phases46_47_no_prefix312_four_or_thirteen
    (Q s) (Q (s+1)) T v he46 he47' hv

private theorem eleven_twelve_phase48_third_seven_data
    (a b v : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::7::B)) :
    v=4 ∨ v=13 := by
  have hv : v≤18 := h48.1 v (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry A.reverse 1)/10=0 ∨
      (v+exitCarry A.reverse 1)/10=1 := by omega
  have hl : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  have hr : v/10=0 ∨ v/10=1 := by omega
  have hdec := Nat.mod_add_div (v+1) 10
  have hdec0 := Nat.mod_add_div v 10
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 7 A B rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

theorem first228_phase59_prefix911_prefix111214_phase48_head12
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::14::R) :
    ∃ b v A, bounded A ∧
      Q ((76*k.val+200)%228)=12::b::v::A ∧
      (b=3 ∨ b=12) ∧ (v=4 ∨ v=13) := by
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48word,h49word,h50word,h51word,h52word,h53word,hR,hab,
      hBcarry,hDcarry,hFlow,hFcase,e48,e49,e50,e51,e52,
      hwmin,hcw,hcmin,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (14::R) h59 h50
  have hc14 : c=14 := by
    simp only [List.cons.injEq] at hR
    exact hR.1.symm
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have h7 : w=7 := by omega
  obtain rfl := h7
  have hv := eleven_twelve_phase48_third_seven_data a b v A B hab e48
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · exact False.elim
      (first228_phase48_no_prefix312_four_or_thirteen Q h k A v h48word hv)
  · exact ⟨b,v,A,bA,h48word,hb,hv⟩

private theorem fourteen_phase46_1511_third_scalar
    (a b c k z : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+k)/10)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=11)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=z) :
    2≤z := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have hm : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  have db := Nat.mod_add_div (b+(a+1)/10) 10
  have hbpair : b=3 ∨ b=12 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hm with hm|hm
    all_goals rw [hl] at da
    all_goals rw [he] at ea
    all_goals rw [hm] at db
    all_goals omega
  rcases hbpair with rfl|rfl
  · have hm0 : (3+(a+1)/10)/10=0 := by omega
    have hbsmall : 3+(c+k)/10<10 := by omega
    rw [hm0,Nat.add_zero,Nat.mod_eq_of_lt hbsmall] at h2
    omega
  · have hm1 : (12+(a+1)/10)/10=1 := by omega
    have hbmod : (12+(c+k)/10)%10=2+(c+k)/10 := by omega
    rw [hm1,hbmod] at h2
    omega

private theorem fourteen_phase46_prefix1511_third_lower
    (A T : List Nat) (z : Nat)
    (h46 : Accept closing46 A (15::11::z::T)) : 2≤z := by
  have hn := accepted_length closing46 A (15::11::z::T) (by decide) h46
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have bF : bounded F := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing46 a b c 15 11 z F T rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[15,11,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,he,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact fourteen_phase46_1511_third_scalar a b c (exitCarry F.reverse 0) z
    ha hb hc hk hp1.1 hp1.2.1 hp1.2.2.1

private theorem fourteen_phase47_1234_source_scalar
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hhi : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=12)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=3)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=4) :
    a=15 ∧ b=11 ∧ c=1 := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hhi] at ea
  have ha15 : a=15 ∧ (b+(c+k)/10)/10=1 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at da
    all_goals omega
  obtain ⟨rfl,hr1⟩ := ha15
  have hbform : (b+1)%10+(b+(c+k)/10)%10=3 := by simpa using h1
  have db := Nat.mod_add_div (b+1) 10
  have eb := Nat.mod_add_div (b+(c+k)/10) 10
  rw [hr1] at eb
  have bl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb11 : b=11 ∧ (c+k)/10=0 := by
    rcases bl with bl|bl
    all_goals rw [bl] at db
    all_goals omega
  obtain ⟨rfl,hq0⟩ := hb11
  have hcsmall : c+k<10 := by omega
  have hcform : (c+1)%10+c+k=4 := by
    simpa [Nat.mod_eq_of_lt hcsmall,Nat.add_assoc] using h2
  have dc := Nat.mod_add_div (c+1) 10
  have cq : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  refine ⟨rfl,rfl,?_⟩
  rcases cq with cq|cq
  all_goals rw [cq] at dc
  all_goals omega

theorem phases46_47_no_prefix1234
    (A B T : List Nat)
    (h46 : Accept closing46 A B)
    (h47 : Accept closing47 B (12::3::4::T)) : False := by
  have hn := accepted_length closing47 B (12::3::4::T) (by decide) h47
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, B=a::b::c::F := by
    cases B with
    | nil => simp at hn
    | cons a B =>
      cases B with
      | nil => simp at hn
      | cons b B =>
        cases B with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have hc : c≤18 := h47.1 c (by simp)
  have bF : bounded F := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hh : exitCarry (a::b::c::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => h47.1 x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::F).reverse 0=1 := by
    have hg := h47.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hhigh : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := eleven_twelve_prefix_three closing47 a b c 12 3 4 F T rfl h47
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[12,3,4] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨rfl,rfl,rfl⟩ := fourteen_phase47_1234_source_scalar
    a b c (exitCarry F.reverse 0) ha hb hc hk hhigh
    hp1.1 hp1.2.1 hp1.2.2.1
  have bad := fourteen_phase46_prefix1511_third_lower A F 1 h46
  omega

theorem first228_phase48_no_prefix1234
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h48 : Q ((76*k.val+200)%228)=12::3::4::T) : False := by
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=12::3::4::T := by simpa only [hr2] using h48
  have he47' : Accept closing47 (Q (s+1)) (12::3::4::T) := by
    simpa only [ht] using he47
  exact phases46_47_no_prefix1234 (Q s) (Q (s+1)) T he46 he47'

theorem first228_phase59_prefix911_prefix111214_phase48_three_triples
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::14::R) :
    ∃ b v A, bounded A ∧
      Q ((76*k.val+200)%228)=12::b::v::A ∧
      ((b=3 ∧ v=13) ∨ (b=12 ∧ (v=4 ∨ v=13))) := by
  obtain ⟨b,v,A,bA,hword,hb,hv⟩ :=
    first228_phase59_prefix911_prefix111214_phase48_head12 Q h k T R h59 h50
  rcases hb with rfl|rfl
  · rcases hv with rfl|rfl
    · exact False.elim (first228_phase48_no_prefix1234 Q h k A hword)
    · exact ⟨3,13,A,bA,hword,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨12,v,A,bA,hword,Or.inr ⟨rfl,hv⟩⟩

theorem first228_phase59_prefix911_prefix111214_phase48_two_triples
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::14::R) :
    ∃ A, bounded A ∧
      (Q ((76*k.val+200)%228)=12::3::13::A ∨
       Q ((76*k.val+200)%228)=12::12::4::A) := by
  obtain ⟨b,v,A,bA,hword,hcases⟩ :=
    first228_phase59_prefix911_prefix111214_phase48_three_triples Q h k T R h59 h50
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,hv⟩
  · exact ⟨A,bA,Or.inl hword⟩
  · rcases hv with rfl|rfl
    · exact ⟨A,bA,Or.inr hword⟩
    · exact False.elim
        (first228_phase59_prefix911_prefix111214_no_prefix121213
          Q h k T R A h59 h50 hword)

#print axioms phases48_to52_prefix1112_third_cases
#print axioms first228_phase59_prefix911_prefix1112_third_cases
#print axioms phases46_47_no_prefix312_four_or_thirteen
#print axioms first228_phase48_no_prefix312_four_or_thirteen
#print axioms first228_phase59_prefix911_prefix111214_phase48_head12
#print axioms phases46_47_no_prefix1234
#print axioms first228_phase48_no_prefix1234
#print axioms first228_phase59_prefix911_prefix111214_phase48_three_triples
#print axioms first228_phase59_prefix911_prefix111214_phase48_two_triples

end N228ClosingPrefix85
```

### Complete exact compiler log

```text
'N228ClosingPrefix85.phases48_to52_prefix1112_third_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase59_prefix911_prefix1112_third_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.phases46_47_no_prefix312_four_or_thirteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.first228_phase48_no_prefix312_four_or_thirteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.first228_phase59_prefix911_prefix111214_phase48_head12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.phases46_47_no_prefix1234' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase48_no_prefix1234' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase59_prefix911_prefix111214_phase48_three_triples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.first228_phase59_prefix911_prefix111214_phase48_two_triples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
