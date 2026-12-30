## CI5: phase21 split and phase17 branch elimination checked by Lean 4.19.0

P196 and unrestricted First228 remain unresolved. This entry records two new original-Q endpoints and the exact audit-wrapper failure; it does not assert a 228-edge cycle or a global exclusion.

The single original run [52051773869](https://github.com/taco-jpg/p196-algorithm/actions/runs/52051773869), candidate `4cedb9642a78e8db74b33ae68ae3687d2f714aaf`, restored all 87 exact cached objects without rebuilding dependencies. All three attempted source files returned Lean code 0:

| Module | Seconds | Clean axiom audits | Original-Q endpoints |
|---|---:|---:|---:|
| Phase43Prefix668Phase21Scalars | 67.238073740 | 6 | 0 |
| Phase43Prefix668Phase21Sources | 16.304344850 | 4 | 1 |
| Phase43Prefix668Phase17Sources | 48.625398753 | 6 | 1 |

Allowed axioms remain only `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`, custom axiom, or native decision procedure. The original CI wrapper stopped at Phase17 solely because its two private printed declaration names included Lean's exact `_private.<module>.0.` prefix. The six recorded Phase17 audits are clean. The original failure record is retained, and a supplement maps only those two exact private names. No compiler was rerun to obtain this conclusion. Phase15 and Phase14 were never invoked.

The Phase17 endpoint retains the same original Q and complete actual edges. For the phase43 prefix 6,6,8, it eliminates the prior head19=11 branch: the actual phase19/20/21/22 heads become 13/7/7/15; phase18 has head9, and phase17 has head4 or9 with the recorded actual reverse-carry constraints. All source statements and proofs are included below.

### Durable evidence

- [Outcome and exact audit supplement](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/1772f334b515a04266fe4de44ff5f6a7aca505ea) — SHA256 `67fa100420bd87dfe984a854b4097cb03ca75aa2bfd967dd21dca4fccd05a97b`, 15608 bytes.
- [Complete recovery manifest](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/ba9da95df796f201f47573ab8d94951db59faafc) — includes complete original compiler logs, complete result, and exact part identities for the original ZIP, envelope, records and retained objects.
- [Complete 106 noncontrol records](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/cd9618d5e1a807c1f3ed5ba0f823e6a59ca3d9fb).
- [Evidence-only recovery run 52054430277](https://github.com/taco-jpg/p196-algorithm/actions/runs/52054430277) succeeded with zero compiler invocations and zero proof-source evaluations.

Both Phase21 object bodies are durably preserved. The original collector omitted the Phase17 object body because the wrapper audit flag was false, although its raw result records a successful 3,923,552-byte object with SHA256 `30aa20c882fcb3e44f894613c045c70861fd65ea99039651c1cb3724f5e22c05`. That identity alone is not a recoverable binary. This cache-byte gap is kept separate from the established Lean result.

### P196.N228ClosingPrefix85.Phase43Prefix668Phase21Scalars

Source Git blob `17c6d2ff912b5123bb732871aa3a401e3ac46c43`; SHA256 `aa4a4c7ed14e76c22616cead678adc4485710c7a21dcdbccceefded5309b2691`; 6530 bytes.

```lean
import Std

namespace N228ClosingPrefix85.C5Earlier19To21
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

def prefix19 (a r : Nat) : Nat := (a+1)%10+(a+r)%10
def head20 (v s : Nat) : Nat := v%10+(v+s)/10
def prefix21 (x q : Nat) : Nat := x%10+(x+q)%10

def rows19 (x a v r : Nat) : Prop :=
  (x=3 ∧ a=11 ∧ v=3 ∧ r=0) ∨
  (x=3 ∧ a=15 ∧ v=12 ∧ r=1) ∨
  (x=7 ∧ a=13 ∧ v=7 ∧ r=0) ∨
  (x=7 ∧ a=17 ∧ v=16 ∧ r=1)

instance (x a v r : Nat) : Decidable (rows19 x a v r) := by
  unfold rows19
  infer_instance

def rows21 (e a v x r q : Nat) : Prop :=
  (e=6 ∧ a=11 ∧ v=3 ∧ x=3 ∧ r=0 ∧ q=0) ∨
  (e=6 ∧ a=15 ∧ v=12 ∧ x=3 ∧ r=1 ∧ q=0) ∨
  (e=15 ∧ a=13 ∧ v=7 ∧ x=7 ∧ r=0 ∧ q=1) ∨
  (e=15 ∧ a=17 ∧ v=16 ∧ x=7 ∧ r=1 ∧ q=1)

/-- A closed quotient proof of the two shifted output heads. -/
private theorem head20_three_or_seven_sources
    (v s x : Nat) (hv : v≤18) (hs : s≤1)
    (he : head20 v s=x) (hx : x=3 ∨ x=7) :
    (x=3 ∧ (v=3 ∨ v=12)) ∨ (x=7 ∧ (v=7 ∨ v=16)) := by
  unfold head20 at he
  have hm := Nat.mod_add_div v 10
  have hd : v/10=0 ∨ v/10=1 := by omega
  rcases hx with rfl|rfl
  · left
    constructor
    · rfl
    · rcases hd with hd|hd
      · left
        omega
      · right
        omega
  · right
    constructor
    · rfl
    · rcases hd with hd|hd
      · left
        omega
      · right
        omega

/-- The same four correlated rows, proved by small symbolic quotient cases.
The original finite-certificate proof is retained only in failed source history. -/
theorem phase19_20_four_rows
    (a r s x : Nat) (ha : a≤18) (hr : r≤1) (hs : s≤1)
    (hg : (a+r)/10=1)
    (he : head20 (prefix19 a r) s=x) (hx : x=3 ∨ x=7) :
    rows19 x a (prefix19 a r) r := by
  have hlow : 10≤a+r := by omega
  by_cases ha9 : a=9
  · subst a
    have hr1 : r=1 := by omega
    subst r
    have hzero : head20 (prefix19 9 1) s=0 := by
      simp only [head20,prefix19,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [hzero] at he
    rcases hx with hx|hx <;> omega
  · have ha10 : 10≤a := by omega
    have hmod1 : (a+1)%10=a-9 := by omega
    have hmod2 : (a+r)%10=a+r-10 := by omega
    have hlinear : prefix19 a r+19=2*a+r := by
      unfold prefix19
      rw [hmod1,hmod2]
      omega
    have hv : prefix19 a r≤18 := by omega
    have heads := head20_three_or_seven_sources (prefix19 a r) s x
      hv hs he hx
    unfold rows19
    rcases heads with h3|h7
    · obtain ⟨hx3,hv3⟩ := h3
      rcases hv3 with hv3|hv12
      · have har : a=11 ∧ r=0 := by omega
        exact Or.inl ⟨hx3,har.1,hv3,har.2⟩
      · have har : a=15 ∧ r=1 := by omega
        exact Or.inr (Or.inl ⟨hx3,har.1,hv12,har.2⟩)
    · obtain ⟨hx7,hv7⟩ := h7
      rcases hv7 with hv7|hv16
      · have har : a=13 ∧ r=0 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hx7,har.1,hv7,har.2⟩))
      · have har : a=17 ∧ r=1 := by omega
        exact Or.inr (Or.inr (Or.inr ⟨hx7,har.1,hv16,har.2⟩))

/-- The actual phase21 prefix gate prevents a wrapped first summand. -/
theorem phase21_two_rows
    (x q e : Nat) (hx : x≤18) (hq : q≤1)
    (hg : (x+q)/10=0) (he : prefix21 x q=e)
    (hp : e=6 ∨ e=15) :
    (e=6 ∧ x=3 ∧ q=0) ∨ (e=15 ∧ x=7 ∧ q=1) := by
  have hxl : x<10 := by omega
  have hql : x+q<10 := by omega
  unfold prefix21 at he
  rw [Nat.mod_eq_of_lt hxl,Nat.mod_eq_of_lt hql] at he
  omega

private theorem phase20_head3_sources
    (v s : Nat) (hv : v≤18) (hs : s≤1)
    (he : head20 v s=3) : v=3 ∨ v=12 := by
  unfold head20 at he
  have hm := Nat.mod_add_div v 10
  have hd : v/10=0 ∨ v/10=1 := by omega
  rcases hd with hd|hd
  · left
    omega
  · right
    omega

private theorem phase20_pair_head3_lower
    (v b r t : Nat) (hv : v≤18) (hb : b≤18) (hr : r≤1)
    (hfirst : v%10+(v+(b+r)/10)/10=3)
    (hsecond : (b+v/10)%10+(v+(b+r)/10)%10=t) :
    2≤t := by
  have hq : (b+r)/10≤1 := by omega
  have hvrows := phase20_head3_sources v ((b+r)/10) hv hq hfirst
  rcases hvrows with rfl|rfl
  · change b%10+(3+(b+r)/10)%10=t at hsecond
    have hm : (3+(b+r)/10)%10=3+(b+r)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at hsecond
    omega
  · change (b+1)%10+(12+(b+r)/10)%10=t at hsecond
    have hm : (12+(b+r)/10)%10=2+(b+r)/10 := by omega
    rw [hm] at hsecond
    omega

/-- The second-column argument is isolated from every original-Q disjunction. -/
theorem phase21_22_head6_forces_seven
    (t b k r c : Nat) (ht : t≤18) (hb : b≤18)
    (hk : k≤1) (hr : r≤1) (ht2 : 2≤t)
    (hq : (t+k)/10=0)
    (h21 : t%10+(t+k)%10=b)
    (h22 : b%10+(6+(b+r)/10)%10=c)
    (hc : c=6 ∨ c=7) :
    t=5 ∧ k=0 ∧ b=10 ∧ c=7 := by
  have htl : t<10 := by omega
  have htkl : t+k<10 := by omega
  rw [Nat.mod_eq_of_lt htl,Nat.mod_eq_of_lt htkl] at h21
  have hb4 : 4≤b := by omega
  have hqb : (b+r)/10≤1 := by omega
  have hm6 : (6+(b+r)/10)%10=6+(b+r)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm6] at h22
  have hm := Nat.mod_add_div b 10
  have hd : b/10=0 ∨ b/10=1 := by omega
  rcases hd with hd|hd <;> omega

private theorem combine_head_rows
    (e a v x r q : Nat) (h19 : rows19 x a v r)
    (h21 : (e=6 ∧ x=3 ∧ q=0) ∨ (e=15 ∧ x=7 ∧ q=1)) :
    rows21 e a v x r q := by
  unfold rows19 at h19
  unfold rows21
  omega

/-- Export only the proved scalar implication across the module boundary. -/
theorem phase20_head3_sources_bridge
    (v s : Nat) (hv : v≤18) (hs : s≤1)
    (he : head20 v s=3) : v=3 ∨ v=12 := by
  exact phase20_head3_sources v s hv hs he

theorem phase20_pair_head3_lower_bridge
    (v b r t : Nat) (hv : v≤18) (hb : b≤18) (hr : r≤1)
    (hfirst : v%10+(v+(b+r)/10)/10=3)
    (hsecond : (b+v/10)%10+(v+(b+r)/10)%10=t) :
    2≤t := by
  exact phase20_pair_head3_lower v b r t hv hb hr hfirst hsecond

theorem combine_head_rows_bridge
    (e a v x r q : Nat) (h19 : rows19 x a v r)
    (h21 : (e=6 ∧ x=3 ∧ q=0) ∨ (e=15 ∧ x=7 ∧ q=1)) :
    rows21 e a v x r q := by
  exact combine_head_rows e a v x r q h19 h21

#print axioms phase19_20_four_rows
#print axioms phase21_two_rows
#print axioms phase21_22_head6_forces_seven
#print axioms phase20_head3_sources_bridge
#print axioms phase20_pair_head3_lower_bridge
#print axioms combine_head_rows_bridge
#check "D64B_C5_PHASE21_CORRELATED_SCALAR01_COMPLETE"
end N228ClosingPrefix85.C5Earlier19To21

```

Exact compiler log:

```text
'N228ClosingPrefix85.C5Earlier19To21.phase19_20_four_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.C5Earlier19To21.phase21_two_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.C5Earlier19To21.phase21_22_head6_forces_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.C5Earlier19To21.phase20_head3_sources_bridge' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C5Earlier19To21.phase20_pair_head3_lower_bridge' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C5Earlier19To21.combine_head_rows_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
"D64B_C5_PHASE21_CORRELATED_SCALAR01_COMPLETE" : String
```

### P196.N228ClosingPrefix85.Phase43Prefix668Phase21Sources

Source Git blob `0e33633c60b56ef513a40add24df767d8710fdc5`; SHA256 `8f8bcc3f3af24aae4e0f3ad46c1c8c19fd913a0fcf63bfc35ee892eb89f2a4a0`; 21870 bytes.

```lean
import P196.N228ClosingPrefix85.Phase43Prefix668Phase23Sources
import P196.N228ClosingPrefix85.Phase43Prefix668Phase21Scalars

namespace N228ClosingPrefix85.C5Earlier19To21
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

private theorem phase23_row_projection
    (p c r : Nat) (hrow : C5Earlier22To24.rows23 p c r) :
    (c=6 ∨ c=7) ∧ (c=7 → p=7 ∨ p=8) := by
  unfold C5Earlier22To24.rows23 at hrow
  omega

end N228ClosingPrefix85.C5Earlier19To21

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

def closing19Earlier668 : LiteralBridge.Frame :=
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩
def closing20Earlier668 : LiteralBridge.Frame :=
  ⟨0,1,0,[0],[0],[],true,true,[1],[1],[],true,true,[],[5]⟩
def closing21Earlier668 : LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩

private theorem table19Earlier668 : tableFrame 19=closing19Earlier668 := rfl
private theorem table20Earlier668 : tableFrame 20=closing20Earlier668 := rfl
private theorem table21Earlier668 : tableFrame 21=closing21Earlier668 := rfl

/-- A complete phase20 output beginning with 3 has a second cell at least 2.
The singleton input candidates [3] and [12] produce [3,4], which cannot
meet the exact terminal target 5. No nonempty-tail assumption is added. -/
theorem phase20_full_head3_second_lower
    (A F : List Nat) (h20 : Accept closing20Earlier668 A (3::F)) :
    ∃ v b H t T, A=v::b::H ∧ F=t::T ∧ (v=3 ∨ v=12) ∧ 2≤t := by
  have hn := accepted_length closing20Earlier668 A (3::F) (by decide) h20
  have hnA : 1≤A.length := by
    simp only [List.length_cons] at hn
    omega
  obtain ⟨v,K,rfl⟩ : ∃ v K, A=v::K := by
    cases A with
    | nil => simp at hnA
    | cons v K => exact ⟨v,K,rfl⟩
  have hv : v≤18 := h20.1 v (by simp)
  have bK : bounded K := fun n hn => h20.1 n (by simp [hn])
  have hr : exitCarry K.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun n hn => bK n (List.mem_reverse.mp hn))
  have hbit : (v+exitCarry K.reverse 1)/10=0 ∨
      (v+exitCarry K.reverse 1)/10=1 := by omega
  have hp := take_window_prefix closing20Earlier668 [v] K
  have hw := h20.2.2.1
  change frameWindow closing20Earlier668 ([v]++K)=
    closing20Earlier668.targetLeft++(3::F)++closing20Earlier668.targetRight at hw
  rw [hw] at hp
  have hfirst : C5Earlier19To21.head20 v (exitCarry K.reverse 1)=3 := by
    have eqn : [v%10+(v+exitCarry K.reverse 1)/10]=[3] := by
      rcases hbit with hz|ho
      · simpa [prefixFrame,closing20Earlier668,digits,exitCarry,hz,Nat.add_assoc]
          using hp.symm
      · simpa [prefixFrame,closing20Earlier668,digits,exitCarry,ho,Nat.add_assoc]
          using hp.symm
    exact (List.cons.inj eqn).1
  have hvrows := C5Earlier19To21.phase20_head3_sources_bridge v
    (exitCarry K.reverse 1) hv hr hfirst
  cases K with
  | nil =>
    have hF : F=[] := by
      cases F with
      | nil => rfl
      | cons t T =>
        simp only [List.length_cons,List.length_nil] at hn
        omega
    subst F
    rcases hvrows with rfl|rfl
    all_goals
      have he := h20.2.2.1
      change [3,4]=[3,5] at he
      have bad : (4:Nat)=5 := (List.cons.inj (List.cons.inj he).2).1
      omega
  | cons b H =>
    have hb : b≤18 := bK b (by simp)
    have bH : bounded H := fun n hn => bK n (by simp [hn])
    have hrH : exitCarry H.reverse 1≤1 :=
      exit_bound _ 1 (by decide) (fun n hn => bH n (List.mem_reverse.mp hn))
    have hnF : 1≤F.length := by
      simp only [List.length_cons] at hn
      omega
    obtain ⟨t,T,rfl⟩ : ∃ t T, F=t::T := by
      cases F with
      | nil => simp at hnF
      | cons t T => exact ⟨t,T,rfl⟩
    have hq : (b+exitCarry H.reverse 1)/10≤1 := by omega
    have hbit2 : (v+(b+exitCarry H.reverse 1)/10)/10=0 ∨
        (v+(b+exitCarry H.reverse 1)/10)/10=1 := by omega
    have hp2 := take_window_prefix closing20Earlier668 [v,b] H
    have hw2 := h20.2.2.1
    change frameWindow closing20Earlier668 ([v,b]++H)=
      closing20Earlier668.targetLeft++(3::t::T)++closing20Earlier668.targetRight at hw2
    rw [hw2] at hp2
    have eqn :
        [v%10+(v+(b+exitCarry H.reverse 1)/10)/10,
         (b+v/10)%10+(v+(b+exitCarry H.reverse 1)/10)%10]=[3,t] := by
      rcases hbit2 with hz|ho
      · simpa [prefixFrame,closing20Earlier668,digits,exitCarry,hz,Nat.add_assoc]
          using hp2.symm
      · simpa [prefixFrame,closing20Earlier668,digits,exitCarry,ho,Nat.add_assoc]
          using hp2.symm
    have ht2 := C5Earlier19To21.phase20_pair_head3_lower_bridge v b
      (exitCarry H.reverse 1) t hv hb hrH (List.cons.inj eqn).1
      (List.cons.inj (List.cons.inj eqn).2).1
    exact ⟨v,b,H,t,T,rfl,rfl,hvrows,ht2⟩

/-- With the actual phase22 head equal to 6, the preceding complete edge
removes the low second-cell alternatives and forces the phase23 head to 7. -/
theorem phases20_21_22_head6_sources
    (A B K U : List Nat) (c : Nat)
    (h20 : Accept closing20Earlier668 A B)
    (h21 : Accept closing21Earlier668 B (6::K))
    (h22 : Accept closing22Earlier668 (6::K) (c::U))
    (hc : c=6 ∨ c=7) :
    ∃ F G, bounded F ∧ bounded G ∧ B=3::5::F ∧ K=10::G ∧
      exitCarry F.reverse 0=0 ∧ c=7 := by
  have hn21 := accepted_length closing21Earlier668 B (6::K) (by decide) h21
  have hnB : 1≤B.length := by
    simp only [List.length_cons] at hn21
    omega
  obtain ⟨x,W,rfl⟩ : ∃ x W, B=x::W := by
    cases B with
    | nil => simp at hnB
    | cons x W => exact ⟨x,W,rfl⟩
  have hx : x≤18 := h21.1 x (by simp)
  have bW : bounded W := fun n hn => h21.1 n (by simp [hn])
  have hq : exitCarry W.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bW n (List.mem_reverse.mp hn))
  have hhigh : exitCarry (x::W).reverse 0=0 := by
    have hg := h21.2.1
    change (if exitCarry (x::W).reverse 0=0 then true else false)=true at hg
    by_cases he : exitCarry (x::W).reverse 0=0
    · exact he
    · rw [if_neg he] at hg
      cases hg
  have hg : (x+exitCarry W.reverse 0)/10=0 := by
    simpa only [high_cons] using hhigh
  have hp1 := take_window_prefix closing21Earlier668 [x] W
  have hw1 := h21.2.2.1
  change frameWindow closing21Earlier668 ([x]++W)=
    closing21Earlier668.targetLeft++(6::K)++closing21Earlier668.targetRight at hw1
  rw [hw1] at hp1
  have e21 : C5Earlier19To21.prefix21 x (exitCarry W.reverse 0)=6 := by
    have eqn : [x%10+(x+exitCarry W.reverse 0)%10]=[6] := by
      simpa [prefixFrame,closing21Earlier668,digits,exitCarry] using hp1.symm
    exact (List.cons.inj eqn).1
  have hrow := C5Earlier19To21.phase21_two_rows x (exitCarry W.reverse 0)
    6 hx hq hg e21 (Or.inl rfl)
  have hxq : x=3 ∧ exitCarry W.reverse 0=0 := by
    rcases hrow with ⟨_,hx,hq⟩|⟨bad,_,_⟩
    · exact ⟨hx,hq⟩
    · omega
  rcases hxq with ⟨rfl,hW0⟩
  obtain ⟨v,b,H,t,F,hA,hW,hvrows,ht2⟩ :=
    phase20_full_head3_second_lower A W h20
  subst W
  have hnK : 1≤K.length := by
    simp only [List.length_cons] at hn21
    omega
  obtain ⟨b,G,rfl⟩ : ∃ b G, K=b::G := by
    cases K with
    | nil => simp at hnK
    | cons b G => exact ⟨b,G,rfl⟩
  have ht : t≤18 := h21.1 t (by simp)
  have hb : b≤18 := h22.1 b (by simp)
  have bF : bounded F := fun n hn => h21.1 n (by simp [hn])
  have bG : bounded G := fun n hn => h22.1 n (by simp [hn])
  have hkF : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bF n (List.mem_reverse.mp hn))
  have hrG : exitCarry G.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun n hn => bG n (List.mem_reverse.mp hn))
  have hqF : (t+exitCarry F.reverse 0)/10=0 := by
    simpa only [high_cons] using hW0
  have hp21 := take_window_prefix closing21Earlier668 [3,t] F
  have hw21 := h21.2.2.1
  change frameWindow closing21Earlier668 ([3,t]++F)=
    closing21Earlier668.targetLeft++(6::b::G)++closing21Earlier668.targetRight at hw21
  rw [hw21] at hp21
  have e21second : t%10+(t+exitCarry F.reverse 0)%10=b := by
    have eqn : [6,t%10+(t+exitCarry F.reverse 0)%10]=[6,b] := by
      simpa [prefixFrame,closing21Earlier668,digits,exitCarry,hqF] using hp21.symm
    exact (List.cons.inj (List.cons.inj eqn).2).1
  have hqb : (b+exitCarry G.reverse 1)/10≤1 := by omega
  have hzero : (6+(b+exitCarry G.reverse 1)/10)/10=0 := by omega
  have hp22 := take_window_prefix closing22Earlier668 [6,b] G
  have hw22 := h22.2.2.1
  change frameWindow closing22Earlier668 ([6,b]++G)=
    closing22Earlier668.targetLeft++(c::U)++closing22Earlier668.targetRight at hw22
  rw [hw22] at hp22
  have e22second : b%10+(6+(b+exitCarry G.reverse 1)/10)%10=c := by
    have eqn : [10,b%10+(6+(b+exitCarry G.reverse 1)/10)%10]=[10,c] := by
      simpa [prefixFrame,closing22Earlier668,digits,exitCarry,hzero] using hp22.symm
    exact (List.cons.inj (List.cons.inj eqn).2).1
  obtain ⟨ht5,hF0,hb10,hc7⟩ :=
    C5Earlier19To21.phase21_22_head6_forces_seven t b
      (exitCarry F.reverse 0) (exitCarry G.reverse 1) c
      ht hb hkF hrG ht2 hqF e21second e22second hc
  subst t
  subst b
  exact ⟨F,G,bF,bG,rfl,rfl,hF0,hc7⟩

/-- Three complete actual edges retain all four heads and both aligned
reverse-tail carries. The shifted edge keeps its own independent inlet-1
carry; no equal-lap or supplied-carry premise is used. -/
theorem phases19_20_21_four_full_sources
    (A B C K : List Nat) (e : Nat)
    (h19 : Accept closing19Earlier668 A B)
    (h20 : Accept closing20Earlier668 B C)
    (h21 : Accept closing21Earlier668 C (e::K))
    (he : e=6 ∨ e=15) :
    ∃ a v x R S W, bounded R ∧ bounded S ∧ bounded W ∧
      A=a::R ∧ B=v::S ∧ C=x::W ∧
      (a+exitCarry R.reverse 0)/10=1 ∧
      C5Earlier19To21.prefix19 a (exitCarry R.reverse 0)=v ∧
      C5Earlier19To21.head20 v (exitCarry S.reverse 1)=x ∧
      (x+exitCarry W.reverse 0)/10=0 ∧
      C5Earlier19To21.prefix21 x (exitCarry W.reverse 0)=e ∧
      C5Earlier19To21.rows21 e a v x
        (exitCarry R.reverse 0) (exitCarry W.reverse 0) ∧
      Accept closing19Earlier668 (a::R) (v::S) ∧
      Accept closing20Earlier668 (v::S) (x::W) ∧
      Accept closing21Earlier668 (x::W) (e::K) := by
  have hn19 := accepted_length closing19Earlier668 A B (by decide) h19
  have hn20 := accepted_length closing20Earlier668 B C (by decide) h20
  have hn21 := accepted_length closing21Earlier668 C (e::K) (by decide) h21
  have hnC : 1≤C.length := by
    simp only [List.length_cons] at hn21
    omega
  have hnB : 1≤B.length := by omega
  have hnA : 1≤A.length := by omega
  obtain ⟨a,R,rfl⟩ : ∃ a R, A=a::R := by
    cases A with
    | nil => simp at hnA
    | cons a R => exact ⟨a,R,rfl⟩
  obtain ⟨v,S,rfl⟩ : ∃ v S, B=v::S := by
    cases B with
    | nil => simp at hnB
    | cons v S => exact ⟨v,S,rfl⟩
  obtain ⟨x,W,rfl⟩ : ∃ x W, C=x::W := by
    cases C with
    | nil => simp at hnC
    | cons x W => exact ⟨x,W,rfl⟩
  have ha : a≤18 := h19.1 a (by simp)
  have hv : v≤18 := h20.1 v (by simp)
  have hx : x≤18 := h21.1 x (by simp)
  have bR : bounded R := fun n hn => h19.1 n (by simp [hn])
  have bS : bounded S := fun n hn => h20.1 n (by simp [hn])
  have bW : bounded W := fun n hn => h21.1 n (by simp [hn])
  have hr : exitCarry R.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bR n (List.mem_reverse.mp hn))
  have hs : exitCarry S.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun n hn => bS n (List.mem_reverse.mp hn))
  have hq : exitCarry W.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bW n (List.mem_reverse.mp hn))
  have hhigh19 : exitCarry (a::R).reverse 0=1 := by
    have hb := exit_bound (a::R).reverse 0 (by decide)
      (fun n hn => h19.1 n (List.mem_reverse.mp hn))
    have hg := h19.2.1
    change (if exitCarry (a::R).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::R).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hg19 : (a+exitCarry R.reverse 0)/10=1 := by
    simpa only [high_cons] using hhigh19
  have hhigh21 : exitCarry (x::W).reverse 0=0 := by
    have hg := h21.2.1
    change (if exitCarry (x::W).reverse 0=0 then true else false)=true at hg
    by_cases hz : exitCarry (x::W).reverse 0=0
    · exact hz
    · rw [if_neg hz] at hg
      cases hg
  have hg21 : (x+exitCarry W.reverse 0)/10=0 := by
    simpa only [high_cons] using hhigh21
  have hp19 := take_window_prefix closing19Earlier668 [a] R
  have hw19 := h19.2.2.1
  change frameWindow closing19Earlier668 ([a]++R)=
    closing19Earlier668.targetLeft++(v::S)++closing19Earlier668.targetRight at hw19
  rw [hw19] at hp19
  have e19 : C5Earlier19To21.prefix19 a (exitCarry R.reverse 0)=v := by
    have eqn : [(a+1)%10+(a+exitCarry R.reverse 0)%10]=[v] := by
      simpa [prefixFrame,closing19Earlier668,digits,exitCarry] using hp19.symm
    exact (List.cons.inj eqn).1
  have hp20 := take_window_prefix closing20Earlier668 [v] S
  have hw20 := h20.2.2.1
  change frameWindow closing20Earlier668 ([v]++S)=
    closing20Earlier668.targetLeft++(x::W)++closing20Earlier668.targetRight at hw20
  rw [hw20] at hp20
  have hbit20 : (v+exitCarry S.reverse 1)/10=0 ∨
      (v+exitCarry S.reverse 1)/10=1 := by omega
  have e20 : C5Earlier19To21.head20 v (exitCarry S.reverse 1)=x := by
    have eqn : [v%10+(v+exitCarry S.reverse 1)/10]=[x] := by
      rcases hbit20 with hz|ho
      · simpa [prefixFrame,closing20Earlier668,digits,exitCarry,hz,Nat.add_assoc]
          using hp20.symm
      · simpa [prefixFrame,closing20Earlier668,digits,exitCarry,ho,Nat.add_assoc]
          using hp20.symm
    exact (List.cons.inj eqn).1
  have hp21 := take_window_prefix closing21Earlier668 [x] W
  have hw21 := h21.2.2.1
  change frameWindow closing21Earlier668 ([x]++W)=
    closing21Earlier668.targetLeft++(e::K)++closing21Earlier668.targetRight at hw21
  rw [hw21] at hp21
  have e21 : C5Earlier19To21.prefix21 x (exitCarry W.reverse 0)=e := by
    have eqn : [x%10+(x+exitCarry W.reverse 0)%10]=[e] := by
      simpa [prefixFrame,closing21Earlier668,digits,exitCarry] using hp21.symm
    exact (List.cons.inj eqn).1
  have row21 := C5Earlier19To21.phase21_two_rows x (exitCarry W.reverse 0)
    e hx hq hg21 e21 he
  have hxrows : x=3 ∨ x=7 := by
    rcases row21 with ⟨_,hx,_⟩|⟨_,hx,_⟩
    · exact Or.inl hx
    · exact Or.inr hx
  have row19 := C5Earlier19To21.phase19_20_four_rows a (exitCarry R.reverse 0)
    (exitCarry S.reverse 1) x ha hr hs hg19
    (by simpa only [e19] using e20) hxrows
  have row19' : C5Earlier19To21.rows19 x a v (exitCarry R.reverse 0) := by
    simpa only [e19] using row19
  have rows := C5Earlier19To21.combine_head_rows_bridge e a v x
    (exitCarry R.reverse 0) (exitCarry W.reverse 0) row19' row21
  exact ⟨a,v,x,R,S,W,bR,bS,bW,rfl,rfl,rfl,hg19,e19,e20,hg21,e21,rows,h19,h20,h21⟩

/-- Add exact actual19/20/21 words and the head6 second-column refinement
before the complete frozen23/25/27/29/31/33 witness chain. -/
theorem first228_phase43_prefix668_phase21_four_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h43 : Q ((76*k.val+195)%228)=6::6::8::T) :
    ∃ a19 v20 x21 R S W e c d K U V w z x y a b p q u v L M X Y F G H,
      bounded R ∧ bounded S ∧ bounded W ∧
      Q ((76*k.val+171)%228)=a19::R ∧
      Q ((76*k.val+172)%228)=v20::S ∧
      Q ((76*k.val+173)%228)=x21::W ∧
      (a19+exitCarry R.reverse 0)/10=1 ∧
      C5Earlier19To21.prefix19 a19 (exitCarry R.reverse 0)=v20 ∧
      C5Earlier19To21.head20 v20 (exitCarry S.reverse 1)=x21 ∧
      (x21+exitCarry W.reverse 0)/10=0 ∧
      C5Earlier19To21.prefix21 x21 (exitCarry W.reverse 0)=e ∧
      C5Earlier19To21.rows21 e a19 v20 x21
        (exitCarry R.reverse 0) (exitCarry W.reverse 0) ∧
      Accept closing19Earlier668 (a19::R) (v20::S) ∧
      Accept closing20Earlier668 (v20::S) (x21::W) ∧
      Accept closing21Earlier668 (x21::W) (e::K) ∧
      (e=6 → ∃ J N, bounded J ∧ bounded N ∧
        x21::W=3::5::J ∧ K=10::N ∧ exitCarry J.reverse 0=0 ∧
        c=7 ∧ (w=7 ∨ w=8)) ∧
      bounded K ∧ bounded U ∧ bounded V ∧
      Q ((76*k.val+174)%228)=e::K ∧
      Q ((76*k.val+175)%228)=c::U ∧
      Q ((76*k.val+176)%228)=d::V ∧
      (e=6 ∨ e=15) ∧
      e%10+4+(e+exitCarry K.reverse 1)/10=10 ∧
      (K=[] → c=7) ∧ 5≤c ∧
      (c+exitCarry U.reverse 0)/10=0 ∧
      C5Earlier22To24.prefix23 c (exitCarry U.reverse 0)=d ∧
      C5Earlier22To24.head24 d (exitCarry V.reverse 1)=w ∧
      C5Earlier22To24.rows23 w c (exitCarry U.reverse 0) ∧
      Accept closing22Earlier668 (e::K) (c::U) ∧
      Accept closing23Earlier668 (c::U) (d::V) ∧
      Accept closing24Earlier668 (d::V) (w::L) ∧
      bounded L ∧ bounded M ∧ bounded X ∧ bounded Y ∧
      bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+177)%228)=w::L ∧
      Q ((76*k.val+178)%228)=z::M ∧
      Q ((76*k.val+179)%228)=x::X ∧
      Q ((76*k.val+180)%228)=y::Y ∧
      Q ((76*k.val+181)%228)=a::b::F ∧
      Q ((76*k.val+183)%228)=p::q::G ∧
      Q ((76*k.val+185)%228)=u::v::H ∧
      (w+exitCarry L.reverse 0)/10=0 ∧
      (z+exitCarry M.reverse 1)/10=1 ∧
      C5Earlier25To26.prefix25 w (exitCarry L.reverse 0)=z ∧
      z%10=x ∧
      C5Earlier25To26.rows25 x w z (exitCarry L.reverse 0) ∧
      (x+exitCarry X.reverse 0)/10=0 ∧
      C5Earlier27To28.prefix27 x (exitCarry X.reverse 0)=y ∧
      C5Earlier27To28.head28 y (exitCarry Y.reverse 0)=a ∧
      C5Earlier27To28.rows27 a x (exitCarry X.reverse 0) ∧
      C5Earlier28Pruning.rows29Eleven a b (exitCarry F.reverse 0) p ∧
      C5Earlier31To32.rows31 p q (exitCarry G.reverse 0) u v ∧
      ((u=10 ∧ v=9 ∧ exitCarry H.reverse 0=0) ∨
       (u=12 ∧ v=9 ∧ exitCarry H.reverse 0=1) ∨
       (u=12 ∧ v=10 ∧ exitCarry H.reverse 0=0) ∨
       (u=12 ∧ v=14 ∧ exitCarry H.reverse 0=1)) := by
  -- Keep every index calculation and literal edge outside the parent row context.
  let s : Nat := (76*k.val+171)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=19 := by dsimp [s]; omega
  have hm1 : (s+1)%76=20 := by dsimp [s]; omega
  have hm2 : (s+2)%76=21 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hr1 : (76*k.val+172)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+173)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+174)%228=s+3 := by dsimp [s]; omega
  have literal := (literal_first228_iff_original Q).mpr h
  have h19 : Accept closing19Earlier668 (Q s) (Q (s+1)) := by
    simpa only [hm0,table19Earlier668,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using literal s hs
  have h20 : Accept closing20Earlier668 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table20Earlier668,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using literal (s+1) hs1
  have h21 : Accept closing21Earlier668 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table21Earlier668,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using literal (s+2) hs2
  obtain ⟨e,c,d,K,U,V,w,z,x,y,a,b,p,q,u,v,L,M,X,Y,F,G,H,
      bK,bU,bV,h22word,h23word,h24word,herows,hfirst,hsingle,hc5,
      hgate23,hprefix23,hhead24,rows23,h22full,h23full,h24full,
      bL,bM,bX,bY,bF,bG,bH,h25word,h26word,h27word,h28word,h29word,h31word,h33word,
      hgate25,hgate26,hprefix25,hhead26,rows25,hgate27,hprefix27,hhead28,
      rows27,rows29,rows31,hport⟩ :=
    first228_phase43_prefix668_phase23_four_sources Q h k T h43
  have h22' : Q (s+3)=e::K := by simpa only [hr3] using h22word
  rw [h22'] at h21
  obtain ⟨a19,v20,x21,R,S,W,bR,bS,bW,h19word,h20word,h21word,
      hg19,e19,e20,hg21,e21,rows21,h19full,h20full,h21full⟩ :=
    phases19_20_21_four_full_sources (Q s) (Q (s+1)) (Q (s+2)) K e
      h19 h20 h21 herows
  have h20original : Q ((76*k.val+172)%228)=v20::S := by
    simpa only [hr1] using h20word
  have h21original : Q ((76*k.val+173)%228)=x21::W := by
    simpa only [hr2] using h21word
  have small_branch : e=6 → ∃ J N, bounded J ∧ bounded N ∧
      x21::W=3::5::J ∧ K=10::N ∧ exitCarry J.reverse 0=0 ∧
      c=7 ∧ (w=7 ∨ w=8) := by
    intro he6
    have projection := C5Earlier19To21.phase23_row_projection w c
      (exitCarry U.reverse 0) rows23
    obtain ⟨J,N,bJ,bN,hJ,hN,hJ0,hc7⟩ :=
      phases20_21_22_head6_sources (v20::S) (x21::W) K U c h20full
        (by simpa only [he6] using h21full)
        (by simpa only [he6] using h22full) projection.1
    exact ⟨J,N,bJ,bN,hJ,hN,hJ0,hc7,projection.2 hc7⟩
  exact ⟨a19,v20,x21,R,S,W,e,c,d,K,U,V,w,z,x,y,a,b,p,q,u,v,L,M,X,Y,F,G,H,
    bR,bS,bW,h19word,h20original,h21original,hg19,e19,e20,hg21,e21,rows21,
    h19full,h20full,h21full,small_branch,
    bK,bU,bV,h22word,h23word,h24word,herows,hfirst,hsingle,hc5,
    hgate23,hprefix23,hhead24,rows23,h22full,h23full,h24full,
    bL,bM,bX,bY,bF,bG,bH,h25word,h26word,h27word,h28word,h29word,h31word,h33word,
    hgate25,hgate26,hprefix25,hhead26,rows25,hgate27,hprefix27,hhead28,
    rows27,rows29,rows31,hport⟩

#print axioms phase20_full_head3_second_lower
#print axioms phases20_21_22_head6_sources
#print axioms phases19_20_21_four_full_sources
#print axioms first228_phase43_prefix668_phase21_four_sources
#check "D64B_C5_PHASE21_CORRELATED_ORIGINAL_Q01_COMPLETE"
end N228ClosingPrefix85
```

Exact compiler log:

```text
'N228ClosingPrefix85.phase20_full_head3_second_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases20_21_22_head6_sources' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases19_20_21_four_full_sources' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase43_prefix668_phase21_four_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
"D64B_C5_PHASE21_CORRELATED_ORIGINAL_Q01_COMPLETE" : String
```

### P196.N228ClosingPrefix85.Phase43Prefix668Phase17Sources

Source Git blob `c4e7ae553cb3198a8aecd55c7deab9996dd797f3`; SHA256 `42a338f0ffb867cdd02996a933d85c0c1365de75cbe4592d48bb2a5602ec2262`; 21273 bytes.

```lean
import P196.N228ClosingPrefix85.Phase43Prefix668Phase21Sources

namespace N228ClosingPrefix85.C5Earlier17To18
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefix17 (a r : Nat) : Nat := (a+1)%10+(a+r)%10
def head18 (v s : Nat) : Nat := v%10+3+(v+s)/10

/-- Only quotient cases are used; no finite classifier is evaluated. -/
private theorem phase18_head_rows
    (v s z : Nat) (hv : v≤18) (hs : s≤1)
    (he : head18 v s=z) :
    z≤13 ∧ (z=11 → v=8 ∨ v=17) ∧
      (z=13 → v=9 ∧ s=1) := by
  unfold head18 at he
  have hm := Nat.mod_add_div v 10
  have hq : (v+s)/10≤1 := by omega
  have hd : v/10=0 ∨ v/10=1 := by omega
  rcases hd with hd|hd <;> omega

private theorem phase18_pair11_second_lower
    (v b r t : Nat) (hv : v≤18) (hb : b≤18) (hr : r≤1)
    (hfirst : v%10+3+(v+(b+r)/10)/10=11)
    (hsecond : (b+v/10)%10+(v+(b+r)/10)%10=t) :
    7≤t := by
  have hq : (b+r)/10≤1 := by omega
  have rows := phase18_head_rows v ((b+r)/10) 11 hv hq hfirst
  rcases rows.2.1 rfl with rfl|rfl
  · change b%10+(8+(b+r)/10)%10=t at hsecond
    have hm : (8+(b+r)/10)%10=8+(b+r)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at hsecond
    omega
  · change (b+1)%10+(17+(b+r)/10)%10=t at hsecond
    have hm : (17+(b+r)/10)%10=7+(b+r)/10 := by omega
    rw [hm] at hsecond
    omega

private theorem phase20_second_sources
    (b r : Nat) (hb : b≤18) (hr : r≤1)
    (he : b%10+(3+(b+r)/10)%10=5) :
    b=2 ∨ b=11 := by
  have hq : (b+r)/10≤1 := by omega
  have hm3 : (3+(b+r)/10)%10=3+(b+r)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm3] at he
  have hm := Nat.mod_add_div b 10
  have hd : b/10=0 ∨ b/10=1 := by omega
  rcases hd with hd|hd
  · left
    omega
  · right
    omega

private theorem phase19_second_sources
    (t k b : Nat) (ht : t≤18) (hk : k≤1)
    (hq : (t+k)/10=0)
    (he : (t+1)%10+(t+k)%10=b)
    (hb : b=2 ∨ b=11) :
    t=0 ∨ t=5 := by
  have ht9 : t≤9 := by omega
  have htkl : t+k<10 := by omega
  by_cases htEq : t=9
  · subst t
    have hk0 : k=0 := by omega
    subst k
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  · have htl : t+1<10 := by omega
    rw [Nat.mod_eq_of_lt htl,Nat.mod_eq_of_lt htkl] at he
    omega

private theorem phase17_head9_sources
    (a r : Nat) (ha : a≤18) (hr : r≤1)
    (hg : (a+r)/10=0) (he : prefix17 a r=9) :
    (a=4 ∨ a=9) ∧ r=0 := by
  have ha9 : a≤9 := by omega
  have har : a+r<10 := by omega
  unfold prefix17 at he
  rw [Nat.mod_eq_of_lt har] at he
  by_cases haEq : a=9
  · subst a
    exact ⟨Or.inr rfl,by omega⟩
  · have hal : a+1<10 := by omega
    rw [Nat.mod_eq_of_lt hal] at he
    exact ⟨Or.inl (by omega),by omega⟩

/-- This row projection has no original-Q or large witness context. -/
private theorem phase21_reduced_rows
    (e a v x r q : Nat)
    (hrow : C5Earlier19To21.rows21 e a v x r q) (ha : a≤13) :
    (a=11 ∧ v=3 ∧ x=3 ∧ e=6 ∧ r=0 ∧ q=0) ∨
    (a=13 ∧ v=7 ∧ x=7 ∧ e=15 ∧ r=0 ∧ q=1) := by
  unfold C5Earlier19To21.rows21 at hrow
  rcases hrow with ⟨he,ha11,hv,hx,hr,hq⟩|⟨_,ha15,_,_,_,_⟩|
      ⟨he,ha13,hv,hx,hr,hq⟩|⟨_,ha17,_,_,_,_⟩
  · exact Or.inl ⟨ha11,hv,hx,he,hr,hq⟩
  · omega
  · exact Or.inr ⟨ha13,hv,hx,he,hr,hq⟩
  · omega

#print axioms phase18_head_rows
#print axioms phase17_head9_sources
#check "D64B_C5_PHASE17_SYMBOLIC_SCALAR01_COMPLETE"
end N228ClosingPrefix85.C5Earlier17To18

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing17Earlier668 : LiteralBridge.Frame :=
  ⟨1,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩
def closing18Earlier668 : LiteralBridge.Frame :=
  ⟨0,0,0,[4],[3],[],true,true,[5],[4],[],true,true,[],[5]⟩

private theorem table17Earlier668 : tableFrame 17=closing17Earlier668 := rfl
private theorem table18Earlier668 : tableFrame 18=closing18Earlier668 := rfl

/-- The first-cell bound comes from a complete actual phase18 edge.
Its suffix carry is the real reverse inlet0 carry of the extracted word. -/
theorem phase18_full_head_rows
    (A K : List Nat) (e : Nat)
    (h18 : Accept closing18Earlier668 A (e::K)) :
    ∃ v B, bounded B ∧ A=v::B ∧
      C5Earlier17To18.head18 v (exitCarry B.reverse 0)=e ∧
      e≤13 ∧ (e=11 → v=8 ∨ v=17) ∧
      (e=13 → v=9 ∧ exitCarry B.reverse 0=1) := by
  have hn := accepted_length closing18Earlier668 A (e::K) (by decide) h18
  have hnA : 1≤A.length := by
    simp only [List.length_cons] at hn
    omega
  obtain ⟨v,B,rfl⟩ : ∃ v B, A=v::B := by
    cases A with
    | nil => simp at hnA
    | cons v B => exact ⟨v,B,rfl⟩
  have hv : v≤18 := h18.1 v (by simp)
  have bB : bounded B := fun n hn => h18.1 n (by simp [hn])
  have hr : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bB n (List.mem_reverse.mp hn))
  have hbit : (v+exitCarry B.reverse 0)/10=0 ∨
      (v+exitCarry B.reverse 0)/10=1 := by omega
  have hp := take_window_prefix closing18Earlier668 [v] B
  have hw := h18.2.2.1
  change frameWindow closing18Earlier668 ([v]++B)=
    closing18Earlier668.targetLeft++(e::K)++closing18Earlier668.targetRight at hw
  rw [hw] at hp
  have he : C5Earlier17To18.head18 v (exitCarry B.reverse 0)=e := by
    have eqn : [v%10+3+(v+exitCarry B.reverse 0)/10]=[e] := by
      rcases hbit with hz|ho
      · simpa [prefixFrame,closing18Earlier668,digits,exitCarry,hz,Nat.add_assoc]
          using hp.symm
      · simpa [prefixFrame,closing18Earlier668,digits,exitCarry,ho,Nat.add_assoc]
          using hp.symm
    exact (List.cons.inj eqn).1
  have rows := C5Earlier17To18.phase18_head_rows v (exitCarry B.reverse 0)
    e hv hr he
  exact ⟨v,B,bB,rfl,he,rows⟩


/-- A complete18/19/20 chain cannot carry head11 with reverse tail0 to
the exact phase21 prefix3,5. Required second cells follow from that final
two-cell target and accepted lengths, so singleton sources are not omitted. -/
theorem phases18_19_20_no_head11_to_prefix35
    (A R S J : List Nat)
    (h18 : Accept closing18Earlier668 A (11::R))
    (h19 : Accept closing19Earlier668 (11::R) (3::S))
    (h20 : Accept closing20Earlier668 (3::S) (3::5::J))
    (hR : exitCarry R.reverse 0=0) : False := by
  have hn18 := accepted_length closing18Earlier668 A (11::R) (by decide) h18
  have hn19 := accepted_length closing19Earlier668 (11::R) (3::S) (by decide) h19
  have hn20 := accepted_length closing20Earlier668 (3::S) (3::5::J) (by decide) h20
  have hnS : 1≤S.length := by
    simp only [List.length_cons] at hn20
    omega
  have hnR : 1≤R.length := by
    simp only [List.length_cons] at hn19
    omega
  have hnA : 2≤A.length := by
    simp only [List.length_cons] at hn18
    omega
  obtain ⟨b,G,rfl⟩ : ∃ b G, S=b::G := by
    cases S with
    | nil => simp at hnS
    | cons b G => exact ⟨b,G,rfl⟩
  obtain ⟨t,F,rfl⟩ : ∃ t F, R=t::F := by
    cases R with
    | nil => simp at hnR
    | cons t F => exact ⟨t,F,rfl⟩
  obtain ⟨v,d,E,rfl⟩ : ∃ v d E, A=v::d::E := by
    cases A with
    | nil => simp at hnA
    | cons v A' =>
      cases A' with
      | nil => simp at hnA
      | cons d E => exact ⟨v,d,E,rfl⟩
  have hv : v≤18 := h18.1 v (by simp)
  have hd : d≤18 := h18.1 d (by simp)
  have ht : t≤18 := h19.1 t (by simp)
  have hb : b≤18 := h20.1 b (by simp)
  have bE : bounded E := fun n hn => h18.1 n (by simp [hn])
  have bF : bounded F := fun n hn => h19.1 n (by simp [hn])
  have bG : bounded G := fun n hn => h20.1 n (by simp [hn])
  have hrE : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bE n (List.mem_reverse.mp hn))
  have hkF : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bF n (List.mem_reverse.mp hn))
  have hrG : exitCarry G.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun n hn => bG n (List.mem_reverse.mp hn))
  have hqF : (t+exitCarry F.reverse 0)/10=0 := by
    simpa only [high_cons] using hR
  have hqE : (d+exitCarry E.reverse 0)/10≤1 := by omega
  have hbit18 : (v+(d+exitCarry E.reverse 0)/10)/10=0 ∨
      (v+(d+exitCarry E.reverse 0)/10)/10=1 := by omega
  have hp18 := take_window_prefix closing18Earlier668 [v,d] E
  have hw18 := h18.2.2.1
  change frameWindow closing18Earlier668 ([v,d]++E)=
    closing18Earlier668.targetLeft++(11::t::F)++closing18Earlier668.targetRight at hw18
  rw [hw18] at hp18
  have e18 :
      [v%10+3+(v+(d+exitCarry E.reverse 0)/10)/10,
       (d+v/10)%10+(v+(d+exitCarry E.reverse 0)/10)%10]=[11,t] := by
    rcases hbit18 with hz|ho
    · simpa [prefixFrame,closing18Earlier668,digits,exitCarry,hz,Nat.add_assoc]
        using hp18.symm
    · simpa [prefixFrame,closing18Earlier668,digits,exitCarry,ho,Nat.add_assoc]
        using hp18.symm
  have ht7 := C5Earlier17To18.phase18_pair11_second_lower v d
    (exitCarry E.reverse 0) t hv hd hrE (List.cons.inj e18).1
    (List.cons.inj (List.cons.inj e18).2).1
  have hp19 := take_window_prefix closing19Earlier668 [11,t] F
  have hw19 := h19.2.2.1
  change frameWindow closing19Earlier668 ([11,t]++F)=
    closing19Earlier668.targetLeft++(3::b::G)++closing19Earlier668.targetRight at hw19
  rw [hw19] at hp19
  have e19 : (t+1)%10+(t+exitCarry F.reverse 0)%10=b := by
    have eqn : [3,(t+1)%10+(t+exitCarry F.reverse 0)%10]=[3,b] := by
      simpa [prefixFrame,closing19Earlier668,digits,exitCarry,hqF] using hp19.symm
    exact (List.cons.inj (List.cons.inj eqn).2).1
  have hqG : (b+exitCarry G.reverse 1)/10≤1 := by omega
  have hzero20 : (3+(b+exitCarry G.reverse 1)/10)/10=0 := by omega
  have hp20 := take_window_prefix closing20Earlier668 [3,b] G
  have hw20 := h20.2.2.1
  change frameWindow closing20Earlier668 ([3,b]++G)=
    closing20Earlier668.targetLeft++(3::5::J)++closing20Earlier668.targetRight at hw20
  rw [hw20] at hp20
  have e20 : b%10+(3+(b+exitCarry G.reverse 1)/10)%10=5 := by
    have eqn : [3,b%10+(3+(b+exitCarry G.reverse 1)/10)%10]=[3,5] := by
      simpa [prefixFrame,closing20Earlier668,digits,exitCarry,hzero20] using hp20.symm
    exact (List.cons.inj (List.cons.inj eqn).2).1
  have hbrows := C5Earlier17To18.phase20_second_sources b
    (exitCarry G.reverse 1) hb hrG e20
  have htrows := C5Earlier17To18.phase19_second_sources t
    (exitCarry F.reverse 0) b ht hkF hqF e19 hbrows
  rcases htrows with ht0|ht5 <;> omega

/-- The surviving phase19 head13 forces phase18 head9 and its actual
reverse suffix carry1. The complete preceding aligned edge then leaves
phase17 head4 or9 with reverse suffix carry0. Both suffixes are nonempty
conclusions, not assumptions. -/
theorem phases17_18_head13_sources
    (A B R : List Nat)
    (h17 : Accept closing17Earlier668 A B)
    (h18 : Accept closing18Earlier668 B (13::R)) :
    ∃ c F G, bounded F ∧ bounded G ∧ A=c::F ∧ B=9::G ∧
      (c=4 ∨ c=9) ∧ exitCarry F.reverse 0=0 ∧
      exitCarry G.reverse 0=1 ∧ F≠[] ∧ G≠[] ∧
      (c+exitCarry F.reverse 0)/10=0 ∧
      C5Earlier17To18.prefix17 c (exitCarry F.reverse 0)=9 ∧
      C5Earlier17To18.head18 9 (exitCarry G.reverse 0)=13 ∧
      Accept closing17Earlier668 (c::F) (9::G) ∧
      Accept closing18Earlier668 (9::G) (13::R) := by
  obtain ⟨v,G,bG,hB,he18,_,_,h13⟩ := phase18_full_head_rows B R 13 h18
  obtain ⟨hv9,hG1⟩ := h13 rfl
  subst v
  subst B
  have hGne : G≠[] := by
    intro he
    subst G
    change (0:Nat)=1 at hG1
    omega
  have hn17 := accepted_length closing17Earlier668 A (9::G) (by decide) h17
  have hnA : 1≤A.length := by
    simp only [List.length_cons] at hn17
    omega
  obtain ⟨c,F,rfl⟩ : ∃ c F, A=c::F := by
    cases A with
    | nil => simp at hnA
    | cons c F => exact ⟨c,F,rfl⟩
  have hc : c≤18 := h17.1 c (by simp)
  have bF : bounded F := fun n hn => h17.1 n (by simp [hn])
  have hrF : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => bF n (List.mem_reverse.mp hn))
  have hhigh : exitCarry (c::F).reverse 0=0 := by
    have hg := h17.2.1
    change (if exitCarry (c::F).reverse 0=0 then true else false)=true at hg
    by_cases hz : exitCarry (c::F).reverse 0=0
    · exact hz
    · rw [if_neg hz] at hg
      cases hg
  have hg17 : (c+exitCarry F.reverse 0)/10=0 := by
    simpa only [high_cons] using hhigh
  have hp17 := take_window_prefix closing17Earlier668 [c] F
  have hw17 := h17.2.2.1
  change frameWindow closing17Earlier668 ([c]++F)=
    closing17Earlier668.targetLeft++(9::G)++closing17Earlier668.targetRight at hw17
  rw [hw17] at hp17
  have e17 : C5Earlier17To18.prefix17 c (exitCarry F.reverse 0)=9 := by
    have eqn : [(c+1)%10+(c+exitCarry F.reverse 0)%10]=[9] := by
      simpa [prefixFrame,closing17Earlier668,digits,exitCarry] using hp17.symm
    exact (List.cons.inj eqn).1
  obtain ⟨hcrows,hF0⟩ := C5Earlier17To18.phase17_head9_sources c
    (exitCarry F.reverse 0) hc hrF hg17 e17
  have hFne : F≠[] := by
    intro he
    subst F
    have hnG : G.length=0 := by
      simp only [List.length_cons,List.length_nil] at hn17
      omega
    exact hGne (List.length_eq_zero.mp hnG)
  exact ⟨c,F,G,bF,bG,rfl,rfl,hcrows,hF0,hG1,hFne,hGne,hg17,e17,he18,h17,h18⟩


/-- Eliminate the phase19-head11 branch with complete18/19/20 edges,
retain the sole phase19/20/21/22 head chain13/7/7/15, and prepend the
actual17/18 words and nonempty correlated suffixes to the entire parent
conclusion. No fixed width or equality of the three laps is assumed. -/
theorem first228_phase43_prefix668_phase17_two_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h43 : Q ((76*k.val+195)%228)=6::6::8::T) :
    ∃ c17 A17 B18 a19 v20 x21 R S W e c d K U V w z x y a b p q u v L M X Y F G H,
      bounded A17 ∧ bounded B18 ∧
      Q ((76*k.val+169)%228)=c17::A17 ∧
      Q ((76*k.val+170)%228)=9::B18 ∧
      (c17=4 ∨ c17=9) ∧
      exitCarry A17.reverse 0=0 ∧ exitCarry B18.reverse 0=1 ∧
      A17≠[] ∧ B18≠[] ∧
      (c17+exitCarry A17.reverse 0)/10=0 ∧
      C5Earlier17To18.prefix17 c17 (exitCarry A17.reverse 0)=9 ∧
      C5Earlier17To18.head18 9 (exitCarry B18.reverse 0)=13 ∧
      a19=13 ∧ v20=7 ∧ x21=7 ∧ e=15 ∧
      exitCarry R.reverse 0=0 ∧ exitCarry W.reverse 0=1 ∧
      Accept closing17Earlier668 (c17::A17) (9::B18) ∧
      Accept closing18Earlier668 (9::B18) (13::R) ∧
      bounded R ∧ bounded S ∧ bounded W ∧
      Q ((76*k.val+171)%228)=a19::R ∧
      Q ((76*k.val+172)%228)=v20::S ∧
      Q ((76*k.val+173)%228)=x21::W ∧
      (a19+exitCarry R.reverse 0)/10=1 ∧
      C5Earlier19To21.prefix19 a19 (exitCarry R.reverse 0)=v20 ∧
      C5Earlier19To21.head20 v20 (exitCarry S.reverse 1)=x21 ∧
      (x21+exitCarry W.reverse 0)/10=0 ∧
      C5Earlier19To21.prefix21 x21 (exitCarry W.reverse 0)=e ∧
      C5Earlier19To21.rows21 e a19 v20 x21
        (exitCarry R.reverse 0) (exitCarry W.reverse 0) ∧
      Accept closing19Earlier668 (a19::R) (v20::S) ∧
      Accept closing20Earlier668 (v20::S) (x21::W) ∧
      Accept closing21Earlier668 (x21::W) (e::K) ∧
      (e=6 → ∃ J N, bounded J ∧ bounded N ∧
        x21::W=3::5::J ∧ K=10::N ∧ exitCarry J.reverse 0=0 ∧
        c=7 ∧ (w=7 ∨ w=8)) ∧
      bounded K ∧ bounded U ∧ bounded V ∧
      Q ((76*k.val+174)%228)=e::K ∧
      Q ((76*k.val+175)%228)=c::U ∧
      Q ((76*k.val+176)%228)=d::V ∧
      (e=6 ∨ e=15) ∧
      e%10+4+(e+exitCarry K.reverse 1)/10=10 ∧
      (K=[] → c=7) ∧ 5≤c ∧
      (c+exitCarry U.reverse 0)/10=0 ∧
      C5Earlier22To24.prefix23 c (exitCarry U.reverse 0)=d ∧
      C5Earlier22To24.head24 d (exitCarry V.reverse 1)=w ∧
      C5Earlier22To24.rows23 w c (exitCarry U.reverse 0) ∧
      Accept closing22Earlier668 (e::K) (c::U) ∧
      Accept closing23Earlier668 (c::U) (d::V) ∧
      Accept closing24Earlier668 (d::V) (w::L) ∧
      bounded L ∧ bounded M ∧ bounded X ∧ bounded Y ∧
      bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+177)%228)=w::L ∧
      Q ((76*k.val+178)%228)=z::M ∧
      Q ((76*k.val+179)%228)=x::X ∧
      Q ((76*k.val+180)%228)=y::Y ∧
      Q ((76*k.val+181)%228)=a::b::F ∧
      Q ((76*k.val+183)%228)=p::q::G ∧
      Q ((76*k.val+185)%228)=u::v::H ∧
      (w+exitCarry L.reverse 0)/10=0 ∧
      (z+exitCarry M.reverse 1)/10=1 ∧
      C5Earlier25To26.prefix25 w (exitCarry L.reverse 0)=z ∧
      z%10=x ∧
      C5Earlier25To26.rows25 x w z (exitCarry L.reverse 0) ∧
      (x+exitCarry X.reverse 0)/10=0 ∧
      C5Earlier27To28.prefix27 x (exitCarry X.reverse 0)=y ∧
      C5Earlier27To28.head28 y (exitCarry Y.reverse 0)=a ∧
      C5Earlier27To28.rows27 a x (exitCarry X.reverse 0) ∧
      C5Earlier28Pruning.rows29Eleven a b (exitCarry F.reverse 0) p ∧
      C5Earlier31To32.rows31 p q (exitCarry G.reverse 0) u v ∧
      ((u=10 ∧ v=9 ∧ exitCarry H.reverse 0=0) ∨
       (u=12 ∧ v=9 ∧ exitCarry H.reverse 0=1) ∨
       (u=12 ∧ v=10 ∧ exitCarry H.reverse 0=0) ∨
       (u=12 ∧ v=14 ∧ exitCarry H.reverse 0=1)) := by
  -- All modular indices and actual literal edges precede the large parent rows.
  let s : Nat := (76*k.val+169)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=17 := by dsimp [s]; omega
  have hm1 : (s+1)%76=18 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hr1 : (76*k.val+170)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+171)%228=s+2 := by dsimp [s]; omega
  have literal := (literal_first228_iff_original Q).mpr h
  have h17 : Accept closing17Earlier668 (Q s) (Q (s+1)) := by
    simpa only [hm0,table17Earlier668,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using literal s hs
  have h18 : Accept closing18Earlier668 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table18Earlier668,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using literal (s+1) hs1
  obtain ⟨a19,v20,x21,R,S,W,e,c,d,K,U,V,w,z,x,y,a,b,p,q,u,v,L,M,X,Y,F,G,H,
      bR,bS,bW,h19word,h20original,h21original,hg19,e19,e20,hg21,e21,rows21,
      h19full,h20full,h21full,small_branch,
      bK,bU,bV,h22word,h23word,h24word,herows,hfirst,hsingle,hc5,
      hgate23,hprefix23,hhead24,rows23,h22full,h23full,h24full,
      bL,bM,bX,bY,bF,bG,bH,h25word,h26word,h27word,h28word,h29word,h31word,h33word,
      hgate25,hgate26,hprefix25,hhead26,rows25,hgate27,hprefix27,hhead28,
      rows27,rows29,rows31,hport⟩ :=
    first228_phase43_prefix668_phase21_four_sources Q h k T h43
  have h19local : Q (s+2)=a19::R := by simpa only [hr2] using h19word
  rw [h19local] at h18
  have ha19 : a19≤13 := by
    obtain ⟨v18,B,bB,hB,he,hbound,h11,h13⟩ :=
      phase18_full_head_rows (Q (s+1)) R a19 h18
    exact hbound
  have good : a19=13 ∧ v20=7 ∧ x21=7 ∧ e=15 ∧
      exitCarry R.reverse 0=0 ∧ exitCarry W.reverse 0=1 := by
    rcases C5Earlier17To18.phase21_reduced_rows e a19 v20 x21
        (exitCarry R.reverse 0) (exitCarry W.reverse 0) rows21 ha19 with bad|good
    · rcases bad with ⟨ha11,hv3,hx3,he6,hR0,hW0⟩
      obtain ⟨J,N,bJ,bN,hJ,hN,hJ0,hc7,hwrows⟩ := small_branch he6
      have h18bad : Accept closing18Earlier668 (Q (s+1)) (11::R) := by
        simpa only [ha11] using h18
      have h19bad : Accept closing19Earlier668 (11::R) (3::S) := by
        simpa only [ha11,hv3] using h19full
      have h20bad : Accept closing20Earlier668 (3::S) (3::5::J) := by
        simpa only [hv3,hJ] using h20full
      exact (phases18_19_20_no_head11_to_prefix35 (Q (s+1)) R S J
        h18bad h19bad h20bad hR0).elim
    · exact good
  rcases good with ⟨ha13,hv7,hx7,he15,hR0,hW1⟩
  have h18surviving : Accept closing18Earlier668 (Q (s+1)) (13::R) := by
    simpa only [ha13] using h18
  obtain ⟨c17,A17,B18,bA17,bB18,h17word,h18word,hc17,hA0,hB1,hAne,hBne,
      hg17,he17,he18,h17full,h18full⟩ :=
    phases17_18_head13_sources (Q s) (Q (s+1)) R h17 h18surviving
  have h18original : Q ((76*k.val+170)%228)=9::B18 := by
    simpa only [hr1] using h18word
  exact ⟨c17,A17,B18,a19,v20,x21,R,S,W,e,c,d,K,U,V,w,z,x,y,a,b,p,q,u,v,L,M,X,Y,F,G,H,
    bA17,bB18,h17word,h18original,hc17,hA0,hB1,hAne,hBne,hg17,he17,he18,
    ha13,hv7,hx7,he15,hR0,hW1,h17full,h18full,
    bR,bS,bW,h19word,h20original,h21original,hg19,e19,e20,hg21,e21,rows21,
    h19full,h20full,h21full,small_branch,
    bK,bU,bV,h22word,h23word,h24word,herows,hfirst,hsingle,hc5,
    hgate23,hprefix23,hhead24,rows23,h22full,h23full,h24full,
    bL,bM,bX,bY,bF,bG,bH,h25word,h26word,h27word,h28word,h29word,h31word,h33word,
    hgate25,hgate26,hprefix25,hhead26,rows25,hgate27,hprefix27,hhead28,
    rows27,rows29,rows31,hport⟩

#print axioms phase18_full_head_rows
#print axioms phases18_19_20_no_head11_to_prefix35
#print axioms phases17_18_head13_sources
#print axioms first228_phase43_prefix668_phase17_two_sources
#check "D64B_C5_PHASE17_BRANCH_ELIMINATION_ORIGINAL_Q01_COMPLETE"
end N228ClosingPrefix85
```

Exact compiler log:

```text
'_private.P196.N228ClosingPrefix85.Phase43Prefix668Phase17Sources.0.N228ClosingPrefix85.C5Earlier17To18.phase18_head_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.P196.N228ClosingPrefix85.Phase43Prefix668Phase17Sources.0.N228ClosingPrefix85.C5Earlier17To18.phase17_head9_sources' depends on axioms: [propext,
 Quot.sound]
"D64B_C5_PHASE17_SYMBOLIC_SCALAR01_COMPLETE" : String
/home/runner/work/_temp/d64b-phase21-split-ci01/sources/P196/N228ClosingPrefix85/Phase43Prefix668Phase17Sources.lean:326:16: warning: `List.length_eq_zero` has been deprecated: use `List.length_eq_zero_iff` instead
'N228ClosingPrefix85.phase18_full_head_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases18_19_20_no_head11_to_prefix35' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases17_18_head13_sources' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase43_prefix668_phase17_two_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
"D64B_C5_PHASE17_BRANCH_ELIMINATION_ORIGINAL_Q01_COMPLETE" : String
```

