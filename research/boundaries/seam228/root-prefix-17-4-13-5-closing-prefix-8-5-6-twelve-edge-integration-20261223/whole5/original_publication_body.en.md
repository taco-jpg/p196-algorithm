> **English reading copy.** The [preserved original document](https://github.com/taco-jpg/p196-algorithm/blob/2e2c3125be9db7d813c7f10d55c2db8d5907b38f/research/checkpoints/d64b-whole5-twelve856-main-20261223/whole5/original_publication_body.md) remains byte-for-byte unchanged for its recorded source and verification bindings. This copy restores English prose only; its mathematical statements and historical verification claims are unchanged.

## Whole174135: selected Lean sources and registry

Canonical commit `f6292af46d19409f28e9e3510fef2086f70aa4b3`. Compilation, fresh official kernel replay and all23 endpoint audits passed. P196 and First228 existence remain unresolved.

### lean/P196/N228ClosingPrefix174/OddNext.lean

```lean
import P196.N228ClosingPrefix174.FifthEven

namespace N228ClosingPrefix174
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem odd_source_high (c d e f k v : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hv : 2≤v)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=6)
    (hV : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v) :
    (e+(f+k)/10)%10≤v := by
  have hfk : (f+k)/10≤1 := by omega
  have hef : (e+(f+k)/10)/10≤1 := by omega
  have hde : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have hde_cases : (d+(e+(f+k)/10)/10)/10=0 ∨
      (d+(e+(f+k)/10)/10)/10=1 := by omega
  have hfk_cases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have hef_cases : (e+(f+k)/10)/10=0 ∨ (e+(f+k)/10)/10=1 := by omega
  have hd' : d=1 ∨ d=10 := by
    rcases hc with hc|hc <;> rcases hde_cases with hde|hde <;> subst c
    all_goals simp only [Nat.reduceDiv,hde,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hu
    all_goals omega
  rcases hc with hc|hc <;> rcases hd' with hd'|hd' <;>
    subst c <;> subst d
  all_goals rcases hfk_cases with hp|hp <;> rcases hef_cases with hq|hq
  all_goals have hq' := hq
  all_goals simp only [hp,Nat.add_zero] at hq'
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,
    hp,hq'] at hu hV ⊢
  all_goals omega

private theorem odd_next_upper (c d e f k v : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hv : 2≤v)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=6)
    (hV : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v) :
    (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10≤v+9 := by
  have hh := odd_source_high c d e f k v hc hd he hf hk hv hu hV
  have hl : (f+(e+(d+c/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem odd_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- The adjacent middle coefficients share the same physical source and suffix carry. -/
theorem phase74_prefix68126_next_upper (P T : List Nat) (v s : Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (h : Accept closingEven P (6::8::12::6::v::s::T)) : s≤v+9 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (6::v::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::6::v::s::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        have ha : a≤18 := h.1 a (by simp)
        have hb : b≤18 := h.1 b (by simp)
        have hd : d≤18 := h.1 d (by simp)
        have he : e≤18 := h.1 e (by simp)
        have hf : f≤18 := h.1 f (by simp)
        have hk : exitCarry F.reverse 1≤1 := exit_bound _ 1 (by decide)
          (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hp := take_window_prefix closingEven [a,b,c,d,e,f] F
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,c,d,e,f]++F) =
          []++(6::8::12::6::v::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,6,v,s] := by
          simpa [closingEven] using hp.symm
        have hform := odd_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [6,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hnext := odd_next_upper c d e f (exitCarry F.reverse 1) v
          hc hd he hf hk hv hform.1.symm hform.2.1.symm
        rw [←hform.2.2.1] at hnext
        exact hnext

/-- An odd fourth returned coefficient retains a one reverse carry.
The same physical middle word bounds the next coefficient, except for its9 wrap. -/
theorem literal_closing_prefix17413_odd_next (P Z T : List Nat) (v w u : Nat)
    (hv : 2≤v) (hv8 : v≤8)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::13::(2*v+1)::w::u::T)) :
    w=9 ∨ w+2≤2*v+1 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z ((2*v+1)::w::u::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=v := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have hvdiv : v/10=0 := by omega
    have wE : w::u::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.add_zero,hvdiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hnext := phase74_prefix68126_next_upper P F v f hv (by omega) h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      by_cases hf9 : f=9
      · left
        omega
      · right
        omega

theorem first228_prefix17413_odd_next (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (v w u : Nat) (T : List Nat)
    (hv : 2≤v) (hv8 : v≤8)
    (hroot : Q (76*k.val)=[17,4,13,2*v+1,w,u]++T) : w=9 ∨ w+2≤2*v+1 := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  rw [hroot] at h75
  exact literal_closing_prefix17413_odd_next (Q s) (Q (s+1)) T v w u hv hv8 h74 h75

#print axioms phase74_prefix68126_next_upper
#print axioms literal_closing_prefix17413_odd_next
#print axioms first228_prefix17413_odd_next
end N228ClosingPrefix174
```

### lean/P196/N228ClosingPrefix174/OddStrict.lean

```lean
import P196.N228ClosingPrefix174.OddNext

namespace N228ClosingPrefix174
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem odd_maximal_source (c d e f k v s : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hv : 2≤v) (hv9 : v≤9)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=6)
    (hV : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v)
    (hS : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=s)
    (hmax : s=v+9) : e+1=v ∧ f=9 ∧ k=1 := by
  have hfk : (f+k)/10≤1 := by omega
  have hef : (e+(f+k)/10)/10≤1 := by omega
  have hde : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have hde_cases : (d+(e+(f+k)/10)/10)/10=0 ∨
      (d+(e+(f+k)/10)/10)/10=1 := by omega
  have hfk_cases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have hef_cases : (e+(f+k)/10)/10=0 ∨ (e+(f+k)/10)/10=1 := by omega
  have hd' : d=1 ∨ d=10 := by
    rcases hc with hc|hc <;> rcases hde_cases with hde|hde <;> subst c
    all_goals simp only [Nat.reduceDiv,hde,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hu
    all_goals omega
  rcases hc with hc|hc <;> rcases hd' with hd'|hd' <;>
    subst c <;> subst d
  all_goals rcases hfk_cases with hp|hp <;> rcases hef_cases with hq|hq
  all_goals have hq' := hq
  all_goals simp only [hp,Nat.add_zero] at hq'
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,
    hp,hq'] at hu hV hS
  all_goals omega

private theorem odd_maximal_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]


private theorem odd_maximal_window_bound (A : List Nat) (l h L b : Nat)
    (hL : L≤1) (hb : b≤9) :
    ∀ x ∈ window A l h [L] [b] [], x≤18 := by
  induction A generalizing l b with
  | nil =>
    intro x hx
    have hx' : x=L+b := by simpa [window,digits] using hx
    omega
  | cons q A ih =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have hm : (q+l)%10<10 := Nat.mod_lt _ (by decide)
      omega
    · apply ih ((q+l)/10) ((q+exitCarry A.reverse h)%10) ?_ x hx
      have hm : (q+exitCarry A.reverse h)%10<10 := Nat.mod_lt _ (by decide)
      omega

/-- The dual finite carry state cannot reach its actual right boundary.
Every nonempty continuation would be nine, while its finite terminus has
an output exit zero. -/
theorem dual_nine_latch_impossible (A : List Nat) :
    ∀ L : Nat, L≤1 → (∀ q ∈ A,q≤18) → exitCarry A.reverse 1=1 →
      exitCarry (window A 0 1 [L] [0] []).reverse 0=1 → False := by
  induction A with
  | nil =>
    intro L hL hA ha hz
    simp [window,digits,exitCarry] at hz
    omega
  | cons q A ih =>
    intro L hL hA ha hz
    have hqbound : q≤18 := hA q (by simp)
    have hAbound : ∀ a ∈ A,a≤18 := fun a ha => hA a (by simp [ha])
    have hkbound : exitCarry A.reverse 1≤1 :=
      exit_bound _ 1 (by decide) (by simpa using hAbound)
    have hwindow := odd_maximal_window_bound A (q/10) 1 L
      ((q+exitCarry A.reverse 1)%10) hL (by
        have hm : (q+exitCarry A.reverse 1)%10<10 := Nat.mod_lt _ (by decide)
        omega)
    have hout := exit_bound
      (window A (q/10) 1 [L] [(q+exitCarry A.reverse 1)%10] []).reverse 0
      (by decide) (by simpa using hwindow)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at ha
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      N152CarrySeparation.TerminalPrefixProduct.high_cons] at hz
    simp only [Nat.add_zero] at hz
    have hq : q=9 := by omega
    have hk : exitCarry A.reverse 1=1 := by omega
    subst q
    have ht : exitCarry (window A 0 1 [L] [0] []).reverse 0=1 := by
      simp only [hk,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hz hout
      omega
    exact ih L hL hAbound hk ht

private theorem odd_maximal_drop_six (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

theorem phase74_prefix68126_maximal_high_exit (P T : List Nat) (v s : Nat)
    (hv : 2≤v) (hv9 : v≤9) (hmax : s=v+9)
    (hT : exitCarry T.reverse 0=1)
    (h : Accept closingEven P (6::8::12::6::v::s::T)) : False := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (6::v::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::6::v::s::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        have ha : a≤18 := h.1 a (by simp)
        have hb : b≤18 := h.1 b (by simp)
        have hd : d≤18 := h.1 d (by simp)
        have he : e≤18 := h.1 e (by simp)
        have hf : f≤18 := h.1 f (by simp)
        have hk : exitCarry F.reverse 1≤1 := exit_bound _ 1 (by decide)
          (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hp := take_window_prefix closingEven [a,b,c,d,e,f] F
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,c,d,e,f]++F) =
          []++(6::8::12::6::v::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,6,v,s] := by
          simpa [closingEven] using hp.symm
        have hform := odd_maximal_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [6,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hev,hf9,hk1⟩ := odd_maximal_source c d e f (exitCarry F.reverse 1) v s
          hc hd he hf hk hv hv9 hform.1.symm hform.2.1.symm
          hform.2.2.1.symm hmax
        have hecarry : (e+(d+c/10)/10)/10=0 := by omega
        let L : Nat := if exitCarry (a::b::c::d::e::f::F) 0=0 then 0 else 1
        let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse 1=0 then 5 else 6
        have hwin : window (a::b::c::d::e::f::F) 0 1 [L] [B] [] =
            (6::8::12::6::v::s::T)++[2] := by
          have hw := h.2.2.1
          by_cases hl : exitCarry (a::b::c::d::e::f::F) 0=0 <;>
            by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse 1=0
          all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
            if_pos,if_neg,List.nil_append] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
        change (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
          ((6::8::12::6::v::s::T)++[2]).drop 6 at hdrop
        rw [odd_maximal_drop_six] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow,hecarry,hf9,hk1] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        apply dual_nine_latch_impossible F L (by dsimp [L]; split <;> omega)
          (fun x hx => h.1 x (by simp [hx])) hk1
        rw [hdrop]
        simpa [List.reverse_append,exit_append,exitCarry] using hT

theorem literal_closing_prefix17413_odd_strict (P Z T : List Nat) (v w u : Nat)
    (hv : 2≤v) (hv8 : v≤8)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::13::(2*v+1)::w::u::T)) :
    w=9 ∨ w+2<2*v+1 := by
  by_cases hw9 : w=9
  · exact Or.inl hw9
  right
  have hb := literal_closing_prefix17413_odd_next P Z T v w u hv hv8 h74 h75
  have hbound : w+2≤2*v+1 := hb.resolve_left hw9
  apply Classical.byContradiction
  intro hn
  have hmax : w+2=2*v+1 := by omega
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z ((2*v+1)::w::u::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=v := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have hvdiv : v/10=0 := by omega
    have wE : w::u::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.add_zero,hvdiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hfmax : f=v+9 := by omega
      have hgF : exitCarry F.reverse 0=1 := by omega
      exact phase74_prefix68126_maximal_high_exit P F v f
        hv (by omega) hfmax hgF h74

theorem first228_prefix17413_odd_strict (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (v w u : Nat) (T : List Nat)
    (hv : 2≤v) (hv8 : v≤8)
    (hroot : Q (76*k.val)=[17,4,13,2*v+1,w,u]++T) : w=9 ∨ w+2<2*v+1 := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  rw [hroot] at h75
  exact literal_closing_prefix17413_odd_strict (Q s) (Q (s+1)) T v w u hv hv8 h74 h75

#print axioms dual_nine_latch_impossible
#print axioms phase74_prefix68126_maximal_high_exit
#print axioms literal_closing_prefix17413_odd_strict
#print axioms first228_prefix17413_odd_strict
end N228ClosingPrefix174
```

### lean/P196/N228ClosingPrefix174/FiveResidual.lean

```lean
import P196.N228ClosingPrefix174.OddStrict
import P196.N228RootPrefix1741359.Basic

namespace N228ClosingPrefix174
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The odd fourth coefficient5 forces an actual nonempty remaining
middle suffix. Its final boundary supplies one additional output cell. -/
theorem literal_closing_prefix174135_short (Z T : List Nat)
    (hlen : T.length<2)
    (h75 : Accept closingOdd Z ([17,4,13,5]++T)) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z (5::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun y hy => bD y (by simp [hy])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=2 := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have wE : T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have hn := congrArg List.length wE
      simp only [aligned_cons,List.length_append,List.length_cons,
        List.length_singleton] at hn
      omega

private theorem residual_actual_odd (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ∃ Z, Accept closingOdd Z (Q (76*k.val)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+227)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hm : s%76=75 := by dsimp [s]; omega
  have hz : (s+1)%228=76*k.val := by dsimp [s]; omega
  have he := hl s hs
  refine ⟨Q s,?_⟩
  simpa only [hm,table75,Nat.mod_eq_of_lt hs,hz] using he

theorem first228_prefix174135_tail_length (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,13,5]++T) : 2≤T.length := by
  obtain ⟨Z,h75⟩ := residual_actual_odd Q h k
  rw [hroot] at h75
  have hnot : ¬ T.length<2 := fun ht => literal_closing_prefix174135_short Z T ht h75
  omega

/-- The already checked opening obstruction removes the exceptional9
branch of the strict closing bound. No forward calculation is repeated. -/
theorem first228_prefix174135_fifth_le_two (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,13,5,w]++T) : w≤2 := by
  cases T with
  | nil =>
    have hn := first228_prefix174135_tail_length Q h k [w]
      (by simpa using hroot)
    simp at hn
  | cons u U =>
    have hb := first228_prefix17413_odd_strict Q h k 2 w u U
      (by decide) (by decide) (by simpa using hroot)
    rcases hb with hw|hb
    · subst w
      exact (N228RootPrefix1741359.first228_no_prefix1741359 Q h k (u::U)
        hroot).elim
    · omega

theorem first228_prefix174135_residual_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,13,5]++T) :
    ∃ w u U, T=w::u::U ∧ w≤2 := by
  have hn := first228_prefix174135_tail_length Q h k T hroot
  cases T with
  | nil => simp at hn
  | cons w W =>
    cases W with
    | nil => simp at hn
    | cons u U =>
      refine ⟨w,u,U,rfl,?_⟩
      exact first228_prefix174135_fifth_le_two Q h k w (u::U)
        (by simpa using hroot)

#print axioms literal_closing_prefix174135_short
#print axioms first228_prefix174135_tail_length
#print axioms first228_prefix174135_fifth_le_two
#print axioms first228_prefix174135_residual_shape
end N228ClosingPrefix174
```

### lean/P196/N228RootPrefix174135/Basic.lean

```lean
import P196.N228RootPrefix1741314.Opening
import P196.N228ClosingPrefix174.FiveResidual

namespace N228RootPrefix174135
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefixes0 : List (List Nat) := [[17,4,13,5,0],[17,4,13,5,1]]

def prefixes1 : List (List Nat) := [[12,12,8,9,5],[12,12,8,9,6]]

def prefixes2 : List (List Nat) := [[6,5,17,18,10],[6,5,17,18,11],[6,5,17,18,12],[6,5,17,18,13]]

def prefixes3 : List (List Nat) := [[10,11,13,17,10],[10,11,13,17,11],[10,11,13,17,12],[10,11,13,17,13]]

def prefixes4 : List (List Nat) := [[2,4,8,16,1],[2,4,8,16,2],[2,4,8,16,3],[2,4,8,16,4],[2,4,8,16,5],[2,4,8,16,6],[2,4,8,16,7],[2,4,8,16,8]]

def two0 : List (List Nat) := [[17,4,13,5,2]]


theorem checked0 : stepCheck (tableFrame 0) prefixes0 prefixes1 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z
    (by decide) (by decide) (by decide) checked0 hp hE


theorem checked1 : stepCheck (tableFrame 1) prefixes1 prefixes2 = true := by
  decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z
    (by decide) (by decide) (by decide) checked1 hp hE


theorem checked2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z
    (by decide) (by decide) (by decide) checked2 hp hE


theorem checked3 : stepCheck (tableFrame 3) prefixes3 prefixes4 = true := by
  decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z
    (by decide) (by decide) (by decide) checked3 hp hE


theorem checked4 : stepCheck (tableFrame 4) prefixes4 N228RootPrefix174133.prefixes5 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix N228RootPrefix174133.prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 N228RootPrefix174133.prefixes5 Q Z
    (by decide) (by decide) (by decide) checked4 hp hE


theorem two_checked0 : stepCheck (tableFrame 0) two0
    N228RootPrefix1741314.low1 = true := by
  decide +kernel

theorem two_step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix two0 Q) : HasPrefix N228RootPrefix1741314.low1 Z :=
  transfer (tableFrame 0) two0 N228RootPrefix1741314.low1 Q Z
    (by decide) (by decide) (by decide) two_checked0 hp hE

/-- The suffix chain acts on the same actual intermediate word and suffix. -/
theorem no_literal_from_phase5 (Q : Nat → List Nat)
    (h5 : HasPrefix N228RootPrefix174133.prefixes5 (Q 5))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h6 := N228RootPrefix174133.step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := N228RootPrefix174133.step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := N228RootPrefix174133.step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := N228RootPrefix174133.step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := N228RootPrefix174133.step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := N228RootPrefix174133.step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := N228RootPrefix174133.step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h12old : HasPrefix N228RootPrefix174132.prefixes12 (Q 12) := by
    simpa only [N228RootPrefix174133.prefixes12_eq_old] using h12
  have h13 := N228RootPrefix174132.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12old
  have h14 := N228RootPrefix174132.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix174132.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix174132.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix174132.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix174132.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix174132.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix174132.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS


theorem no_literal_low (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  exact no_literal_from_phase5 Q h5 hE

theorem no_literal_two (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0=[17,4,13,5,2]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix two0 (Q 0) := ⟨[17,4,13,5,2],by decide,T,hroot⟩
  have h1 := two_step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := N228RootPrefix1741314.low1_transfer (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := N228RootPrefix1741314.low2_transfer (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := N228RootPrefix1741314.low3_transfer (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := N228RootPrefix1741314.low4_transfer (Q 4) (Q 5) (hE 4 (by decide)) h4
  exact no_literal_from_phase5 Q h5 hE

theorem no_literal_allowed (Q : Nat → List Nat) (w : Nat) (T : List Nat)
    (hw : w≤2) (hroot : Q 0=[17,4,13,5,w]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hc : w=0 ∨ w=1 ∨ w=2 := by omega
  rcases hc with rfl|rfl|rfl
  · exact no_literal_low Q ⟨[17,4,13,5,0],by decide,T,hroot⟩ hE
  · exact no_literal_low Q ⟨[17,4,13,5,1],by decide,T,hroot⟩ hE
  · exact no_literal_two Q T hroot hE

theorem first228_no_allowed_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w : Nat) (T : List Nat)
    (hw : w≤2) : Q (76*k.val) ≠ [17,4,13,5,w]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_allowed (fun i => Q (76*k.val+i)) w T hw
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

/-- Whole fourth5 exclusion, with arbitrary suffix and independently indexed lap roots. -/
theorem first228_no_prefix174135 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,5]++T := by
  intro hroot
  obtain ⟨w,u,U,rfl,hw⟩ :=
    N228ClosingPrefix174.first228_prefix174135_residual_shape Q h k T hroot
  exact first228_no_allowed_fifth Q h k w (u::U) hw (by simpa using hroot)


#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms two_checked0
#print axioms no_literal_from_phase5
#print axioms no_literal_low
#print axioms no_literal_two
#print axioms no_literal_allowed
#print axioms first228_no_allowed_fifth
#print axioms first228_no_prefix174135
end N228RootPrefix174135
```

### lean/registry.d/N228RootPrefix174135.json

```json
{
  "N228RootPrefix174135": {
    "id": "N228RootPrefix174135",
    "title": "Whole fourth5 exclusion from the closing residual and saved opening joins",
    "scope": "Every independently indexed original First228 root0,76,152 forbids [17,4,13,5] with arbitrary finite suffix. The previously checked closing restriction leaves fifth coefficients0,1,2. Six new opening transfer checks reach already checked same-phase families on the same actual intermediate words and tails. No fixed-width or equal-root hypothesis is used.",
    "modules": [
      "P196.N228ClosingPrefix174.OddNext",
      "P196.N228ClosingPrefix174.OddStrict",
      "P196.N228ClosingPrefix174.FiveResidual",
      "P196.N228RootPrefix174135.Basic"
    ],
    "roots": [
      "P196.N228RootPrefix174135.Basic"
    ],
    "endpoints": [
      "N228ClosingPrefix174.phase74_prefix68126_next_upper",
      "N228ClosingPrefix174.literal_closing_prefix17413_odd_next",
      "N228ClosingPrefix174.first228_prefix17413_odd_next",
      "N228ClosingPrefix174.dual_nine_latch_impossible",
      "N228ClosingPrefix174.phase74_prefix68126_maximal_high_exit",
      "N228ClosingPrefix174.literal_closing_prefix17413_odd_strict",
      "N228ClosingPrefix174.first228_prefix17413_odd_strict",
      "N228ClosingPrefix174.literal_closing_prefix174135_short",
      "N228ClosingPrefix174.first228_prefix174135_tail_length",
      "N228ClosingPrefix174.first228_prefix174135_fifth_le_two",
      "N228ClosingPrefix174.first228_prefix174135_residual_shape",
      "N228RootPrefix174135.checked0",
      "N228RootPrefix174135.checked1",
      "N228RootPrefix174135.checked2",
      "N228RootPrefix174135.checked3",
      "N228RootPrefix174135.checked4",
      "N228RootPrefix174135.two_checked0",
      "N228RootPrefix174135.no_literal_from_phase5",
      "N228RootPrefix174135.no_literal_low",
      "N228RootPrefix174135.no_literal_two",
      "N228RootPrefix174135.no_literal_allowed",
      "N228RootPrefix174135.first228_no_allowed_fifth",
      "N228RootPrefix174135.first228_no_prefix174135"
    ],
    "endpoint_modules": {
      "N228ClosingPrefix174.phase74_prefix68126_next_upper": "P196.N228ClosingPrefix174.OddNext",
      "N228ClosingPrefix174.literal_closing_prefix17413_odd_next": "P196.N228ClosingPrefix174.OddNext",
      "N228ClosingPrefix174.first228_prefix17413_odd_next": "P196.N228ClosingPrefix174.OddNext",
      "N228ClosingPrefix174.dual_nine_latch_impossible": "P196.N228ClosingPrefix174.OddStrict",
      "N228ClosingPrefix174.phase74_prefix68126_maximal_high_exit": "P196.N228ClosingPrefix174.OddStrict",
      "N228ClosingPrefix174.literal_closing_prefix17413_odd_strict": "P196.N228ClosingPrefix174.OddStrict",
      "N228ClosingPrefix174.first228_prefix17413_odd_strict": "P196.N228ClosingPrefix174.OddStrict",
      "N228ClosingPrefix174.literal_closing_prefix174135_short": "P196.N228ClosingPrefix174.FiveResidual",
      "N228ClosingPrefix174.first228_prefix174135_tail_length": "P196.N228ClosingPrefix174.FiveResidual",
      "N228ClosingPrefix174.first228_prefix174135_fifth_le_two": "P196.N228ClosingPrefix174.FiveResidual",
      "N228ClosingPrefix174.first228_prefix174135_residual_shape": "P196.N228ClosingPrefix174.FiveResidual",
      "N228RootPrefix174135.checked0": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.checked1": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.checked2": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.checked3": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.checked4": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.two_checked0": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.no_literal_from_phase5": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.no_literal_low": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.no_literal_two": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.no_literal_allowed": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.first228_no_allowed_fifth": "P196.N228RootPrefix174135.Basic",
      "N228RootPrefix174135.first228_no_prefix174135": "P196.N228RootPrefix174135.Basic"
    }
  }
}
```
