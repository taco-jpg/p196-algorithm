import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.FifthEven

namespace N228ClosingPrefix174
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem strict_minimal_source (c d e f k v s : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hv : 2≤v) (hv9 : v≤9)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=6)
    (hV : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v)
    (hS : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=s)
    (hmin : s+2=v) : e=v+8 ∧ f=9 ∧ k=0 := by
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

private theorem strict_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]


/-- The finite suffix cannot sustain this mixed carry state: its empty
terminus has high inlet one. Every nonempty accepted step would be nine. -/
theorem nine_latch_impossible (A : List Nat) :
    ∀ L : Nat, exitCarry A.reverse 1=0 →
      exitCarry (window A 1 1 [L] [9] []).reverse 0=0 → False := by
  induction A with
  | nil =>
    intro L ha hz
    simp [exitCarry] at ha
  | cons q A ih =>
    intro L ha hz
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at ha
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      N152CarrySeparation.TerminalPrefixProduct.high_cons] at hz
    have hq : q=9 := by omega
    have hk : exitCarry A.reverse 1=0 := by omega
    subst q
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hk,Nat.add_zero] at hz
    have ht : exitCarry (window A 1 1 [L] [9] []).reverse 0=0 := by omega
    exact ih L hk ht

private theorem strict_drop_six (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

theorem phase74_prefix68126_minimal_high_exit (P T : List Nat) (v s : Nat)
    (hv : 2≤v) (hv9 : v≤9) (hmin : s+2=v)
    (hT : exitCarry T.reverse 0=0)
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
        have hform := strict_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [6,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hev,hf9,hk0⟩ := strict_minimal_source c d e f (exitCarry F.reverse 1) v s
          hc hd he hf hk hv hv9 hform.1.symm hform.2.1.symm
          hform.2.2.1.symm hmin
        have hecarry : (e+(d+c/10)/10)/10=1 := by omega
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
        rw [strict_drop_six] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow,hecarry,hf9,hk0] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        apply nine_latch_impossible F L hk0
        rw [hdrop]
        simpa [List.reverse_append,exit_append,exitCarry] using hT

theorem literal_closing_prefix17413_even_strict (P Z T : List Nat) (v w u : Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::13::(2*v)::w::u::T)) : 2*v<w+4 := by
  have hbound := literal_closing_prefix17413_even_next P Z T v w u hv hv9 h74 h75
  apply Classical.byContradiction
  intro hn
  have hmin : w+4=2*v := by omega
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z ((2*v)::w::u::T) h75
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
    have hgE : exitCarry E.reverse 0=0 := by omega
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
      have hfmin : f+2=v := by omega
      have hgF : exitCarry F.reverse 0=0 := by omega
      exact phase74_prefix68126_minimal_high_exit P F v f hv hv9 hfmin hgF h74

theorem first228_prefix17413_even_strict (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (v w u : Nat) (T : List Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (hroot : Q (76*k.val)=[17,4,13,2*v,w,u]++T) : 2*v<w+4 := by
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
  exact literal_closing_prefix17413_even_strict (Q s) (Q (s+1)) T v w u hv hv9 h74 h75

#print axioms nine_latch_impossible
#print axioms phase74_prefix68126_minimal_high_exit
#print axioms literal_closing_prefix17413_even_strict
#print axioms first228_prefix17413_even_strict
end N228ClosingPrefix174
