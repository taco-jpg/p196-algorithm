import P196.N228ClosingPrefix173SixthCoupled.Checks
import P196.N228ClosingPrefix174.OddStrict
import P196.N228ClosingPrefix174.StrictEven

namespace N228ClosingPrefix173SixthCoupled
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix173 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem coupled_drop_seven (a b c d e f g L B : Nat) (G : List Nat) :
    (window (a::b::c::d::e::f::g::G) 0 1 [L] [B] []).drop 7 =
      window G ((g+(f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10)/10) 1 [L]
        [(g+exitCarry G.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

private theorem seven_formula (a b c d e f g k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f,g] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+(g+k)/10)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+(g+k)/10)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+(g+k)/10)/10)%10,
       (g+(f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10)%10+
          (f+(g+k)/10)%10] := by
  by_cases hg :
    (a+(b+(c+(d+(e+(f+(g+k)/10)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- Both adjacent middle cells come from one physical seven-cell source window. -/
theorem phase74_seven_cell_middle_preimage (P T : List Nat) (v s t : Nat)
    (h : Accept closingEven P (6::8::11::12::v::s::t::T)) :
    ∃ e l f g k, e≤18 ∧ l≤1 ∧ f≤18 ∧ g≤18 ∧ k≤1 ∧
      ((v=9 → e=1 ∨ e=10) ∧ (v=10 → e=2 ∨ e=11) ∧
       (v=14 → e=6 ∨ e=15) ∧ (v=15 → e=7 ∨ e=16)) ∧
      s=(f+(e+l)/10)%10+(e+(f+(g+k)/10)/10)%10 ∧
      t=(g+(f+(e+l)/10)/10)%10+(f+(g+k)/10)%10 ∧
      CoupledPorts e l f g k (exitCarry T.reverse 0) := by
  obtain ⟨a,b,c,A,rfl,hc⟩ :=
    phase74_prefix6811_source P (12::v::s::t::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::11::12::v::s::t::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        cases F with
        | nil => simp at hlen
        | cons g G =>
          have ha : a≤18 := h.1 a (by simp)
          have hb : b≤18 := h.1 b (by simp)
          have hd : d≤18 := h.1 d (by simp)
          have he : e≤18 := h.1 e (by simp)
          have hf : f≤18 := h.1 f (by simp)
          have hgs : g≤18 := h.1 g (by simp)
          have hk : exitCarry G.reverse 1≤1 := exit_bound _ 1 (by decide)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
          have hab : (b+a/10)/10≤1 := by omega
          have hlow : (c+(b+a/10)/10)/10=c/10 := by
            rcases hc with hc|hc <;> omega
          have hld : (d+c/10)/10≤1 := by
            rcases hc with hc|hc <;> omega
          have hgc : (g+exitCarry G.reverse 1)/10≤1 := by omega
          have hfc : (f+(g+exitCarry G.reverse 1)/10)/10≤1 := by omega
          have hp := take_window_prefix closingEven [a,b,c,d,e,f,g] G
          have hw := h.2.2.1
          change frameWindow closingEven ([a,b,c,d,e,f,g]++G) =
            []++(6::8::11::12::v::s::t::T)++[2] at hw
          rw [hw] at hp
          have hp' : prefixFrame closingEven [a,b,c,d,e,f,g]
              (exitCarry G.reverse 1) = [6,8,11,12,v,s,t] := by
            simpa [closingEven] using hp.symm
          have hform := seven_formula a b c d e f g (exitCarry G.reverse 1)
          rw [hp',hlow] at hform
          change [12,v,s,t] =
            [(d+c/10)%10+
                (c+(d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)/10)%10,
             (e+(d+c/10)/10)%10+
                (d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)%10,
             (f+(e+(d+c/10)/10)/10)%10+
                (e+(f+(g+exitCarry G.reverse 1)/10)/10)%10,
             (g+(f+(e+(d+c/10)/10)/10)/10)%10+
                (f+(g+exitCarry G.reverse 1)/10)%10] at hform
          simp only [List.cons.injEq] at hform
          have hpre := sixth_source_preimages c d e
            ((f+(g+exitCarry G.reverse 1)/10)/10)
            hc hd he hfc hform.1.symm
          dsimp only at hpre
          rw [←hform.2.1] at hpre
          let L : Nat := if exitCarry (a::b::c::d::e::f::g::G) 0=0 then 0 else 1
          let B : Nat := if exitCarry (a::b::c::d::e::f::g::G).reverse 1=0 then 5 else 6
          have hwin : window (a::b::c::d::e::f::g::G) 0 1 [L] [B] [] =
              (6::8::11::12::v::s::t::T)++[2] := by
            have hw := h.2.2.1
            by_cases hl : exitCarry (a::b::c::d::e::f::g::G) 0=0 <;>
              by_cases hg : exitCarry (a::b::c::d::e::f::g::G).reverse 1=0
            all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
              if_pos,if_neg,List.nil_append] using hw
          have hdrop := congrArg (fun W : List Nat => W.drop 7) hwin
          change (window (a::b::c::d::e::f::g::G) 0 1 [L] [B] []).drop 7 =
            ((6::8::11::12::v::s::t::T)++[2]).drop 7 at hdrop
          rw [coupled_drop_seven] at hdrop
          simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
          rw [hlow] at hdrop
          have hguards : CoupledPorts e ((d+c/10)/10) f g
              (exitCarry G.reverse 1) (exitCarry T.reverse 0) := by
            constructor
            · rintro ⟨hg9,hk0,ht0,hfc1⟩
              have hspecial := hdrop
              rw [hg9,hk0,hfc1] at hspecial
              simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hspecial
              apply N228ClosingPrefix174.nine_latch_impossible G L hk0
              rw [hspecial]
              simpa [List.reverse_append,exit_append,exitCarry] using ht0
            · rintro ⟨hg9,hk1,ht1,hfc0⟩
              have hspecial := hdrop
              rw [hg9,hk1,hfc0] at hspecial
              simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hspecial
              apply N228ClosingPrefix174.dual_nine_latch_impossible G L
              · dsimp [L]
                split <;> decide
              · intro q hq
                exact h.1 q (by simp [hq])
              · exact hk1
              · rw [hspecial]
                simpa [List.reverse_append,exit_append,exitCarry] using ht1
          exact ⟨e,(d+c/10)/10,f,g,exitCarry G.reverse 1,
            he,hld,hf,hgs,hk,hpre,hform.2.2.1,hform.2.2.2.1,hguards⟩

#print axioms phase74_seven_cell_middle_preimage
end N228ClosingPrefix173SixthCoupled
