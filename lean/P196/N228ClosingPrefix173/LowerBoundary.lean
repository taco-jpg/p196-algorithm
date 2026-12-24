import P196.N228ClosingPrefix173.FifthSix
import P196.N228ClosingPrefix174.StrictEven

namespace N228ClosingPrefix173
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem lower_tail_source (e f l k v s : Nat)
    (hf : f≤18) (hl : l≤1) (hk : k≤1)
    (hcase : (v=10 ∧ s=1 ∧ (e=2 ∨ e=11)) ∨
      (v=15 ∧ s=6 ∧ (e=7 ∨ e=16)))
    (hs : (f+(e+l)/10)%10+(e+(f+k)/10)%10=s) :
    e=v+1 ∧ f=9 ∧ k=0 := by
  have hlcases : l=0 ∨ l=1 := by omega
  have hkcases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  rcases hcase with ⟨rfl,rfl,he⟩|⟨rfl,rfl,he⟩
  all_goals rcases he with rfl|rfl
  all_goals rcases hlcases with rfl|rfl
  all_goals rcases hkcases with hq|hq
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hq] at hs ⊢
  all_goals try constructor
  all_goals try constructor
  all_goals omega

private theorem lower_source (c d e f k v s : Nat)
    (hc : c=4 ∨ c=13) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hcase : (v=10 ∧ s=1) ∨ (v=15 ∧ s=6))
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=12)
    (hV : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v)
    (hS : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=s) :
    e=v+1 ∧ f=9 ∧ k=0 := by
  have hfk : (f+k)/10≤1 := by omega
  have hl : (d+c/10)/10≤1 := by rcases hc with hc|hc <;> omega
  have hpre := sixth_source_preimages c d e ((f+k)/10) hc hd he hfk hu
  dsimp only at hpre
  rw [hV] at hpre
  apply lower_tail_source e f ((d+c/10)/10) k v s hf hl hk ?_ hS
  rcases hcase with ⟨hv,hs⟩|⟨hv,hs⟩
  · exact Or.inl ⟨hv,hs,hpre.2.1 hv⟩
  · exact Or.inr ⟨hv,hs,hpre.2.2.2 hv⟩

private theorem lower_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]


private theorem lower_drop_six (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

theorem phase74_prefix681112_lower_high_exit (P T : List Nat) (v s : Nat)
    (hcase : (v=10 ∧ s=1) ∨ (v=15 ∧ s=6))
    (hT : exitCarry T.reverse 0=0)
    (h : Accept closingEven P (6::8::11::12::v::s::T)) : False := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P (12::v::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::11::12::v::s::T) (by decide) h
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
          []++(6::8::11::12::v::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,11,12,v,s] := by
          simpa [closingEven] using hp.symm
        have hform := lower_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [12,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hev,hf9,hk0⟩ := lower_source c d e f (exitCarry F.reverse 1) v s
          hc hd he hf hk hcase hform.1.symm hform.2.1.symm
          hform.2.2.1.symm
        have hecarry : (e+(d+c/10)/10)/10=1 := by omega
        let L : Nat := if exitCarry (a::b::c::d::e::f::F) 0=0 then 0 else 1
        let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse 1=0 then 5 else 6
        have hwin : window (a::b::c::d::e::f::F) 0 1 [L] [B] [] =
            (6::8::11::12::v::s::T)++[2] := by
          have hw := h.2.2.1
          by_cases hl : exitCarry (a::b::c::d::e::f::F) 0=0 <;>
            by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse 1=0
          all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
            if_pos,if_neg,List.nil_append] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
        change (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
          ((6::8::11::12::v::s::T)++[2]).drop 6 at hdrop
        rw [lower_drop_six] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow,hecarry,hf9,hk0] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        apply N228ClosingPrefix174.nine_latch_impossible F L hk0
        rw [hdrop]
        simpa [List.reverse_append,exit_append,exitCarry] using hT

/-- The two lower endpoint pairs cannot share the same actual finite
closing suffix. The empty-suffix case is retained through the real border. -/
theorem literal_closing_prefix1736_lower_boundary_impossible
    (P Z T : List Nat) (w x : Nat)
    (hcase : (w=1 ∧ x=3) ∨ (w=11 ∧ x=13))
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::6::w::x::T)) : False := by
  obtain ⟨D,rfl,bD,hcarry,wD⟩ :=
    literal_closing_prefix1736_cut P Z (w::x::T) h74 h75
  cases D with
  | nil => simp [exitCarry] at hcarry
  | cons e E =>
    have be : e≤18 := bD e (by simp)
    have bE : bounded E := fun y hy => bD y (by simp [hy])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have hports := sixth_fourth_ports e (exitCarry E.reverse 0) be hE hcarry
    dsimp only at hports
    rw [←wD.1] at hports
    have wE : x::T=NeutralRunInverse.aligned E ((e+1)/10) 0++
        [4+exitCarry E ((e+1)/10)] := by
      simpa only [exitCarry] using wD.2
    cases E with
    | nil =>
      have he := phase74_five_cell681112_last P e h74
      subst e
      simp [exitCarry] at hcarry
    | cons f F =>
      have bf : f≤18 := bE f (by simp)
      have bF : bounded F := fun y hy => bE y (by simp [hy])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      simp only [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hports
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hx := wE.1
      rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · obtain ⟨he,hrev⟩ := hports.2.1 rfl
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv] at hx
        have hf : f=1 := by omega
        have hg : exitCarry F.reverse 0=0 := by omega
        subst f
        exact phase74_prefix681112_lower_high_exit P F 10 1
          (Or.inl ⟨rfl,rfl⟩) hg h74
      · obtain ⟨he,hrev⟩ := hports.2.2.2.2 rfl
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv] at hx
        have hf : f=6 := by omega
        have hg : exitCarry F.reverse 0=0 := by omega
        subst f
        exact phase74_prefix681112_lower_high_exit P F 15 6
          (Or.inr ⟨rfl,rfl⟩) hg h74

theorem literal_closing_prefix1736_fifth_lower (P Z T : List Nat) (w x : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::6::w::x::T)) :
    (w=1 → 4≤x) ∧ (w=11 → x=9 ∨ 14≤x) := by
  have hb := literal_closing_prefix1736_fifth P Z T w x h74 h75
  constructor
  · intro hw
    have hge := hb.2.1 hw
    have hne : x≠3 := by
      intro hx
      exact literal_closing_prefix1736_lower_boundary_impossible P Z T w x
        (Or.inl ⟨hw,hx⟩) h74 h75
    omega
  · intro hw
    rcases hb.2.2.2.2 hw with hx|hx
    · exact Or.inl hx
    · have hne : x≠13 := by
        intro heq
        exact literal_closing_prefix1736_lower_boundary_impossible P Z T w x
          (Or.inr ⟨hw,heq⟩) h74 h75
      exact Or.inr (by omega)

/-- The original incoming pairs are independent at roots0,76,152.
No physical width premise or opening classifier is added. -/
theorem first228_prefix1736_fifth_lower (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w x : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,6,w,x]++T) :
    (w=1 → 4≤x) ∧ (w=11 → x=9 ∨ 14≤x) := by
  obtain ⟨P,Z,h74,h75⟩ := sixth_six_actual_pair Q h k
  rw [hroot] at h75
  exact literal_closing_prefix1736_fifth_lower P Z T w x h74 h75

#print axioms phase74_prefix681112_lower_high_exit
#print axioms literal_closing_prefix1736_lower_boundary_impossible
#print axioms literal_closing_prefix1736_fifth_lower
#print axioms first228_prefix1736_fifth_lower
end N228ClosingPrefix173
