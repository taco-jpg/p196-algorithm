import P196.N228ClosingPrefix17416.FifthAfterNine
import P196.N228ClosingPrefix17415.EighteenSevenOdd
import P196.N228ClosingPrefix17415.EighteenSixteenEven

namespace N228ClosingPrefix17416
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N228ClosingPrefix17415 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem source_after_seven_nine (c d e p : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+p)/10)%10=9) :
    (d=2 ∨ d=11) ∧ (e=7 ∨ e=16) := by
  have hep : (e+p)/10≤1 := by omega
  have hdep : (d+(e+p)/10)/10≤1 := by omega
  have hdep_cases : (d+(e+p)/10)/10=0 ∨ (d+(e+p)/10)/10=1 := by omega
  have hp_cases : p=0 ∨ p=1 := by omega
  have hep_cases : (e+p)/10=0 ∨ (e+p)/10=1 := by omega
  have hd' : d=2 ∨ d=11 := by
    rcases hc with hc|hc <;> rcases hdep_cases with hdep|hdep <;> subst c
    all_goals simp only [Nat.reduceDiv,hdep,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hu
    all_goals omega
  rcases hc with hc|hc <;> rcases hd' with hd'|hd' <;> subst c <;> subst d
  all_goals rcases hp_cases with hp|hp <;> rcases hep_cases with hq|hq
  all_goals have hq' := hq
  all_goals simp only [hp,Nat.add_zero] at hq'
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,hp,hq'] at hu hv
  all_goals omega

private theorem sharp_six_prefix_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- This keeps the actual sixth source cell and its actual reverse suffix carry.
No sixth output value is fixed in the source-shape conclusion. -/
theorem phase74_prefix681279_source (P T : List Nat) (s : Nat)
    (h : Accept closingEven P (6::8::12::7::9::s::T)) :
    ∃ a b c d e f F, P=a::b::c::d::e::f::F ∧
      (c=5 ∨ c=14) ∧ (d=2 ∨ d=11) ∧ (e=7 ∨ e=16) ∧
      s=(f+(e+(d+c/10)/10)/10)%10+
        (e+(f+exitCarry F.reverse 1)/10)%10 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::9::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::9::s::T) (by decide) h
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
        have hp := take_window_prefix closingEven [a,b,c,d,e,f] F
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,c,d,e,f]++F) =
          []++(6::8::12::7::9::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,9,s] := by
          simpa [closingEven] using hp.symm
        have hform := sharp_six_prefix_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,9,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hd',he'⟩ := source_after_seven_nine c d e
          ((f+exitCarry F.reverse 1)/10) hc hd he (by omega)
          hform.1.symm hform.2.1.symm
        exact ⟨a,b,c,d,e,f,F,rfl,hc,hd',he',hform.2.2.1⟩

private theorem odd_one_zero_after_eight (g r f : Nat)
    (hg : g≤18) (hgl : 8≤g) (hr : r≤1)
    (h : EarlierFinite.oddCell 1 0 g r f) : f=9 ∨ f=17 ∨ f=18 := by
  have hcarry : (g+r)/10=0 := h.1
  have hg_cases : g=8 ∨ g=9 := by omega
  have hr_cases : r=0 ∨ r=1 := by omega
  rcases hg_cases with rfl|rfl <;> rcases hr_cases with rfl|rfl
  all_goals simp only [EarlierFinite.oddCell,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod] at h
  all_goals omega

private theorem following_fifteen_lower (f k : Nat)
    (hf : f=9 ∨ f=17 ∨ f=18) (hk : k≤1) :
    15≤f%10+(7+(f+k)/10)%10 := by
  have hk_cases : k=0 ∨ k=1 := by omega
  rcases hf with rfl|rfl|rfl <;> rcases hk_cases with rfl|rfl <;> decide

/-- The same actual phase72 and phase73 words force the phase74 image's sixth
coefficient to be at least15. All suffix carries remain attached to their words. -/
theorem literal_72_74_prefix681279_next_lower (U V P T : List Nat) (s : Nat)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V P)
    (h74 : Accept closingEven P (6::8::12::7::9::s::T)) : 15≤s := by
  obtain ⟨a,b,c,d,e,f,F,hP,hc,hd,he,hs⟩ := phase74_prefix681279_source P T s h74
  obtain ⟨b',c',A,hP',hb',_⟩ :=
    literal_72_74_prefix6812_head_one U V P (7::9::s::T) h72 h73 h74
  rw [hP] at hP'
  simp only [List.cons.injEq] at hP'
  obtain ⟨ha,hbb,_,_⟩ := hP'
  have hb : b=7 ∨ b=16 := by simpa only [hbb] using hb'
  have h73' : Accept f1 V (1::b::c::d::e::f::F) := by
    simpa only [hP,ha] using h73
  obtain ⟨g,G,hV,he7,hcell⟩ :=
    literal_72_73_eighteen_source_shape U V F b c d e f hb hc hd he h72 h73'
  have hg : g≤18 := h73.1 g (by rw [hV]; simp)
  have hr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => h73.1 x (by rw [hV]; simp [List.mem_reverse.mp hx]))
  have h72' : Accept fourteenClosing72 U (10::7::12::10::13::g::G) := by
    simpa only [hV] using h72
  have hgl := phase72_prefix107121013_next_lower U G g h72'
  have hf := odd_one_zero_after_eight g (exitCarry G.reverse 0) f hg hgl hr hcell
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => h74.1 x (by rw [hP]; simp [List.mem_reverse.mp hx]))
  have hlow : (e+(d+c/10)/10)/10=0 := by
    rcases hc with hc|hc <;> rcases hd with hd|hd
    all_goals simp only [he7,hc,hd,Nat.reduceDiv,Nat.reduceAdd]
  rw [hlow,he7] at hs
  simp only [Nat.add_zero] at hs
  rw [hs]
  exact following_fifteen_lower f (exitCarry F.reverse 1) hf hk

/-- The four actual incoming edges give a physical fifth at least10 after174169.
The empty suffixes are handled by the actual high reverse-carry requirements. -/
theorem literal_closing_prefix174169_fifth_lower (U V P Z T : List Nat)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V P)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::16::9::T)) :
    ∃ x X, T=x::X ∧ 10≤x := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17416_cut Z (9::T) h75
  cases D with
  | nil => simp [exitCarry] at gD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    have he := phase74_prefix68127_next_upper P E e h74
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he9 : e=9 := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have wT : T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hf := literal_72_74_prefix681279_next_lower U V P F f h72 h73 h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wT
      simp only [List.cons_append] at wT
      cases T with
      | nil => simp at wT
      | cons x X =>
        simp only [List.cons.injEq] at wT
        refine ⟨x,X,rfl,?_⟩
        omega

/-- The incoming phase72 through phase75 edges at each independent original lap. -/
theorem first228_prefix174169_fifth_lower (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16,9]++T) :
    ∃ x X, T=x::X ∧ 10≤x := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+224)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=72 := by dsimp [s]; omega
  have hm1 : (s+1)%76=73 := by dsimp [s]; omega
  have hm2 : (s+2)%76=74 := by dsimp [s]; omega
  have hm3 : (s+3)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have hz : (s+4)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have h72 : Accept fourteenClosing72 (Q s) (Q (s+1)) := by
    simpa only [hm0,fourteenTable72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,fourteenTable73,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h75 : Accept closingOdd (Q (s+3)) (17::4::16::9::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  exact literal_closing_prefix174169_fifth_lower
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75

/-- Composition with the independently checked upper bound keeps the same fifth
cell of the same actual original root. This asserts a necessary interval only. -/
theorem first228_prefix174169_fifth_sharp (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16,9]++T) :
    ∃ x X, T=x::X ∧ 10≤x ∧ x≤15 := by
  obtain ⟨x,X,hT,hx⟩ := first228_prefix174169_fifth_lower Q h k T hroot
  obtain ⟨y,Y,hT',hy⟩ := first228_prefix174169_fifth Q h k T hroot
  have hxy : x=y := (List.cons.inj (hT.symm.trans hT')).1
  exact ⟨x,X,hT,hx,by omega⟩

#print axioms phase74_prefix681279_source
#print axioms literal_72_74_prefix681279_next_lower
#print axioms literal_closing_prefix174169_fifth_lower
#print axioms first228_prefix174169_fifth_lower
#print axioms first228_prefix174169_fifth_sharp
end N228ClosingPrefix17416
