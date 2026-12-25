import P196.N228ClosingPrefix17416.FifthAfterNineStrict
import P196.N228ClosingPrefix174.StrictEven

namespace N228ClosingPrefix17416
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N228ClosingPrefix17415 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- Physical source/shape formulas reused from the staged EighteenSixteenEven source.
private theorem lower_source_six (U T : List Nat) (g : Nat)
    (h : Accept fourteenClosing72 U (10::7::12::10::13::g::T)) :
    ∃ a b c d e f F, U=a::b::c::d::e::f::F := by
  have hn := accepted_length fourteenClosing72 U (10::7::12::10::13::g::T) (by decide) h
  cases U with
  | nil => simp at hn
  | cons a U =>
    cases U with
    | nil => simp at hn
    | cons b U =>
      cases U with
      | nil => simp at hn
      | cons c U =>
        cases U with
        | nil => simp at hn
        | cons d U =>
          cases U with
          | nil => simp at hn
          | cons e U =>
            cases U with
            | nil => simp at hn
            | cons f F => exact ⟨a,b,c,d,e,f,F,rfl⟩

private theorem lower_carry_bound (x r : Nat) (hx : x≤18) (hr : r≤1) :
    (x+r)/10≤1 := by omega

private theorem lower_carry_cases (n : Nat) (hn : n≤1) : n=0 ∨ n=1 := by
  omega

private theorem lower_stable_six_fifteen (x r : Nat) (hx : x=6 ∨ x=15)
    (hr : r≤1) : (x+r)/10=x/10 := by
  rcases hx with rfl|rfl <;> omega

private theorem lower_stable_four_thirteen (x r : Nat) (hx : x=4 ∨ x=13)
    (hr : r≤1) : (x+r)/10=x/10 := by
  rcases hx with rfl|rfl <;> omega


private theorem lower_formula72_six (a b c d e f k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hf : f≤18) (hk : k≤1) :
    prefixFrame fourteenClosing72 [a,b,c,d,e,f] k =
      [(a+1)%10+(8+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(e+(f+k)/10)%10] := by
  have h5 := lower_carry_bound f k hf hk
  have h4 := lower_carry_bound e ((f+k)/10) he h5
  have h3 := lower_carry_bound d ((e+(f+k)/10)/10) hd h4
  have h2 := lower_carry_bound c ((d+(e+(f+k)/10)/10)/10) hc h3
  have h1 := lower_carry_bound b ((c+(d+(e+(f+k)/10)/10)/10)/10) hb h2
  have h0 := lower_carry_bound a ((b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10) ha h1
  have hh : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=1 := lower_carry_cases _ h0
  rcases hh with hh|hh <;> simp [prefixFrame,fourteenClosing72,digits,exitCarry,hh]


private theorem eight_forces_latch (d e f k : Nat)
    (hd : d=4 ∨ d=13) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (h4 : (e+d/10)%10+(d+(e+(f+k)/10)/10)%10=13)
    (h5 : (f+(e+d/10)/10)%10+(e+(f+k)/10)%10=8) :
    e=18 ∧ f=9 ∧ k=0 := by
  have hr : (f+k)/10≤1 := by omega
  have hs : (e+(f+k)/10)/10≤1 := by omega
  have he' : (e=9 ∧ (f+k)/10=0) ∨ e=18 := by
    rcases hd with rfl|rfl <;>
      rcases lower_carry_cases _ hs with hs0|hs1
    · simp only [hs0,Nat.reduceDiv,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at h4
      omega
    · simp only [hs1,Nat.reduceDiv,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at h4
      omega
    · simp only [hs0,Nat.reduceDiv,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at h4
      omega
    · simp only [hs1,Nat.reduceDiv,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at h4
      omega
  have he18 : e=18 := by
    rcases he' with ⟨he9,hr0⟩|he18
    · rw [he9,hr0] at h5
      simp only [Nat.reduceAdd,Nat.reduceMod] at h5
      omega
    · exact he18
  subst e
  have hlow : (18+d/10)/10=1 := by
    rcases hd with rfl|rfl <;> decide
  rw [hlow] at h5
  have hr0 : (f+k)/10=0 := by
    have hcases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
    rcases hcases with h0|h1
    · exact h0
    · rw [h1] at h5
      simp only [Nat.reduceAdd,Nat.reduceMod] at h5
      omega
  rw [hr0] at h5
  simp only [Nat.reduceAdd,Nat.reduceMod] at h5
  have hf9 : f=9 := by omega
  exact ⟨rfl,hf9,by omega⟩

private theorem lower_drop_six (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 1 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero]

/-- The actual phase72 right border and the same finite suffix rule out a
low reverse output carry after the minimal next coefficient8. -/
theorem phase72_prefix1071210138_no_low_exit (U T : List Nat)
    (hT : exitCarry T.reverse 0=0)
    (h : Accept fourteenClosing72 U (10::7::12::10::13::8::T)) : False := by
  obtain ⟨a,b,c,d,e,f,F,rfl⟩ := lower_source_six U T 8 h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hd := h.1 d (by simp)
  have he := h.1 e (by simp)
  have hf := h.1 f (by simp)
  let k := exitCarry F.reverse 1
  let r := (f+k)/10
  let s := (e+r)/10
  let t := (d+s)/10
  let u := (c+t)/10
  let v := (b+u)/10
  let la := (a+1)/10
  let lb := (b+la)/10
  let lc := (c+lb)/10
  let ld := (d+lc)/10
  let le := (e+ld)/10
  have hk : k≤1 := exit_bound F.reverse 1 (by decide)
    (fun p hp => h.1 p (by simp [List.mem_reverse.mp hp]))
  have hr : r≤1 := lower_carry_bound f k hf hk
  have hs : s≤1 := lower_carry_bound e r he hr
  have ht : t≤1 := lower_carry_bound d s hd hs
  have hu : u≤1 := lower_carry_bound c t hc ht
  have hv : v≤1 := lower_carry_bound b u hb hu
  have hla : la≤1 := lower_carry_bound a 1 ha (by decide)
  have hlb : lb≤1 := lower_carry_bound b la hb hla
  have hlc : lc≤1 := lower_carry_bound c lb hc hlb
  have hp := take_window_prefix fourteenClosing72 [a,b,c,d,e,f] F
  have hw := h.2.2.1
  change frameWindow fourteenClosing72 ([a,b,c,d,e,f]++F)=
    []++(10::7::12::10::13::8::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame fourteenClosing72 [a,b,c,d,e,f] k=[10,7,12,10,13,8] := by
    simpa [fourteenClosing72,k] using hp.symm
  rw [lower_formula72_six a b c d e f k ha hb hc hd he hf hk] at hp'
  simp only [List.cons.injEq] at hp'
  have h0 : (a+1)%10+(8+(a+v)/10)=10 := hp'.1
  have h1 : (b+(a+1)/10)%10+(a+(b+u)/10)%10=7 := hp'.2.1
  have h2 : (c+lb)%10+(b+(c+t)/10)%10=12 := hp'.2.2.1
  have h3 : (d+lc)%10+(c+(d+s)/10)%10=10 := hp'.2.2.2.1
  have h4 : (e+ld)%10+(d+(e+r)/10)%10=13 := hp'.2.2.2.2.1
  have h5 : (f+le)%10+(e+r)%10=8 := hp'.2.2.2.2.2.1
  have ha' := FourteenNineFinite.even_head_ten a v ha hv h0
  have hb' := FourteenNineFinite.even_second_seven a b u ha' hb hu h1
  have hlb' : lb=b/10 := by
    dsimp [lb,la]
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> rfl
  have hc' := FourteenNineFinite.even_third_twelve b c t hb' hc ht
    (by simpa only [hlb'] using h2)
  have hlc' : lc=c/10 := lower_stable_six_fifteen c lb hc' hlb
  have hd' := FourteenNineFinite.even_after_six_ten c d s hc' hd hs
    (by simpa only [hlc'] using h3)
  have hld' : ld=d/10 := lower_stable_four_thirteen d lc hd' hlc
  obtain ⟨he18,hf9,hk0⟩ := eight_forces_latch d e f k hd' he hf hk
    (by simpa only [hld',r] using h4)
    (by simpa only [le,hld',r] using h5)
  have hkF : exitCarry F.reverse 1=0 := by simpa only [k] using hk0
  have lowF : (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)/10=1 := by
    change (f+(e+ld)/10)/10=1
    rw [hld',he18,hf9]
    rcases hd' with rfl|rfl <;> decide
  let L : Nat := if exitCarry (a::b::c::d::e::f::F) 1=0 then 0 else 1
  let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse 1=0 then 8 else 9
  have hwin : window (a::b::c::d::e::f::F) 1 1 [L] [B] [] =
      (10::7::12::10::13::8::T)++[5] := by
    have hw := h.2.2.1
    by_cases hl : exitCarry (a::b::c::d::e::f::F) 1=0 <;>
      by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse 1=0
    all_goals simpa only [L,B,frameWindow,fourteenClosing72,hl,hg,
      if_pos,if_neg,List.nil_append] using hw
  have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
  change (window (a::b::c::d::e::f::F) 1 1 [L] [B] []).drop 6 =
    ((10::7::12::10::13::8::T)++[5]).drop 6 at hdrop
  rw [lower_drop_six] at hdrop
  simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
  rw [lowF,hf9,hkF] at hdrop
  simp only [Nat.reduceAdd,Nat.reduceMod] at hdrop
  apply nine_latch_impossible F L hkF
  rw [hdrop]
  simpa [List.reverse_append,exit_append,exitCarry] using hT

private theorem fifteen_forces_eight (g r f k : Nat)
    (hg : g≤18) (hgl : 8≤g) (hr : r≤1) (hk : k≤1)
    (hcell : EarlierFinite.oddCell 1 0 g r f)
    (hs : f%10+(7+(f+k)/10)%10=15) : g=8 ∧ r=0 := by
  have hcarry := hcell.1
  have hgcases : g=8 ∨ g=9 := by omega
  have hrcases : r=0 ∨ r=1 := by omega
  have hkcases : k=0 ∨ k=1 := by omega
  rcases hgcases with rfl|rfl
  · rcases hrcases with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · have hf18 : f=18 := by
        have heq := hcell.2
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at heq
        omega
      subst f
      rcases hkcases with rfl|rfl
      all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hs
      all_goals omega
  · rcases hrcases with rfl|rfl
    · have hf9 : f=9 := by
        have heq := hcell.2
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at heq
        omega
      subst f
      rcases hkcases with rfl|rfl
      all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hs
      all_goals omega
    · simp only [Nat.reduceAdd,Nat.reduceDiv] at hcarry
      omega

/-- The same actual earlier words cannot produce the sixth middle coefficient15. -/
theorem literal_72_74_prefix68127915_impossible (U V P T : List Nat)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V P)
    (h74 : Accept closingEven P (6::8::12::7::9::15::T)) : False := by
  obtain ⟨a,b,c,d,e,f,F,hP,hc,hd,he,hs⟩ := phase74_prefix681279_source P T 15 h74
  obtain ⟨b',c',A,hP',hb',_⟩ :=
    literal_72_74_prefix6812_head_one U V P (7::9::15::T) h72 h73 h74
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
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => h74.1 x (by rw [hP]; simp [List.mem_reverse.mp hx]))
  have hlow : (e+(d+c/10)/10)/10=0 := by
    rcases hc with hc|hc <;> rcases hd with hd|hd
    all_goals simp only [he7,hc,hd,Nat.reduceDiv,Nat.reduceAdd]
    all_goals decide
  rw [hlow,he7] at hs
  simp only [Nat.add_zero] at hs
  obtain ⟨hg8,hr0⟩ := fifteen_forces_eight g (exitCarry G.reverse 0) f
    (exitCarry F.reverse 1) hg hgl hr hk hcell hs.symm
  apply phase72_prefix1071210138_no_low_exit U G hr0
  simpa only [hg8] using h72'

/-- Fifth10 and fifth11 force that impossible middle coefficient on the same words. -/
theorem literal_closing_no_prefix174169_low (U V P Z T : List Nat) (x : Nat)
    (hx : x=10 ∨ x=11)
    (h72 : Accept fourteenClosing72 U V) (h73 : Accept f1 V P)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::16::9::x::T)) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17416_cut Z (9::x::T) h75
  cases D with
  | nil => simp [exitCarry] at gD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun u hu => bD u (by simp [hu])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    have he := phase74_prefix68127_next_upper P E e h74
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he9 : e=9 := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have wE : x::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun u hu => bE u (by simp [hu])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hf := literal_72_74_prefix681279_next_lower U V P F f h72 h73 h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hf15 : f=15 := by rcases hx with hx|hx <;> omega
      subst f
      exact literal_72_74_prefix68127915_impossible U V P F h72 h73 h74

theorem first228_no_prefix174169_low (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (x : Nat) (T : List Nat)
    (hx : x=10 ∨ x=11)
    (hroot : Q (76*k.val)=[17,4,16,9,x]++T) : False := by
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
  have h75 : Accept closingOdd (Q (s+3)) (17::4::16::9::x::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  exact literal_closing_no_prefix174169_low
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T x hx h72 h73 h74 h75

theorem first228_no_prefix17416910 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val)≠[17,4,16,9,10]++T := by
  intro hr
  exact first228_no_prefix174169_low Q h k 10 T (Or.inl rfl) hr

theorem first228_no_prefix17416911 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val)≠[17,4,16,9,11]++T := by
  intro hr
  exact first228_no_prefix174169_low Q h k 11 T (Or.inr rfl) hr

/-- A necessary interval on the actual fifth cell, with no attainability claim. -/
theorem first228_prefix174169_fifth_twelve_fourteen (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16,9]++T) :
    ∃ x X, T=x::X ∧ 12≤x ∧ x≤14 := by
  obtain ⟨x,X,hT,hlo,hhi⟩ := first228_prefix174169_strict_fifth_interval Q h k T hroot
  have hnot : ¬(x=10 ∨ x=11) := by
    intro hx
    apply first228_no_prefix174169_low Q h k x X hx
    simpa only [hT,List.cons_append,List.nil_append] using hroot
  exact ⟨x,X,hT,by omega,hhi⟩

#print axioms phase72_prefix1071210138_no_low_exit
#print axioms literal_72_74_prefix68127915_impossible
#print axioms literal_closing_no_prefix174169_low
#print axioms first228_no_prefix174169_low
#print axioms first228_no_prefix17416910
#print axioms first228_no_prefix17416911
#print axioms first228_prefix174169_fifth_twelve_fourteen
end N228ClosingPrefix17416
