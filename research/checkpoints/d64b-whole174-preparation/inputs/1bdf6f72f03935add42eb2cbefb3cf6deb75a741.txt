import P196.N228ClosingPrefix17415.StrictEven

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem one_carry (x r : Nat) (hx : x≤18) (hr : r≤1) :
    (x+r)/10≤1 := by omega

private theorem fourth_input_checked : ∀ s : Fin 2, ∀ d : Fin 19, ∀ r : Fin 2,
    let c := if s.val=0 then 5 else 14
    (d.val+c/10)%10+(c+(d.val+r.val)/10)%10=7 → d.val=2 ∨ d.val=11 := by
  decide +kernel

private theorem fourth_input (c d r : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (hr : r≤1)
    (hu : (d+c/10)%10+(c+(d+r)/10)%10=7) : d=2 ∨ d=11 := by
  rcases hc with rfl|rfl
  · exact fourth_input_checked ⟨0,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ hu
  · exact fourth_input_checked ⟨1,by decide⟩ ⟨d,by omega⟩ ⟨r,by omega⟩ hu

private theorem middle_seven_checked : ∀ s : Fin 2, ∀ e : Fin 19, ∀ p : Fin 2,
    let d := if s.val=0 then 2 else 11
    (e.val+d/10)%10+(d+(e.val+p.val)/10)%10=7 →
      e.val=5 ∨ e.val=14 := by
  decide +kernel

private theorem middle_seven (d e p : Nat)
    (hd : d=2 ∨ d=11) (he : e≤18) (hp : p≤1)
    (hv : (e+d/10)%10+(d+(e+p)/10)%10=7) : e=5 ∨ e=14 := by
  rcases hd with rfl|rfl
  · exact middle_seven_checked ⟨0,by decide⟩ ⟨e,by omega⟩ ⟨p,by omega⟩ hv
  · exact middle_seven_checked ⟨1,by decide⟩ ⟨e,by omega⟩ ⟨p,by omega⟩ hv

private theorem source_values (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=7) :
    (d=2 ∨ d=11) ∧ (e=5 ∨ e=14) := by
  have hfk := one_carry f k hf hk
  have hef := one_carry e ((f+k)/10) he hfk
  have hde := one_carry d ((e+(f+k)/10)/10) hd hef
  have hd' := fourth_input c d ((e+(f+k)/10)/10) hc hd hef hu
  have hlow : (d+c/10)/10=d/10 := by
    rcases hc with rfl|rfl <;> rcases hd' with rfl|rfl <;> rfl
  rw [hlow] at hv
  exact ⟨hd',middle_seven d e ((f+k)/10) hd' he hfk hv⟩

private theorem source_four_end_checked : ∀ s : Fin 2, ∀ f : Fin 19, ∀ k : Fin 2,
    let e := if s.val=0 then 5 else 14
    (f.val+e/10)%10+(e+(f.val+k.val)/10)%10=4 →
      e=14 ∧ f.val=9 ∧ k.val=0 := by
  decide +kernel

private theorem source_five_end_checked : ∀ s : Fin 2, ∀ f : Fin 19, ∀ k : Fin 2,
    let e := if s.val=0 then 5 else 14
    (f.val+e/10)%10+(e+(f.val+k.val)/10)%10=5 →
      f.val=0 ∨ (e=14 ∧ f.val=9 ∧ k.val=1) := by
  decide +kernel

private theorem source_four (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=7)
    (hs : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=4) :
    e=14 ∧ f=9 ∧ k=0 := by
  obtain ⟨hd',he'⟩ := source_values c d e f k hc hd he hf hk hu hv
  have hlow : (e+(d+c/10)/10)/10=e/10 := by
    rcases hc with rfl|rfl <;> rcases hd' with rfl|rfl <;>
      rcases he' with rfl|rfl <;> rfl
  rw [hlow] at hs
  rcases he' with rfl|rfl
  · exact source_four_end_checked ⟨0,by decide⟩ ⟨f,by omega⟩ ⟨k,by omega⟩ hs
  · exact source_four_end_checked ⟨1,by decide⟩ ⟨f,by omega⟩ ⟨k,by omega⟩ hs

private theorem source_five (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=7)
    (hs : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=5) :
    f=0 ∨ (e=14 ∧ f=9 ∧ k=1) := by
  obtain ⟨hd',he'⟩ := source_values c d e f k hc hd he hf hk hu hv
  have hlow : (e+(d+c/10)/10)/10=e/10 := by
    rcases hc with rfl|rfl <;> rcases hd' with rfl|rfl <;>
      rcases he' with rfl|rfl <;> rfl
  rw [hlow] at hs
  rcases he' with rfl|rfl
  · exact source_five_end_checked ⟨0,by decide⟩ ⟨f,by omega⟩ ⟨k,by omega⟩ hs
  · exact source_five_end_checked ⟨1,by decide⟩ ⟨f,by omega⟩ ⟨k,by omega⟩ hs

private theorem suffix_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

private theorem suffix_drop_six (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

private structure SourceData (P M : List Nat) (s : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  tail : List Nat
  source_eq : P=[a,b,c,d,e,f]++tail
  bounded_tail : bounded tail
  tail_length : tail.length=M.length
  third : c=5 ∨ c=14
  d_bound : d≤18
  e_bound : e≤18
  f_bound : f≤18
  low_bound : (d+c/10)/10≤1
  high_bound : exitCarry tail.reverse 1≤1
  output_u : (d+c/10)%10+(c+(d+(e+(f+exitCarry tail.reverse 1)/10)/10)/10)%10=7
  output_v : (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry tail.reverse 1)/10)/10)%10=7
  output_s : (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry tail.reverse 1)/10)%10=s
  suffix_window :
    window tail ((f+(e+(d+c/10)/10)/10)/10) 1
      [if exitCarry tail ((f+(e+(d+c/10)/10)/10)/10)=0 then 0 else 1]
      [(f+exitCarry tail.reverse 1)%10] []=M++[2]

private theorem source_pair_bound (a b : Nat) (ha : a≤18) (hb : b≤18) :
    (b+a/10)/10≤1 := by
  have ha' : a/10≤1 := by omega
  exact one_carry b (a/10) hb ha'

private theorem source_third_stable (c u : Nat)
    (hc : c=5 ∨ c=14) (hu : u≤1) : (c+u)/10=c/10 := by
  rcases hc with rfl|rfl <;> omega

private theorem source_fourth_bound (c d : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) : (d+c/10)/10≤1 := by
  rcases hc with rfl|rfl <;> omega

private theorem actual_source_data (P M : List Nat) (s : Nat)
    (h : Accept closingEven P (6::8::12::7::7::s::M)) : Nonempty (SourceData P M s) := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::7::s::M) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::7::s::M) (by decide) h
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
        have bF : bounded F := fun x hx => h.1 x (by simp [hx])
        have hk : exitCarry F.reverse 1≤1 := exit_bound _ 1 (by decide)
          (fun x hx => bF x (List.mem_reverse.mp hx))
        have hab : (b+a/10)/10≤1 := source_pair_bound a b ha hb
        have hlow : (c+(b+a/10)/10)/10=c/10 :=
          source_third_stable c ((b+a/10)/10) hc hab
        have hld : (d+c/10)/10≤1 := source_fourth_bound c d hc hd
        have hp := take_window_prefix closingEven [a,b,c,d,e,f] F
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,c,d,e,f]++F) =
          []++(6::8::12::7::7::s::M)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,7,s] := by
          simpa [closingEven] using hp.symm
        have hform := suffix_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,7,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        let L : Nat := if exitCarry (a::b::c::d::e::f::F) 0=0 then 0 else 1
        let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse 1=0 then 5 else 6
        have hwin : window (a::b::c::d::e::f::F) 0 1 [L] [B] [] =
            (6::8::12::7::7::s::M)++[2] := by
          have hw := h.2.2.1
          by_cases hl : exitCarry (a::b::c::d::e::f::F) 0=0 <;>
            by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse 1=0
          all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
            if_pos,if_neg,List.nil_append] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
        change (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
          ((6::8::12::7::7::s::M)++[2]).drop 6 at hdrop
        rw [suffix_drop_six] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow] at hdrop
        have hlexit : exitCarry (a::b::c::d::e::f::F) 0 =
            exitCarry F ((f+(e+(d+c/10)/10)/10)/10) := by
          simp only [exitCarry,Nat.add_zero]
          rw [hlow]
        simp only [L,hlexit] at hdrop
        have hlength : F.length=M.length :=
          Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
            (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hlen.symm)))))
        exact ⟨⟨a,b,c,d,e,f,F,rfl,bF,hlength,hc,hd,he,hf,hld,hk,
          hform.1.symm,hform.2.1.symm,hform.2.2.1.symm,hdrop⟩⟩

/-- The retained state concerns the same finite phase74 suffix and its physical border. -/
def FourteenTenState (F M : List Nat) : Prop :=
  bounded F ∧ F.length=M.length ∧
    ∃ lo, lo≤1 ∧ (lo=1 → exitCarry F.reverse 1=1) ∧
      window F lo 1 [if exitCarry F lo=0 then 0 else 1]
        [if lo=0 then exitCarry F.reverse 1 else 0] []=M++[2]

/-- The minimal middle coefficient4 forces the checked nine-latch source state. -/
theorem phase74_prefix6812774_suffix (P M : List Nat)
    (h : Accept closingEven P (6::8::12::7::7::4::M)) :
    ∃ A F L, P=A++F ∧ A.length=6 ∧ bounded F ∧ exitCarry F.reverse 1=0 ∧
      window F 1 1 [L] [9] []=M++[2] := by
  obtain ⟨d⟩ := actual_source_data P M 4 h
  obtain ⟨he,hf,hk⟩ := source_four d.c d.d d.e d.f (exitCarry d.tail.reverse 1)
    d.third d.d_bound d.e_bound d.f_bound d.high_bound d.output_u d.output_v d.output_s
  have hl : (d.e+(d.d+d.c/10)/10)/10=1 := by
    have hb := d.low_bound
    omega
  have hw := d.suffix_window
  rw [he,hf,hk] at hw
  have hl' : (14+(d.d+d.c/10)/10)/10=1 := by simpa [he] using hl
  simp only [hl',Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hw
  exact ⟨[d.a,d.b,d.c,d.d,d.e,d.f],d.tail,
    if exitCarry d.tail 1=0 then 0 else 1,d.source_eq,by rfl,d.bounded_tail,hk,hw⟩

theorem phase74_prefix6812775_suffix (P M : List Nat)
    (h : Accept closingEven P (6::8::12::7::7::5::M)) :
    ∃ A F, P=A++F ∧ A.length=6 ∧ FourteenTenState F M := by
  obtain ⟨d⟩ := actual_source_data P M 5 h
  have hc := source_five d.c d.d d.e d.f (exitCarry d.tail.reverse 1)
    d.third d.d_bound d.e_bound d.f_bound d.high_bound d.output_u d.output_v d.output_s
  refine ⟨[d.a,d.b,d.c,d.d,d.e,d.f],d.tail,d.source_eq,by rfl,
    d.bounded_tail,d.tail_length,?_⟩
  rcases hc with hf|⟨he,hf,hk⟩
  · have hl : (d.e+(d.d+d.c/10)/10)/10≤1 := by
      have hb := d.low_bound
      have he := d.e_bound
      omega
    have hz : (0+(d.e+(d.d+d.c/10)/10)/10)/10=0 := by omega
    have hk := d.high_bound
    have hmod : (0+exitCarry d.tail.reverse 1)%10=exitCarry d.tail.reverse 1 := by omega
    have hw := d.suffix_window
    rw [hf,hz,hmod] at hw
    refine ⟨0,by decide,by omega,?_⟩
    simpa only [if_pos rfl] using hw
  · have hl : (14+(d.d+d.c/10)/10)/10=1 := by
      have hb := d.low_bound
      omega
    have hw := d.suffix_window
    rw [he,hf,hk] at hw
    simp only [hl,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hw
    refine ⟨1,by decide,fun _ => hk,?_⟩
    simpa only [Nat.one_ne_zero,if_false] using hw

private theorem window_head_lower (F : List Nat) (lo hi L B : Nat) :
    B≤(window F lo hi [L] [B] []).headD 0 := by
  cases F with
  | nil =>
    simpa [window,digits,exitCarry] using (show B≤L+B by omega)
  | cons g G =>
    simpa only [N152CarrySeparation.NeutralEvenBarrier.window_cons,List.headD_cons]
      using (show B≤(g+lo)%10+B by omega)

/-- The same source suffix gives the next middle coefficient, including the physical border2. -/
theorem fourteen_nine_middle_next (F : List Nat) (L u : Nat) (V : List Nat)
    (bF : bounded F) (hk : exitCarry F.reverse 1=0) (hu : 10≤u)
    (hw : window F 1 1 [L] [9] []=(u::V)++[2]) :
    u≤(V++[2]).headD 0+10 := by
  cases F with
  | nil => simp [exitCarry] at hk
  | cons g G =>
    have bg := bF g (by simp)
    have bG : bounded G := fun x hx => bF x (by simp [hx])
    have hG : exitCarry G.reverse 1≤1 := exit_bound _ 1 (by decide)
      (fun x hx => bG x (List.mem_reverse.mp hx))
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hk
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at hw
    simp only [List.cons_append,List.cons.injEq] at hw
    have hm : (g+exitCarry G.reverse 1)%10=g+exitCarry G.reverse 1 := by omega
    have hnext := window_head_lower G ((g+1)/10) 1 L ((g+exitCarry G.reverse 1)%10)
    rw [hw.2,hm] at hnext
    omega

/-- Only76 bounded scalar cases are checked here; this is not a prefix-discovery computation. -/
private theorem near_step_checked :
    ∀ lo : Fin 2, ∀ g : Fin 19, ∀ h : Fin 2,
      (lo.val=1 → (g.val+h.val)/10=1) →
      let u := (g.val+lo.val)%10+
        (if lo.val=0 then (g.val+h.val)/10 else 0)
      u≤9 → u≤(g.val+h.val)%10+1 ∧
        (u=(g.val+h.val)%10+1 → (g.val+lo.val)/10=1 ∧ h.val=0) := by
  decide +kernel

private theorem near_step (lo g h : Nat) (hlo : lo≤1) (hg : g≤18) (hh : h≤1)
    (hk : lo=1 → (g+h)/10=1) :
    let u := (g+lo)%10+(if lo=0 then (g+h)/10 else 0)
    u≤9 → u≤(g+h)%10+1 ∧ (u=(g+h)%10+1 → (g+lo)/10=1 ∧ h=0) := by
  exact near_step_checked ⟨lo,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ hk

theorem fourteen_ten_middle_nonempty (F M : List Nat)
    (h : FourteenTenState F M) : M≠[] := by
  intro hm
  obtain ⟨bF,hlen,lo,hlo,hmode,hw⟩ := h
  have hf : F=[] := by
    apply List.length_eq_zero.mp
    simpa [hm] using hlen
  subst F
  rcases (show lo=0 ∨ lo=1 by omega) with rfl|rfl
  all_goals simp [hm,window,digits,exitCarry] at hw

/-- Equality in the adjacent middle bound would enter the checked finite nine latch. -/
theorem fourteen_ten_middle_pair (F M : List Nat) (u v : Nat) (T : List Nat)
    (h : FourteenTenState F M) (hout : M++[2]=u::v::T) (hu_bound : u≤9) :
    u≤v+1 ∧ (exitCarry T.reverse 0=0 → u<v+1) := by
  obtain ⟨bF,_,lo,hlo,hmode,hw⟩ := h
  rw [hout] at hw
  cases F with
  | nil =>
    have hn := congrArg List.length hw
    simp [window,digits,exitCarry] at hn
  | cons g G =>
    have bg := bF g (by simp)
    have bG : bounded G := fun x hx => bF x (by simp [hx])
    have hG : exitCarry G.reverse 1≤1 := exit_bound _ 1 (by decide)
      (fun x hx => bG x (List.mem_reverse.mp hx))
    have hmode' : lo=1 → (g+exitCarry G.reverse 1)/10=1 := by
      intro hl
      simpa only [N152CarrySeparation.TerminalPrefixProduct.high_cons] using hmode hl
    have hs0 := near_step lo g (exitCarry G.reverse 1) hlo bg hG hmode'
    dsimp only at hs0
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons,
      N152CarrySeparation.NeutralEvenBarrier.window_cons] at hw
    simp only [List.cons.injEq] at hw
    have hs := hs0 (by omega)
    let L : Nat := if exitCarry (g::G) lo=0 then 0 else 1
    have hrest : window G ((g+lo)/10) 1 [L]
        [(g+exitCarry G.reverse 1)%10] []=v::T := by
      simpa only [L] using hw.2
    have hhead := window_head_lower G ((g+lo)/10) 1 L ((g+exitCarry G.reverse 1)%10)
    rw [hrest] at hhead
    simp only [List.headD_cons] at hhead
    have hbound : u≤v+1 := by omega
    refine ⟨hbound,?_⟩
    intro hT
    apply Classical.byContradiction
    intro hn
    have heq : u=v+1 := by omega
    have hc : (g+lo)%10+
        (if lo=0 then (g+exitCarry G.reverse 1)/10 else 0)
          =(g+exitCarry G.reverse 1)%10+1 := by omega
    obtain ⟨hlo1,hG0⟩ := hs.2 hc
    have hv : v=(g+exitCarry G.reverse 1)%10 := by omega
    cases G with
    | nil => simp [exitCarry] at hG0
    | cons q H =>
      have bq := bG q (by simp)
      have bH : bounded H := fun x hx => bG x (by simp [hx])
      have hH : exitCarry H.reverse 1≤1 := exit_bound _ 1 (by decide)
        (fun x hx => bH x (List.mem_reverse.mp hx))
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hG0
      rw [hlo1,N152CarrySeparation.NeutralEvenBarrier.window_cons] at hrest
      simp only [List.cons.injEq] at hrest
      have hq : q=9 := by omega
      have hk : exitCarry H.reverse 1=0 := by omega
      subst q
      have htail : window H 1 1 [L] [9] []=T := by
        simpa only [hk,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
          using hrest.2
      apply nine_latch_impossible H L hk
      rw [htail]
      exact hT

/-- The same actual phase74 source has the exact fifth and sixth cells needed
by the earlier-edge obstruction. No independent preimage is substituted. -/
theorem phase74_prefix6812774_source (P M : List Nat)
    (h : Accept closingEven P (6::8::12::7::7::4::M)) :
    ∃ a b c d F, P=[a,b,c,d,14,9]++F ∧
      (c=5 ∨ c=14) ∧ (d=2 ∨ d=11) ∧ exitCarry F.reverse 1=0 := by
  obtain ⟨q⟩ := actual_source_data P M 4 h
  have hv := source_values q.c q.d q.e q.f (exitCarry q.tail.reverse 1)
    q.third q.d_bound q.e_bound q.f_bound q.high_bound q.output_u q.output_v
  obtain ⟨he,hf,hk⟩ := source_four q.c q.d q.e q.f (exitCarry q.tail.reverse 1)
    q.third q.d_bound q.e_bound q.f_bound q.high_bound q.output_u q.output_v q.output_s
  refine ⟨q.a,q.b,q.c,q.d,q.tail,?_,q.third,hv.1,hk⟩
  simpa only [he,hf] using q.source_eq

#print axioms phase74_prefix6812774_source

/-- The same actual phase74 word supplies all six source cells and one
correlated remaining carry for the middle ending in five. -/
theorem phase74_prefix6812775_source (P M : List Nat)
    (h : Accept closingEven P (6::8::12::7::7::5::M)) :
    ∃ a b c d e f F, P=[a,b,c,d,e,f]++F ∧
      (c=5 ∨ c=14) ∧ (d=2 ∨ d=11) ∧ (e=5 ∨ e=14) ∧
      (f=0 ∨ (e=14 ∧ f=9 ∧ exitCarry F.reverse 1=1)) := by
  obtain ⟨q⟩ := actual_source_data P M 5 h
  have hv := source_values q.c q.d q.e q.f (exitCarry q.tail.reverse 1)
    q.third q.d_bound q.e_bound q.f_bound q.high_bound q.output_u q.output_v
  have hf := source_five q.c q.d q.e q.f (exitCarry q.tail.reverse 1)
    q.third q.d_bound q.e_bound q.f_bound q.high_bound q.output_u q.output_v q.output_s
  exact ⟨q.a,q.b,q.c,q.d,q.e,q.f,q.tail,q.source_eq,q.third,hv.1,hv.2,hf⟩

#print axioms phase74_prefix6812775_source

#print axioms phase74_prefix6812774_suffix
#print axioms phase74_prefix6812775_suffix
#print axioms fourteen_nine_middle_next
#print axioms fourteen_ten_middle_nonempty
#print axioms fourteen_ten_middle_pair
end N228ClosingPrefix17415
