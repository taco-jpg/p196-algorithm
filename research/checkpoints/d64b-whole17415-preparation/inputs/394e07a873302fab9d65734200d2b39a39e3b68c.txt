import P196.N228ClosingPrefix17415.FourteenNineEven

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem fifth_thirteen_checked : ∀ j : Fin 2, ∀ e : Fin 19, ∀ r : Fin 2,
    let d : Nat := if j.val=0 then 4 else 13
    (e.val+d/10)%10+(d+(e.val+r.val)/10)%10=13 →
      (e.val=9 ∧ r.val=0) ∨ e.val=18 := by
  decide +kernel

private theorem fifth_thirteen (d e r : Nat) (hd : d=4 ∨ d=13)
    (he : e≤18) (hr : r≤1)
    (h : (e+d/10)%10+(d+(e+r)/10)%10=13) :
    (e=9 ∧ r=0) ∨ e=18 := by
  rcases hd with rfl|rfl
  · exact fifth_thirteen_checked ⟨0,by decide⟩ ⟨e,by omega⟩ ⟨r,by omega⟩ h
  · exact fifth_thirteen_checked ⟨1,by decide⟩ ⟨e,by omega⟩ ⟨r,by omega⟩ h

private theorem source_six (U T : List Nat) (g : Nat)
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

private theorem carry_bound (x r : Nat) (hx : x≤18) (hr : r≤1) :
    (x+r)/10≤1 := by omega

private theorem carry_cases (n : Nat) (hn : n≤1) : n=0 ∨ n=1 := by
  omega

private theorem stable_six_fifteen (x r : Nat) (hx : x=6 ∨ x=15)
    (hr : r≤1) : (x+r)/10=x/10 := by
  rcases hx with rfl|rfl <;> omega

private theorem stable_four_thirteen (x r : Nat) (hx : x=4 ∨ x=13)
    (hr : r≤1) : (x+r)/10=x/10 := by
  rcases hx with rfl|rfl <;> omega

private theorem fifth_remainder_lower (e r : Nat) (hr : r≤1)
    (he : (e=9 ∧ r=0) ∨ e=18) : 8≤(e+r)%10 := by
  rcases he with ⟨rfl,rfl⟩|rfl
  · decide
  · omega

private theorem lower_from_sum (x y g : Nat) (hy : 8≤y)
    (hsum : x+y=g) : 8≤g := by
  omega

private theorem formula72_six (a b c d e f k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hf : f≤18) (hk : k≤1) :
    prefixFrame fourteenClosing72 [a,b,c,d,e,f] k =
      [(a+1)%10+(8+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(e+(f+k)/10)%10] := by
  have h5 := carry_bound f k hf hk
  have h4 := carry_bound e ((f+k)/10) he h5
  have h3 := carry_bound d ((e+(f+k)/10)/10) hd h4
  have h2 := carry_bound c ((d+(e+(f+k)/10)/10)/10) hc h3
  have h1 := carry_bound b ((c+(d+(e+(f+k)/10)/10)/10)/10) hb h2
  have h0 := carry_bound a ((b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10) ha h1
  have hh : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=1 := carry_cases _ h0
  rcases hh with hh|hh <;> simp [prefixFrame,fourteenClosing72,digits,exitCarry,hh]

/-- An actual phase72 image beginning10,7,12,10,13 has next coefficient at least8. -/
theorem phase72_prefix107121013_next_lower (U T : List Nat) (g : Nat)
    (h : Accept fourteenClosing72 U (10::7::12::10::13::g::T)) : 8≤g := by
  obtain ⟨a,b,c,d,e,f,F,rfl⟩ := source_six U T g h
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
  have hr : r≤1 := carry_bound f k hf hk
  have hs : s≤1 := carry_bound e r he hr
  have ht : t≤1 := carry_bound d s hd hs
  have hu : u≤1 := carry_bound c t hc ht
  have hv : v≤1 := carry_bound b u hb hu
  have hla : la≤1 := carry_bound a 1 ha (by decide)
  have hlb : lb≤1 := carry_bound b la hb hla
  have hlc : lc≤1 := carry_bound c lb hc hlb
  have hp := take_window_prefix fourteenClosing72 [a,b,c,d,e,f] F
  have hw := h.2.2.1
  change frameWindow fourteenClosing72 ([a,b,c,d,e,f]++F)=
    []++(10::7::12::10::13::g::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame fourteenClosing72 [a,b,c,d,e,f] k=[10,7,12,10,13,g] := by
    simpa [fourteenClosing72,k] using hp.symm
  rw [formula72_six a b c d e f k ha hb hc hd he hf hk] at hp'
  simp only [List.cons.injEq] at hp'
  have h0 : (a+1)%10+(8+(a+v)/10)=10 := hp'.1
  have h1 : (b+(a+1)/10)%10+(a+(b+u)/10)%10=7 := hp'.2.1
  have h2 : (c+lb)%10+(b+(c+t)/10)%10=12 := hp'.2.2.1
  have h3 : (d+lc)%10+(c+(d+s)/10)%10=10 := hp'.2.2.2.1
  have h4 : (e+ld)%10+(d+(e+r)/10)%10=13 := hp'.2.2.2.2.1
  have h5 : (f+le)%10+(e+r)%10=g := hp'.2.2.2.2.2.1
  have ha' := FourteenNineFinite.even_head_ten a v ha hv h0
  have hb' := FourteenNineFinite.even_second_seven a b u ha' hb hu h1
  have hlb' : lb=b/10 := stable_six_fifteen b la hb' hla
  have hc' := FourteenNineFinite.even_third_twelve b c t hb' hc ht
    (by simpa only [hlb'] using h2)
  have hlc' : lc=c/10 := stable_six_fifteen c lb hc' hlb
  have hd' := FourteenNineFinite.even_after_six_ten c d s hc' hd hs
    (by simpa only [hlc'] using h3)
  have hld' : ld=d/10 := stable_four_thirteen d lc hd' hlc
  have he' := fifth_thirteen d e r hd' he hr
    (by simpa only [hld'] using h4)
  have lower : 8≤(e+r)%10 := fifth_remainder_lower e r hr he'
  exact lower_from_sum ((f+le)%10) ((e+r)%10) g lower h5

#print axioms phase72_prefix107121013_next_lower
end N228ClosingPrefix17415
