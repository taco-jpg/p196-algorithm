import P196.N228ClosingPrefix17415.FourteenEarlier
import P196.N228ClosingPrefix17415.FourteenNineScalars

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem carry_bound (x r : Nat) (hx : x≤18) (hr : r≤1) :
    (x+r)/10≤1 := by omega

private theorem mod_sum_upper (x y B : Nat) (hy : y≤B) :
    x%10+y≤9+B := by
  have hm := Nat.mod_lt x (by decide : 0<10)
  omega

private theorem mod_sum_lower (x y B : Nat) (hy : B≤y) :
    B≤x%10+y := by omega

private theorem residue_zero_nine (x r : Nat) (hr : r≤1)
    (hx : x=0 ∨ (x=9 ∧ r=1)) : (x+r)%10≤1 := by
  rcases hx with rfl|⟨rfl,rfl⟩ <;> omega

private theorem residue_six_fifteen (x r : Nat) (hr : r≤1)
    (hx : x=6 ∨ x=15) : (x+r)%10≤7 := by
  rcases hx with rfl|rfl <;> omega

private theorem residue_five_fourteen (x r : Nat) (hr : r≤1)
    (hx : x=5 ∨ x=14) : 4≤(x+r)%10 := by
  rcases hx with rfl|rfl <;> omega

private theorem residue_four_thirteen (x r : Nat) (hr : r≤1)
    (hx : x=4 ∨ x=13) : (x+r)%10≤5 := by
  rcases hx with rfl|rfl <;> omega

private theorem residue_nine_eighteen (x r : Nat) (hr : r≤1)
    (hx : (x=9 ∧ r=0) ∨ x=18) : 8≤(x+r)%10 := by
  rcases hx with ⟨rfl,rfl⟩|rfl <;> omega

private theorem low_five_fourteen (x l : Nat) (hl : l≤1)
    (hx : x=5 ∨ x=14) : (x+l)/10=x/10 := by
  rcases hx with rfl|rfl <;> omega

private theorem low_six_fifteen (x l : Nat) (hl : l≤1)
    (hx : x=6 ∨ x=15) : (x+l)/10=x/10 := by
  rcases hx with rfl|rfl <;> omega

/-- Six necessary scalar consequences, preserving one common set of carries. -/
private theorem even_five_scalar (a b c d e k x y z w : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (he : e≤18) (hk : k≤1)
    (h0 : (a+1)%10+(8+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10)=10)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=x)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=y)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+k)/10)/10)%10=z)
    (h4 : (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+k)/10)%10=w) :
    (x=7 → y≤16) ∧
    (x=3 → y=2 → z≤10) ∧
    (x=3 → y=7 → 4≤z) ∧
    (x=3 → y=7 → z=5 → w≤10) ∧
    (x=7 → y=12 → z=10 → w≤14) ∧
    (x=7 → y=12 → z=15 → 8≤w) := by
  let r := (e+k)/10
  let s := (d+r)/10
  let t := (c+s)/10
  let u := (b+t)/10
  let la := (a+1)/10
  let lb := (b+la)/10
  let lc := (c+lb)/10
  let ld := (d+lc)/10
  have hr : r≤1 := carry_bound e k he hk
  have hs : s≤1 := carry_bound d r hd hr
  have ht : t≤1 := carry_bound c s hc hs
  have hu : u≤1 := carry_bound b t hb ht
  have hla : la≤1 := carry_bound a 1 ha (by decide)
  have hlb : lb≤1 := carry_bound b la hb hla
  have ha' := FourteenNineFinite.even_head_ten a u ha hu h0
  have h1' : (b+(a+1)/10)%10+(a+(b+t)/10)%10=x := h1
  have h2' : (c+lb)%10+(b+(c+s)/10)%10=y := h2
  have h3' : (d+lc)%10+(c+(d+r)/10)%10=z := h3
  have h4' : (e+ld)%10+(d+r)%10=w := h4
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro hx
    have hb' := FourteenNineFinite.even_second_seven a b t ha' hb ht
      (by simpa only [hx] using h1')
    have hm := residue_six_fifteen b t ht hb'
    calc
      y = (c+lb)%10+(b+t)%10 := h2'.symm
      _ ≤16 := mod_sum_upper (c+lb) ((b+t)%10) 7 hm
  · intro hx hy
    have hb' := FourteenNineFinite.even_second_three a b t ha' hb ht
      (by simpa only [hx] using h1')
    have hlb' : lb=b/10 := by
      dsimp [lb,la]
      rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> rfl
    have hc' := FourteenNineFinite.even_third_two b c s hb' hc hs
      (by simpa only [hlb',hy] using h2')
    have hm := residue_zero_nine c s hs hc'
    calc
      z = (d+lc)%10+(c+s)%10 := h3'.symm
      _ ≤10 := mod_sum_upper (d+lc) ((c+s)%10) 1 hm
  · intro hx hy
    have hb' := FourteenNineFinite.even_second_three a b t ha' hb ht
      (by simpa only [hx] using h1')
    have hlb' : lb=b/10 := by
      dsimp [lb,la]
      rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> rfl
    have hc' := FourteenNineFinite.even_third_seven b c s hb' hc hs
      (by simpa only [hlb',hy] using h2')
    have hm := residue_five_fourteen c s hs hc'
    calc
      4 ≤ (d+lc)%10+(c+s)%10 := mod_sum_lower (d+lc) ((c+s)%10) 4 hm
      _ = z := h3'
  · intro hx hy hz
    have hb' := FourteenNineFinite.even_second_three a b t ha' hb ht
      (by simpa only [hx] using h1')
    have hlb' : lb=b/10 := by
      dsimp [lb,la]
      rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> rfl
    have hc' := FourteenNineFinite.even_third_seven b c s hb' hc hs
      (by simpa only [hlb',hy] using h2')
    have hlc : lc=c/10 := low_five_fourteen c lb hlb hc'
    have hd' := FourteenNineFinite.even_after_five_five c d r hc' hd hr
      (by simpa only [hlc,hz] using h3')
    have hm := residue_zero_nine d r hr hd'
    calc
      w = (e+ld)%10+(d+r)%10 := h4'.symm
      _ ≤10 := mod_sum_upper (e+ld) ((d+r)%10) 1 hm
  · intro hx hy hz
    have hb' := FourteenNineFinite.even_second_seven a b t ha' hb ht
      (by simpa only [hx] using h1')
    have hlb' : lb=b/10 := by
      dsimp [lb,la]
      rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> rfl
    have hc' := FourteenNineFinite.even_third_twelve b c s hb' hc hs
      (by simpa only [hlb',hy] using h2')
    have hlc : lc=c/10 := low_six_fifteen c lb hlb hc'
    have hd' := FourteenNineFinite.even_after_six_ten c d r hc' hd hr
      (by simpa only [hlc,hz] using h3')
    have hm := residue_four_thirteen d r hr hd'
    calc
      w = (e+ld)%10+(d+r)%10 := h4'.symm
      _ ≤14 := mod_sum_upper (e+ld) ((d+r)%10) 5 hm
  · intro hx hy hz
    have hb' := FourteenNineFinite.even_second_seven a b t ha' hb ht
      (by simpa only [hx] using h1')
    have hlb' : lb=b/10 := by
      dsimp [lb,la]
      rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> rfl
    have hc' := FourteenNineFinite.even_third_twelve b c s hb' hc hs
      (by simpa only [hlb',hy] using h2')
    have hlc : lc=c/10 := low_six_fifteen c lb hlb hc'
    have hd' := FourteenNineFinite.even_after_six_fifteen c d r hc' hd hr
      (by simpa only [hlc,hz] using h3')
    have hm := residue_nine_eighteen d r hr hd'
    calc
      8 ≤ (e+ld)%10+(d+r)%10 := mod_sum_lower (e+ld) ((d+r)%10) 8 hm
      _ = w := h4'

private theorem earlier_source_five (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (v w x y z : Nat)
    (gf : Geometry f) (h : Accept f P (v::w::x::y::z::T)) :
    ∃ a b c d e A, P=a::b::c::d::e::A := by
  have hn := accepted_length f P (v::w::x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c P =>
        cases P with
        | nil => simp at hn
        | cons d P =>
          cases P with
          | nil => simp at hn
          | cons e A => exact ⟨a,b,c,d,e,A,rfl⟩

private theorem formula72_five (a b c d e k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (he : e≤18) (hk : k≤1) :
    prefixFrame fourteenClosing72 [a,b,c,d,e] k =
      [(a+1)%10+(8+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+k)/10)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+k)/10)%10] := by
  have h4 := carry_bound e k he hk
  have h3 := carry_bound d ((e+k)/10) hd h4
  have h2 := carry_bound c ((d+(e+k)/10)/10) hc h3
  have h1 := carry_bound b ((c+(d+(e+k)/10)/10)/10) hb h2
  have h0 := carry_bound a ((b+(c+(d+(e+k)/10)/10)/10)/10) ha h1
  have hh : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;> simp [prefixFrame,fourteenClosing72,digits,exitCarry,hh]

/-- All six inequalities describe the same actual phase72 output and finite suffix. -/
theorem fourteen_nine_phase72_bounds (U T : List Nat) (x y z w : Nat)
    (h : Accept fourteenClosing72 U (10::x::y::z::w::T)) :
    (x=7 → y≤16) ∧
    (x=3 → y=2 → z≤10) ∧
    (x=3 → y=7 → 4≤z) ∧
    (x=3 → y=7 → z=5 → w≤10) ∧
    (x=7 → y=12 → z=10 → w≤14) ∧
    (x=7 → y=12 → z=15 → 8≤w) := by
  obtain ⟨a,b,c,d,e,A,rfl⟩ :=
    earlier_source_five fourteenClosing72 U T 10 x y z w (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hd := h.1 d (by simp)
  have he := h.1 e (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun q hq => h.1 q (by simp [List.mem_reverse.mp hq]))
  have hp := take_window_prefix fourteenClosing72 [a,b,c,d,e] A
  have hw := h.2.2.1
  change frameWindow fourteenClosing72 ([a,b,c,d,e]++A)=
    []++(10::x::y::z::w::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame fourteenClosing72 [a,b,c,d,e] (exitCarry A.reverse 1)=
      [10,x,y,z,w] := by
    simpa [fourteenClosing72] using hp.symm
  rw [formula72_five a b c d e _ ha hb hc hd he hk] at hp'
  simp only [List.cons.injEq] at hp'
  exact even_five_scalar a b c d e (exitCarry A.reverse 1) x y z w
    ha hb hc hd he hk hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.1

#print axioms fourteen_nine_phase72_bounds
end N228ClosingPrefix17415
