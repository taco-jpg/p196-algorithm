import P196.W20ScalarT240.Terminal11SixFourFifthActual
import P196.W20ScalarT240.Terminal17RemainingFutureActual
import P196.W20ScalarT240.Terminal21TripleFutureActual

/-! The same phase23 carry excludes both phase17-third9 alternatives
in the phase11 fifth profile. No additional row or suffix is chosen. -/
namespace W20ScalarT240.Terminal11SixFourFifth
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_succ_getD (q : List Nat) (i : Nat) (hi : i<q.length) :
    q.take (i+1)=q.take i++[q.getD i 0] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    Option.getD_some]

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤17) : base+s<240 := by omega

private theorem caps_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤17) (hn : n<width) (prefix : List Nat) (x : Nat)
    (hp : (rows.getD (base+s) []).take n=prefix)
    (hx : (rows.getD (base+s) []).getD n 0=x) :
    (rows.getD (base+s) []).take (n+1)=prefix++[x] := by
  have len := (caps_head_data width rows hc (base+s) (phase_lt base s hb hs)).source_length
  have h := take_succ_getD (rows.getD (base+s) []) n (by rw [len]; exact hn)
  rw [hp,hx] at h
  exact h

theorem caps_phase11_1764_fifth_exact
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+11) []).take 4=[1,7,6,4]) :
    (rows.getD (base+11) []).getD 4 0=10 ∧
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 5=0 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=0 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 4=1 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1 ∧
    (rows.getD (base+12) []).getD 4 0=0 ∧
    (rows.getD (base+13) []).getD 3 0=10 ∧
    (rows.getD (base+14) []).getD 3 0=0 ∧
    (rows.getD (base+15) []).getD 3 0=5 ∧
    (rows.getD (base+16) []).getD 3 0=12 ∧
    (rows.getD (base+17) []).getD 2 0=8 := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) hw
  have hi2 : 2<width := Nat.lt_of_lt_of_le (by decide : 2<5) hw
  have no_nine : (rows.getD (base+17) []).getD 2 0≠9 := by
    intro nine
    obtain ⟨_,_,_,_,_,pair17⟩ :=
      Terminal11SixFourFuture.caps_phase11_1764_future width rows hc base hb hw4 hentry
    have entry17 : (rows.getD (base+17) []).take 3=[10,7,9] :=
      caps_extend width rows hc base hb 17 2 (by decide) hi2 [10,7] 9 pair17 nine
    have future := Terminal17RemainingFuture.caps_phase17_1079_future
      width rows hc base hb hw3 entry17
    have one : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=1 :=
      future.2.2.1
    have zero := Terminal21TripleFuture.caps_phase23_cut2_zero width rows hc base hb
    have bad : (0 : Nat)=1 := zero.symm.trans one
    cases bad
  have profile := caps_phase11_1764_fifth_profile width rows hc base hb hw hentry
  unfold FifthProfile at profile
  rcases profile with good | bad | bad
  · exact good
  · rcases bad with ⟨_,_,_,_,_,_,_,_,_,_,nine⟩
    exact False.elim (no_nine nine)
  · rcases bad with ⟨_,_,_,_,_,_,_,_,_,_,nine⟩
    exact False.elim (no_nine nine)

theorem caps_phase11_1764_full_prefixes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+11) []).take 4=[1,7,6,4]) :
    (rows.getD (base+11) []).take 5=[1,7,6,4,10] ∧
    (rows.getD (base+12) []).take 5=[3,14,12,9,0] ∧
    (rows.getD (base+13) []).take 4=[8,8,2,10] ∧
    (rows.getD (base+14) []).take 4=[17,16,5,0] ∧
    (rows.getD (base+15) []).take 4=[8,15,12,5] ∧
    (rows.getD (base+16) []).take 4=[17,11,5,12] ∧
    (rows.getD (base+17) []).take 3=[10,7,8] := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  have hi4 : 4<width := Nat.lt_of_lt_of_le (by decide : 4<5) hw
  have hi3 : 3<width := Nat.lt_of_lt_of_le (by decide : 3<5) hw
  have hi2 : 2<width := Nat.lt_of_lt_of_le (by decide : 2<5) hw
  obtain ⟨x10,_,_,_,_,y0,z10,u0,v5,w12,t8⟩ :=
    caps_phase11_1764_fifth_exact width rows hc base hb hw hentry
  obtain ⟨_,_,q12,q13⟩ :=
    Terminal11SixFourCarry.caps_phase11_1764_profile width rows hc base hb hw4 hentry
  obtain ⟨_,_,q14,q15,q16,q17⟩ :=
    Terminal11SixFourFuture.caps_phase11_1764_future width rows hc base hb hw4 hentry
  exact ⟨caps_extend width rows hc base hb 11 4 (by decide) hi4 _ 10 hentry x10,
    caps_extend width rows hc base hb 12 4 (by decide) hi4 _ 0 q12 y0,
    caps_extend width rows hc base hb 13 3 (by decide) hi3 _ 10 q13 z10,
    caps_extend width rows hc base hb 14 3 (by decide) hi3 _ 0 q14 u0,
    caps_extend width rows hc base hb 15 3 (by decide) hi3 _ 5 q15 v5,
    caps_extend width rows hc base hb 16 3 (by decide) hi3 _ 12 q16 w12,
    caps_extend width rows hc base hb 17 2 (by decide) hi2 _ 8 q17 t8⟩

theorem caps_phase11_1764_fifth_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+11) []).take 4=[1,7,6,4])
    (htwelve : (rows.getD (base+11) []).getD 4 0=12) : False := by
  have ten := (caps_phase11_1764_fifth_exact width rows hc base hb hw hentry).1
  have bad : (10 : Nat)=12 := ten.symm.trans htwelve
  cases bad

#print axioms caps_phase11_1764_fifth_exact
#print axioms caps_phase11_1764_full_prefixes
#print axioms caps_phase11_1764_fifth_twelve_excluded
end W20ScalarT240.Terminal11SixFourFifth
