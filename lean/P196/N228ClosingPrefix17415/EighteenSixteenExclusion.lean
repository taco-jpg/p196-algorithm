import P196.N228ClosingPrefix17415.EighteenEightSource
import P196.N228ClosingPrefix17415.EighteenSevenOdd
import P196.N228ClosingPrefix17415.EighteenSixteenEven

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem odd_one_or_ten_small_checked : ∀ j : Fin 2, ∀ g : Fin 19, ∀ r : Fin 2,
    EarlierFinite.oddCell 1 0 g.val r.val (if j.val=0 then 1 else 10) → g.val≤4 := by
  unfold EarlierFinite.oddCell
  decide +kernel

private theorem odd_one_or_ten_small (g r w : Nat) (hg : g≤18) (hr : r≤1)
    (hw : w=1 ∨ w=10) (h : EarlierFinite.oddCell 1 0 g r w) : g≤4 := by
  rcases hw with rfl|rfl
  · exact odd_one_or_ten_small_checked ⟨0,by decide⟩ ⟨g,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_one_or_ten_small_checked ⟨1,by decide⟩ ⟨g,by omega⟩ ⟨r,by omega⟩ h

/-- The shared predecessor has sixth coefficient at most4 and at least8. -/
theorem literal_72_74_no_prefix6812798 (U V P T : List Nat)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V P)
    (h74 : Accept closingEven P (6::8::12::7::9::8::T)) : False := by
  obtain ⟨a,b,c,d,e,f,F,hP,hc,hd,he,hf⟩ := phase74_prefix6812798_source P T h74
  obtain ⟨b',c',A,hP',hb',_⟩ :=
    literal_72_74_prefix6812_head_one U V P (7::9::8::T) h72 h73 h74
  rw [hP] at hP'
  simp only [List.cons.injEq] at hP'
  obtain ⟨ha,hbb,_,_⟩ := hP'
  have hb : b=7 ∨ b=16 := by simpa only [hbb] using hb'
  have h73' : Accept f1 V (1::b::c::d::e::f::F) := by
    simpa only [hP,ha] using h73
  obtain ⟨g,G,hV,_,hcell⟩ :=
    literal_72_73_eighteen_source_shape U V F b c d e f hb hc hd he h72 h73'
  have hg : g≤18 := h73.1 g (by rw [hV]; simp)
  have hk : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun p hp => h73.1 p (by rw [hV]; simp [List.mem_reverse.mp hp]))
  have small := odd_one_or_ten_small g (exitCarry G.reverse 0) f hg hk hf hcell
  have h72' : Accept fourteenClosing72 U (10::7::12::10::13::g::G) := by
    simpa only [hV] using h72
  have large := phase72_prefix107121013_next_lower U G g h72'
  omega

/-- Four actual consecutive closing edges exclude every finite tail after174151816. -/
theorem literal_closing_no_prefix174151816 (U V P Z T : List Nat)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V P)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::18::16::T)) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z (18::16::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=9 := by omega
    have hgE : exitCarry E.reverse 0=0 := by omega
    subst e
    have wE : 16::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hf : f=8 := by omega
      subst f
      exact literal_72_74_no_prefix6812798 U V P F h72 h73 h74

/-- All finite tails at all three independent original lap roots are covered. -/
theorem first228_no_prefix174151816 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val)≠[17,4,15,18,16]++T := by
  intro hroot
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
  have h75 : Accept closingOdd (Q (s+3)) (17::4::15::18::16::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  exact literal_closing_no_prefix174151816
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75

#print axioms literal_72_74_no_prefix6812798
#print axioms literal_closing_no_prefix174151816
#print axioms first228_no_prefix174151816
end N228ClosingPrefix17415
