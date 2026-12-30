import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_4_4.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.Scalars

namespace N228ClosingPrefix856
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix844 Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem phase74_prefix64213_structure (P T : List Nat)
    (h : Accept closingEven P (6::4::2::13::T)) :
    ∃ a A, P=a::12::9::3::A ∧ (12+a/10)/10=1 := by
  obtain ⟨a,A,rfl,hl,hA⟩ := phase74_prefix642_structure P (13::T) h
  cases A with
  | nil => simp [exitCarry] at hA
  | cons d D =>
    have hd : d≤18 := h.1 d (by simp)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hA
    have hp := take_window_prefix closingEven [a,12,9,d] D
    have hw := h.2.2.1
    change frameWindow closingEven ([a,12,9,d]++D) =
      []++(6::4::2::13::T)++[2] at hw
    rw [hw] at hp
    have hp' : prefixFrame closingEven [a,12,9,d]
        (exitCarry D.reverse 1) = [6,4,2,13] := by
      simpa [closingEven] using hp.symm
    have hv := congrArg (fun L : List Nat => L.getLastD 0) hp'
    have hv' : (d+1)%10+9=13 := by
      by_cases hg : (a+1)/10=0
      all_goals simpa [prefixFrame,closingEven,digits,exitCarry,hA,hl,hg] using hv
    have hd3 : d=3 := by omega
    subst d
    exact ⟨a,D,rfl,hl⟩

private theorem prefix1293_fifth (a y k : Nat)
    (hl : (12+a/10)/10=1) (hy : y≤18) (hk : k≤1) :
    (prefixFrame closingEven [a,12,9,3,y] k).getLastD 0 =
      y%10+3+(y+k)/10 := by
  have hq : (y+k)/10=0 ∨ (y+k)/10=1 := by omega
  rcases hq with hq|hq
  all_goals
    by_cases hg : (a+1)/10=0
    all_goals simp [prefixFrame,closingEven,digits,exitCarry,hl,hq,hg,Nat.add_assoc]

private theorem prefix1293_sixth (a y z k : Nat)
    (hl : (12+a/10)/10=1) (hy : y≤18) (hz : z≤18) (hk : k≤1) :
    (prefixFrame closingEven [a,12,9,3,y,z] k).getLastD 0 =
      (z+y/10)%10+(y+(z+k)/10)%10 := by
  have hp : (z+k)/10≤1 := by omega
  have hq : (y+(z+k)/10)/10=0 ∨ (y+(z+k)/10)/10=1 := by omega
  rcases hq with hq|hq
  all_goals
    by_cases hg : (a+1)/10=0
    all_goals simp [prefixFrame,closingEven,digits,exitCarry,hl,hq,hg,Nat.add_assoc]

/-- Bounds on adjacent coefficients of the same actual phase74 target. -/
theorem phase74_prefix64213_next_bounds (P T : List Nat) (e f : Nat)
    (h : Accept closingEven P (6::4::2::13::e::f::T)) :
    (e=3 → f≤10) ∧ (e=7 → f≤14) ∧ (e=8 → 4≤f) := by
  obtain ⟨a,D,rfl,hl⟩ := phase74_prefix64213_structure P (e::f::T) h
  have hlen := accepted_length closingEven (a::12::9::3::D)
    (6::4::2::13::e::f::T) (by decide) h
  cases D with
  | nil => simp at hlen
  | cons y Y =>
    cases Y with
    | nil => simp at hlen
    | cons z F =>
      have hy : y≤18 := h.1 y (by simp)
      have hz : z≤18 := h.1 z (by simp)
      let k := exitCarry F.reverse 1
      have hk : k≤1 := exit_bound F.reverse 1 (by decide)
        (fun v hv => h.1 v (by simp [List.mem_reverse.mp hv]))
      have hpbound : (z+k)/10≤1 := by omega
      have hp5 := take_window_prefix closingEven [a,12,9,3,y] (z::F)
      have hw5 := h.2.2.1
      change frameWindow closingEven ([a,12,9,3,y]++(z::F)) =
        []++(6::4::2::13::e::f::T)++[2] at hw5
      rw [hw5] at hp5
      have hp5' : prefixFrame closingEven [a,12,9,3,y] ((z+k)/10) =
          [6,4,2,13,e] := by
        have hp := hp5.symm
        change prefixFrame closingEven [a,12,9,3,y]
          (exitCarry (z::F).reverse 1) = [6,4,2,13,e] at hp
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hp
        exact hp
      have h5 := prefix1293_fifth a y ((z+k)/10) hl hy hpbound
      rw [hp5'] at h5
      have he : e=y%10+3+(y+(z+k)/10)/10 := by simpa using h5
      have hp6 := take_window_prefix closingEven [a,12,9,3,y,z] F
      have hw6 := h.2.2.1
      change frameWindow closingEven ([a,12,9,3,y,z]++F) =
        []++(6::4::2::13::e::f::T)++[2] at hw6
      rw [hw6] at hp6
      have hp6' : prefixFrame closingEven [a,12,9,3,y,z] k =
          [6,4,2,13,e,f] := by
        simpa [closingEven,k] using hp6.symm
      have h6 := prefix1293_sixth a y z k hl hy hz hk
      rw [hp6'] at h6
      have hf : f=(z+y/10)%10+(y+(z+k)/10)%10 := by simpa using h6
      have hc := middle_bounds_checked ⟨y,by omega⟩ ⟨z,by omega⟩ ⟨k,by omega⟩
      dsimp only at hc
      rw [←he,←hf] at hc
      exact hc

/-- A six-cell root exposes genuine middle coefficients on both incoming edges.
The remaining suffix is arbitrary. -/
theorem literal_closing_prefix856_fifth
    (P Z T : List Nat) (w x u : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (8::5::6::w::x::u::T)) :
    (w=8 → x=0 ∨ x=1 ∨ x=9) ∧
    (w=16 → x≤9) ∧ (w=17 → 8≤x) := by
  have hlen := accepted_length closingOdd Z (8::5::6::w::x::u::T) (by decide) h75
  obtain ⟨A,rfl,b,g,hout⟩ := phase75_exact_cut Z (8::5::6::w::x::u::T) h75
  cases A with
  | nil => simp at hlen
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun v hv => b v (by simp [hv])
    have hA := exit_bound A.reverse 0 (by decide)
      (fun v hv => bA v (List.mem_reverse.mp hv))
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at hout
    simp only [List.cons_append,List.cons.injEq] at hout
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 5::6::w::x::u::T =
        aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hout.2
    cases A with
    | nil => simp at hlen
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun v hv => bA v (by simp [hv])
      have hC := exit_bound C.reverse 0 (by decide)
        (fun v hv => bC v (List.mem_reverse.mp hv))
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=2 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      have wt' : 6::w::x::u::T =
          aligned C 0 0++[4+exitCarry C 0] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases C with
      | nil => simp at hlen
      | cons d D =>
        have bd := bC d (by simp)
        have bD : bounded D := fun v hv => bC v (by simp [hv])
        have hD := exit_bound D.reverse 0 (by decide)
          (fun v hv => bD v (List.mem_reverse.mp hv))
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgC
        rw [aligned_cons] at wt'
        simp only [List.cons_append,List.cons.injEq] at wt'
        obtain ⟨hd,hgD⟩ := third_six_checked ⟨d,by omega⟩
          ⟨exitCarry D.reverse 0,by omega⟩ hgC wt'.1.symm
        change d=13 at hd
        change exitCarry D.reverse 0=0 at hgD
        subst d
        have wt4 : w::x::u::T =
            aligned D 1 0++[4+exitCarry D 1] := by
          simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt'.2
        cases D with
        | nil => simp at hlen
        | cons e E =>
          have be := bD e (by simp)
          have bE : bounded E := fun v hv => bD v (by simp [hv])
          have hE := exit_bound E.reverse 0 (by decide)
            (fun v hv => bE v (List.mem_reverse.mp hv))
          rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgD
          rw [aligned_cons] at wt4
          simp only [List.cons_append,List.cons.injEq] at wt4
          have ports := fourth_ports_checked ⟨e,by omega⟩
            ⟨exitCarry E.reverse 0,by omega⟩ hgD
          have wt5 : x::u::T =
              aligned E ((e+1)/10) 0++[4+exitCarry E ((e+1)/10)] := by
            simpa only [exitCarry] using wt4.2
          cases E with
          | nil => simp at hlen
          | cons f F =>
            have bf := bE f (by simp)
            have bF : bounded F := fun v hv => bE v (by simp [hv])
            have hF := exit_bound F.reverse 0 (by decide)
              (fun v hv => bF v (List.mem_reverse.mp hv))
            have bounds := phase74_prefix64213_next_bounds P F e f h74
            have final := fifth_bounds_checked ⟨f,by omega⟩
              ⟨exitCarry F.reverse 0,by omega⟩
            rw [aligned_cons] at wt5
            simp only [List.cons_append,List.cons.injEq] at wt5
            refine ⟨?_, ?_, ?_⟩
            · intro hw
              obtain ⟨he,hcarry⟩ := ports.1 (by simpa [hw] using wt4.1.symm)
              change e=3 at he
              change exitCarry (f::F).reverse 0=1 at hcarry
              rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
              have hx : x=f%10+(f+exitCarry F.reverse 0)%10 := by
                simpa [he] using wt5.1
              rw [hx]
              exact final.1 hcarry (bounds.1 he)
            · intro hw
              obtain ⟨he,hcarry⟩ := ports.2.1 (by simpa [hw] using wt4.1.symm)
              change e=7 at he
              change exitCarry (f::F).reverse 0=1 at hcarry
              rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
              have hx : x=f%10+(f+exitCarry F.reverse 0)%10 := by
                simpa [he] using wt5.1
              rw [hx]
              exact final.2.1 hcarry (bounds.2.1 he)
            · intro hw
              obtain ⟨he,hcarry⟩ := ports.2.2 (by simpa [hw] using wt4.1.symm)
              change e=8 at he
              change exitCarry (f::F).reverse 0=0 at hcarry
              rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
              have hx : x=f%10+(f+exitCarry F.reverse 0)%10 := by
                simpa [he] using wt5.1
              rw [hx]
              exact final.2.2 hcarry (bounds.2.2 he)

open N76LiteralBridge MovingWall N76CycleLift

/-- The same two incoming physical edges at each independent root0,76,152.
Six actual root cells are explicit; no width-five claim is made here. -/
theorem first228_prefix856_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (w x u : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[8,5,6,w,x,u]++T) :
    (w=8 → x=0 ∨ x=1 ∨ x=9) ∧
    (w=16 → x≤9) ∧ (w=17 → 8≤x) := by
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
  have h75 : Accept closingOdd (Q (s+1)) (8::5::6::w::x::u::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  exact literal_closing_prefix856_fifth (Q s) (Q (s+1)) T w x u h74 h75

#print axioms phase74_prefix64213_structure
#print axioms phase74_prefix64213_next_bounds
#print axioms literal_closing_prefix856_fifth
#print axioms first228_prefix856_fifth
end N228ClosingPrefix856
