import P196.W20ScalarT240.Terminal73OutgoingNineTrap
import P196.W20ScalarT240.Terminal73FifteenSurvivorsClosed

/-!
The zero cut4 alternative of the third15 branch has a further same-word
restriction. The existing incoming nine-trap proof applies to the identical
B/C normalization subrelation of the outgoing run. Actual late returns then
exclude fifth9 and force fifth7. Every carry stays on its original row.
No numerical graph, query, or native invocation is used.
-/
namespace W20ScalarT240.Terminal73FifteenZeroCut
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal73FifteenSurvivors

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0 = q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

private theorem take5_of_take4 (q : List Nat) (a b c d e : Nat)
    (hlen : 5 ≤ q.length) (hp : q.take 4=[a,b,c,d])
    (he : q.getD 4 0=e) : q.take 5=[a,b,c,d,e] := by
  cases q with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      cases ys with
      | nil => simp at hlen
      | cons z zs =>
        cases zs with
        | nil => simp at hlen
        | cons w ws =>
          cases ws with
          | nil => simp at hlen
          | cons v vs =>
            have hx : x=a := congrArg (fun q : List Nat => q.getD 0 0) hp
            have hy : y=b := congrArg (fun q : List Nat => q.getD 1 0) hp
            have hz : z=c := congrArg (fun q : List Nat => q.getD 2 0) hp
            have hw : w=d := congrArg (fun q : List Nat => q.getD 3 0) hp
            have hv : v=e := he
            change [x,y,z,w,v]=[a,b,c,d,e]
            rw [hx,hy,hz,hw,hv]

theorem two_step76 (c : Nat) (hc : c≤1) :
    step 76 [1,2,0,2] c=[3,2,2] := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem two_step77 (c : Nat) (hc : c≤1) :
    step 77 [3,2,2] c=[7,4,4+c] := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem two_step78 (x c : Nat) (hx : x≤1) (hc : c≤1) :
    step 78 [7,4,4+x] c=[8,11,8+x] := by
  have hx' : x=0 ∨ x=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  rcases hx' with rfl | rfl <;> rcases hc' with rfl | rfl <;> rfl

theorem two_step79 (x c : Nat) (hx : x≤1) (hc : c≤1) :
    (step 79 [8,11,8+x] c).take 2 =
      [17,2+(8+x+c)/10] := by
  have hx' : x=0 ∨ x=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  rcases hx' with rfl | rfl <;> rcases hc' with rfl | rfl <;> rfl

/-- Prefix1202 forces two later actual omitted-suffix carries, not free bits. -/
theorem caps_phase76_1202_inlets
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 4≤width)
    (h76 : (rows.getD (b+76) []).take 4=[1,2,0,2]) :
    highCarryAt (rows.getD (b+77) []) (scalarCarry (b+77)) 3=1 ∧
    highCarryAt (rows.getD (b+79) []) (scalarCarry (b+79)) 3=1 := by
  let c76 := (norm ((rows.getD (b+76) []).drop 4).reverse
    (scalarCarry (b+76))).2
  have e76 := caps_late_partial_edge width rows hc b hb
    76 (by decide) (by decide) 4 (by decide) hw
  have f76 := partial_edge_forward 76 _ _ c76 e76
  have h77 : (rows.getD (b+77) []).take 3=[3,2,2] := by
    have h := f76.2
    change (rows.getD (b+77) []).take 3 =
      step 76 ((rows.getD (b+76) []).take 4) c76 at h
    rw [h76,two_step76 c76 f76.1] at h
    exact h
  let c77 := (norm ((rows.getD (b+77) []).drop 3).reverse
    (scalarCarry (b+77))).2
  have e77 := caps_late_partial_edge width rows hc b hb
    77 (by decide) (by decide) 3 (by decide) (by omega)
  have f77 := partial_edge_forward 77 _ _ c77 e77
  have h78 : (rows.getD (b+78) []).take 3=[7,4,4+c77] := by
    have h := f77.2
    change (rows.getD (b+78) []).take 3 =
      step 77 ((rows.getD (b+77) []).take 3) c77 at h
    rw [h77,two_step77 c77 f77.1] at h
    exact h
  let c78 := (norm ((rows.getD (b+78) []).drop 3).reverse
    (scalarCarry (b+78))).2
  have e78 := caps_late_partial_edge width rows hc b hb
    78 (by decide) (by decide) 3 (by decide) (by omega)
  have f78 := partial_edge_forward 78 _ _ c78 e78
  have h79 : (rows.getD (b+79) []).take 3=[8,11,8+c77] := by
    have h := f78.2
    change (rows.getD (b+79) []).take 3 =
      step 78 ((rows.getD (b+78) []).take 3) c78 at h
    rw [h78,two_step78 c77 c78 f77.1 f78.1] at h
    exact h
  let c79 := (norm ((rows.getD (b+79) []).drop 3).reverse
    (scalarCarry (b+79))).2
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc b hb 3 (by decide) (by omega)
  have f79 := partial_edge_forward 79 _ _ c79 e79
  have h80 : (rows.getD ((b+80)%240) []).take 2 =
      [17,2+(8+c77+c79)/10] := by
    have h := congrArg (fun q : List Nat => q.take 2) f79.2
    change ((rows.getD ((b+80)%240) []).take 3).take 2 =
      (step 79 ((rows.getD (b+79) []).take 3) c79).take 2 at h
    rw [h79,two_step79 c77 c79 f77.1 f79.1] at h
    simpa only [List.take_take,show min 2 3=2 by rfl] using h
  have hb77 := f77.1
  have hb79 := f79.1
  have hpair := caps_next_base_second width rows hc b hb
    (by omega) (2+(8+c77+c79)/10) (by omega) h80
  change c77=1 ∧ c79=1
  omega

theorem two_fifth_step76 (d c : Nat) (hd : d≤18) (hc : c≤1) :
    step 76 [1,2,0,2,d] c =
      [3,2,2,d%10+2+(d+c)/10] := by
  have hq : (d+c)/10≤1 := by omega
  have h2 : (2+(d+c)/10)/10=0 := by omega
  have hm : (2+(d+c)/10)%10=2+(d+c)/10 := by omega
  have ha : d%10+(2+(d+c)/10)=d%10+2+(d+c)/10 := by omega
  change [2+(1+(2+(0+(2+(d+c)/10)/10)/10)/10)%10,
    0+(2+(0+(2+(d+c)/10)/10)/10)%10,
    2+(0+(2+(d+c)/10)/10)%10,d%10+(2+(d+c)/10)%10] =
      [3,2,2,d%10+2+(d+c)/10]
  rw [h2,hm,ha]

theorem two_fifth_step77 (f c : Nat)
    (hq : (f+c)/10=1) :
    step 77 [3,2,2,f] c =
      [7,4,5,f%10+(f+c)%10] := by
  change [4+(3+(2+(2+(f+c)/10)/10)/10)%10,
    2+(2+(2+(f+c)/10)/10)%10,
    2+(2+(f+c)/10)%10,f%10+(f+c)%10] =
      [7,4,5,f%10+(f+c)%10]
  rw [hq]

theorem two_fifth_step78 (g c : Nat) (hg : g≤18) (hc : c≤1) :
    step 78 [7,4,5,g] c =
      [8,11,9,g%10+5+(g+c)/10] := by
  have hq : (g+c)/10≤1 := by omega
  have h5 : (5+(g+c)/10)/10=0 := by omega
  have hm : (5+(g+c)/10)%10=5+(g+c)/10 := by omega
  have ha : g%10+(5+(g+c)/10)=g%10+5+(g+c)/10 := by omega
  change [8,4+(7+(4+(5+(g+c)/10)/10)/10)%10,
    5+(4+(5+(g+c)/10)/10)%10,g%10+(5+(g+c)/10)%10] =
      [8,11,9,g%10+5+(g+c)/10]
  rw [h5,hm,ha]

theorem two_fifth_arithmetic (d a b c e : Nat)
    (hd : d≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (he : e≤1) :
    let f := d%10+2+(d+a)/10
    let g := f%10+(f+b)%10
    (f+b)/10=1 →
      (g%10+5+(g+c)/10+e)/10=1 →
        (d=7 ∨ d=9 ∨ d=16) := by
  dsimp only
  omega

/-- Two later necessary carries constrain the same original phase76 fifth
coefficient. Every intermediate coefficient is transported through its edge. -/
theorem caps_phase76_1202_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (h76 : (rows.getD (b+76) []).take 4=[1,2,0,2]) :
    (rows.getD (b+76) []).getD 4 0=7 ∨
    (rows.getD (b+76) []).getD 4 0=9 ∨
    (rows.getD (b+76) []).getD 4 0=16 := by
  let d := (rows.getD (b+76) []).getD 4 0
  let c76 := (norm ((rows.getD (b+76) []).drop 5).reverse
    (scalarCarry (b+76))).2
  have len76 := (caps_head_data width rows hc (b+76) (by omega)).source_length
  have entry : (rows.getD (b+76) []).take 5=[1,2,0,2,d] :=
    take5_of_take4 _ 1 2 0 2 d (by omega) h76 rfl
  have e76 := caps_late_partial_edge width rows hc b hb
    76 (by decide) (by decide) 5 (by decide) hw
  have srcBound := e76
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at srcBound
  have hd : d≤18 := by
    have hm : d ∈ (rows.getD (b+76) []).take 5 := by rw [entry]; simp
    exact of_decide_eq_true
      (List.all_eq_true.mp srcBound.1.1.1.1.2 d hm)
  have f76 := partial_edge_forward 76 _ _ c76 e76
  let f := d%10+2+(d+c76)/10
  have q77 : (rows.getD (b+77) []).take 4=[3,2,2,f] := by
    have h := f76.2
    change (rows.getD (b+77) []).take 4 =
      step 76 ((rows.getD (b+76) []).take 5) c76 at h
    rw [entry,two_fifth_step76 d c76 hd f76.1] at h
    exact h
  have inlets := caps_phase76_1202_inlets width rows hc b hb (by omega) h76
  have in77 := inlets.1
  have in79 := inlets.2
  let c77 := (norm ((rows.getD (b+77) []).drop 4).reverse
    (scalarCarry (b+77))).2
  have e77 := caps_late_partial_edge width rows hc b hb
    77 (by decide) (by decide) 4 (by decide) (by omega)
  have f77 := partial_edge_forward 77 _ _ c77 e77
  have get77 : ((rows.getD (b+77) []).take 4).getD 3 0 = f :=
    congrArg (fun q : List Nat => q.getD 3 0) q77
  rw [take_getD _ 4 3 (by decide)] at get77
  change (rows.getD (b+77) []).getD 3 0=f at get77
  have len77 := (caps_head_data width rows hc (b+77) (by omega)).source_length
  have high77 := highCarryAt_eq (rows.getD (b+77) [])
    (scalarCarry (b+77)) 3 (by omega)
  have quotient77 : (f+c77)/10=1 := by
    rw [get77] at high77
    change highCarryAt (rows.getD (b+77) []) (scalarCarry (b+77)) 3 =
      (f+c77)/10 at high77
    omega
  let g := f%10+(f+c77)%10
  have q78 : (rows.getD (b+78) []).take 4=[7,4,5,g] := by
    have h := f77.2
    change (rows.getD (b+78) []).take 4 =
      step 77 ((rows.getD (b+77) []).take 4) c77 at h
    rw [q77,two_fifth_step77 f c77 quotient77] at h
    exact h
  have hg : g≤18 := by dsimp only [g]; omega
  let c78 := (norm ((rows.getD (b+78) []).drop 4).reverse
    (scalarCarry (b+78))).2
  have e78 := caps_late_partial_edge width rows hc b hb
    78 (by decide) (by decide) 4 (by decide) (by omega)
  have f78 := partial_edge_forward 78 _ _ c78 e78
  have q79 : (rows.getD (b+79) []).take 4 =
      [8,11,9,g%10+5+(g+c78)/10] := by
    have h := f78.2
    change (rows.getD (b+79) []).take 4 =
      step 78 ((rows.getD (b+78) []).take 4) c78 at h
    rw [q78,two_fifth_step78 g c78 hg f78.1] at h
    exact h
  let c79 := (norm ((rows.getD (b+79) []).drop 4).reverse
    (scalarCarry (b+79))).2
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc b hb 4 (by decide) (by omega)
  have f79 := partial_edge_forward 79 _ _ c79 e79
  have get79 : ((rows.getD (b+79) []).take 4).getD 3 0 =
      g%10+5+(g+c78)/10 :=
    congrArg (fun q : List Nat => q.getD 3 0) q79
  rw [take_getD _ 4 3 (by decide)] at get79
  change (rows.getD (b+79) []).getD 3 0=g%10+5+(g+c78)/10 at get79
  have len79 := (caps_head_data width rows hc (b+79) (by omega)).source_length
  have high79 := highCarryAt_eq (rows.getD (b+79) [])
    (scalarCarry (b+79)) 3 (by omega)
  have quotient79 : (g%10+5+(g+c78)/10+c79)/10=1 := by
    rw [get79] at high79
    change highCarryAt (rows.getD (b+79) []) (scalarCarry (b+79)) 3 =
      (g%10+5+(g+c78)/10+c79)/10 at high79
    omega
  exact two_fifth_arithmetic d c76 c77 c78 c79 hd
    f76.1 f77.1 f78.1 f79.1 quotient77 quotient79

/-- The delayed incoming digit gives a nontrivial lower bound on the fifth
coefficient of the same shared phase73 row. Width6 keeps that emitted cell
inside an ordinary incoming column, rather than substituting a terminal scalar. -/
theorem incoming_run_fifteen_thirteen_fifth_band
    (base width : Nat) (A B C : List Nat)
    (s : Nat → Terminal73WholeIncoming.State)
    (hr : Terminal73WholeIncoming.Run base width A B C s)
    (hw : 6≤width) (hz : C.getD 2 0=15) (hy : C.getD 3 0=13) :
    5≤C.getD 4 0 ∧ C.getD 4 0≤16 := by
  have previous := (Terminal73MiddleThird.incoming_run_middle_adjacent
    base width A B C s hr (by omega) (by omega) (by omega)).1
  rw [hz] at previous
  have alternatives : B.getD 3 0=7 ∨ B.getD 3 0=16 := by omega
  rcases hr with ⟨_hw,_la,_lb,_lc,_pref,_initial,_terminal,bounds,_first,columns⟩
  rcases (show Terminal73WholeIncoming.Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 2 0) from
    columns 3 (by decide) (by omega)) with
    ⟨bound3,_bound4,_a3,_b3,_c2,_la3,_ha3,_ab3,
      lb3,_hb3,_bc3,_lc3,_hc3,prev4⟩
  rcases (show Terminal73WholeIncoming.Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 3 0) from
    columns 4 (by decide) (by omega)) with
    ⟨_bound4',bound5,_a4,b4,_c3,_la4,_ha4,_ab4,
      lb4,hb4,bc4,_lc4,_hc4,prev5⟩
  rcases (show Terminal73WholeIncoming.Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 4 0) from
    columns 5 (by decide) (by omega)) with
    ⟨_bound5',_bound6,_a5,_b5,_c4,_la5,_ha5,_ab5,
      _lb5,_hb5,bc5,_lc5,_hc5,_prev6⟩
  have lb3b : (s 3).loB≤1 := bound3.2.2.1
  have hb4b : (s 4).hiB≤1 := (bounds 4 (by omega)).2.2.2.1
  have hb5b : (s 5).hiB≤1 := bound5.2.2.2.1
  have prevBand : 5≤(s 5).prevB ∧ (s 5).prevB≤7 := by
    rcases alternatives with h7 | h16 <;> omega
  have digit : (B.getD 5 0+(s 5).loB)%10≤9 := by omega
  omega

/-- The sixth incoming column and the exact outgoing tail constraint eliminate
the apparent fifth9 option by the persistent B/C trap. -/
theorem outgoing_run_fifteen_zero_cut_fifth
    (base width : Nat) (A B C D : List Nat)
    (s : Nat → Terminal73WholeSuffix.State)
    (hr : Terminal73WholeSuffix.Run base width A B C D s)
    (hw : 5≤width) (hz : A.getD 2 0=15) (hy : A.getD 3 0=13)
    (hh : (s 4).hiA=0) (hv : (s 4).hiC=1)
    (ha : 5≤A.getD 4 0)
    (hd : D.getD 4 0=7 ∨ D.getD 4 0=9 ∨ D.getD 4 0=16) :
    A.getD 4 0=7 ∧ (s 5).hiC=0 ∧
      B.getD 4 0=15+(s 5).hiA ∧
      C.getD 4 0=13+(s 5).hiA ∧
      D.getD 4 0=7+2*(s 5).hiA := by
  have profile := outgoing_run_fifteen_small
    base width A B C D s hr (by omega) hz (Or.inr hy)
  have b3 : B.getD 3 0=7 := by
    have h := (profile.2.2.2.2 hy).1
    omega
  have c3 : C.getD 3 0=10 := by
    have h := (profile.2.2.2.2 hy).2.1
    omega
  have bounds := hr.2.2.2.2.2.2.2.2.2.1
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  rcases (show Terminal73WholeSuffix.Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 3 0) (D.getD 3 0) from
    columns 3 (by omega)) with
    ⟨bound3,_bound4,_a3,_b3,_c3,_d3,la3,_ha3,_ab3,lb3,_hb3,
      _bc3,lc3,_hc3,_cd3,_ld3,_hd3,prev4⟩
  rcases (show Terminal73WholeSuffix.Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) from
    columns 4 (by omega)) with
    ⟨_bound4',bound5,a4,_b4,_c4,_d4,_la4,ha4,ab4,lb4,hb4,bc4,
      _lc4,hc4,cd4,_ld4,_hd4,prev5⟩
  have la3b : (s 3).loA≤1 := bound3.1
  have lb3b : (s 3).loB≤1 := bound3.2.2.1
  have lc3b : (s 3).loC≤1 := bound3.2.2.2.2.1
  have hb4b : (s 4).hiB≤1 := (bounds 4 (by omega)).2.2.2.1
  have ha5b : (s 5).hiA≤1 := bound5.2.1
  have hb5b : (s 5).hiB≤1 := bound5.2.2.2.1
  have hc5b : (s 5).hiC≤1 := bound5.2.2.2.2.2.1
  have lowA4 : (s 4).loA=1 := by omega
  have lowB4 : (s 4).loB=0 := by omega
  have lowC4 : (s 4).loC=1 := by omega
  have candidate : A.getD 4 0=7 ∨ A.getD 4 0=9 := by omega
  have noNine : A.getD 4 0≠9 := by
    intro h9
    have ht : (s 5).loB=0 ∧ (s 5).hiB=1 ∧
        (s 5).hiC=1 ∧ (s 5).prevB=0 := by omega
    exact outgoing_run_no_nine_trap base width A B C D s hr 5 (by omega) ht
  have a7 : A.getD 4 0=7 := by omega
  refine ⟨a7,?_,?_,?_,?_⟩ <;> omega

/-- A new actual branch elimination: cut4 reverse carry0 forces the shared
phase73 fifth coefficient7 and the same phase75 cut5 reverse carry0. -/
theorem caps_third15_zero_cut_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 6≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=15)
    (hh : highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 4=0) :
    let a := highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 5
    (rows.getD (b+73) []).getD 3 0=13 ∧
      (rows.getD (b+73) []).getD 4 0=7 ∧
      highCarryAt (rows.getD (b+75) []) (scalarCarry (b+75)) 5=0 ∧
      (rows.getD (b+74) []).getD 4 0=15+a ∧
      (rows.getD (b+75) []).getD 4 0=13+a ∧
      (rows.getD (b+76) []).getD 4 0=7+2*a := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := Terminal73WholeSuffix.actualState b A B C D
  have hr : Terminal73WholeSuffix.Run b width A B C D s :=
    Terminal73WholeSuffix.caps_run width rows hc b hb (by omega)
  have prior := caps_third15_final_profile width rows hc b hb (by omega) hz
  have hy : A.getD 3 0=13 := prior.1
  have hv : (s 4).hiC=1 := by
    rcases prior.2 with p | p | p
    · exact p.2.1
    · have h := p.1
      change highCarryAt A (scalarCarry (b+73)) 4=1 at h
      omega
    · have h := p.1
      change highCarryAt A (scalarCarry (b+73)) 4=1 at h
      omega
  have entry : D.take 4=[1,2,0,2] := by
    rcases prior.2 with p | p | p
    · exact p.2.2.2.2
    · have h := p.1
      change highCarryAt A (scalarCarry (b+73)) 4=1 at h
      omega
    · have h := p.1
      change highCarryAt A (scalarCarry (b+73)) 4=1 at h
      omega
  have incoming := Terminal73WholeIncoming.caps_run
    width rows hc b hb (by omega)
  have band := incoming_run_fifteen_thirteen_fifth_band
    b width _ _ _ _ incoming hw hz hy
  have dRange := caps_phase76_1202_fifth
    width rows hc b hb (by omega) entry
  have result := outgoing_run_fifteen_zero_cut_fifth
    b width A B C D s hr (by omega) hz hy hh hv band.1 dRange
  exact ⟨hy,result⟩

#print axioms outgoing_run_no_nine_trap
#print axioms two_step76
#print axioms two_step77
#print axioms two_step78
#print axioms two_step79
#print axioms caps_phase76_1202_inlets
#print axioms two_fifth_step76
#print axioms two_fifth_step77
#print axioms two_fifth_step78
#print axioms two_fifth_arithmetic
#print axioms caps_phase76_1202_fifth
#print axioms incoming_run_fifteen_thirteen_fifth_band
#print axioms outgoing_run_fifteen_zero_cut_fifth
#print axioms caps_third15_zero_cut_fifth
end W20ScalarT240.Terminal73FifteenZeroCut
