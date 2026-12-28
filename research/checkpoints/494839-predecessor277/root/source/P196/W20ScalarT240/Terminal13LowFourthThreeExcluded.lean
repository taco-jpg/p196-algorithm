import P196.W20ScalarT240.Terminal13LowFifthSeven

/-! The remaining low11 phase17 fourth3 route is impossible.
The prior fifth9 obstruction is reused unchanged; only fifth10/11
are transported here. All later carries remain actual row carries. -/
namespace W20ScalarT240.Terminal13LowFourthThree
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def later18 (j a : Fin 2) : List Nat :=
  (step 17 [10,7,6,3,10+j.val] a.val).take 5
def later19 (j a b : Fin 2) : List Nat :=
  (step 18 (later18 j a) b.val).take 5
def later20 (j a b c : Fin 2) : List Nat :=
  (step 19 (later19 j a b) c.val).take 5
def later21 (j a b c d : Fin 2) : List Nat :=
  (step 20 (later20 j a b c) d.val).take 4

theorem ten_eleven_trace : ∀ j a b c d : Fin 2,
    (later21 j a b c d).take 3=[9,5,10] ∨
    ((later21 j a b c d).take 3=[9,5,11] ∧
      1≤(later21 j a b c d).getD 3 0 ∧
      (later21 j a b c d).getD 3 0≤3) := by
  decide +kernel

def moving17 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 16 [17,2,14,1,11,v.val] a.val).take 5

theorem moving_bound : ∀ v : Fin 19, ∀ a : Fin 2,
    (moving17 v a).take 4=[10,7,6,3] ∧ (moving17 v a).getD 4 0≤11 := by
  decide +kernel

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_six_from_five (q : List Nat) (hq : 6≤q.length) :
    q.take 6=q.take 5 ++ [q.getD 5 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q => rfl

private theorem take_five_from_four (q : List Nat) (hq : 5≤q.length) :
    q.take 5=q.take 4 ++ [q.getD 4 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs =>
        cases zs with
        | nil => simp at hq
        | cons w ws =>
          cases ws with
          | nil => simp at hq
          | cons v vs => rfl

private theorem profile_three (k v a b c d e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (hp : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (fourth : q17.getD 3 0=3) :
    v=1 ∨ (v=6 ∧ a=0) ∨ (q16=[17,2,14,1,11] ∧ e=1) := by
  rcases hp with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · exact Or.inl p.2.1
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (4 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (8 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (9 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,he,_,_,hq,_⟩
    exact Or.inr (Or.inr ⟨hq,he⟩)
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (4 : Nat)=3 at fourth
    omega
  · exact Or.inr (Or.inl ⟨p.2.1,p.2.2.1⟩)
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (4 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (8 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (9 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,he,_,_,hq,_⟩
    exact Or.inr (Or.inr ⟨hq,he⟩)
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (4 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (11 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (12 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (11 : Nat)=3 at fourth
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    rw [hq] at fourth
    change (12 : Nat)=3 at fourth
    omega

private theorem profile_four_eight (k v a b c d e : Nat)
    (q14 q15 q16 q17 : List Nat) (hv : v=4 ∨ v=8)
    (hp : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (not_three : q17.getD 3 0≠3) :
    c=1 ∧ e=0 ∧ q16=[17,2,14,1,12] ∧ q17=[10,7,6,4] := by
  rcases hp with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · omega
  · omega
  · omega
  · omega
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    apply False.elim
    apply not_three
    rw [hq]
    rfl
  · rcases p with ⟨_,_,_,hc,he,_,_,q16,q17⟩
    exact ⟨hc,he,q16,q17⟩
  · omega
  · omega
  · omega
  · omega
  · rcases p with ⟨_,_,_,_,_,_,_,_,hq⟩
    apply False.elim
    apply not_three
    rw [hq]
    rfl
  · rcases p with ⟨_,_,_,hc,he,_,_,q16,q17⟩
    exact ⟨hc,he,q16,q17⟩
  · omega
  · omega
  · omega
  · omega

theorem caps_phase17_10763_ten_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (j : Fin 2)
    (hentry : (rows.getD (base+17) []).take 5=[10,7,6,3,10+j.val]) : False := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have q18 : (rows.getD (base+18) []).take 5=later18 j a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [hentry,later18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have q19 : (rows.getD (base+19) []).take 5=later19 j a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,later19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have q20 : (rows.getD (base+20) []).take 5=later20 j a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,later20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have q21 : (rows.getD (base+21) []).take 4=later21 j a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,later21] using e20
  rcases ten_eleven_trace j a b c d with ten | ⟨eleven,lower,upper⟩
  · have q21three : (rows.getD (base+21) []).take 3=[9,5,10] := by
      have h : ((rows.getD (base+21) []).take 4).take 3=[9,5,10] :=
        (congrArg (fun q : List Nat => q.take 3) q21).trans ten
      simpa only [List.take_take] using h
    have third : (rows.getD (base+21) []).getD 2 0=10 := by
      have h : ((rows.getD (base+21) []).take 3).getD 2 0=10 :=
        congrArg (fun q : List Nat => q.getD 2 0) q21three
      rw [take_getD _ 3 2 (by decide)] at h
      exact h
    have entry : Terminal21TripleFuture.Entry
        ((rows.getD (base+21) []).getD 2 0)
        (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3) :=
      (Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb).2.1
    rw [third] at entry
    rcases entry with p | p | p | p | p | p <;> omega
  · have q21three : (rows.getD (base+21) []).take 3=[9,5,11] := by
      have h : ((rows.getD (base+21) []).take 4).take 3=[9,5,11] :=
        (congrArg (fun q : List Nat => q.take 3) q21).trans eleven
      simpa only [List.take_take] using h
    rw [←q21,take_getD _ 4 3 (by decide)] at lower upper
    have cover := Terminal21ElevenFourth.caps_phase21_eleven_fourth_cover
      width rows hc base hb (by omega) q21three
    rcases cover with p | p <;> omega

theorem caps_phase17_10763_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+17) []).take 4=[10,7,6,3])
    (hhigh : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1)
    (hsmall : (rows.getD (base+17) []).getD 4 0≤11) : False := by
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have qfive : (rows.getD (base+17) []).take 5=
      [10,7,6,3,(rows.getD (base+17) []).getD 4 0] := by
    rw [take_five_from_four _ (by rw [ports.1]; exact hw),hentry]
    rfl
  have hbound := ports.2.2.2.2.1 5
  have recurrence := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 4
    (by rw [ports.1]; omega)
  change highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
    ((rows.getD (base+17) []).getD 4 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 at recurrence
  rw [hhigh] at recurrence
  have values : (rows.getD (base+17) []).getD 4 0=9 ∨
      (rows.getD (base+17) []).getD 4 0=10 ∨
      (rows.getD (base+17) []).getD 4 0=11 := by omega
  rcases values with nine | ten | eleven
  · have hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1 := by
      rw [nine] at recurrence
      omega
    rw [nine] at qfive
    exact Terminal13LowOne.caps_phase17_107639_high_excluded
      width rows hc base hb hw qfive hcut
  · rw [ten] at qfive
    exact caps_phase17_10763_ten_eleven_excluded width rows hc base hb hw 0 qfive
  · rw [eleven] at qfive
    exact caps_phase17_10763_ten_eleven_excluded width rows hc base hb hw 1 qfive

theorem caps_phase16_eleven_high17_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+16) []).take 5=[17,2,14,1,11])
    (hhigh : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1) :
    False := by
  have ports := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (by omega))
  let z := (rows.getD (base+16) []).getD 5 0
  have qsix : (rows.getD (base+16) []).take 6=[17,2,14,1,11,z] := by
    rw [take_six_from_five _ (by rw [ports.1]; exact hw),hentry]
    rfl
  have zb : z≤18 := ports.2.2.1 z (List.mem_of_mem_take (by rw [qsix]; simp))
  let V : Fin 19 := ⟨z,by omega⟩
  obtain ⟨a,aa,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have q17 : (rows.getD (base+17) []).take 5=moving17 V a := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) a.val).take 5 at e16
    simpa only [qsix,moving17] using e16
  have p := moving_bound V a
  have qfour : (rows.getD (base+17) []).take 4=[10,7,6,3] := by
    have h : ((rows.getD (base+17) []).take 5).take 4=[10,7,6,3] :=
      (congrArg (fun q : List Nat => q.take 4) q17).trans p.1
    simpa only [List.take_take] using h
  have bound : (rows.getD (base+17) []).getD 4 0≤11 := by
    have h := p.2
    rw [←q17,take_getD _ 5 4 (by decide)] at h
    exact h
  exact caps_phase17_10763_small_fifth_excluded width rows hc base hb (by omega) qfour hhigh bound

theorem caps_low11_phase17_fourth_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hthree : (rows.getD (base+17) []).getD 3 0=3) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,aa,_ba,_ca,_da,ea,_q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb (by omega) k11 hentry
  have cell : ((rows.getD (base+17) []).take 4).getD 3 0=3 := by
    rw [take_getD _ 4 3 (by decide)]
    exact hthree
  rcases profile_three k.val v.val a.val b.val c.val d.val e.val _ _ _ _ p cell with
    one | six | eleven
  · exact Terminal13LowFifthSeven.caps_low11_phase13_one_excluded
      width rows hc base hb k11 hentry (vv.symm.trans one)
  · exact Terminal13LowSixZero.caps_phase13_six_low_cut_excluded
      width rows hc base hb hw k11 hentry (vv.symm.trans six.1) (aa.symm.trans six.2)
  · exact caps_phase16_eleven_high17_excluded
      width rows hc base hb hw eleven.1 (ea.symm.trans eleven.2)

theorem caps_low11_four_eight_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hv : (rows.getD (base+13) []).getD 4 0=4 ∨
      (rows.getD (base+13) []).getD 4 0=8) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=1 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 ∧
    (rows.getD (base+16) []).take 5=[17,2,14,1,12] ∧
    (rows.getD (base+17) []).take 4=[10,7,6,4] := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,_aa,_ba,ca,_da,ea,_q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb (by omega) k11 hentry
  have hv' : v.val=4 ∨ v.val=8 := by rw [vv]; exact hv
  have not_three : ((rows.getD (base+17) []).take 4).getD 3 0≠3 := by
    intro heq
    rw [take_getD _ 4 3 (by decide)] at heq
    exact caps_low11_phase17_fourth_three_excluded width rows hc base hb k11 hentry heq
  have result := profile_four_eight k.val v.val a.val b.val c.val d.val e.val _ _ _ _ hv' p not_three
  exact ⟨ca.symm.trans result.1,ea.symm.trans result.2.1,result.2.2⟩

#print axioms ten_eleven_trace
#print axioms moving_bound
#print axioms caps_phase17_10763_ten_eleven_excluded
#print axioms caps_phase17_10763_small_fifth_excluded
#print axioms caps_phase16_eleven_high17_excluded
#print axioms caps_low11_phase17_fourth_three_excluded
#print axioms caps_low11_four_eight_return
end W20ScalarT240.Terminal13LowFourthThree
