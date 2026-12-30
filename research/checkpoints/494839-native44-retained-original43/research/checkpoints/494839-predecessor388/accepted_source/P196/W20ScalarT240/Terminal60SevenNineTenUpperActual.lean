import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenSixthActual

namespace W20ScalarT240.Terminal60SevenNineTenUpper
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate_four (p y s k : Nat) :
    ((step 60 [11,14,10,7,p,y,s] k).take 6).getD 3 0=
      p%10+(7+(p+(y+(s+k)/10)/10)/10)%10 := by
  rfl

theorem coordinate_five (p y s k : Nat) :
    ((step 60 [11,14,10,7,p,y,s] k).take 6).getD 4 0=
      (y+p/10)%10+(p+(y+(s+k)/10)/10)%10 := by
  rfl

theorem coordinate_six (p y s k : Nat) :
    ((step 60 [11,14,10,7,p,y,s] k).take 6).getD 5 0=
      (s+(y+p/10)/10)%10+(y+(s+k)/10)%10 := by
  rfl

private theorem fourth_inverse (p c : Nat) (hp : p≤18) (hc : c≤1)
    (image : p%10+(7+(p+c)/10)%10=16) :
    (p=9 ∧ c=0) ∨ p=18 := by
  have quotient : (p+c)/10≤1 := by omega
  have outer : (7+(p+c)/10)%10=7+(p+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [outer] at image
  have quotientCases : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases quotientCases with zero | one
  · left
    have small : p<10 := by omega
    rw [zero,Nat.mod_eq_of_lt small] at image
    exact ⟨by omega,by omega⟩
  · right
    rw [one] at image
    by_cases small : p<10
    · rw [Nat.mod_eq_of_lt small] at image
      omega
    · have remainder : p%10=p-10 := by omega
      rw [remainder] at image
      omega

theorem next_upper (p y s k x : Nat)
    (hp : p≤18) (hy : y≤18) (hs : s≤18) (hk : k≤1)
    (hx : x=9 ∨ x=10)
    (fourth : p%10+(7+(p+(y+(s+k)/10)/10)/10)%10=16)
    (fifth : (y+p/10)%10+(p+(y+(s+k)/10)/10)%10=x) :
    (s+(y+p/10)/10)%10+(y+(s+k)/10)%10≤x+1 := by
  let e : Nat := (s+k)/10
  let c : Nat := (y+e)/10
  have eb : e≤1 := by dsimp only [e]; omega
  have cb : c≤1 := by dsimp only [c]; omega
  have clink : c=(y+e)/10 := rfl
  change p%10+(7+(p+c)/10)%10=16 at fourth
  change (y+p/10)%10+(p+c)%10=x at fifth
  have source := fourth_inverse p c hp cb fourth
  have delayed : (y+e)%10≤x-8 := by
    rcases source with ⟨hp9,hc0⟩ | hp18
    · rw [hp9,hc0] at fifth
      rcases hx with hx | hx <;> omega
    · rw [hp18] at fifth
      have bit : c=0 ∨ c=1 := by omega
      rcases bit with hc0 | hc1
      · rw [hc0] at fifth
        rcases hx with hx | hx <;> omega
      · rw [hc1] at fifth
        rcases hx with hx | hx <;> omega
  have digit : (s+(y+p/10)/10)%10≤9 := by omega
  have lower : 8≤x := by rcases hx with rfl | rfl <;> decide
  change (s+(y+p/10)/10)%10+(y+e)%10≤x+1
  omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤73) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤72) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤72) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ v : Fin 19, v.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [v.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let v0 := (rows.getD t []).getD n 0
  have raw : (rows.getD t []).take (n+1)=p ++ [v0] := by
    calc
      _ = (rows.getD t []).take n ++ [v0] := take_succ_getD _ n (by
        rw [ports.1]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw)
      _ = p ++ [v0] := congrArg (fun q : List Nat => q ++ [v0]) hp
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [raw]; simp))
  exact ⟨⟨v0,Nat.lt_succ_of_le vb⟩,rfl,raw⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base x : Nat)
    (p y s : Fin 19) (k : Fin 2) : Prop where
  width_seven : 7≤width
  source : (rows.getD (base+60) []).take 7=[11,14,10,7,p.val,y.val,s.val]
  target : (rows.getD (base+61) []).take 5=[7,6,8,16,x]
  pval : p.val=(rows.getD (base+60) []).getD 4 0
  yval : y.val=(rows.getD (base+60) []).getD 5 0
  sval : s.val=(rows.getD (base+60) []).getD 6 0
  kcut : k.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  forward : (rows.getD (base+61) []).take 6=
    (step 60 [11,14,10,7,p.val,y.val,s.val] k.val).take 6
  image_four : p.val%10+(7+(p.val+(y.val+(s.val+k.val)/10)/10)/10)%10=16
  image_five : (y.val+p.val/10)%10+(p.val+(y.val+(s.val+k.val)/10)/10)%10=x
  upper : (rows.getD (base+61) []).getD 5 0≤x+1

theorem caps_phase60_seven_nine_ten_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (q60 : (rows.getD (base+60) []).take 4=[11,14,10,7])
    (x : Nat) (hx : x=9 ∨ x=10)
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,x]) :
    ∃ p y s : Fin 19, ∃ k : Fin 2, ActualProfile width rows base x p y s k := by
  have hw5 : 5≤width := by omega
  have hw6 : 6≤width := by omega
  obtain ⟨p,pval,q60five⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 4 hw5 _ q60
  change (rows.getD (base+60) []).take 5=[11,14,10,7,p.val] at q60five
  obtain ⟨y,yval,q60six⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 5 hw6 _ q60five
  change (rows.getD (base+60) []).take 6=[11,14,10,7,p.val,y.val] at q60six
  obtain ⟨s,sval,q60seven⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ q60six
  change (rows.getD (base+60) []).take 7=[11,14,10,7,p.val,y.val,s.val] at q60seven
  obtain ⟨k,kcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+61) []).take 6=
    (step 60 ((rows.getD (base+60) []).take 7) k.val).take 6 at out60
  rw [q60seven] at out60
  have observed4 := take_value _ _ 6 3 (by decide) out60
  have observed5 := take_value _ _ 6 4 (by decide) out60
  have observed6 := take_value _ _ 6 5 (by decide) out60
  have value4 : (rows.getD (base+61) []).getD 3 0=16 :=
    take_value _ [7,6,8,16,x] 5 3 (by decide) q61
  have value5 : (rows.getD (base+61) []).getD 4 0=x :=
    take_value _ [7,6,8,16,x] 5 4 (by decide) q61
  have image4 : p.val%10+(7+(p.val+(y.val+(s.val+k.val)/10)/10)/10)%10=16 :=
    (observed4.trans (coordinate_four p y s k)).symm.trans value4
  have image5 : (y.val+p.val/10)%10+(p.val+(y.val+(s.val+k.val)/10)/10)%10=x :=
    (observed5.trans (coordinate_five p y s k)).symm.trans value5
  have image6 : (rows.getD (base+61) []).getD 5 0=
      (s.val+(y.val+p.val/10)/10)%10+(y.val+(s.val+k.val)/10)%10 :=
    observed6.trans (coordinate_six p y s k)
  have upperRaw := next_upper p y s k x
    (Nat.le_of_lt_succ p.isLt) (Nat.le_of_lt_succ y.isLt)
    (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ k.isLt) hx image4 image5
  exact ⟨p,y,s,k,{
    width_seven := hw7
    source := q60seven
    target := q61
    pval := pval
    yval := yval
    sval := sval
    kcut := kcut
    forward := out60
    image_four := image4
    image_five := image5
    upper := by rw [image6]; exact upperRaw }⟩

theorem caps_phase60_seven_nine_ten_next_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (q60 : (rows.getD (base+60) []).take 4=[11,14,10,7])
    (x : Nat) (hx : x=9 ∨ x=10)
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,x]) :
    (rows.getD (base+61) []).getD 5 0≤x+1 := by
  obtain ⟨p,y,s,k,h⟩ :=
    caps_phase60_seven_nine_ten_next_profile width rows hc base hb hw7 q60 x hx q61
  exact h.upper

theorem caps_phase60_seven_phase61_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q60 : (rows.getD (base+60) []).take 4=[11,14,10,7])
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1)
    (history : ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k) : False := by
  have hw7 : 7≤width := by
    obtain ⟨w,x,a,b,c,d,k,h⟩ := history
    exact h.width_seven
  have upper := caps_phase60_seven_nine_ten_next_upper width rows hc base hb
    hw7 q60 9 (Or.inl rfl) q61
  have values :=
    Terminal56SixSixteenTwelveTenSixth.caps_phase61_eight_sixteen_nine_sixth_values
      width rows hc base hb q61 cut61 history
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

#print axioms next_upper
#print axioms caps_phase60_seven_nine_ten_next_profile
#print axioms caps_phase60_seven_nine_ten_next_upper
#print axioms caps_phase60_seven_phase61_nine_excluded
end W20ScalarT240.Terminal60SevenNineTenUpper
