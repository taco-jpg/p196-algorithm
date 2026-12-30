import Lean
import P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenElevenFutureActual
import P196.W20ScalarT240.Terminal65SeventeenTwoThreeFutureActual
import P196.W20ScalarT240.Terminal69FourteenThirteenNineFifthActual
import P196.W20ScalarT240.Terminal73TwelveEightTailClosedActual

namespace W20ScalarT240.Terminal65SeventeenSevenSmallFifth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []
def H (rows : List (List Nat)) (base s k : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) k

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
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
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q, x≤18) → ∀ i, q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
    intro hq i
    cases i with
    | zero => exact hq x (by simp)
    | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

private theorem image_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p.take n) : q.getD i 0=p.getD i 0 := by
  have value := take_value q (p.take n) n i hi hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]
    using value

private theorem extend_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤69) (hw : 6≤width)
    (p : List Nat) (hp : (Q rows base s).take 5=p) :
    (Q rows base s).take 6=p++[(Q rows base s).getD 5 0] := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  calc
    _ = (Q rows base s).take 5++[(Q rows base s).getD 5 0] :=
      take_succ_getD _ 5 (by
        change 5<(rows.getD (base+s) []).length
        rw [ports.1]
        exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
    _ = p++[(Q rows base s).getD 5 0] := by rw [hp]


structure ActualProfile (width : Nat) (rows : List (List Nat)) (base x : Nat)
    (e f g h k : Fin 2) : Prop where
  prior : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65SeventeenClean.ActualProfile rows base w A B C D
  width_six : 6≤width
  q65 : (Q rows base 65).take 5=[5,17,17,7,x]
  ecut : e.val=H rows base 65 5
  fcut : f.val=H rows base 66 5
  gcut : g.val=H rows base 67 5
  hcut : h.val=H rows base 68 5
  kcut : k.val=H rows base 69 4
  q66 : (Q rows base 66).take 5=row66 x e
  q67 : (Q rows base 67).take 5=row67 x e f
  q68 : (Q rows base 68).take 5=row68 x e f g
  q69 : (Q rows base 69).take 4=row69 x e f g h
  cut67_four_one : H rows base 67 4=1
  cut69_three_zero : H rows base 69 3=0
  middle_link : ((row67 x e f).getD 4 0+g.val)/10=1
  target_link : ((row69 x e f g h).getD 3 0+k.val)/10=0
  selected : Selected x e.val g.val k.val (row69 x e f g h)

theorem caps_phase65_seventeen_seven_small_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width) (x : Nat) (lower : 9≤x) (upper : x≤14)
    (entry : (Q rows base 65).take 5=[5,17,17,7,x]) :
    ∃ e f g h k : Fin 2, ActualProfile width rows base x e f g h k := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤6) hw
  have entry3 : (Q rows base 65).take 3=[5,17,17] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨w,A,B,C,D,old⟩ :=
    Terminal65SeventeenClean.caps_phase65_seventeen_seventeen_clean_profile
      width rows hc base hb entry3
  have cut67one : H rows base 67 4=1 := old.prior.trace.ccut.symm.trans old.selected.1
  have cut69zero : H rows base 69 3=0 := old.cut69_three_zero
  obtain ⟨e,ecut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 5 (by decide) hw5 5 (by decide)
  have q66 : (Q rows base 66).take 5=row66 x e := by
    change (Q rows base 66).take 5=
      (step 65 ((Q rows base 65).take 5) e.val).take 5 at out65
    simpa only [entry,row66] using out65
  obtain ⟨f,fcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 5 (by decide) hw5 5 (by decide)
  have q67 : (Q rows base 67).take 5=row67 x e f := by
    change (Q rows base 67).take 5=
      (step 66 ((Q rows base 66).take 5) f.val).take 5 at out66
    simpa only [q66,row67] using out66
  obtain ⟨g,gcut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 5 (by decide) hw5 5 (by decide)
  have q68 : (Q rows base 68).take 5=row68 x e f g := by
    change (Q rows base 68).take 5=
      (step 67 ((Q rows base 67).take 5) g.val).take 5 at out67
    simpa only [q67,row68] using out67
  obtain ⟨h,hcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 5 (by decide) hw5 4 (by decide)
  have q69 : (Q rows base 69).take 4=row69 x e f g h := by
    change (Q rows base 69).take 4=
      (step 68 ((Q rows base 68).take 5) h.val).take 4 at out68
    simpa only [q68,row69] using out68
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  let k : Fin 2 := ⟨H rows base 69 4,Nat.lt_succ_of_le (ports69.2.2.2.2.1 4)⟩
  have kcut : k.val=H rows base 69 4 := rfl
  have middle := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 4 hw5 _ q67 g gcut
  have target := actual_cut width rows hc (base+69)
    (phase_lt base 69 hb (by decide)) 3 hw4 _ q69 k kcut
  have middleLink : ((row67 x e f).getD 4 0+g.val)/10=1 :=
    middle.symm.trans cut67one
  have targetLink : ((row69 x e f g h).getD 3 0+k.val)/10=0 :=
    target.symm.trans cut69zero
  have selected := certificate x lower upper e f g h k middleLink targetLink
  exact ⟨e,f,g,h,k,{
    prior := ⟨w,A,B,C,D,old⟩
    width_six := hw
    q65 := entry
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    kcut := kcut
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    cut67_four_one := cut67one
    cut69_three_zero := cut69zero
    middle_link := middleLink
    target_link := targetLink
    selected := selected }⟩


theorem caps_phase66_eleven_fifteen_two_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width)
    (entry66 : (Q rows base 66).take 5=[11,15,15,16,2])
    (entry67 : (Q rows base 67).take 5=[11,8,12,13,9])
    (entry68 : (Q rows base 68).take 5=[3,18,5,8,0])
    (cut67five : H rows base 67 5=1)
    (cut69four : H rows base 69 4=1) : False := by
  let u := (Q rows base 66).getD 5 0
  let v := (Q rows base 67).getD 5 0
  let w := (Q rows base 68).getD 5 0
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc _ (phase_lt base 66 hb (by decide)))
  have ub : u≤18 := getD_bound _ ports66.2.2.1 5
  have raw66 : (Q rows base 66).take 6=[11,15,15,16,2,u] :=
    extend_five width rows hc base hb 66 (by decide) hw _ entry66
  have raw67 : (Q rows base 67).take 6=[11,8,12,13,9,v] :=
    extend_five width rows hc base hb 67 (by decide) hw _ entry67
  have raw68 : (Q rows base 68).take 6=[3,18,5,8,0,w] :=
    extend_five width rows hc base hb 68 (by decide) hw _ entry68
  obtain ⟨f,fcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 67).take 6=
    (step 66 ((Q rows base 66).take 6) f.val).take 6 at out66
  have veq : v=u%10+(2+(u+f.val)/10)%10 := by
    have image := image_value _ _ 6 5 (by decide) out66
    rw [raw66,sixth67_image] at image
    exact image
  have bounds := middle_bound u f.val ub (Nat.le_of_lt_succ f.isLt)
  have vb : v≤12 := by
    rw [veq,bounds.1]
    exact bounds.2
  obtain ⟨g,gcut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 68).take 6=
    (step 67 ((Q rows base 67).take 6) g.val).take 6 at out67
  have weq : w=(v+1)%10+(v+g.val)%10 := by
    have image := image_value _ _ 6 5 (by decide) out67
    rw [raw67,sixth68_image] at image
    exact image
  have cut67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 5 hw _ raw67 g gcut
  change H rows base 67 5=(v+g.val)/10 at cut67
  have middle : (v+g.val)/10=1 := cut67.symm.trans cut67five
  obtain ⟨h,hcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw 5 (by decide)
  change (Q rows base 69).take 5=
    (step 68 ((Q rows base 68).take 6) h.val).take 5 at out68
  have output : (Q rows base 69).getD 4 0=w%10+((w+h.val)/10)%10 := by
    have image := image_value _ _ 5 4 (by decide) out68
    rw [raw68,fifth69_image] at image
    exact image
  have final := final_bound v g.val h.val vb
    (Nat.le_of_lt_succ g.isLt) (Nat.le_of_lt_succ h.isLt) middle
  dsimp only at final
  have fifthBound : (Q rows base 69).getD 4 0≤6 := by
    rw [output,weq]
    exact final.2.2
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  have nextBound : H rows base 69 5≤1 := ports69.2.2.2.2.1 5
  have hi : 4<(Q rows base 69).length := by
    change 4<(rows.getD (base+69) []).length
    rw [ports69.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw
  have link : H rows base 69 4=
      ((Q rows base 69).getD 4 0+H rows base 69 5)/10 :=
    highCarryAt_eq _ _ 4 hi
  have small : (Q rows base 69).getD 4 0+H rows base 69 5<10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add fifthBound nextBound) (by decide : 6+1<10)
  have zero : H rows base 69 4=0 := link.trans (Nat.div_eq_of_lt small)
  exact Nat.zero_ne_one (zero.symm.trans cut69four)


theorem caps_phase65_seventeen_seven_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width) (x : Nat) (lower : 9≤x) (upper : x≤14)
    (entry : (Q rows base 65).take 5=[5,17,17,7,x]) : False := by
  obtain ⟨e,f,g,h,k,p⟩ := caps_phase65_seventeen_seven_small_fifth_profile
    width rows hc base hb hw x lower upper entry
  rcases p.selected with first | second | third
  · have entry69 : (Q rows base 69).take 4=[12,14,11,8+g.val] :=
      p.q69.trans first.2.2.1
    have sourcePort :
        Terminal65SeventeenTwoThreeFuture.SourcePort 0 (8+g.val) := by
      unfold Terminal65SeventeenTwoThreeFuture.SourcePort
      refine Or.inl ⟨rfl,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      have gb := g.isLt
      omega
    obtain ⟨A69,B70,C71,D72,later⟩ :=
      Terminal65SeventeenTwoThreeFuture.caps_phase69_fourteen_small_late_profile
        width rows hc base hb (0 : Fin 2) (8+g.val) entry69 sourcePort
    have selection := later.selected
    change Terminal65SeventeenTwoThreeFuture.FinalPort 0 (8+g.val) A69.val _ at selection
    unfold Terminal65SeventeenTwoThreeFuture.FinalPort at selection
    rcases selection with bad | bad
    · have impossible := bad.2.1
      omega
    · have impossible := bad.1
      omega
  · obtain ⟨hx,he,hg,model69⟩ := second
    have entry69 : (Q rows base 69).take 4=[12,14,13,8] := p.q69.trans model69
    have sourcePort : Terminal65SeventeenTwoThreeFuture.SourcePort 1 8 := by
      simp [Terminal65SeventeenTwoThreeFuture.SourcePort]
    obtain ⟨A69,B70,C71,D72,later⟩ :=
      Terminal65SeventeenTwoThreeFuture.caps_phase69_fourteen_small_late_profile
        width rows hc base hb (1 : Fin 2) 8 entry69 sourcePort
    have aone : A69.val=1 := by
      have selection := later.selected
      change Terminal65SeventeenTwoThreeFuture.FinalPort 1 8 A69.val _ at selection
      unfold Terminal65SeventeenTwoThreeFuture.FinalPort at selection
      rcases selection with bad | good
      · have impossible := bad.1
        omega
      · rcases good.2.1 with chosen | bad
        · exact chosen.2
        · have impossible := bad.1
          omega
    have eZero : e=(0 : Fin 2) := Fin.ext he
    have gOne : g=(1 : Fin 2) := Fin.ext hg
    have literal := eleven_rows f h
    have entry66 : (Q rows base 66).take 5=[11,15,15,16,2] :=
      p.q66.trans (by simpa only [hx,eZero] using literal.1)
    have entry67 : (Q rows base 67).take 5=[11,8,12,13,9] :=
      p.q67.trans (by simpa only [hx,eZero] using literal.2.1)
    have entry68 : (Q rows base 68).take 5=[3,18,5,8,0] :=
      p.q68.trans (by simpa only [hx,eZero,gOne] using literal.2.2.1)
    exact caps_phase66_eleven_fifteen_two_excluded width rows hc base hb hw
      entry66 entry67 entry68 (p.gcut.symm.trans hg) (later.acut.symm.trans aone)
  · have entry69 : (Q rows base 69).take 4=[12,14,13,9] :=
      p.q69.trans third.2.1
    obtain ⟨v,a,b,c,d,later⟩ :=
      Terminal69FourteenThirteenNineFifth.caps_phase69_fourteen_thirteen_nine_refined_profile
        width rows hc base hb entry69
    exact Terminal73TwelveEightTailClosed.caps_phase73_twelve_excluded
      width rows hc base hb later.q73three

theorem late_profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i a b c d : Fin 2)
    (p : Terminal57FiveSeventeenSixteenElevenFuture.LateProfile
      width rows base i a b c d) : False := by
  obtain ⟨A,B,C,D,old⟩ := p.previous
  have entry4 : (Q rows base 65).take 4=[5,17,17,7] :=
    old.q65.trans old.selected.2.2
  let x := (Q rows base 65).getD 4 0
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have entry5 : (Q rows base 65).take 5=[5,17,17,7,x] := by
    calc
      _ = (Q rows base 65).take 4++[x] :=
        take_succ_getD _ 4 (by
          change 4<(rows.getD (base+65) []).length
          rw [ports65.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<6) p.width_six)
      _ = [5,17,17,7,x] := by rw [entry4]; rfl
  exact caps_phase65_seventeen_seven_small_fifth_excluded
    width rows hc base hb p.width_six x p.fifth65_bounds.1 p.fifth65_bounds.2 entry5

theorem caps_phase57_five_seventeen_sixteen_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hsixteen : (Q rows base 57).getD 4 0=16)
    (heleven : (Q rows base 55).getD 6 0=11) : False := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,
      E,F,G,B58,C59,D60,a61,b62,c63,d64,p⟩ :=
    Terminal57FiveSeventeenSixteenElevenFuture.caps_phase57_five_seventeen_sixteen_eleven_future_profile
      width rows hc base hb hfive hseventeen hsixteen heleven
  exact late_profile_excluded width rows hc base hb B58 a61 b62 c63 d64 p.late

theorem caps_phase57_five_seventeen_sixteen_thirteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hsixteen : (Q rows base 57).getD 4 0=16) :
    ∃ m y v z u r s k : Fin 19,
    ∃ A B a b e alpha beta gamma b58 c59 d60 : Fin 2,
      Terminal57FiveSeventeenSixteenTail.ActualProfile width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 ∧
      r.val=13 ∧ alpha.val=0 ∧ k.val=15 ∧ gamma.val=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,tail,selection⟩ :=
    Terminal57FiveSeventeenSixteenElevenFuture.caps_phase57_five_seventeen_sixteen_future_residual
      width rows hc base hb hfive hseventeen hsixteen
  refine ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,tail,?_⟩
  rcases selection with chosen | impossible
  · exact chosen
  · obtain ⟨E,F,G,B58,C59,D60,a61,b62,c63,d64,p⟩ := impossible
    exact False.elim (late_profile_excluded width rows hc base hb
      B58 a61 b62 c63 d64 p.late)

#print axioms caps_phase65_seventeen_seven_small_fifth_profile
#print axioms caps_phase66_eleven_fifteen_two_excluded
#print axioms caps_phase65_seventeen_seven_small_fifth_excluded
#print axioms late_profile_excluded
#print axioms caps_phase57_five_seventeen_sixteen_eleven_excluded
#print axioms caps_phase57_five_seventeen_sixteen_thirteen_profile
end W20ScalarT240.Terminal65SeventeenSevenSmallFifth
