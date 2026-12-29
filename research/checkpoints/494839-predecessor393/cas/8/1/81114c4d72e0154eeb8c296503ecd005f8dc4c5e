import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEighthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoFutureActual
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEighth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

structure LateProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (r t l m n : Fin 19) (a b c d e : Fin 2) : Prop where
  rval : r.val=(rows.getD (base+55) []).getD 7 0
  tval : t.val=(rows.getD (base+56) []).getD 7 0
  lval : l.val=(rows.getD (base+57) []).getD 6 0
  mval : m.val=(rows.getD (base+58) []).getD 6 0
  nval : n.val=(rows.getD (base+59) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8
  ccut : c.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7
  dcut : d.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7
  ecut : e.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7
  q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,8,2,r.val]
  q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,16,5,t.val]
  q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,14,12,l.val]
  q58 : (rows.getD (base+58) []).take 7=[16,18,14,17,9,5,m.val]
  q59 : (rows.getD (base+59) []).take 7=[15,16,14,13,7,15,n.val]
  sourceCut : (r.val+a.val)/10=1
  image56 : t.val=r.val%10+(r.val+a.val)%10
  image57 : l.val=t.val%10+5+(t.val+b.val)/10
  cut57 : (l.val+c.val)/10=0
  image58 : m.val=(l.val+1)%10+(l.val+c.val)%10
  image59 : n.val=m.val%10+5+(m.val+d.val)/10
  cut59 : (n.val+e.val)/10=0
  selected : (r.val=10 ∨ r.val=15) ∧ (r.val=15 → a.val=0) ∧
    (l.val=5 ∨ (l.val=6 ∧ c.val=0)) ∧ (m.val+d.val)/10=1

section Profile
variable {width : Nat} {rows : List (List Nat)} {base : Nat}
variable {j : Fin 3} {x y u t p s k : Fin 19}
variable {a b c A B C D E F G H : Fin 2}

private theorem late_actual (hc : capsB width rows=true)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoFuture.ActualProfile
      width rows base j x y u t p s k a b c A B C D E F G H) :
    ∃ (r T l m n : Fin 19) (aa bb cc dd ee : Fin 2),
      LateProfile width rows base r T l m n aa bb cc dd ee := by
  have hw8 := prior.prior.columns.boundary.width_eight
  have hw7 : 7≤width := by omega
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide)))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide)))
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide)))
  let r : Fin 19 := ⟨(rows.getD (base+55) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports55.2.2.1)⟩
  let T : Fin 19 := ⟨(rows.getD (base+56) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports56.2.2.1)⟩
  let l : Fin 19 := ⟨(rows.getD (base+57) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports57.2.2.1)⟩
  let m : Fin 19 := ⟨(rows.getD (base+58) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports58.2.2.1)⟩
  let n : Fin 19 := ⟨(rows.getD (base+59) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports59.2.2.1)⟩
  have index55 : 7<(rows.getD (base+55) []).length := by rw [ports55.1]; omega
  have index56 : 7<(rows.getD (base+56) []).length := by rw [ports56.1]; omega
  have index57 : 6<(rows.getD (base+57) []).length := by rw [ports57.1]; omega
  have index58 : 6<(rows.getD (base+58) []).length := by rw [ports58.1]; omega
  have index59 : 6<(rows.getD (base+59) []).length := by rw [ports59.1]; omega
  have q55seven : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,2] := by
    simpa only [prior.source_two] using prior.prior.columns.boundary.incoming.q55
  have q56seven : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,5] := by
    simpa only [prior.seventh56] using prior.prior.columns.boundary.incoming.q56
  have q57six : (rows.getD (base+57) []).take 6=[8,9,7,8,14,12] := by
    simpa only [prior.sixth57] using prior.prior.columns.boundary.incoming.q57
  have q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,8,2,r.val] := by
    simpa only [q55seven] using take_succ_getD (rows.getD (base+55) []) 7 index55
  have q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,16,5,T.val] := by
    simpa only [q56seven] using take_succ_getD (rows.getD (base+56) []) 7 index56
  have q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,14,12,l.val] := by
    simpa only [q57six] using take_succ_getD (rows.getD (base+57) []) 6 index57
  have q58 : (rows.getD (base+58) []).take 7=[16,18,14,17,9,5,m.val] := by
    simpa only [prior.q58] using take_succ_getD (rows.getD (base+58) []) 6 index58
  have q59 : (rows.getD (base+59) []).take 7=[15,16,14,13,7,15,n.val] := by
    simpa only [prior.q59] using take_succ_getD (rows.getD (base+59) []) 6 index59
  obtain ⟨aa,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨bb,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  obtain ⟨cc,ccut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨dd,dcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw7 7 (by decide)
  let ee : Fin 2 := ⟨highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7,
    Nat.lt_succ_of_le (ports59.2.2.2.2.1 7)⟩
  have sourceCut : (r.val+aa.val)/10=1 := by
    have gate := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      7 hw8 _ q55 aa acut
    change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=
      (r.val+aa.val)/10 at gate
    exact gate.symm.trans
      (prior.prior.columns.boundary.incoming.Ccut.symm.trans prior.cut55_seven)
  have cut57 : (l.val+cc.val)/10=0 := by
    have gate := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      6 hw7 _ q57 cc ccut
    change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=
      (l.val+cc.val)/10 at gate
    exact gate.symm.trans
      (prior.prior.columns.boundary.incoming.Ecut.symm.trans prior.Ezero)
  have cut59 : (n.val+ee.val)/10=0 := by
    have gate := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
      6 hw7 _ q59 ee rfl
    change highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=
      (n.val+ee.val)/10 at gate
    exact gate.symm.trans (prior.Gcut.symm.trans prior.Gzero)
  have image55 : (rows.getD (base+56) []).take 8=
      (step 55 [7,6,3,5,8,8,2,r.val] aa.val).take 8 := by
    simpa only [forwardPrefix,q55] using out55
  have image56 : T.val=r.val%10+(r.val+aa.val)%10 :=
    (take_value _ _ 8 7 (by decide) image55).trans (eight56_image r.val aa.val)
  have image56row : (rows.getD (base+57) []).take 7=
      (step 56 [14,12,6,10,16,16,5,T.val] bb.val).take 7 := by
    simpa only [forwardPrefix,q56] using out56
  have raw57 := (take_value _ _ 7 6 (by decide) image56row).trans
    (seven57_image T.val bb.val)
  have qbound56 : (T.val+bb.val)/10≤1 := by
    have ht := T.isLt
    have hb := bb.isLt
    omega
  have rem56 : (5+(T.val+bb.val)/10)%10=5+(T.val+bb.val)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have image57 : l.val=T.val%10+5+(T.val+bb.val)/10 := by
    simpa only [rem56,Nat.add_assoc] using raw57
  have image57row : (rows.getD (base+58) []).take 7=
      (step 57 [8,9,7,8,14,12,l.val] cc.val).take 7 := by
    simpa only [forwardPrefix,q57] using out57
  have image58 : m.val=(l.val+1)%10+(l.val+cc.val)%10 :=
    (take_value _ _ 7 6 (by decide) image57row).trans (seven58_image l.val cc.val)
  have image58row : (rows.getD (base+59) []).take 7=
      (step 58 [16,18,14,17,9,5,m.val] dd.val).take 7 := by
    simpa only [forwardPrefix,q58] using out58
  have raw59 := (take_value _ _ 7 6 (by decide) image58row).trans
    (seven59_image m.val dd.val)
  have qbound58 : (m.val+dd.val)/10≤1 := by
    have hm := m.isLt
    have hd := dd.isLt
    omega
  have rem58 : (5+(m.val+dd.val)/10)%10=5+(m.val+dd.val)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have image59 : n.val=m.val%10+5+(m.val+dd.val)/10 := by
    simpa only [rem58,Nat.add_assoc] using raw59
  have selected := next_source r.val aa.val T.val bb.val l.val cc.val m.val dd.val n.val ee.val
    (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ aa.isLt)
    (Nat.le_of_lt_succ T.isLt) (Nat.le_of_lt_succ bb.isLt)
    (Nat.le_of_lt_succ cc.isLt) (Nat.le_of_lt_succ dd.isLt)
    sourceCut image56 image57 cut57 image58 image59 cut59
  exact ⟨r,T,l,m,n,aa,bb,cc,dd,ee,{
    rval := rfl
    tval := rfl
    lval := rfl
    mval := rfl
    nval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := rfl
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    sourceCut := sourceCut
    image56 := image56
    image57 := image57
    cut57 := cut57
    image58 := image58
    image59 := image59
    cut59 := cut59
    selected := selected }⟩

private theorem width_nine (hc : capsB width rows=true)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoFuture.ActualProfile
      width rows base j x y u t p s k a b c A B C D E F G H)
    (r T l m n : Fin 19) (aa bb cc dd ee : Fin 2)
    (later : LateProfile width rows base r T l m n aa bb cc dd ee) :
    9≤width := by
  have lower := prior.prior.columns.boundary.width_eight
  by_cases h : 9≤width
  · exact h
  · have widthEight : width=8 := by omega
    subst width
    have ports55 := edge_ports 8 (base+55) _ _
      (actual_edge 8 rows hc (base+55) (phase_lt base 55 hb (by decide)))
    have rPhysical : r.val=scalar (base+55) := by
      have tail55 : (rows.getD (base+55) []).getD 7 0=scalar (base+55) := by
        simpa only [tailDigit] using
          caps_scalar_tail 8 rows hc (base+55) (phase_lt base 55 hb (by decide))
      exact later.rval.trans tail55
    have TPhysical : T.val=scalar (base+56) := by
      have tail56 : (rows.getD (base+56) []).getD 7 0=scalar (base+56) := by
        simpa only [tailDigit] using
          caps_scalar_tail 8 rows hc (base+56) (phase_lt base 56 hb (by decide))
      exact later.tval.trans tail56
    have aPhysical : aa.val=scalarCarry (base+55) := by
      have ending : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=
          scalarCarry (base+55) := by
        simpa only [ports55.1] using
          highCarryAt_length (rows.getD (base+55) []) (scalarCarry (base+55))
      exact later.acut.trans ending
    have cut : (scalar (base+55)+scalarCarry (base+55))/10=1 := by
      simpa only [rPhysical,aPhysical] using later.sourceCut
    have image : scalar (base+56)=
        (scalar (base+55))%10+(scalar (base+55)+scalarCarry (base+55))%10 := by
      simpa only [rPhysical,aPhysical,TPhysical] using later.image56
    exact False.elim (physical_eight base hb cut image)

end Profile

theorem profile_outer_incoming_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (x s t u v w z r y : Fin 19) (f D A : Fin 2)
    (prior : Terminal56SixSixteenSixteenSource.NineProfile
      width rows base x s t u v w z r y f D A)
    (hx : x.val=16)
    (hSeven : (rows.getD (base+53) []).getD 6 0=9)
    (hEight : (rows.getD (base+53) []).getD 7 0=2)
    (hCut : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=0) :
    False := by
  have zSix : z.val=6 := by
    rcases prior.seventh52 with h | h <;> omega
  have yNine : y.val=9 := prior.yval.trans hSeven
  have image7 : r.val%10+(6+(r.val+D.val)/10)%10=9 := by
    simpa only [zSix,yNine] using prior.cell_image.symm
  have rChoices := incoming_r r.val D.val
    (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ D.isLt) image7
  have facts51 := phase_facts base 51 hb (by decide)
  have facts52 := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by
    simpa only [facts52.2.1] using
      actual_edge width rows hc (base+52) facts52.1
  have ports52 := edge_ports width (base+52) _ _ edge52
  have index8 : 8<(rows.getD (base+52) []).length := by rw [ports52.1]; omega
  have index7 : 7<(rows.getD (base+52) []).length := by omega
  let n := (rows.getD (base+52) []).getD 8 0
  let e := highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 9
  let L := lowCarryAt (rows.getD (base+52) [])
    (leftLow (base+52) (cut (base+52))) 7
  have link : D.val=(n+e)/10 := by
    calc
      D.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8 := prior.Dcut
      _=(n+e)/10 := highCarryAt_eq _ _ 8 index8
  have clock52 : clock (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have cell := moving_cell width (base+52) _ _ edge52 clock52 advance52 7 (by omega)
  have image := cell.symm.trans hEight
  rw [lowDigitAt_eq _ _ 8 index8,highDigitAt_eq _ _ 7 index7,
    lowCarryAt_succ _ _ 7 index7,←prior.rval,←prior.Dcut] at image
  change (n+(r.val+L)/10)%10+(r.val+D.val)%10=2 at image
  have chosen := incoming_eighth r.val L n D.val e rChoices
    (ports52.2.2.2.1 7) (getD_bound _ 8 ports52.2.2.1)
    (Nat.le_of_lt_succ D.isLt) (ports52.2.2.2.2.1 9) link image
  have rTwelve := chosen.1
  have nNine := chosen.2.2.1
  have eZero := chosen.2.2.2
  have low8 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 8=1 := by
    rw [lowCarryAt_succ _ _ 7 index7,←prior.rval,rTwelve]
    have lowBound := ports52.2.2.2.1 7
    omega
  have low9 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 9=1 := by
    rw [lowCarryAt_succ _ _ 8 index8,low8]
    change (n+1)/10=1
    rw [nNine]
  have previous : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8=9 := by
    rw [highDigitAt_eq _ _ 8 index8]
    change (n+e)%10=9
    rw [nNine,eZero]
  have edge51 : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    have time : base+52-1=base+51 := by omega
    rw [time]
    simpa only [facts51.2.1] using
      actual_edge width rows hc (base+51) facts51.1
  have clock51 : clock (base+52-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance51 : advance (base+52-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+52)
    (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
    edge51 edge52 clock51 advance51 clock52 advance52 9 (by decide) hw9
    low9 eZero (by simpa only [facts52.2.1] using hCut) previous

structure EarlierProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x y u t r z R : Fin 19) (A B mu nu : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+53) []).getD 7 0
  Rval : R.val=(rows.getD (base+54) []).getD 7 0
  mucut : mu.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8
  nucut : nu.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 8
  q53 : (rows.getD (base+53) []).take 8=
    Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y.val,z.val]
  q54 : (rows.getD (base+54) []).take 8=
    Terminal56SixSixteenSixthSource.source54 j ++ [u.val,t.val,R.val]
  image53 : (rows.getD (base+54) []).take 8=
    (step 53 (Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y.val,z.val]) mu.val).take 8
  image54 : (rows.getD (base+55) []).take 8=
    (step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val,t.val,R.val]) nu.val).take 8
  link53 : A.val=(z.val+mu.val)/10
  link54 : B.val=(R.val+nu.val)/10
  uTwelve : u.val=12
  tNine : t.val=9
  Bzero : B.val=0
  source54 : (r.val=10 ∧ R.val=0) ∨ (r.val=15 ∧ R.val=5)

section Profile
variable {width : Nat} {rows : List (List Nat)} {base : Nat}
variable {j : Fin 3} {x y u t p s k : Fin 19}
variable {a b c A B C D E F G H : Fin 2}

private theorem two_coordinates
    (prior : Terminal56SixSixteenSixteenTwoFuture.ActualProfile
      width rows base j x y u t p s k a b c A B C D E F G H) :
    (((j.val=0 ∨ j.val=2) ∧ x.val=16 ∧ y.val=9 ∧ A.val=0) ∨
      (j.val=1 ∧ x.val=6 ∧ y.val=4 ∧ A.val=1)) ∧
      u.val=12 ∧ t.val=9 ∧ b.val=0 := by
  have selected :
      ((j.val=0 ∨ j.val=2) ∧
        ((x.val=11 ∧ Terminal56SixSixteenSixteenSeventh.OuterEleven y.val A.val b.val t.val p.val C.val) ∨
         (x.val=16 ∧ Terminal56SixSixteenSixteenSeventh.OuterSixteen y.val A.val b.val t.val p.val C.val))) ∨
      (j.val=1 ∧ x.val=6 ∧ Terminal56SixSixteenSixteenSeventh.Middle y.val A.val b.val t.val p.val C.val) := by
    rcases prior.prior.selected with left | ⟨hj,hx,picked,_⟩
    · exact Or.inl left
    · exact Or.inr ⟨hj,hx,picked⟩
  exact source_two_coordinates j.val x.val y.val u.val t.val p.val a.val b.val A.val C.val
    prior.prior.columns.sixth54 prior.prior.columns.link53 prior.source_two selected

private theorem earlier_actual (hc : capsB width rows=true)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoFuture.ActualProfile
      width rows base j x y u t p s k a b c A B C D E F G H)
    (r T l m n : Fin 19) (aa bb cc dd ee : Fin 2)
    (later : LateProfile width rows base r T l m n aa bb cc dd ee) :
    ∃ (z R : Fin 19) (mu nu : Fin 2),
      EarlierProfile width rows base j x y u t r z R A B mu nu := by
  have hw8 := prior.prior.columns.boundary.width_eight
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (phase_lt base 54 hb (by decide)))
  let z : Fin 19 := ⟨(rows.getD (base+53) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports53.2.2.1)⟩
  let R : Fin 19 := ⟨(rows.getD (base+54) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports54.2.2.1)⟩
  have index53 : 7<(rows.getD (base+53) []).length := by rw [ports53.1]; omega
  have index54 : 7<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have q53 : (rows.getD (base+53) []).take 8=
      Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y.val,z.val] := by
    simpa only [prior.prior.columns.q53,List.append_assoc] using
      take_succ_getD (rows.getD (base+53) []) 7 index53
  have q54 : (rows.getD (base+54) []).take 8=
      Terminal56SixSixteenSixthSource.source54 j ++ [u.val,t.val,R.val] := by
    simpa only [prior.prior.columns.q54,List.append_assoc] using
      take_succ_getD (rows.getD (base+54) []) 7 index54
  obtain ⟨mu,mucut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨nu,nucut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 8 (by decide) hw8 8 (by decide)
  have image53 : (rows.getD (base+54) []).take 8=
      (step 53 (Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y.val,z.val]) mu.val).take 8 := by
    simpa only [forwardPrefix,q53] using out53
  have image54 : (rows.getD (base+55) []).take 8=
      (step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val,t.val,R.val]) nu.val).take 8 := by
    simpa only [forwardPrefix,q54] using out54
  have link53 : A.val=(z.val+mu.val)/10 := by
    calc
      A.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7 :=
        prior.prior.columns.Acut
      _=(z.val+mu.val)/10 := by
        simpa only [←mucut] using highCarryAt_eq _ (scalarCarry (base+53)) 7 index53
  have link54 : B.val=(R.val+nu.val)/10 := by
    calc
      B.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7 :=
        prior.prior.columns.Bcut
      _=(R.val+nu.val)/10 := by
        simpa only [←nucut] using highCarryAt_eq _ (scalarCarry (base+54)) 7 index54
  have coordinates := two_coordinates prior
  have uTwelve := coordinates.2.1
  have tNine := coordinates.2.2.1
  have bZero := coordinates.2.2.2
  have Bzero : B.val=0 := by
    have gate := prior.prior.columns.link54
    rw [bZero,tNine] at gate
    have bound := B.isLt
    omega
  have zero54 : (R.val+nu.val)/10=0 := link54.symm.trans Bzero
  have image54literal : (rows.getD (base+55) []).take 8=
      (step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [12,9,R.val]) nu.val).take 8 := by
    simpa only [uTwelve,tNine] using image54
  have raw := later.rval.trans
    ((take_value _ _ 8 7 (by decide) image54literal).trans (eight55_image j R.val nu.val))
  have rawSimple : r.val=(R.val+1)%10+9 := by
    simpa only [zero54] using raw
  have selected := source54_ports R.val nu.val r.val
    (Nat.le_of_lt_succ nu.isLt) zero54 rawSimple later.selected.1
  exact ⟨z,R,mu,nu,{
    zval := rfl
    Rval := rfl
    mucut := mucut
    nucut := nucut
    q53 := q53
    q54 := q54
    image53 := image53
    image54 := image54
    link53 := link53
    link54 := link54
    uTwelve := uTwelve
    tNine := tNine
    Bzero := Bzero
    source54 := selected }⟩

private theorem outer_false (hc : capsB width rows=true)
    (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (prior : Terminal56SixSixteenSixteenTwoFuture.ActualProfile
      width rows base j x y u t p s k a b c A B C D E F G H)
    (r z R : Fin 19) (mu nu : Fin 2)
    (earlier : EarlierProfile width rows base j x y u t r z R A B mu nu)
    (outer : (j.val=0 ∨ j.val=2) ∧ x.val=16 ∧ y.val=9 ∧ A.val=0) :
    False := by
  obtain ⟨jOuter,xSixteen,yNine,AZero⟩ := outer
  have image53 : (rows.getD (base+54) []).take 8=
      (step 53 (Terminal56SixSixteenSixthSource.source53 j ++ [16,9,z.val]) mu.val).take 8 := by
    simpa only [xSixteen,yNine] using earlier.image53
  have image := earlier.Rval.trans
    ((take_value _ _ 8 7 (by decide) image53).trans (eight54_outer_image j z.val mu.val))
  have rangeR : R.val=0 ∨ R.val=5 := by
    rcases earlier.source54 with h | h <;> omega
  have zero53 : (z.val+mu.val)/10=0 := earlier.link53.symm.trans AZero
  obtain ⟨zTwo,muZero,_⟩ := outer_eighth z.val mu.val R.val
    (Nat.le_of_lt_succ mu.isLt) zero53 image rangeR
  have actualSeven : (rows.getD (base+53) []).getD 6 0=9 :=
    prior.prior.columns.yval.symm.trans yNine
  have actualEight : (rows.getD (base+53) []).getD 7 0=2 :=
    earlier.zval.symm.trans zTwo
  have actualCut : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=0 :=
    earlier.mucut.symm.trans muZero
  obtain ⟨j0,x0,a0,b0,c0,source,choice⟩ := prior.prior.columns.original.source
  have sameJ : j0.val=j.val :=
    source53_injective j0 j (source.five53.symm.trans prior.prior.columns.source.five53)
  have sameX : x0.val=x.val :=
    source.xval.trans prior.prior.columns.source.xval.symm
  rcases choice with ⟨jOne,_⟩ | ⟨_,S,T,U,V,W,Z,R0,Y,f0,D0,A0,nine⟩
  · omega
  · exact profile_outer_incoming_excluded width rows hc base hb hw9
      x0 S T U V W Z R0 Y f0 D0 A0 nine (sameX.trans xSixteen)
      actualSeven actualEight actualCut

end Profile

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x y u t p s k r T l m n z R : Fin 19)
    (a b c A B C D E F G H aa bb cc dd ee mu nu : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenTwoFuture.ActualProfile
    width rows base j x y u t p s k a b c A B C D E F G H
  later : LateProfile width rows base r T l m n aa bb cc dd ee
  earlier : EarlierProfile width rows base j x y u t r z R A B mu nu
  width_nine : 9≤width
  middle : j.val=1 ∧ x.val=6 ∧ y.val=4 ∧ A.val=1
  eighth : (z.val=10 ∧ mu.val=0 ∧ R.val=0) ∨
    (z.val=12 ∧ mu.val=1 ∧ R.val=5)

theorem caps_phase56_six_sixteen_sixteen_two_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    ∃ (j : Fin 3) (x y u t p s k r T l m n z R : Fin 19)
      (a b c A B C D E F G H aa bb cc dd ee mu nu : Fin 2),
      ActualProfile width rows base j x y u t p s k r T l m n z R
        a b c A B C D E F G H aa bb cc dd ee mu nu := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,F,G,H,prior⟩ :=
    Terminal56SixSixteenSixteenTwoFuture.caps_phase56_six_sixteen_sixteen_two_future_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨r,T,l,m,n,aa,bb,cc,dd,ee,later⟩ := late_actual hc hb prior
  have hw9 := width_nine hc hb prior r T l m n aa bb cc dd ee later
  obtain ⟨z,R,mu,nu,earlier⟩ := earlier_actual hc hb prior r T l m n aa bb cc dd ee later
  have picked : j.val=1 ∧ x.val=6 ∧ y.val=4 ∧ A.val=1 := by
    rcases (two_coordinates prior).1 with outer | middle
    · exact False.elim (outer_false hc hb hw9 prior r z R mu nu earlier outer)
    · exact middle
  obtain ⟨jOne,xSix,yFour,AOne⟩ := picked
  have eqj : j=(1 : Fin 3) := Fin.ext jOne
  have literal : (rows.getD (base+54) []).take 8=
      (step 53 [12,10,5,6,7,6,4,z.val] mu.val).take 8 := by
    simpa only [eqj,Terminal56SixSixteenSixthSource.source53,xSix,yFour] using earlier.image53
  have image := earlier.Rval.trans
    ((take_value _ _ 8 7 (by decide) literal).trans (eight54_middle_image z.val mu.val))
  have cut : (z.val+mu.val)/10=1 := earlier.link53.symm.trans AOne
  have rangeR : R.val=0 ∨ R.val=5 := by
    rcases earlier.source54 with h | h <;> omega
  have eighth := middle_eighth z.val mu.val R.val
    (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ mu.isLt) cut image rangeR
  exact ⟨j,x,y,u,t,p,s,k,r,T,l,m,n,z,R,
    a,b,c,A,B,C,D,E,F,G,H,aa,bb,cc,dd,ee,mu,nu,{
      prior := prior
      later := later
      earlier := earlier
      width_nine := hw9
      middle := ⟨jOne,xSix,yFour,AOne⟩
      eighth := eighth }⟩

theorem caps_phase56_six_sixteen_sixteen_two_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    9≤width ∧ (rows.getD (base+53) []).take 7=[12,10,5,6,7,6,4] ∧
      (((rows.getD (base+53) []).getD 7 0=10 ∧
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=0) ∨
       ((rows.getD (base+53) []).getD 7 0=12 ∧
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=1)) := by
  obtain ⟨j,x,y,u,t,p,s,k,r,T,l,m,n,z,R,
    a,b,c,A,B,C,D,E,F,G,H,aa,bb,cc,dd,ee,mu,nu,profile⟩ :=
    caps_phase56_six_sixteen_sixteen_two_eighth_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨jOne,xSix,yFour,_⟩ := profile.middle
  have eqj : j=(1 : Fin 3) := Fin.ext jOne
  have row : (rows.getD (base+53) []).take 7=[12,10,5,6,7,6,4] := by
    have cropped := congrArg (List.take 7) profile.earlier.q53
    simpa only [List.take_take,eqj,Terminal56SixSixteenSixthSource.source53,xSix,yFour] using cropped
  refine ⟨profile.width_nine,row,?_⟩
  rcases profile.eighth with ⟨hz,hmu,_⟩ | ⟨hz,hmu,_⟩
  · exact Or.inl ⟨profile.earlier.zval.symm.trans hz,profile.earlier.mucut.symm.trans hmu⟩
  · exact Or.inr ⟨profile.earlier.zval.symm.trans hz,profile.earlier.mucut.symm.trans hmu⟩

#print axioms profile_outer_incoming_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_eighth_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eighth_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEighth
