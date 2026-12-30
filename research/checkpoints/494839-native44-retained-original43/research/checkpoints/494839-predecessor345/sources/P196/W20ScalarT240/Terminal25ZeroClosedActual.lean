import P196.W20ScalarT240.Terminal25ZeroClosedAlgebra
import P196.W20ScalarT240.Terminal29ZeroSixthFutureActual
import P196.W20ScalarT240.Terminal33SixTwelveClosedActual
import P196.W20ScalarT240.Terminal13TwelveSixReturnResidualActual

namespace W20ScalarT240.Terminal25ZeroClosed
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

theorem caps_phase25_zero_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) : False := by
  have hw5 : 5≤width := by omega
  obtain ⟨A,y,a29,b30,c31,d32,e33,p⟩ :=
    Terminal29ZeroSixthFuture.caps_phase25_zero_zero_sixth_profile
      width rows hc base hb hw6 entry
  obtain ⟨j,a33,b34,c35,d36,e37,prior⟩ := p.prior
  rcases prior.refined with twelve | thirteen
  · have q33 : (rows.getD (base+33) []).take 4=[10,3,6,12] := by
      simpa only [twelve.1] using prior.q33
    exact Terminal33SixTwelveClosed.caps_phase33_six_twelve_excluded
      width rows hc base hb hw5 q33
  · have q33four : (rows.getD (base+33) []).take 4=[10,3,6,13] := by
      simpa only [thirteen.1] using prior.q33
    have value33three : (rows.getD (base+33) []).getD 3 0=13 :=
      take_value _ _ 4 3 (by decide) q33four
    have cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0 :=
      prior.acut.symm.trans thirteen.2.1
    have cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=0 :=
      prior.ccut.symm.trans thirteen.2.2.1
    have fifth : (rows.getD (base+33) []).getD 4 0∈[8,9] := by
      rcases p.fifth with low | high
      · have bad := low.2.1
        omega
      · rcases high.2 with low | high
        · have bad := low.1
          omega
        · exact high.2
    let w := (rows.getD (base+33) []).getD 4 0
    have bounds : 8≤w ∧ w≤9 := by
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at fifth
      omega
    let k : Fin 2 := ⟨w-8,by omega⟩
    have kw : 8+k.val=w := by dsimp [k]; omega
    have ports33 := edge_ports width (base+33) _ _
      (actual_edge width rows hc _ (by omega))
    have q33 : (rows.getD (base+33) []).take 5=[10,3,6,13,8+k.val] := by
      rw [take_succ_getD _ 4 (by rw [ports33.1]; omega),q33four]
      change [10,3,6,13] ++ [w]=[10,3,6,13,8+k.val]
      rw [←kw]
      rfl
    obtain ⟨a,acut,out33⟩ := caps_forward_prefix width rows hc base hb
      33 (by decide) 5 (by decide) hw5 5 (by decide)
    have q34 : (rows.getD (base+34) []).take 5=row34 k a := by
      change (rows.getD (base+34) []).take 5=
        (step 33 ((rows.getD (base+33) []).take 5) a.val).take 5 at out33
      simpa only [q33,row34] using out33
    obtain ⟨b,bcut,out34⟩ := caps_forward_prefix width rows hc base hb
      34 (by decide) 5 (by decide) hw5 5 (by decide)
    have q35 : (rows.getD (base+35) []).take 5=row35 k a b := by
      change (rows.getD (base+35) []).take 5=
        (step 34 ((rows.getD (base+34) []).take 5) b.val).take 5 at out34
      simpa only [q34,row35] using out34
    obtain ⟨c,ccut,_⟩ := caps_forward_prefix width rows hc base hb
      35 (by decide) 5 (by decide) hw5 5 (by decide)
    have rec33 := actual_cut width rows hc (base+33) (by omega) 4 hw5 _ q33 a acut
    have zero33 : (8+k.val+a.val)/10=0 := rec33.symm.trans cut33
    have rec35 := actual_cut width rows hc (base+35) (by omega) 4 hw5 _ q35 c ccut
    have zero35 : ((row35 k a b).getD 4 0+c.val)/10=0 := rec35.symm.trans cut35
    have one35 := certificate k a b c zero33
    exact Nat.zero_ne_one (zero35.symm.trans one35)

theorem caps_original_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (zero25 : (rows.getD (base+25) []).getD 5 0=0) : False := by
  obtain ⟨hw,prior,alternatives⟩ :=
    Terminal13TwelveSixReturnResidual.caps_original_zero_or_seven
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  rcases alternatives with zero | seven
  · exact caps_phase25_zero_zero_excluded width rows hc base hb (by omega) zero
  · have value := take_value _ _ 6 5 (by decide) seven.1
    change (rows.getD (base+25) []).getD 5 0=7 at value
    omega

theorem caps_original_return_only_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ Terminal13TwelveSixReturnResidual.ActualProfile rows base k11 ∧
    (rows.getD (base+25) []).take 6=[8,12,10,1,1,7] ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1 ∧
    (rows.getD (base+29) []).getD 4 0=8 ∧
    (rows.getD (base+33) []).take 4=[10,1,2,11] := by
  obtain ⟨hw,prior,alternatives⟩ :=
    Terminal13TwelveSixReturnResidual.caps_original_zero_or_seven
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  rcases alternatives with zero | seven
  · exact False.elim (caps_phase25_zero_zero_excluded width rows hc base hb (by omega) zero)
  · exact ⟨hw,prior,seven⟩

#print axioms caps_phase25_zero_zero_excluded
#print axioms caps_original_zero_excluded
#print axioms caps_original_return_only_seven
end W20ScalarT240.Terminal25ZeroClosed
