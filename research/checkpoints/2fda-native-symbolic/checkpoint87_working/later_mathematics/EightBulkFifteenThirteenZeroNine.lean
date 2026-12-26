import P196.NeutralNineCap.EightBulkFifteenThirteenSmallCarry
import P196.NeutralNineCap.EightBulkClosingPrefix

/-! A further genuine predecessor restriction for the surviving (15,13)
pair. The zero-window branch retains the exact inner source and target. -/
namespace NeutralNineCap.EightBulkFifteenThirteenZeroNine
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LiftProfile (P W L : List Nat) (J : Nat) : Prop :=
  ∃ Q : List Nat, ∃ p : Nat,
    P=Q++[p] ∧ (p=0 ∨ p=9) ∧ bounded Q ∧
    ∃ Z M Y N : List Nat, ∃ z y m : Nat,
      W=Z++[z,16] ∧ L=M++[7,6] ∧
      Z=Y++[y] ∧ M=N++[m] ∧
      N=window Y 1 ((y+(z+1)/10)/10) [(y+exitCarry Y 1)%10] [J] [] ∧
      aligned N 0 (m/10)=[9]++Q ∧
      bounded Y ∧ bounded N ∧ y≤18 ∧
      ((m=9 ∧ p=9 ∧ exitCarry N 0=1) ∨
       (m=10 ∧ p=0 ∧ exitCarry N 0=0 ∧ z=0 ∧ y=9 ∧ exitCarry Y 1=1))

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_last (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 0=
      aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem fifteen_inner (z c T d : Nat)
    (h : EightBulkClosingSmallPairPredecessors.InnerOptions z c T d 15 13) :
    T=7 ∧ d=1 ∧ (z=0 ∨ (z=9 ∧ c=1)) := by
  rcases h with h13|h0|h9|h14
  · exact ⟨h13.2.2.1,by omega,h13.2.2.2.2⟩
  · exact False.elim ((by decide : (13 : Nat)≠18) h0.1)
  · exact False.elim ((by decide : (13 : Nat)≠18) h9.1)
  · exact False.elim ((by decide : (13 : Nat)≠18) h14.1)

private theorem closing_last_bound (z c y : Nat) (hc : c≤1)
    (h : z=0 ∨ (z=9 ∧ c=1)) :
    (z+c)%10+(y+(z+1)/10)%10≤10 := by
  have hm := Nat.mod_lt (y+(z+1)/10) (by decide : 0<10)
  rcases h with hz|⟨hz,hc1⟩
  · rw [hz,Nat.zero_add,Nat.mod_eq_of_lt (show c<10 by omega)]
    omega
  · rw [hz,hc1]
    omega

private theorem prefix_nonempty (R0 P : List Nat)
    (h : word 0++R0=P++[15,13,6,11,10,5,5,5,1,4]) : P≠[] := by
  intro hp
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  rw [hp] at hh
  change (0 : Nat)=15 at hh
  exact (by decide : (0 : Nat)≠15) hh

private theorem small_one_options (m c : Nat) (hm : m≤10) (hc : c≤1)
    (h : (m+c)/10=1) : (m=9 ∧ c=1) ∨ m=10 := by omega

private theorem ten_source (z c y d : Nat) (hy : y≤18) (hc : c≤1) (hd : d≤1)
    (hcarry : c=(y+d)/10) (hz : z=0 ∨ (z=9 ∧ c=1))
    (h : (z+c)%10+(y+(z+1)/10)%10=10) : z=0 ∧ y=9 ∧ d=1 := by
  have hm := Nat.mod_lt y (by decide : 0<10)
  rcases hz with hz0|⟨hz9,hc1⟩
  · have hc10 : c<10 := by omega
    have hh : c+y%10=10 := by
      simpa only [hz0,Nat.zero_add,Nat.mod_eq_of_lt hc10,
        Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using h
    have hc1 : c=1 := by omega
    have hy9 : y=9 := by
      have hdiv := Nat.mod_add_div y 10
      omega
    have hd1 : d=1 := by
      rw [hc1,hy9] at hcarry
      omega
    exact ⟨hz0,hy9,hd1⟩
  · have hm1 := Nat.mod_lt (y+1) (by decide : 0<10)
    have hh : (y+1)%10=10 := by
      simpa only [hz9,hc1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add] using h
    omega

private theorem nine_zero_carry (c : Nat) (hc : c≤1)
    (h : (9+c)/10=0) : c=0 := by omega


theorem closing_fifteen_thirteen_lift
    (P W L : List Nat) (J : Nat)
    (hne : P≠[]) (hP : bounded P) (hJ : J≤9)
    (hprof : EightBulkClosingSmallPairPredecessors.PrefixProfile P W L 15 13 J) :
    LiftProfile P W L J := by
  obtain ⟨Z,M,z,w,T,t,hW,hL,hMwindow,hlen,hZ,hM,hA,hwt,hopt⟩ := hprof
  have hs := fifteen_inner z (exitCarry Z 1) T (exitCarry M 0) hopt
  have hMone : exitCarry M 0=1 := hs.2.1
  have hA0 : aligned M 0 0=[9]++P := by
    simpa only [hs.1,Nat.reduceDiv] using hA
  have hwt0 : w=16 ∧ t=6 := by
    rcases hwt with h13|h18
    · exact h13.2
    · exact False.elim ((by decide : (13 : Nat)≠18) h18.1)
  have hW16 : W=Z++[z,16] := by simpa only [hwt0.1] using hW
  have hL76 : L=M++[7,6] := by simpa only [hs.1,hwt0.2] using hL
  have hcZ : exitCarry Z 1≤1 := exit_bound Z 1 (by decide) hZ
  have hZne : Z≠[] := by
    intro hz
    apply hne
    apply List.length_eq_zero.mp
    have hh := hlen
    rw [hz,List.length_nil] at hh
    exact hh.symm
  rcases List.eq_nil_or_concat Z with hz0|⟨Y,y,hZsplit⟩
  · exact False.elim (hZne hz0)
  · rw [List.concat_eq_append] at hZsplit
    have hYb : bounded Y := fun x hx => hZ x (by
      rw [hZsplit]
      exact List.mem_append_left [y] hx)
    have hy : y≤18 := hZ y (by rw [hZsplit]; simp)
    have hcY : exitCarry Y 1≤1 := exit_bound Y 1 (by decide) hYb
    let m := (z+exitCarry Z 1)%10+(y+(z+1)/10)%10
    let N := window Y 1 ((y+(z+1)/10)/10) [(y+exitCarry Y 1)%10] [J] []
    have hMsplit : M=N++[m] := by
      calc
        M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := hMwindow
        _=window (Y++[y]) 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := by
          rw [hZsplit]
        _=N++[m] := padded_window_append Y y ((z+1)/10) ((z+exitCarry Z 1)%10) J
    have hm : m≤10 := closing_last_bound z (exitCarry Z 1) y hcZ hs.2.2
    have hNb : bounded N := fun x hx => hM x (by
      rw [hMsplit]
      exact List.mem_append_left [m] hx)
    have hcN : exitCarry N 0≤1 := exit_bound N 0 (by decide) hNb
    have hqM : (m+exitCarry N 0)/10=1 := by
      have hh := hMone
      rw [hMsplit,exit_append] at hh
      exact hh
    rcases List.eq_nil_or_concat P with hp0|⟨Q,p,hPsplit⟩
    · exact False.elim (hne hp0)
    · rw [List.concat_eq_append] at hPsplit
      have hQb : bounded Q := fun x hx => hP x (by
        rw [hPsplit]
        exact List.mem_append_left [p] hx)
      have hAlast : aligned N 0 (m/10)++[(m+exitCarry N 0)%10+m%10]=
          ([9]++Q)++[p] := by
        have hh := hA0
        rw [hMsplit,aligned_last,hPsplit] at hh
        simpa only [List.append_assoc] using hh
      have hvalue : (m+exitCarry N 0)%10+m%10=p :=
        last_cell_eq (aligned N 0 (m/10)) ([9]++Q) _ p hAlast
      have hinner : aligned N 0 (m/10)=[9]++Q := by
        have hh : aligned N 0 (m/10)++[p]=([9]++Q)++[p] := by
          simpa only [hvalue] using hAlast
        exact List.append_cancel_right hh
      rcases small_one_options m (exitCarry N 0) hm hcN hqM with ⟨hm9,hN1⟩|hm10
      · have hp9 : p=9 := by
          have hh := hvalue
          rw [hm9,hN1] at hh
          exact hh.symm
        exact ⟨Q,p,hPsplit,Or.inr hp9,hQb,Z,M,Y,N,z,y,m,
          hW16,hL76,hZsplit,hMsplit,rfl,hinner,hYb,hNb,hy,
          Or.inl ⟨hm9,hp9,hN1⟩⟩
      · have hcZform : exitCarry Z 1=(y+exitCarry Y 1)/10 := by
          simp only [hZsplit,exit_append,exitCarry]
        obtain ⟨hz0,hy9,hYone⟩ := ten_source z (exitCarry Z 1) y (exitCarry Y 1)
          hy hcZ hcY hcZform hs.2.2 hm10
        have hNzeroWindow : N=window Y 1 0 [0] [J] [] := by
          simp only [N,hz0,hy9,hYone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hNzero : exitCarry N 0=0 := by
          have hh := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
            Y J hYb hYone hJ (by simpa only [hNzeroWindow] using hNb)
          simpa only [hNzeroWindow] using hh
        have hpzero : p=0 := by
          have hh := hvalue
          rw [hm10,hNzero] at hh
          exact hh.symm
        exact ⟨Q,p,hPsplit,Or.inl hpzero,hQb,Z,M,Y,N,z,y,m,
          hW16,hL76,hZsplit,hMsplit,rfl,hinner,hYb,hNb,hy,
          Or.inr ⟨hm10,hpzero,hNzero,hz0,hy9,hYone⟩⟩


theorem returning_full_fifteen_thirteen_zero_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    ∃ Q : List Nat, ∃ p : Nat,
      P=Q++[p] ∧ bounded Q ∧ (p=0 ∨ p=9) ∧
      exitCarry P 1=0 ∧ (p=9 → exitCarry Q 1=0) := by
  have hW0 := existingSevenTailOpeningWindows k R hk h
  have hP : bounded P := fun x hx => hW0.source_bounded 0 (by decide) x (by
    rw [hroot]
    exact List.mem_append_left _ hx)
  have hne := prefix_nonempty (R 0) P hroot
  have hroot6 : word 0++R 0=(P++[15,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨W,L,_t,_ht,hWrow,hWone,hLrow,hLzero,hwindow,haligned,hlen⟩ :=
    returning_full_six_eleven_closing k R hk h (P++[15,13]) hroot6
  obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
  have hWb : bounded W := fun x hx => hXb x (by
    rw [hWrow]
    exact List.mem_append_left _ hx)
  have hLb : bounded L := fun x hx => hYb x (by
    rw [hLrow]
    exact List.mem_append_left _ hx)
  have hlen2 : W.length=P.length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen
  have haligned2 : aligned L 0 1=([9]++P)++[15,13] := by
    simpa only [List.append_assoc] using haligned
  have hchoice : EightBulkClosingSmallPairPredecessors.TailChoice 15 13 :=
    Or.inl ⟨rfl,Or.inr rfl⟩
  have hclosing := EightBulkClosingSmallPairPredecessors.closing_small_pair_predecessors
    P W L 15 13 (highA 302) hchoice hWb hLb hlen2 hWone hLzero hwindow haligned2
  obtain ⟨Q,p,hPQ,hp,hQb,_inner⟩ := closing_fifteen_thirteen_lift P W L (highA 302)
    hne hP (by decide) hclosing
  have hPzero := EightBulkFifteenThirteenSmallCarry.returning_full_fifteen_thirteen_carry_zero
    k R hk h P hroot
  refine ⟨Q,p,hPQ,hQb,hp,hPzero,?_⟩
  intro hp9
  have hcQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQb
  have hh := hPzero
  rw [hPQ,exit_append] at hh
  change (p+exitCarry Q 1)/10=0 at hh
  rw [hp9] at hh
  exact nine_zero_carry (exitCarry Q 1) hcQ hh

theorem returning_cap_fifteen_thirteen_zero_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    ∃ Q : List Nat, ∃ p : Nat,
      word 0++P=Q++[p] ∧ bounded Q ∧ (p=0 ∨ p=9) ∧
      exitCarry (word 0++P) 1=0 ∧ (p=9 → exitCarry Q 1=0) := by
  have hfull : word 0++R 0=(word 0++P)++[15,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fifteen_thirteen_zero_nine k R hk h (word 0++P) hfull

#print axioms closing_fifteen_thirteen_lift
#print axioms returning_full_fifteen_thirteen_zero_nine
#print axioms returning_cap_fifteen_thirteen_zero_nine
end NeutralNineCap.EightBulkFifteenThirteenZeroNine
