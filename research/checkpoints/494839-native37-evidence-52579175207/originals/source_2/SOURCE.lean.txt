import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal56SixSixteenSixteenSeventhTwo
open ColumnNormalization Terminal56SixSixteenSixteenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+53<240 ∧ base+54<240 ∧ base+54-1=base+53 ∧
    (base+53+1)%240=base+54 ∧ (base+54+1)%240=base+55 ∧
    clock (base+54-1)=0 ∧ advance (base+54-1)≠1 ∧
    clock (base+54)=1 ∧ advance (base+54)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem high_low (u l : Nat) (hu : 10≤u ∧ u≤18) (hl : l≤1) :
    (u+l)/10=1 := by omega

private theorem nine_zero (d : Nat) (hd : d≤1) (cut : (9+d)/10=0) : d=0 := by omega

private theorem bit_cases (d : Nat) (hd : d≤1) : d=0 ∨ d=1 := by omega

theorem caps_phase54_high_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (valueHigh : 10≤(rows.getD (base+54) []).getD 5 0 ∧
      (rows.getD (base+54) []).getD 5 0≤18)
    (value9 : (rows.getD (base+54) []).getD 6 0=9)
    (cut54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7=0)
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0) :
    False := by
  obtain ⟨lt53,lt54,pred,next53,next54,clockA,advanceA,clock54,advance54⟩ := phases base hb
  have edge53 : edgeB width (base+53) (rows.getD (base+53) [])
      (rows.getD (base+54) [])=true := by
    simpa only [next53] using actual_edge width rows hc (base+53) lt53
  have edge54 : edgeB width (base+54) (rows.getD (base+54) [])
      (rows.getD (base+55) [])=true := by
    simpa only [next54] using actual_edge width rows hc (base+54) lt54
  have edgeA : edgeB width (base+54-1) (rows.getD (base+53) [])
      (rows.getD (base+54) [])=true := by simpa only [pred] using edge53
  have ports54 := edge_ports width (base+54) _ _ edge54
  have index6 : 6<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7
  have index5 : 5<(rows.getD (base+54) []).length :=
    Nat.lt_trans (by decide : 5<6) index6
  have low6 : lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 6=1 := by
    calc
      _=((rows.getD (base+54) []).getD 5 0+
          lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 5)/10 :=
        lowCarryAt_succ _ _ 5 index5
      _=1 := high_low _ _ valueHigh (ports54.2.2.2.1 5)
  have low7 : lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 7=1 := by
    simpa only [value9,low6] using
      lowCarryAt_succ (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 6 index6
  have previous : highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=9 := by
    simpa only [value9,cut54] using
      highDigitAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 6 index6
  have target : highCarryAt (rows.getD (base+55) []) (scalarCarry ((base+54+1)%240)) 7=0 := by
    simpa only [next54] using cut55
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+54)
    (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
    edgeA edge54 clockA advanceA clock54 advance54 7 (by decide) hw7
    low7 cut54 target previous

theorem caps_phase54_ten_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (value10 : (rows.getD (base+54) []).getD 5 0=10)
    (value9 : (rows.getD (base+54) []).getD 6 0=9)
    (cut54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7=0)
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0) :
    False := by
  exact caps_phase54_high_nine_zero_excluded width rows hc base hb hw7
    (by rw [value10]; decide) value9 cut54 cut55

theorem caps_phase54_twelve_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (value12 : (rows.getD (base+54) []).getD 5 0=12)
    (value9 : (rows.getD (base+54) []).getD 6 0=9)
    (cut54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7=0)
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0) :
    False := by
  exact caps_phase54_high_nine_zero_excluded width rows hc base hb hw7
    (by rw [value12]; decide) value9 cut54 cut55

private theorem two_source (x a u y A b t p c : Nat)
    (sixth54 : u=x%10+(x+a)%10) (link53 : a=(y+A)/10) (hp : p=2)
    (selected :
      (x=11 ∧ OuterEleven y A b t p c) ∨
      (x=16 ∧ OuterSixteen y A b t p c) ∨
      (x=6 ∧ Middle y A b t p c)) :
    u=12 ∧ t=9 ∧ b=0 := by
  rcases selected with ⟨hx,picked⟩ | ⟨hx,picked⟩ | ⟨hx,picked⟩
  · unfold OuterEleven at picked
    omega
  · have values : y=9 ∧ A=0 ∧ b=0 ∧ t=9 := by
      unfold OuterSixteen at picked
      omega
    obtain ⟨hy,hA,hb,ht⟩ := values
    have ha : a=0 := by simpa only [hy,hA] using link53
    have hu : u=12 := by simpa only [hx,ha] using sixth54
    exact ⟨hu,ht,hb⟩
  · have values : y=4 ∧ A=1 ∧ b=0 ∧ t=9 := by
      unfold Middle at picked
      omega
    obtain ⟨hy,hA,hb,ht⟩ := values
    have ha : a=0 := by simpa only [hy,hA] using link53
    have hu : u=12 := by simpa only [hx,ha] using sixth54
    exact ⟨hu,ht,hb⟩

private theorem five_image (d k : Nat) (hd : d≤1)
    (image : k=(5+1)%10+(16+(5+d)/10)%10) : k=12 := by
  have zero : (5+d)/10=0 := by omega
  rw [zero] at image
  exact image

theorem caps_phase56_six_sixteen_sixteen_seventh_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    ∃ (j : Fin 3) (x y u t p s k : Fin 19) (a b c A B C D E : Fin 2),
      ActualProfile width rows base j x y u t p s k a b c A B C D E ∧
      (p.val=2 → C.val=1 ∧ s.val=5 ∧ k.val=12) := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,profile⟩ :=
    caps_phase56_six_sixteen_sixteen_seventh_profile width rows hc base hb h56 h16 hSixteen
  refine ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,profile,?_⟩
  intro hp
  have selected :
      (x.val=11 ∧ OuterEleven y.val A.val b.val t.val p.val C.val) ∨
      (x.val=16 ∧ OuterSixteen y.val A.val b.val t.val p.val C.val) ∨
      (x.val=6 ∧ Middle y.val A.val b.val t.val p.val C.val) := by
    rcases profile.selected with ⟨_,choice⟩ | ⟨_,hx,picked,_⟩
    · rcases choice with left | right
      · exact Or.inl left
      · exact Or.inr (Or.inl right)
    · exact Or.inr (Or.inr ⟨hx,picked⟩)
  obtain ⟨u12,t9,bzero⟩ := two_source x.val a.val u.val y.val A.val b.val t.val p.val C.val
    profile.columns.sixth54 profile.columns.link53 hp selected
  have quotient : (9+B.val)/10=0 := by
    simpa only [t9] using profile.columns.link54.symm.trans bzero
  have Bzero := nine_zero B.val (Nat.le_of_lt_succ B.isLt) quotient
  have Cone : C.val=1 := by
    rcases bit_cases C.val (Nat.le_of_lt_succ C.isLt) with Czero | Cone
    · exact False.elim (caps_phase54_twelve_nine_zero_excluded width rows hc base hb
        (Nat.le_trans (by decide : 7≤8) profile.columns.boundary.width_eight)
        (profile.columns.uval.symm.trans u12) (profile.columns.tval.symm.trans t9)
        (profile.columns.Bcut.symm.trans Bzero)
        (profile.columns.boundary.incoming.Ccut.symm.trans Czero))
    · exact Cone
  have s5 : s.val=5 := by
    simpa only [hp,Cone] using profile.columns.boundary.incoming.incoming_image
  have image := profile.columns.boundary.incoming.formula57
  rw [s5] at image
  have k12 := five_image D.val k.val (Nat.le_of_lt_succ D.isLt) image
  exact ⟨Cone,s5,k12⟩

theorem caps_phase56_six_sixteen_sixteen_seventh_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hp : (rows.getD (base+55) []).getD 6 0=2) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1 ∧
      (rows.getD (base+56) []).getD 6 0=5 ∧
      (rows.getD (base+57) []).getD 5 0=12 := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,profile,whenTwo⟩ :=
    caps_phase56_six_sixteen_sixteen_seventh_two_profile width rows hc base hb h56 h16 hSixteen
  have picked := whenTwo (profile.columns.boundary.incoming.pval.trans hp)
  exact ⟨profile.columns.boundary.incoming.Ccut.symm.trans picked.1,
    profile.columns.boundary.incoming.sval.symm.trans picked.2.1,
    profile.columns.boundary.incoming.kval.symm.trans picked.2.2⟩

#print axioms caps_phase54_high_nine_zero_excluded
#print axioms caps_phase54_ten_nine_zero_excluded
#print axioms caps_phase54_twelve_nine_zero_excluded
#print axioms caps_phase56_six_sixteen_sixteen_seventh_two_profile
#print axioms caps_phase56_six_sixteen_sixteen_seventh_two
end W20ScalarT240.Terminal56SixSixteenSixteenSeventhTwo
