import P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenSevenClearance
import P196.UniformSixRelaxationProbe.StationaryEvenSubtractTen
import P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineWallObstruction

/-! Correlated inward history of the original nine return. The predecessor at25
remains a wall read; the later raw read at27 follows a newly derived clearance. -/
namespace UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open StationarySparseReference (Window)
open StationarySignal (Letter signal)
open StationaryMixedSevenSeventeenNineTenHistory (PriorProfiles)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 250000

private abbrev A := (savedNineFour A)
private abbrev L := (savedNineFour L)
private abbrev H := (savedNineFour H)
private abbrev P := (savedNineFour P)
private abbrev J := (savedNineFour J)
private abbrev physical_bounds := (savedNineFour physical_bounds)
private abbrev previous_bounds := (savedNineFour previous_bounds)
private abbrev read_previous := (savedNineFour read_previous)
private abbrev clear_previous := (savedNineFour clear_previous)
private abbrev high_small := (savedNineFour high_small)
private abbrev high_large := (savedNineFour high_large)
private abbrev even_step := (savedNineFour even_step)
private abbrev odd_previous := (savedNineFour odd_previous)
private abbrev weaken {o K d e : Nat} (margin : o+e≤K) (de : d≤e) : o+d≤K :=
  (savedNineFour weaken) margin de
private abbrev earlier_margin := (savedNineFour earlier_margin)
private abbrev even_after := (savedNineFour even_after)
private abbrev odd_after := (savedNineFour odd_after)
private abbrev even_next_margin := (savedNineFour even_next_margin)
private abbrev original_odd_phase := (savedNineFour original_odd_phase)
private abbrev one_carry_lower := (savedNineFour one_carry_lower)

def NineDeepProfiles (s24 t24 lt24 t25 ls25 s26 ls26 s27 r28 lr28 p30 : Nat) : Prop :=
  (s24=7 ∧ s26=9 ∧ ls26=0 ∧ s27=18 ∧ r28=12 ∧ lr28=1 ∧ p30=10 ∧
    ((t24=1 ∧ lt24=1 ∧ t25=3 ∧ ls25=0) ∨
     (t24=6 ∧ lt24=0 ∧ t25=12 ∧ ls25=1))) ∨
  (s24=8 ∧ (r28=7 ∨ r28=8) ∧
    ((t24=5 ∧ lt24=0 ∧ t25=10 ∧ ls25=1 ∧ s26=9 ∧ ls26=1 ∧ s27=9) ∨
     (t24=5 ∧ lt24=1 ∧ t25=11 ∧ ls25=1 ∧ s26=10 ∧ ls26=0 ∧ s27=0) ∨
     (t24=3 ∧ lt24=0 ∧ t25=6 ∧ ls25=0 ∧ s26=14 ∧ ls26=1 ∧ s27=9) ∨
     (t24=7 ∧ lt24=1 ∧ t25=15 ∧ ls25=1 ∧ s26=14 ∧ ls26=1 ∧ s27=9)))

private theorem profiles_nine (y r l s j p k q : Nat)
    (h : PriorProfiles y r l s j p k q) (nine : y=9) :
    (r=6 ∧ l=0 ∧ s=7 ∧ j=0 ∧ p=11 ∧ k=1 ∧ q=4) ∨
    (r=8 ∧ l=1 ∧ s=8 ∧ j=0 ∧ p=16 ∧ k=0 ∧ q=13) := by
  rcases h with ⟨_nine,first | second⟩ | ⟨ten,_cases⟩
  · exact Or.inl first
  · exact Or.inr second
  · have impossible : (9 : Nat)=10 := nine.symm.trans ten
    cases impossible

private theorem small_future (r l q j p : Nat)
    (_rb : r≤12) (_lb : l≤1) (_jb : j≤1)
    (_carry : 1=(r+l)/10)
    (_odd : q=(r+l)%10+(r+1)%10)
    (_even : p=(4+(q+j)/10)%10+q%10)
    (_lower : 9≤p) (_different : p≠9) :
    r=12 ∧ l=1 ∧ q=6 ∧ p=10 := by
  have values : r=9 ∨ r=10 ∨ r=11 ∨ r=12 := by
    clear _jb _odd _even _lower _different
    omega
  have lowBit : l=0 ∨ l=1 := by
    clear _rb _jb _carry _odd _even _lower _different values
    omega
  have nextBit : j=0 ∨ j=1 := by
    clear _rb _lb _carry _odd _even _lower _different values lowBit
    omega
  rcases values with rfl | rfl | rfl | rfl
  all_goals rcases lowBit with rfl | rfl
  all_goals rcases nextBit with rfl | rfl
  all_goals subst q
  all_goals subst p
  all_goals omega

private theorem small_history (s l v j : Nat)
    (_lb : l≤1) (_jb : j≤1) (_small : 0=(s+l)/10)
    (_odd : v=(s+l)%10+s%10)
    (_even : 12=(12+(v+j)/10)%10+(v+1)%10) :
    s=9 ∧ l=0 ∧ v=18 := by
  have bound : s≤9 := by
    clear _jb _odd _even
    omega
  have values : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨
      s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 := by
    clear _lb _jb _small _odd _even
    omega
  have lowBit : l=0 ∨ l=1 := by
    clear _jb _small _odd _even bound values
    omega
  have nextBit : j=0 ∨ j=1 := by
    clear _lb _small _odd _even bound values lowBit
    omega
  rcases values with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals rcases lowBit with rfl | rfl
  all_goals rcases nextBit with rfl | rfl
  all_goals subst v
  all_goals omega

private theorem large_future (r l q j p : Nat)
    (_lb : l≤1) (_jb : j≤1) (_lower : 7≤r)
    (_carry : 0=(r+l)/10)
    (_odd : q=(r+l)%10+(r+1)%10)
    (_even : p=(13+(q+j)/10)%10+(q+1)%10)
    (_required : 9≤p) : r=7 ∨ r=8 := by
  have values : r=7 ∨ r=8 ∨ r=9 := by
    clear _jb _odd _even _required
    omega
  have lowBit : l=0 ∨ l=1 := by
    clear _jb _lower _carry _odd _even _required values
    omega
  have nextBit : j=0 ∨ j=1 := by
    clear _lb _lower _carry _odd _even _required values lowBit
    omega
  rcases values with rfl | rfl | rfl
  all_goals rcases lowBit with rfl | rfl
  all_goals rcases nextBit with rfl | rfl
  all_goals subst q
  all_goals subst p
  all_goals omega

private theorem large_history (s l v j r : Nat)
    (_sb : s≤18) (_lb : l≤1) (_jb : j≤1)
    (_carry : 1=(s+l)/10)
    (_odd : v=(s+l)%10+s%10)
    (_even : r=(17+(v+j)/10)%10+(v+1)%10)
    (selected : r=7 ∨ r=8) :
    (s=9 ∧ l=1 ∧ v=9) ∨ (s=10 ∧ l=0 ∧ v=0) ∨ (s=14 ∧ l=1 ∧ v=9) := by
  have lower : 9≤s := by
    clear _jb _odd _even selected
    omega
  have values : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨
      s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by
    clear _lb _jb _carry _odd _even selected
    omega
  have lowBit : l=0 ∨ l=1 := by
    clear _sb _jb _carry _odd _even selected lower values
    omega
  have nextBit : j=0 ∨ j=1 := by
    clear _sb _lb _carry _odd _even selected lower values lowBit
    omega
  rcases values with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals rcases lowBit with rfl | rfl
  all_goals rcases nextBit with rfl | rfl
  all_goals subst v
  all_goals subst r
  all_goals omega

private theorem small_before (a j q k : Nat)
    (_jb : j≤1) (_kb : k≤1) (_small : 0=(a+j)/10)
    (_odd : q=(a+j)%10+a%10) (_carry : k=(q+0)/10 ∨ k=(q+1)/10)
    (_even : 9=(15+k)%10+(q+1)%10) :
    (a=1 ∧ j=1 ∧ q=3 ∧ k=0) ∨ (a=6 ∧ j=0 ∧ q=12 ∧ k=1) := by
  have bound : a≤9 := by
    clear _kb _odd _carry _even
    omega
  have values : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨
      a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
    clear _jb _kb _small _odd _carry _even
    omega
  have lowBit : j=0 ∨ j=1 := by
    clear _kb _small _odd _carry _even bound values
    omega
  have nextBit : k=0 ∨ k=1 := by
    clear _jb _small _odd _carry _even bound values lowBit
    omega
  rcases values with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals rcases lowBit with rfl | rfl
  all_goals rcases nextBit with rfl | rfl
  all_goals subst q
  all_goals omega

set_option maxHeartbeats 1000000 in
private theorem large_before (a j q k s l v : Nat)
    (_jb : j≤1) (_kb : k≤1)
    (nonzero : 2≤a ∨ (a=1 ∧ j=1))
    (_small : 0=(a+j)/10)
    (_odd : q=(a+j)%10+a%10) (_carry : k=(q+0)/10 ∨ k=(q+1)/10)
    (_even : s=(17+k)%10+(q+1)%10)
    (selected : (s=9 ∧ l=1 ∧ v=9) ∨ (s=10 ∧ l=0 ∧ v=0) ∨ (s=14 ∧ l=1 ∧ v=9)) :
    (a=5 ∧ j=0 ∧ q=10 ∧ k=1 ∧ s=9 ∧ l=1 ∧ v=9) ∨
    (a=5 ∧ j=1 ∧ q=11 ∧ k=1 ∧ s=10 ∧ l=0 ∧ v=0) ∨
    (a=3 ∧ j=0 ∧ q=6 ∧ k=0 ∧ s=14 ∧ l=1 ∧ v=9) ∨
    (a=7 ∧ j=1 ∧ q=15 ∧ k=1 ∧ s=14 ∧ l=1 ∧ v=9) := by
  have bound : a≤9 := by
    clear _kb nonzero _odd _carry _even selected
    omega
  have values : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨
      a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
    clear _jb _kb nonzero _small _odd _carry _even selected
    omega
  have lowBit : j=0 ∨ j=1 := by
    clear _kb nonzero _small _odd _carry _even selected bound values
    omega
  have nextBit : k=0 ∨ k=1 := by
    clear _jb nonzero _small _odd _carry _even selected bound values lowBit
    omega
  rcases values with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals rcases lowBit with rfl | rfl
  all_goals rcases nextBit with rfl | rfl
  all_goals subst q
  all_goals subst s
  all_goals omega

private theorem earlier_eight (a h r j : Nat) (_jb : j≤1)
    (old : (a=6 ∧ h=0) ∨ (a=15 ∧ h=1))
    (_step : 8=(a+(r+j)/10)%10+(r+h)%10) (_rb : r≤18) : r=2 ∨ r=11 := by
  have carry : (r+j)/10=0 ∨ (r+j)/10=1 := by
    clear old _step
    omega
  rcases old with ⟨six,zero⟩ | ⟨fifteen,one⟩
  · rcases carry with low | high
    · rw [six,zero,low] at _step
      change 8=6+r%10 at _step
      exact Or.inl (by omega)
    · rw [six,zero,high] at _step
      change 8=7+r%10 at _step
      exact Or.inr (by omega)
  · rcases carry with low | high
    · rw [fifteen,one,low] at _step
      change 8=5+(r+1)%10 at _step
      exact Or.inl (by omega)
    · rw [fifteen,one,high] at _step
      change 8=6+(r+1)%10 at _step
      exact Or.inr (by omega)
private theorem two_next_lower (l p x : Nat) (_lb : l≤1)
    (_step : x=(2+l)%10+(p+0)%10) : 2≤x := by omega
private theorem eleven_next_lower (l p x : Nat) (_lb : l≤1)
    (_step : x=(11+l)%10+(p+1)%10) : 1≤x := by omega
private theorem one_of_not_two (x : Nat) (_one : 1≤x) (_notTwo : ¬2≤x) : x=1 := by omega
private theorem not_outer (x o : Nat) (values : x=0 ∨ x=9 ∨ x=18)
    (outer : o=1 ∨ o=4 ∨ o=13) : x≠o := by
  rcases values with zero | nine | eighteen <;> rcases outer with one | four | thirteen <;> omega
private theorem prior_not_outer (x o : Nat) (values : x=12 ∨ x=17)
    (outer : o=1 ∨ o=4 ∨ o=13) : x≠o := by
  rcases values with twelve | seventeen <;> rcases outer with one | four | thirteen <;> omega
private theorem carry_options (p j l : Nat) (_jb : j≤1) (eq : l=(p+j)/10) :
    l=(p+0)/10 ∨ l=(p+1)/10 := by
  have bit : j=0 ∨ j=1 := by omega
  rcases bit with zero | one
  · exact Or.inl (by simpa only [zero] using eq)
  · exact Or.inr (by simpa only [one] using eq)
private theorem small_upper (v j : Nat) (_vb : v≤18) (_jb : j≤1) :
    (12+(v+j)/10)%10+(v+1)%10≤12 := by
  have carry : (v+j)/10=0 ∨ (v+j)/10=1 := by omega
  have remainder := Nat.mod_lt (v+1) (by decide : 0<10)
  rcases carry with low | high
  · rw [low]
    change 2+(v+1)%10≤12
    omega
  · rw [high]
    change 3+(v+1)%10≤12
    omega
private theorem large_lower (v j : Nat) (_vb : v≤18) (_jb : j≤1) :
    7≤(17+(v+j)/10)%10+(v+1)%10 := by
  have carry : (v+j)/10=0 ∨ (v+j)/10=1 := by omega
  rcases carry with low | high
  · rw [low]
    change 7≤7+(v+1)%10
    omega
  · rw [high]
    change 7≤8+(v+1)%10
    omega

private theorem actual_eight_predecessor
    (Q : Nat → List Nat) (hq : First228 Q) (b K : Nat)
    (phase : b%2=1) (width : K+4<(Q 0).length)
    (clear24 : origin (b+24)+7≤K)
    (older : A Q b K 23 6=6 ∨ A Q b K 23 6=15)
    (s24 : A Q b K 24 6=8) :
    2≤A Q b K 24 7 ∨ (A Q b K 24 7=1 ∧ L Q b K 24 7=1) := by
  have margin (i : Nat) (hi : i≤24) : origin (b+i)+7≤K := earlier_margin b K i 24 7 hi clear24
  have even23 : (b+23)%2=0 := even_after b 23 phase (by decide)
  have readS23 : P Q b K 23 6=A Q b K 23 7 ∧ J Q b K 23 6=L Q b K 23 7 :=
    read_previous Q b K 23 6 (margin 23 (by decide))
  have carry : L Q b K 23 6=(A Q b K 23 7+L Q b K 23 7)/10 := by
    simpa only [readS23.1,readS23.2] using
      (show L Q b K 23 6=(P Q b K 23 6+J Q b K 23 6)/10 from
        (previous_bounds Q hq b K 23 6 width).2.2)
  have sourceHigh : (A Q b K 23 6=6 ∧ H Q b K 23 6=0) ∨
      (A Q b K 23 6=15 ∧ H Q b K 23 6=1) := by
    rcases older with six | fifteen
    · exact Or.inl ⟨six,high_small Q hq b K 23 6 width
        (weaken (margin 23 (by decide)) (by decide)) (by change A Q b K 23 6≤8; rw [six]; decide)⟩
    · exact Or.inr ⟨fifteen,high_large Q hq b K 23 6 width
        (weaken (margin 23 (by decide)) (by decide)) (by change 10≤A Q b K 23 6; rw [fifteen]; decide)⟩
  have sStep : A Q b K 24 6=(A Q b K 23 6+L Q b K 23 6)%10+(P Q b K 23 6+H Q b K 23 6)%10 :=
    even_step Q hq b K 23 6 width even23
    (weaken (margin 23 (by decide)) (by decide)) (weaken clear24 (by decide))
  rw [s24,carry,readS23.1] at sStep
  have choices:=earlier_eight _ _ _ _ (physical_bounds Q hq b K 23 7).2.1
    sourceHigh sStep (physical_bounds Q hq b K 23 7).1
  have tStep : A Q b K 24 7=(A Q b K 23 7+L Q b K 23 7)%10+(P Q b K 23 7+H Q b K 23 7)%10 :=
    even_step Q hq b K 23 7 width even23 (margin 23 (by decide)) clear24
  have bit:= (physical_bounds Q hq b K 23 7).2.1
  rcases choices with two | eleven
  · have high : H Q b K 23 7=0 :=
      high_small Q hq b K 23 7 width (margin 23 (by decide)) (by change A Q b K 23 7≤8; rw [two]; decide)
    rw [two,high] at tStep
    exact Or.inl (two_next_lower _ _ _ bit tStep)
  · have high : H Q b K 23 7=1 :=
      high_large Q hq b K 23 7 width (margin 23 (by decide)) (by change 10≤A Q b K 23 7; rw [eleven]; decide)
    rw [eleven,high] at tStep
    have lower:=eleven_next_lower _ _ _ bit tStep
    by_cases enough : 2≤A Q b K 24 7
    · exact Or.inl enough
    · have one:=one_of_not_two _ lower enough
      have forced:=StationaryEvenSubtractTen.first228_even_sub_ten_low_one Q hq (b+23) (K-7) 1
        even23 (by have m:=margin 23 (by decide); omega) (by omega) (by decide)
        (by change A Q b K 23 7=11; exact eleven)
        (by
          have observed : Fields.column (edge228 Q) (b+24) (K-7)=1 := one
          simpa only [Nat.add_assoc] using observed)
      exact Or.inr ⟨one,by
        change Fields.inlet (edge228 Q) (b+24) (K-7)=1
        simpa only [Nat.add_assoc] using forced⟩

private theorem actual_nine_profiles
    (Q : Nat → List Nat) (hq : First228 Q) (b K : Nat)
    (phase : b%2=1) (width : K+4<(Q 0).length)
    (clear24 : origin (b+24)+7≤K) (clear26 : origin (b+26)+6≤K)
    (clear30 : origin (b+30)+4≤K)
    (older : A Q b K 23 6=6 ∨ A Q b K 23 6=15)
    (selected :
      (A Q b K 26 5=6 ∧ L Q b K 26 5=0 ∧ A Q b K 24 6=7 ∧ L Q b K 24 6=0 ∧
        A Q b K 28 4=11 ∧ L Q b K 28 4=1 ∧ A Q b K 29 4=4) ∨
      (A Q b K 26 5=8 ∧ L Q b K 26 5=1 ∧ A Q b K 24 6=8 ∧ L Q b K 24 6=0 ∧
        A Q b K 28 4=16 ∧ L Q b K 28 4=0 ∧ A Q b K 29 4=13))
    (prior : P Q b K 27 4=2*A Q b K 26 5+L Q b K 26 5)
    (relation : A Q b K 26 5+9=A Q b K 25 6)
    (low30 : L Q b K 30 3=1) (notNine : A Q b K 30 4≠9) :
    origin (b+28)+6≤K ∧
      NineDeepProfiles (A Q b K 24 6) (A Q b K 24 7) (L Q b K 24 7)
        (P Q b K 25 6) (L Q b K 25 6) (A Q b K 26 6) (L Q b K 26 6)
        (A Q b K 27 6) (A Q b K 28 5) (L Q b K 28 5) (A Q b K 30 4) := by
  have lb (i d : Nat) : L Q b K i d≤1 := (physical_bounds Q hq b K i d).2.1
  have pb (i d : Nat) : P Q b K i d≤18 := (previous_bounds Q hq b K i d width).1
  have jb (i d : Nat) : J Q b K i d≤1 := (previous_bounds Q hq b K i d width).2.1
  have carry (i d : Nat) : L Q b K i d=(P Q b K i d+J Q b K i d)/10 :=
    (previous_bounds Q hq b K i d width).2.2
  have margin4 (i : Nat) (hi : i≤30) : origin (b+i)+4≤K := earlier_margin b K i 30 4 hi clear30
  have margin6 (i : Nat) (hi : i≤26) : origin (b+i)+6≤K := earlier_margin b K i 26 6 hi clear26
  have ev (i : Nat) (hi : i%2=1) : (b+i)%2=0 := even_after b i phase hi
  have od (i : Nat) (hi : i%2=0) : (b+i)%2≠0 := odd_after b i phase hi
  have r27set : P Q b K 27 4=12 ∨ P Q b K 27 4=17 := by
    rcases selected with first | second
    · exact Or.inl (by simpa only [first.1,first.2.1] using prior)
    · exact Or.inr (by simpa only [second.1,second.2.1] using prior)
  have outer27:=StationaryMixedSixteenDeeperReturn.outer_last_even_values Q (b+27) (ev 27 (by decide))
  have clear27five : origin (b+27)+5≤K := clear_previous Q b K 27 4
    (margin4 27 (by decide)) (prior_not_outer _ _ r27set outer27)
  have clear28five : origin (b+28)+5≤K := even_next_margin b K 27 5 (ev 27 (by decide)) clear27five
  have readP27 : P Q b K 27 4=A Q b K 27 5 ∧ J Q b K 27 4=L Q b K 27 5 :=
    read_previous Q b K 27 4 clear27five
  have r27values : A Q b K 27 5=12 ∨ A Q b K 27 5=17 := by
    simpa only [readP27.1] using r27set
  have hr27 : H Q b K 27 5=1 := high_large Q hq b K 27 5 width clear27five (by
    change 10≤A Q b K 27 5
    rcases r27values with twelve | seventeen
    · rw [twelve]; decide
    · rw [seventeen]; decide)
  have hr26 : H Q b K 26 5=0 := high_small Q hq b K 26 5 width
    (weaken clear26 (by decide)) (by
      change A Q b K 26 5≤8
      rcases selected with first | second
      · rw [first.1]; decide
      · rw [second.1]; decide)
  have hp28 : H Q b K 28 4=1 := high_large Q hq b K 28 4 width (margin4 28 (by decide)) (by
    change 10≤A Q b K 28 4
    rcases selected with first | second
    · rw [first.2.2.2.2.1]; decide
    · rw [second.2.2.2.2.1]; decide)
  have s25set : A Q b K 25 6=15 ∨ A Q b K 25 6=17 := by
    rcases selected with first | second
    · exact Or.inl (by simpa only [first.1] using relation.symm)
    · exact Or.inr (by simpa only [second.1] using relation.symm)
  have hs25 : H Q b K 25 6=1 := high_large Q hq b K 25 6 width (margin6 25 (by decide)) (by
    change 10≤A Q b K 25 6
    rcases s25set with fifteen | seventeen
    · rw [fifteen]; decide
    · rw [seventeen]; decide)
  have hs24 : H Q b K 24 6=0 := high_small Q hq b K 24 6 width (margin6 24 (by decide)) (by
    change A Q b K 24 6≤8
    rcases selected with first | second
    · rw [first.2.2.1]; decide
    · rw [second.2.2.1]; decide)
  have readR26 : P Q b K 26 5=A Q b K 26 6 ∧ J Q b K 26 5=L Q b K 26 6 :=
    read_previous Q b K 26 5 clear26
  have lowR26 : L Q b K 26 5=(A Q b K 26 6+L Q b K 26 6)/10 := by
    simpa only [readR26.1,readR26.2] using carry 26 5
  have oddS26 : P Q b K 27 5=(P Q b K 26 5+J Q b K 26 5)%10+(P Q b K 26 5+H Q b K 26 5)%10 :=
    odd_previous Q hq b K 26 5 width (od 26 (by decide))
    (weaken clear26 (by decide)) clear27five
  rw [readR26.1,readR26.2,hr26,Nat.add_zero] at oddS26
  have evenR27 : A Q b K 28 5=(A Q b K 27 5+L Q b K 27 5)%10+(P Q b K 27 5+H Q b K 27 5)%10 :=
    even_step Q hq b K 27 5 width (ev 27 (by decide)) clear27five clear28five
  rw [carry 27 5,hr27] at evenR27
  have readP28 : P Q b K 28 4=A Q b K 28 5 ∧ J Q b K 28 4=L Q b K 28 5 :=
    read_previous Q b K 28 4 clear28five
  have lowP28 : L Q b K 28 4=(A Q b K 28 5+L Q b K 28 5)/10 := by
    simpa only [readP28.1,readP28.2] using carry 28 4
  have oddR28 : P Q b K 29 4=(P Q b K 28 4+J Q b K 28 4)%10+(P Q b K 28 4+H Q b K 28 4)%10 :=
    odd_previous Q hq b K 28 4 width (od 28 (by decide))
    (margin4 28 (by decide)) (margin4 29 (by decide))
  rw [readP28.1,readP28.2,hp28] at oddR28
  have evenP29 : A Q b K 30 4=(A Q b K 29 4+L Q b K 29 4)%10+(P Q b K 29 4+H Q b K 29 4)%10 :=
    even_step Q hq b K 29 4 width (ev 29 (by decide)) (margin4 29 (by decide)) clear30
  rw [carry 29 4] at evenP29
  have readY30 : P Q b K 30 3=A Q b K 30 4 ∧ J Q b K 30 3=L Q b K 30 4 :=
    read_previous Q b K 30 3 clear30
  have lowY30 : 1=(A Q b K 30 4+L Q b K 30 4)/10 := by
    simpa only [low30,readY30.1,readY30.2] using carry 30 3
  have required := one_carry_lower _ _ (lb 30 4) lowY30
  have readS24 : P Q b K 24 6=A Q b K 24 7 ∧ J Q b K 24 6=L Q b K 24 7 :=
    read_previous Q b K 24 6 clear24
  have lowS24 : L Q b K 24 6=(A Q b K 24 7+L Q b K 24 7)/10 := by
    simpa only [readS24.1,readS24.2] using carry 24 6
  have oddT24 : P Q b K 25 6=(P Q b K 24 6+J Q b K 24 6)%10+(P Q b K 24 6+H Q b K 24 6)%10 :=
    odd_previous Q hq b K 24 6 width (od 24 (by decide))
    (margin6 24 (by decide)) (margin6 25 (by decide))
  rw [readS24.1,readS24.2,hs24,Nat.add_zero] at oddT24
  have evenS25 : A Q b K 26 6=(A Q b K 25 6+L Q b K 25 6)%10+(P Q b K 25 6+H Q b K 25 6)%10 :=
    even_step Q hq b K 25 6 width (ev 25 (by decide)) (margin6 25 (by decide)) clear26
  rw [hs25] at evenS25
  have carry25 := carry_options _ _ _ (jb 25 6) (carry 25 6)
  rcases selected with ⟨r26,lr26,s24,ls24,p28,lp28,p29⟩ |
    ⟨r26,lr26,s24,ls24,p28,lp28,p29⟩
  · have r27 : A Q b K 27 5=12 := readP27.1.symm.trans (by simpa only [r26,lr26] using prior)
    rw [r27] at evenR27
    have r28bound : A Q b K 28 5≤12 := by
      rw [evenR27]
      exact small_upper _ _ (pb 27 5) (jb 27 5)
    have hp29 : H Q b K 29 4=0 := high_small Q hq b K 29 4 width
      (margin4 29 (by decide)) (by change A Q b K 29 4≤8; rw [p29]; decide)
    rw [p29,hp29,Nat.add_zero] at evenP29
    have later:=small_future _ _ _ _ _ r28bound (lb 28 5) (jb 29 4)
      (by simpa only [lp28] using lowP28) oddR28 evenP29 required notNine
    have history:=small_history _ _ _ _ (lb 26 6) (jb 27 5)
      (by simpa only [lr26] using lowR26) oddS26
      (by simpa only [later.1] using evenR27)
    have clear27six : origin (b+27)+6≤K := clear_previous Q b K 27 5 clear27five
      (not_outer _ _ (Or.inr (Or.inr history.2.2)) outer27)
    have clear28six : origin (b+28)+6≤K := even_next_margin b K 27 6 (ev 27 (by decide)) clear27six
    have readR27 : P Q b K 27 5=A Q b K 27 6 ∧ J Q b K 27 5=L Q b K 27 6 :=
      read_previous Q b K 27 5 clear27six
    have s27 : A Q b K 27 6=18 := readR27.1.symm.trans history.2.2
    have s25 : A Q b K 25 6=15 := by simpa only [r26] using relation.symm
    have before:=small_before _ _ _ _ (lb 24 7) (lb 25 6)
      (by simpa only [ls24] using lowS24) oddT24 carry25
      (by simpa only [history.1,s25] using evenS25)
    exact ⟨clear28six,Or.inl ⟨s24,history.1,history.2.1,s27,later.1,later.2.1,later.2.2.2,before⟩⟩
  · have r27 : A Q b K 27 5=17 := readP27.1.symm.trans (by simpa only [r26,lr26] using prior)
    rw [r27] at evenR27
    have r28lower : 7≤A Q b K 28 5 := by
      rw [evenR27]
      exact large_lower _ _ (pb 27 5) (jb 27 5)
    have hp29 : H Q b K 29 4=1 := high_large Q hq b K 29 4 width
      (margin4 29 (by decide)) (by change 10≤A Q b K 29 4; rw [p29]; decide)
    rw [p29,hp29] at evenP29
    have later:=large_future _ _ _ _ _ (lb 28 5) (jb 29 4) r28lower
      (by simpa only [lp28] using lowP28) oddR28 evenP29 required
    have history:=large_history _ _ _ _ _ (physical_bounds Q hq b K 26 6).1 (lb 26 6) (jb 27 5)
      (by simpa only [lr26] using lowR26) oddS26 evenR27 later
    have wallOptions : P Q b K 27 5=0 ∨ P Q b K 27 5=9 ∨ P Q b K 27 5=18 := by
      rcases history with first | second | third
      · exact Or.inr (Or.inl first.2.2)
      · exact Or.inl second.2.2
      · exact Or.inr (Or.inl third.2.2)
    have clear27six : origin (b+27)+6≤K := clear_previous Q b K 27 5 clear27five
      (not_outer _ _ wallOptions outer27)
    have clear28six : origin (b+28)+6≤K := even_next_margin b K 27 6 (ev 27 (by decide)) clear27six
    have readR27 : P Q b K 27 5=A Q b K 27 6 ∧ J Q b K 27 5=L Q b K 27 6 :=
      read_previous Q b K 27 5 clear27six
    have nonzero:=actual_eight_predecessor Q hq b K phase width clear24 older s24
    have s25 : A Q b K 25 6=17 := by simpa only [r26] using relation.symm
    have before:=large_before _ _ _ _ _ _ _ (lb 24 7) (lb 25 6) nonzero
      (by simpa only [ls24] using lowS24) oddT24 carry25
      (by simpa only [s25] using evenS25) history
    have rawBefore := before
    rw [readR27.1] at rawBefore
    exact ⟨clear28six,Or.inr ⟨s24,later,rawBefore⟩⟩

/-- Six correlated inward histories survive in the selected nine arm. The
row25 predecessor remains wall-inclusive, while the row27 read has a derived margin. -/
theorem letter_one_two_one_two_one_two_one_seventeen_nine_deep_history
    {Q : Nat → List Nat} {s n K : Nat}
    (h : Window Q s n K) (t : Nat)
    (hp : (s+t)%6=1) (hr : t+41≤n+1)
    (word1 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+j.val) (K+2)=signal (1 : Letter) j.val)
    (word2 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+6+j.val) (K+2)=signal (2 : Letter) j.val)
    (word3 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+12+j.val) (K+2)=signal (1 : Letter) j.val)
    (word4 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+18+j.val) (K+2)=signal (2 : Letter) j.val)
    (word5 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+24+j.val) (K+2)=signal (1 : Letter) j.val)
    (word6 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+30+j.val) (K+2)=signal (2 : Letter) j.val)
    (word7 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+36+j.val) (K+2)=signal (1 : Letter) j.val)
    (eleven : Fields.column (edge228 Q) (s+t+22) K=11) :
    Fields.column (edge228 Q) (s+t+28) (K-2)=17 →
    Fields.column (edge228 Q) (s+t+30) (K-3)=9 →
    origin (s+t+28)+6≤K ∧
      NineDeepProfiles
        (Fields.column (edge228 Q) (s+t+24) (K-6))
        (Fields.column (edge228 Q) (s+t+24) (K-7))
        (Fields.inlet (edge228 Q) (s+t+24) (K-7))
        (StationaryWall.prev (edge228 Q (s+t+25)) (K-6-origin (s+t+25)))
        (Fields.inlet (edge228 Q) (s+t+25) (K-6))
        (Fields.column (edge228 Q) (s+t+26) (K-6))
        (Fields.inlet (edge228 Q) (s+t+26) (K-6))
        (Fields.column (edge228 Q) (s+t+27) (K-6))
        (Fields.column (edge228 Q) (s+t+28) (K-5))
        (Fields.inlet (edge228 Q) (s+t+28) (K-5))
        (Fields.column (edge228 Q) (s+t+30) (K-4)) := by
  intro seventeen nine
  have profiles:=StationaryMixedSevenSeventeenPriorContraction.letter_one_two_one_two_one_two_one_seventeen_prior_profiles
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have selected:=profiles_nine _ _ _ _ _ _ _ _ profiles nine
  have seven:=StationaryMixedSevenSeventeenSevenClearance.letter_one_two_one_two_one_two_one_seventeen_seven_margin_twentyfour
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have deeper:=StationaryMixedSevenSeventeenDeeperHistory.letter_one_two_one_two_one_two_one_seventeen_deeper_history
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have boundary:=StationaryMixedSevenSeventeenBoundaryClearance.letter_one_two_one_two_one_two_one_seventeen_boundary_clearance
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have wall:=StationaryMixedSevenSeventeenWallHistory.letter_one_two_one_two_one_two_one_seventeen_wall_history
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have clearance:=StationaryMixedSevenSeventeenOriginClearance.letter_one_two_one_two_one_two_one_seventeen_four_margin_thirty
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have inward:=StationaryMixedSevenSeventeenInwardReturn.letter_one_two_one_two_one_two_one_seventeen_inward_return
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have lowNine : L Q (s+t) K 30 3=1 := by
    rcases inward.2 with ⟨_u34,_low,_lw31,choices,_eq,_next⟩ |
      ⟨_u34,_lw31,choices,_eq,_next⟩
    · rcases choices with four | five | six
      · have mismatch : (9 : Nat)=4 := nine.symm.trans four
        cases mismatch
      · have mismatch : (9 : Nat)=5 := nine.symm.trans five
        cases mismatch
      · have mismatch : (9 : Nat)=6 := nine.symm.trans six
        cases mismatch
    · rcases choices with ⟨_values,one⟩ | ⟨twelve,_low⟩
      · exact one
      · have mismatch : (9 : Nat)=12 := nine.symm.trans twelve
        cases mismatch
  have older : A Q (s+t) K 23 6=6 ∨ A Q (s+t) K 23 6=15 := by
    rcases deeper.2.1 with six | fifteen
    · exact Or.inl six.2
    · exact Or.inr fifteen.2
  have notWall:=StationaryMixedSevenSeventeenNineWallObstruction.letter_one_two_one_two_one_two_one_seventeen_nine_no_nine_wall
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen nine
  have readY30 : P Q (s+t) K 30 3=A Q (s+t) K 30 4 ∧ J Q (s+t) K 30 3=L Q (s+t) K 30 4 :=
    read_previous Q (s+t) K 30 3 clearance.2
  have notNine : A Q (s+t) K 30 4≠9 := by
    have actualNotWall : P Q (s+t) K 30 3≠9 := notWall
    simpa only [readY30.1] using actualNotWall
  exact actual_nine_profiles Q h.cap (s+t) K (original_odd_phase s t hp) h.width
    seven.2 boundary.1 clearance.2 older selected wall.2.2.2.1 boundary.2.2.1 lowNine notNine

#print axioms NineDeepProfiles
#print axioms letter_one_two_one_two_one_two_one_seventeen_nine_deep_history
end UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory
