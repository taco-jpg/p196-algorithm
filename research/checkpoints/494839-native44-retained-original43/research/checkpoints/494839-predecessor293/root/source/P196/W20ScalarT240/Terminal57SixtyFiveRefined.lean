import P196.W20ScalarT240.Terminal65ThirdActual
import P196.W20ScalarT240.Terminal57FourthActual

namespace W20ScalarT240.Terminal57SixtyFive
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Exact correlated61 tuples retain the output65 coefficient. -/
def Selection61 (y z a v : Nat) : Prop :=
  (y,z,a,v)∈[(1,9,1,15),
    (1,9,1,17),
    (1,14,0,13),
    (1,14,1,15),
    (1,14,1,17),
    (1,18,1,13),
    (4,1,1,13),
    (4,2,0,15),
    (4,2,1,17),
    (4,6,0,13),
    (4,6,1,15),
    (4,7,0,17),
    (6,4,0,13),
    (6,8,1,13),
    (6,9,0,15),
    (8,11,1,13),
    (8,12,0,15),
    (8,12,1,17),
    (8,16,0,13),
    (8,16,1,15),
    (8,17,0,17)]

def ThirdValues61 (y z : Nat) : Prop :=
  (y=1 ∧ z∈[9,14,18]) ∨
  (y=4 ∧ z∈[1,2,6,7]) ∨
  (y=6 ∧ z∈[4,8,9]) ∨
  (y=8 ∧ z∈[11,12,16,17])

def ForcedCarry61 (y z : Nat) : Prop :=
  (y=1 ∧ z=18) ∨ (y=4 ∧ z=1) ∨ (y=6 ∧ z=8) ∨ (y=8 ∧ z=11)

/-- The fields are second57, fourth57, cut57four, second61, third61,
cut61three, second65, and cut65two. Every field stays correlated. -/
def Selection57 (k x a y z e v t : Nat) : Prop :=
  (k,x,a,y,z,e,v,t)∈[(7,10,1,6,4,0,13,0),
    (7,11,1,6,8,1,13,0),
    (7,12,0,6,9,0,15,1),
    (7,13,0,6,4,0,13,0),
    (7,14,0,6,8,1,13,0),
    (7,14,0,6,9,0,15,1),
    (9,3,0,6,4,0,13,0),
    (9,4,0,6,8,1,13,0),
    (9,4,0,6,9,0,15,1),
    (9,7,1,6,4,0,13,0),
    (9,8,1,6,8,1,13,0),
    (9,8,1,6,9,0,15,1),
    (9,13,1,8,11,1,13,0),
    (9,18,0,8,11,1,13,0)]

private theorem project61 (y z a v t : Nat)
    (h : Terminal61Third.Selection y z a v)
    (hs : Terminal65Third.SourceSelection v t) : Selection61 y z a v := by
  simp only [Terminal61Third.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ <;>
    simp_all [Selection61,Terminal65Third.SourceSelection]

private theorem project61_thirds (y z a v : Nat) (h : Selection61 y z a v) :
    ThirdValues61 y z := by
  simp only [Selection61,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ <;> simp [ThirdValues61]

private theorem project61_forced (y z a v : Nat) (h : Selection61 y z a v)
    (hf : ForcedCarry61 y z) : a=1 := by
  simp only [Selection61,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ <;> simp_all [ForcedCarry61]

private theorem project57 (k x a y z e v t : Nat)
    (h57 : Terminal57Fourth.Selection k x a y z)
    (h61 : Selection61 y z e v)
    (h65 : Terminal65Third.SourceSelection v t) :
    Selection57 k x a y z e v t := by
  simp only [Terminal57Fourth.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h57
  rcases h57 with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp [Selection61] at h61
  all_goals rcases h61 with ⟨rfl,rfl⟩
  all_goals simp [Terminal65Third.SourceSelection] at h65
  all_goals subst t
  all_goals simp [Selection57]

private theorem selected57_nine (k x a y z e v t : Nat)
    (h : Selection57 k x a y z e v t) (hk : k=9) :
    x∈[3,4,7,8,13,18] ∧ (x=7 → a=1) ∧ v∈[13,15] := by
  simp only [Selection57,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> simp_all

private theorem selected57_seven_twelve (k x a y z e v t : Nat)
    (h : Selection57 k x a y z e v t) (hk : k=7) (hx : x=12) :
    a=0 ∧ y=6 ∧ z=9 ∧ e=0 ∧ v=15 ∧ t=1 := by
  simp only [Selection57,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> simp_all

/-- The complete61 and65 witnesses share the original rows and base.
The newer65 witness also retains its complete69 continuation. -/
structure Actual61Profile (rows : List (List Nat)) (base : Nat) : Prop where
  earlier61 : ∃ y z : Fin 19, ∃ a b c d : Fin 2,
    Terminal61Third.ActualProfile rows base y z a b c d
  later65 : ∃ v w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base v w A B C D
  selection : Selection61 ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    ((rows.getD (base+65) []).getD 1 0)
  source65 : Terminal65Third.SourceSelection ((rows.getD (base+65) []).getD 1 0)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)

theorem caps_phase61_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Actual61Profile rows base := by
  obtain ⟨y,z,a,b,c,d,p⟩ := Terminal61Third.caps_phase61_third_profile
    width rows hc base hb
  obtain ⟨v,w,A,B,C,D,q⟩ := Terminal65Third.caps_phase65_third_profile
    width rows hc base hb
  have old : Terminal61Third.Selection ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
      ((rows.getD (base+65) []).getD 1 0) := by
    simpa only [p.second61_eq,p.third61_eq,p.carry61_eq] using p.selection
  have source65 : Terminal65Third.SourceSelection ((rows.getD (base+65) []).getD 1 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2) := by
    simpa only [q.second65_eq] using q.source_selection
  exact {
    earlier61 := ⟨y,z,a,b,c,d,p⟩
    later65 := ⟨v,w,A,B,C,D,q⟩
    selection := project61 _ _ _ _ _ old source65
    source65 := source65
  }

theorem caps_phase61_refined_thirds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdValues61 ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0) := by
  have p := caps_phase61_refined_profile width rows hc base hb
  exact project61_thirds _ _ _ _ p.selection

theorem caps_phase61_forced_carry_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hf : ForcedCarry61 ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0)) :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 := by
  have p := caps_phase61_refined_profile width rows hc base hb
  exact project61_forced _ _ _ _ p.selection hf

/-- The full57 producer and the full61/65 join are retained together.
The tuple uses the identical actual61 coordinates and actual65 carry. -/
structure Actual57Profile (rows : List (List Nat)) (base k : Nat) : Prop where
  earlier57 : ∃ x : Fin 19, ∃ a b c d : Fin 2,
    Terminal57Fourth.ActualProfile rows base k x a b c d
  later61 : Actual61Profile rows base
  selection : Selection57 k ((rows.getD (base+57) []).getD 3 0)
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
    ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    ((rows.getD (base+65) []).getD 1 0)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)

theorem caps_phase57_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k : Nat) (hk : k=7 ∨ k=9)
    (hentry : (rows.getD (base+57) []).take 3=[8,k,if k=7 then 4 else 7]) :
    Actual57Profile rows base k := by
  obtain ⟨x,a,b,c,d,p⟩ := Terminal57Fourth.caps_phase57_fourth_profile
    width rows hc base hb k hk hentry
  have q := caps_phase61_refined_profile width rows hc base hb
  have old : Terminal57Fourth.Selection k ((rows.getD (base+57) []).getD 3 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
      ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0) := by
    simpa only [p.fourth57_eq,p.carry57_eq] using p.selection
  exact {
    earlier57 := ⟨x,a,b,c,d,p⟩
    later61 := q
    selection := project57 _ _ _ _ _ _ _ _ old q.selection q.source65
  }

theorem caps_phase57_nine_fourth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,9,7]) :
    (rows.getD (base+57) []).getD 3 0∈[3,4,7,8,13,18] ∧
    ((rows.getD (base+57) []).getD 3 0=7 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) ∧
    (rows.getD (base+65) []).getD 1 0∈[13,15] := by
  have p := caps_phase57_refined_profile width rows hc base hb 9 (Or.inr rfl) hentry
  exact selected57_nine _ _ _ _ _ _ _ _ p.selection rfl

theorem caps_phase57_nine_fourth_two_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,9,7])
    (hx : (rows.getD (base+57) []).getD 3 0=2) : False := by
  have cover := (caps_phase57_nine_fourth_refined width rows hc base hb hentry).1
  rw [hx] at cover
  simp at cover

theorem caps_phase57_seven_twelve_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,7,4])
    (hx : (rows.getD (base+57) []).getD 3 0=12) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0 ∧
    (rows.getD (base+65) []).getD 1 0=15 ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2=1 ∧
    (rows.getD (base+69) []).getD 1 0=14 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=1 := by
  have p := caps_phase57_refined_profile width rows hc base hb 7 (Or.inl rfl) hentry
  obtain ⟨ca,_y,_z,_e,v,t⟩ := selected57_seven_twelve _ _ _ _ _ _ _ _
    p.selection rfl hx
  have future := Terminal65Third.caps_phase65_fifteen_later_fourteen width rows hc base hb v
  exact ⟨ca,v,t,future.1,future.2⟩

#print axioms caps_phase61_refined_profile
#print axioms caps_phase61_refined_thirds
#print axioms caps_phase61_forced_carry_one
#print axioms caps_phase57_refined_profile
#print axioms caps_phase57_nine_fourth_refined
#print axioms caps_phase57_nine_fourth_two_excluded
#print axioms caps_phase57_seven_twelve_future
end W20ScalarT240.Terminal57SixtyFive
