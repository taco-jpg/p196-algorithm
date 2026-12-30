from pathlib import Path
import hashlib
W=Path(__file__).resolve().parents[3]
old=(W/'root_pending/checkpoint294/repairs/eight_six_four_closed_goal/source/P196/W20ScalarT240/Terminal49EightSixFourActual.lean').read_text()
assert hashlib.sha1(b'blob '+str(len(old.encode())).encode()+b'\0'+old.encode()).hexdigest()=='8c8a89177243e2c5df3ec1fa4915000e8b9a4e87'
header=old.split('/-- Original actual49 entry')[0]
header=header.replace('Terminal49EightSixFour','Terminal49EightSixFive').replace('(hs : s≤53)','(hs : s≤57)')
header=header.replace('import P196.W20ScalarT240.OuterThird53Ports\n','import P196.W20ScalarT240.OuterThird53Ports\nimport P196.W20ScalarT240.Terminal57SevenThirdActual\nimport P196.W20ScalarT240.Terminal57NineThirdActual\nimport P196.W20ScalarT240.Terminal57TwoNineRangeActual\n')
seven=(W/'runtime_pending/phase57_seven_doc_repair/source/P196/W20ScalarT240/Terminal57SevenThirdActual.lean').read_text()
header+=seven[seven.index('private theorem phase_facts'):seven.index('private theorem take_value')]
cut=old[old.index('private theorem actual_cut4'):old.index('private theorem actual_cut2_deep')]
cut=cut.replace('actual_cut4','actual_cut3').replace('(hw : 5≤width)','(hw : 4≤width)').replace('.take 5=p','.take 4=p').replace('(scalarCarry t) 5','(scalarCarry t) 4').replace('(scalarCarry t) 4=','(scalarCarry t) 3=')
cut=cut.replace('getD 4 0','getD 3 0').replace('have hi : 4<','have hi : 3<').replace('(by decide : 4<5)','(by decide : 3<4)').replace('(scalarCarry t) 4 =','(scalarCarry t) 3 =').replace('highCarryAt_eq _ _ 4 hi','highCarryAt_eq _ _ 3 hi').replace('take_value _ _ 5 4','take_value _ _ 4 3')
header+=cut
profile='''/-- All eight actual suffix witnesses refer to the SAME rows and base. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e f g h : Fin 2) : Prop where
  prior : ∃ u v : Fin 2, ∃ x y : Fin 19, ∃ A B C D : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base u v x y A B C D
  fifth49 : z.val=(rows.getD (base+49) []).getD 4 0
'''
for t,letter in zip(range(49,57),'abcdefgh'):
    depth=5 if t<53 else 4
    profile+=f'  cut{t} : {letter}.val=highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {depth}\n'
profile+='  q49 : (rows.getD (base+49) []).take 5=[10,8,6,5,z.val]\n'
for t in range(50,58):
    depth=5 if t<53 else 3 if t==57 else 4
    args='z '+' '.join('abcdefgh'[:t-49]) if t<54 else '(row53 z a b c d) '+' '.join('efgh'[:t-53])
    profile+=f'  q{t} : (rows.getD (base+{t}) []).take {depth}=row{t} {args}\n'
profile+='''  incoming : row53 z a b c d∈incoming53
  middle : GoodMiddle (row53 z a b c d) e f g h
  selected : FifthSelection z.val a.val

'''
body=old[old.index('theorem caps_phase49_eight_six_four_excluded'):old.index('  have fixed :')]
body=body.replace('caps_phase49_eight_six_four_excluded','caps_phase49_eight_six_five_profile').replace('[10,8,6,4','[10,8,6,5').replace('y4','y5').replace('y.val=4','y.val=5')
body=body.replace(' : False := by',' :\n    ∃ z : Fin 19, ∃ a b c d e f g h : Fin 2, ActualProfile rows base z a b c d e f g h := by',1)
tail='''  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 : 53+80*lap.val=base+53 := by omega
  have time55 : 55+80*lap.val=base+55 := by omega
  have time56 : 56+80*lap.val=base+56 := by omega
  have obstruction := OuterThird53Ports.caps_fourth_obstructions width rows
    (Nat.le_trans (by decide : 4≤5) hw) hc lap
  dsimp only at obstruction
  rw [time53] at obstruction
  have lower53 : (row53 z a b c d).getD 2 0=4 →
      9≤(row53 z a b c d).getD 3 0 := by
    intro ht
    have actualThird : (rows.getD (base+53) []).getD 2 0=4 :=
      (take_value _ _ 4 2 (by decide) q53).trans ht
    have bound := (obstruction.1 (Or.inl (by rw [actualThird]))).1
    rw [take_value _ _ 4 3 (by decide) q53] at bound
    exact bound
  have incoming := incoming_certificate z a b c d gate49 gate51 p50 p51 p52 joint lower53
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
'''
for t,letter,depth in [(53,'e',4),(54,'f',4),(55,'g',4),(56,'h',3)]:
    cuts={53:'e',54:'e f',55:'e f g',56:'e f g h'}[t]
    tail+=f'''  obtain ⟨{letter},{letter}cut,out{t}⟩ := actual_forward width rows hc base hb
    {t} (by decide) 4 (by decide) hw4 {depth} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {depth}=row{t+1} (row53 z a b c d) {cuts} := by
    change (rows.getD (base+{t+1}) []).take {depth}=
      (step {t} ((rows.getD (base+{t}) []).take 4) {letter}.val).take {depth} at out{t}
    simpa only [q{t},row{t+1}] using out{t}
'''
tail+='''  have history := OuterThird53Ports.caps_high_port_history width rows
    (Nat.le_trans (by decide : 3≤5) hw) hc lap
  rw [time53,time55,time56] at history
  change OuterThird53Ports.CarryHistory ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) at history
  have link53 := actual_cut3 width rows hc _ (phase_lt base 53 hb (by decide)) hw4 _ q53 e ecut
  have link55 := actual_cut3 width rows hc _ (phase_lt base 55 hb (by decide)) hw4 _ q55 g gcut
  have link56 := actual_cut3 width rows hc _ (phase_lt base 56 hb (by decide)) hw4 _ q56 h hcut
  rw [take_value _ _ 4 2 (by decide) q53,link53,link55,link56] at history
  have alternatives := middle_certificate _ incoming.1 e f g h history
  rcases alternatives with good | badNine | badSeven
  · refine ⟨z,a,b,c,d,e,f,g,h,?_⟩
    exact {
      prior := ⟨u,v,x,y,A,B,C,D,prior⟩
      fifth49 := rfl
      cut49 := acut
      cut50 := bcut
      cut51 := ccut
      cut52 := dcut
      cut53 := ecut
      cut54 := fcut
      cut55 := gcut
      cut56 := hcut
      q49 := q49
      q50 := q50
      q51 := q51
      q52 := q52
      q53 := q53
      q54 := q54
      q55 := q55
      q56 := q56
      q57 := q57
      incoming := incoming.1
      middle := good
      selected := incoming.2 good.1
    }
  · exfalso
    have cropped : (rows.getD (base+57) []).take 2=
        (row57 (row53 z a b c d) e f g h).take 2 := by
      simpa only [List.take_take] using congrArg (List.take 2) q57
    have pair := cropped.trans badNine.1
    have values : (rows.getD (base+57) []).getD 2 0∈[8,9,10,11,12,13,14,15] := by
      rw [take_value _ _ 3 2 (by decide) q57]
      exact badNine.2
    rcases bad_nine_split _ values with ⟨oldRange,neSeven⟩ | newRange
    · exact neSeven (Terminal57NineThird.caps_phase57_nine_third_seven width rows hc base hb pair oldRange)
    · exact Terminal57TwoNineRange.caps_phase57_nine_new_range_excluded width rows hc base hb pair newRange
  · exfalso
    have cropped : (rows.getD (base+57) []).take 2=
        (row57 (row53 z a b c d) e f g h).take 2 := by
      simpa only [List.take_take] using congrArg (List.take 2) q57
    have pair := cropped.trans badSeven.1
    have values := (Terminal57SevenThird.caps_phase57_seven_selected_values width rows hc base hb pair).1
    rw [take_value _ _ 3 2 (by decide) q57] at values
    exact badSeven.2 values

'''
tail+='''theorem caps_phase49_eight_six_five_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,8,6,5]) :
    (rows.getD (base+53) []).take 4=[12,10,4,9] ∧
    (rows.getD (base+57) []).take 3=[8,7,4] ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1 ∧
    highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=0 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 ∧
    FifthSelection ((rows.getD (base+49) []).getD 4 0)
      (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5) := by
  obtain ⟨z,a,b,c,d,e,f,g,h,p⟩ := caps_phase49_eight_six_five_profile width rows hc base hb hentry
  refine ⟨p.q53.trans p.middle.1,p.q57.trans p.middle.2.2.2.2.2.2.2,
    p.cut53.symm.trans p.middle.2.1,p.cut54.symm.trans p.middle.2.2.1,
    p.cut55.symm.trans p.middle.2.2.2.1,?_⟩
  simpa only [p.fifth49,p.cut49] using p.selected

theorem caps_phase49_eight_six_five_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,8,6,5]) :
    (rows.getD (base+49) []).getD 4 0∈[10,13,15,17] := by
  have h := (caps_phase49_eight_six_five_future width rows hc base hb hentry).2.2.2.2.2
  simp only [FifthSelection,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

#print axioms caps_phase49_eight_six_five_profile
#print axioms caps_phase49_eight_six_five_future
#print axioms caps_phase49_eight_six_five_fifth_values
end W20ScalarT240.Terminal49EightSixFive
'''
OUT=W/'root_pending/checkpoint295/source/P196/W20ScalarT240/Terminal49EightSixFiveActual.lean'
assert not OUT.exists(),'Do not overwrite a saved source.'
OUT.write_text(header+profile+body+tail)
b=OUT.read_bytes()
print({'path':str(OUT),'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'status':'SOURCE_ONLY_NOT_INVOKED'})
