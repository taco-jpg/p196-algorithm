from pathlib import Path
old=Path('root_pending/checkpoint249/source/P196/W20ScalarT240/Terminal5ThreeFourthActual.lean').read_text()
s=old.replace('Terminal5ThreeFourthGate','Terminal5ThreeTwoFifth').replace('import P196.W20ScalarT240.Terminal5ThreeTwoFifth\n','import P196.W20ScalarT240.Terminal5ThreeTwoFifthGate\nimport P196.W20ScalarT240.Terminal11OneTwoNineExcluded\n')
s=s.replace('caps_phase5_7103_selected_fourth_excluded','caps_phase5_71032_selected_fifth_excluded').replace('(hw : 4≤width)','(hw : 5≤width)').replace('(n : Nat) (hn : n=3 ∨ n=5 ∨ n=7 ∨ n=10)','(n : Nat) (hn : n=1 ∨ n=2 ∨ n=10 ∨ n=11)').replace('.take 4=[7,10,3,n]','.take 5=[7,10,3,2,n]')
start=s.index('  obtain ⟨a,')
stop=s.index('  have nn :',start)
chain=[]
for j,(phase,k,r) in enumerate([(5,5,5),(6,5,5),(7,5,5),(8,5,4),(9,4,4),(10,4,4)]):
    bit='abcdef'[j];prev='hentry' if j==0 else 'q'+str(phase)
    args=' '.join('abcdef'[:j+1]);width='hw' if k==5 else '(Nat.le_trans (by decide : 4≤5) hw)'
    chain.append(f'''  obtain ⟨{bit},_{bit}a,e{phase}⟩ := caps_forward_prefix width rows hc base hb
    {phase} (by decide) {k} (by decide) {width} {r} (by decide)
  have q{phase+1} : (rows.getD (base+{phase+1}) []).take {r}=row{phase+1} n {args} := by
    change (rows.getD (base+{phase+1}) []).take {r}=
      (step {phase} ((rows.getD (base+{phase}) []).take {k}) {bit}.val).take {r} at e{phase}
    simpa only [{prev},row{phase+1}] using e{phase}
''')
chain.append('  obtain ⟨g,g_actual,_e11⟩ := caps_forward_prefix width rows hc base hb\n    11 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)\n')
s=s[:start]+''.join(chain)+s[stop:]
s=s.replace('selected_fourth_certificate','selected_fifth_certificate').replace('(by decide : 2≤4)','(by decide : 2≤5)').replace('take_getD _ 3 2','take_getD _ 4 2').replace('take_head _ 3','take_head _ 4')
Path('root_pending/checkpoint250/source/P196/W20ScalarT240/Terminal5ThreeTwoFifthActual.lean').write_text(s)
