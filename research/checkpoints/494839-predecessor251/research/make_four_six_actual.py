from pathlib import Path
p=Path('root_pending/checkpoint250/source/P196/W20ScalarT240/Terminal5ThreeTwoFifthActual.lean').read_text()
p=p.replace('Terminal5ThreeTwoFifth','Terminal5ThreeFourSixFifth')
p=p.replace('import P196.W20ScalarT240.Terminal11OneSecondActual','import P196.W20ScalarT240.Terminal11OneSecondActual\nimport P196.W20ScalarT240.Terminal11TenFutureActual')
p=p.replace('caps_phase5_71032_selected_fifth_excluded','caps_phase5_7103_four_six_fifth_excluded')
p=p.replace('(n : Nat) (hn : n=1 ∨ n=2 ∨ n=10 ∨ n=11)','(k n : Nat) (hn : selected k n)').replace('[7,10,3,2,n]','[7,10,3,k,n]')
for j in range(6,12):p=p.replace(f'row{j} n ',f'row{j} k n ')
start=p.index('  have nn :')
stop=p.index('  have pair :',start)
heads=[]
for phase,v,length,args in [(6,15,5,'a'),(7,10,5,'a b'),(8,1,5,'a b c'),(9,5,4,'a b c d'),(10,11,4,'a b c d e'),(11,1,4,'a b c d e f')]:
    heads.append(f'''  have head{phase} : headDigit (row{phase} k n {args})={v} := by
    have actual := caps_head_domain width rows hc (base+{phase})
      (phase_lt base {phase} hb (by decide))
    have dom : headDomain (base+{phase})=[{v}] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q{phase}
    rw [take_head _ {length} (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
''')
intro='''  have bounds : k<7 ∧ n<19 := by
    rcases hn with h | h <;> rcases h with ⟨hd,hz⟩ <;> omega
  obtain ⟨bound,shape,exclude⟩ := selected_fifth_certificate
    ⟨k,bounds.1⟩ ⟨n,bounds.2⟩ hn a b c d e f g
'''
p=p[:start]+''.join(heads)+intro+p[stop:]
p=p.replace('exact h2.trans shape','exact h2.trans (shape head11)')
start=p.index('  have hd10 :=')
stop=p.index('  have lower :',start)
p=p[:start]+p[stop:]
p=p.replace('  exact exclude (out10.symm.trans actual10) gate lower','''  have future : (row11 k n a b c d e f).getD 1 0=2 →
      (row11 k n a b c d e f).getD 2 0=10 →
      cut3 (row11 k n a b c d e f) g=1 := by
    intro two ten
    have triple := take_three_of_pair (rows.getD (base+11) [])
      ((row11 k n a b c d e f).getD 1 0) pair (by rw [len11]; omega)
    rw [two,value,ten] at triple
    have actual := Terminal11TenFuture.caps_phase11_1210_inlet_three_one
      width rows hc base hb (Nat.le_trans (by decide : 3≤5) hw) triple
    exact cutAt3.symm.trans actual
  exact exclude head6 head7 head8 head9 head10 head11 gate lower future''')
Path('root_pending/checkpoint251/source/P196/W20ScalarT240/Terminal5ThreeFourSixFifthActual.lean').write_text(p)
