from pathlib import Path
r=Path(__file__).resolve().parent
p=r/'source/P196/W20ScalarT240/Terminal5ThreeNineTailActual.lean'
s=p.read_text()
assert 'obtain ⟨a,_aa,e5⟩' not in s
for t,k,out,bit in [(5,4,4,'a'),(6,4,4,'b'),(7,4,4,'c'),(8,4,3,'d'),(9,3,3,'e'),(10,3,3,'f')]:
 args=' '.join('abcdef'[:t-4]);old='hentry' if t==5 else f'q{t}'
 s+=f'''  obtain ⟨{bit},_{bit}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) {'hw' if k==4 else 'hw3'} {out} (by decide)
'''
 if t==5:
  s+='''  have val5 : (rows.getD (base+5) []).getD 3 0=9 := by
    have h : ((rows.getD (base+5) []).take 4).getD 3 0=9 :=
      congrArg (fun q : List Nat => q.getD 3 0) hentry
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len5 := (caps_head_data width rows hc (base+5) (by omega)).source_length
  have acut : highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 4=a.val := _aa.symm
  have rec5 := highCarryAt_eq (rows.getD (base+5) []) (scalarCarry (base+5)) 3
    (by rw [len5]; omega)
  rw [val5,acut] at rec5
  have quotient : (9+a.val)/10=1 := rec5.symm.trans cut5one
  have a1 : a.val=1 := by have ab := a.isLt; omega
'''
 s+=f'''  have q{t+1} : (rows.getD (base+{t+1}) []).take {out}=row{t+1} {args} := by
    change (rows.getD (base+{t+1}) []).take {out}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {bit}.val).take {out} at e{t}
    simpa only [{old},row{t+1}] using e{t}
'''
s+='''  obtain ⟨g,ga,_e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 3 (by decide) hw3 3 (by decide)
  have value : (rows.getD (base+11) []).getD 2 0=(row11 a b c d e f).getD 2 0 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) q11
    dsimp only at h
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have len11 := (caps_head_data width rows hc (base+11) (by omega)).source_length
  have gcut : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=g.val := ga.symm
  have rec11 := highCarryAt_eq (rows.getD (base+11) []) (scalarCarry (base+11)) 2
    (by rw [len11]; omega)
  rw [value,gcut] at rec11
  have gate : ((row11 a b c d e f).getD 2 0+g.val)/10=0 := rec11.symm.trans cut11
  obtain ⟨shape,reduce⟩ := nine_tail_certificate a b c d e f g a1
  obtain ⟨lower,upper,six⟩ := reduce gate
  refine ⟨_aa.symm.trans a1,(row11 a b c d e f).getD 2 0,lower,upper,q11.trans shape,?_⟩
  intro eqsix
  obtain ⟨bv,cv,ev,p7,p8,p9,p10,_p11⟩ := six eqsix
  exact ⟨_ba.symm.trans bv,_ca.symm.trans cv,_ea.symm.trans ev,
    q7.trans p7,q8.trans p8,q9.trans p9,q10.trans p10⟩

#print axioms caps_phase5_71039_tail_profile
end W20ScalarT240.Terminal5ThreeNineTail
'''
p.write_text(s)
print(p)
