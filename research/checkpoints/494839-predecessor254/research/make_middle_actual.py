from pathlib import Path

r=Path(__file__).resolve().parent
source=(r.parent/'checkpoint253/source/P196/W20ScalarT240/Terminal5NineLargeActual.lean').read_text()
prefix=source[:source.index('private theorem actual_edge')]
prefix=prefix[prefix.index('namespace '):]
prefix=prefix.replace('Terminal5NineLarge','Terminal5TenMiddle').replace('open Terminal0SixTenFour\n','')
out='import P196.W20ScalarT240.Terminal5TenMiddleAlgebra\nimport P196.W20ScalarT240.Terminal11OneSevenOnlyActual\n\n'+prefix
out+='''theorem caps_phase5_ten_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hn : n=3 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,n]) :
    (n=3 ∨ n=6 ∨ n=8) ∧
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 3=(if n=3 then 1 else 0) ∧
    highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 3=(if n=6 then 0 else 1) ∧
    highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 2=1 ∧
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 2=0 ∧
    (rows.getD (base+8) []).take 3=[1,13,if n=6 then 8 else 17] ∧
    (rows.getD (base+9) []).take 2=[5,12] ∧
    (rows.getD (base+10) []).take 2=[11,5] ∧
    (rows.getD (base+11) []).take 2=[1,7] := by
'''
start=source.index('  obtain ⟨a,_aa,e5⟩',source.index('theorem caps_phase5_nine_third_profile'))
end=source.index('  have nn : n<19',start)
out+=source[start:end]
out+='''  have nn : n<9 := by omega
  obtain ⟨bound11,shape11,reduce⟩ := middle_certificate ⟨n,nn⟩ hn a b c d e f
  have pair11 := q11.trans (shape11 head11)
  have prof := Terminal11OneSevenOnly.caps_phase11_one_second_seven
    width rows hc base hb hw ((row11 n a b c d e f).getD 1 0) bound11 pair11
  obtain ⟨values,av,cv,ev,p8,p9,p10,p11⟩ :=
    reduce head6 head9 head10 head11 prof.1
  exact ⟨values,_aa.symm.trans av,_ca.symm.trans cv,_ea.symm.trans ev,
    prof.2,q8.trans p8,q9.trans p9,q10.trans p10,q11.trans p11⟩

#print axioms caps_phase5_ten_middle_profile
'''
for n in (5,7):
 out+=f'''
theorem caps_phase5_710{n}_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,{n}]) : False := by
  have h := (caps_phase5_ten_middle_profile width rows hc base hb hw
    {n} (by decide) hentry).1
  omega

#print axioms caps_phase5_710{n}_excluded
'''
out+='end W20ScalarT240.Terminal5TenMiddle\n'
p=r/'source/P196/W20ScalarT240/Terminal5TenMiddleActual.lean'
assert not p.exists()
p.write_text(out)
print(p)
