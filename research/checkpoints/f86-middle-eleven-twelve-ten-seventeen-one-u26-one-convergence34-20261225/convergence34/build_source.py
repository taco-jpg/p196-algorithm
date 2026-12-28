from pathlib import Path
import ast,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementaryConvergence34'
p7=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-seven32-0001');s7=(p7/'SeventeenOneU26OneComplementarySeven32.lean').read_text()
p3=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-three-rows32-0001');s3=(p3/'SeventeenOneU26OneComplementaryThreeRows32.lean').read_text()
h7=json.loads((p7/'PUBLIC_TYPES.json').read_text())['complete_source_header'];head=h7[:h7.index(' :\n')+2]
output=h7[h7.index('(U 33=9 →')+len('(U 33=9 →'):].strip();assert output.endswith(')');output=output[:-1]
name1='same_u26_one_sixteen_path_converges34';name2='same_u26_one_two_nines_converge34'
header1=head.replace('same_u26_one_complementary_seven32',name1)+'\n    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=9 → U 33=9 →\n      '+output
header2=head.replace('same_u26_one_complementary_seven32',name2)+'\n    U 28=12 → U 29=9 → U 31=9 → U 32=9 → U 33=9 →\n      '+output
call=re.search(r'same_u26_one_complementary_sixteen32 (A P U[^\n]+) u28 u29 u31 p31',s3).group(1)
helpers=s3[s3.index('private theorem row_bit'):s3.index('def ThreeRows32')]
five=s7[s7.index('private theorem five_port'):s7.index('theorem same_u26_one_complementary_seven32')]
prefix='''import SeventeenOneU26OneComplementarySeven32
import SeventeenOneU26OneComplementaryThreeRows32

namespace P196.Research.SeventeenOneU26OneComplementaryConvergence34
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.SeventeenOneU26OneComplementarySeven32
open P196.Research.SeventeenOneU26OneComplementaryThreeRows32
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformNinePhaseTransitions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+five+'''private theorem selected_nine (p t r q a b c : Nat)
    (h : (p,9,t,r,q,a,b,c) ∈ ThreeRows32) :
    p=11 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=0 := by
  simpa [ThreeRows32,Prod.mk.injEq] using h

private theorem nine_high_one (a : Nat) (ha : a≤1) (h : 1=(9+a)/10) : a=1 := by omega
private theorem nine_high_zero (a : Nat) (ha : a≤1) (h : 0=(9+a)/10) : a=0 := by omega

private theorem base_two_port (a beta delta p : Nat)
    (ha : a≤18) (hd : delta≤1) (hb : beta=(a+delta)/10)
    (he : a+2=p+9*beta) (hp : p=7 ∨ p=16) : p=7 ∧ a=5+9*beta := by
  rcases hp with h7 | h16
  · exact ⟨h7,by omega⟩
  · rw [h16] at he
    omega

'''
proof1=''' := by
  intro u28 u29 u31 p31 u32 u33
  obtain ⟨v34,l36,al33,rows,data,_nextLower,future32⟩ :=
    same_u26_one_complementary_three_rows32 CALL u28 u29 u31 p31
  have h33A : 33<V := Nat.lt_of_lt_of_le (by decide : 33<34) v34
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<36) l36
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<36) l36
  have h34L : 34<L := Nat.lt_of_lt_of_le (by decide : 34<36) l36
  have rs := rows
  rw [u32] at rs
  obtain ⟨p32,t32,r32,q32,uh33,th33,rh33⟩ := selected_nine _ _ _ _ _ _ _ rs
  have a32 : A 32=2+9*carry A (V-32) := by
    rcases data with h6 | h9
    · exact False.elim ((by decide : ¬9=6) (u32.symm.trans h6.1))
    · exact h9.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,ul31,tl31,rl31,_,_,_,_,_,_,nine31⟩ :=
    same_u26_one_complementary_rows31 CALL u28 u29
  obtain ⟨t31,r31,_q31,_,_,_,_,_,_,_,_,_,_,_⟩ := nine31 u31
  have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
  have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
  have ul33 : carry U 33=1 := by rw [row_low U 32,u32,ul32]
  have tl33 : carry (T U L) 33=0 := by rw [row_low (T U L) 32,t32,tl32]
  have rl33 : carry (R U L) 33=1 := by rw [row_low (R U L) 32,r32,rl32]
  have ub34 := row_bit U L (L-34) hU (Nat.sub_le L 34)
  have tb34 := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
  have rb34 := row_bit (R U L) L (L-34) hR (Nat.sub_le L 34)
  have uh34 : carry U (L-34)=0 := by
    have he : 0=(9+carry U (L-34))/10 := by
      simpa only [uh33,u33] using row_high U L 33 hU h33L
    exact nine_high_zero _ ub34 he
  have t33 : T U L 33=9 := by
    simpa only [T,u33,ul33,uh34] using row_ng U L 33 hU h33L hcU
  have th34 : carry (T U L) (L-34)=1 := by
    have he : 1=(9+carry (T U L) (L-34))/10 := by
      simpa only [th33,t33] using row_high (T U L) L 33 hT h33L
    exact nine_high_one _ tb34 he
  have r33 : R U L 33=9 := by
    simpa only [R,t33,tl33,th34] using row_ng (T U L) L 33 hT h33L hcT
  have rh34 : carry (R U L) (L-34)=0 := by
    have he : 0=(9+carry (R U L) (L-34))/10 := by
      simpa only [rh33,r33] using row_high (R U L) L 33 hR h33L
    exact nine_high_zero _ rb34 he
  have q33 : Q U L 33=9 := by
    simpa only [Q,r33,rl33,rh34] using row_ng (R U L) L 33 hR h33L hcR
  have ports := same_eleven_nine_ancestor_port A P U V W 32 2 hA hP hWV h33A
    hGrowA hGrowP hAP hPU (by decide) a32 al33 p32 u33
  have normal : carry A 34=carry A (V-33) ∧ A 33+2=P 33+9*carry A (V-33) := by
    rcases ports.2 with normal | high | low
    · exact normal
    · exact False.elim ((by decide : ¬2=8) high.1)
    · exact False.elim ((by decide : ¬2=6) low.1)
  have back33 := row_high A V 33 hA h33A
  have bit34 := row_bit A V (V-34) hA (Nat.sub_le V 34)
  obtain ⟨p33,a33⟩ := base_two_port _ _ _ _ (hA.2.2.1 33 h33A) bit34 back33 normal.2
    (by rcases ports.1 with h | h; exact Or.inl h.1; exact Or.inr h.1)
  have al34 := normal.1
  have hi34A := matched_successor_interior A V 33 h33A hA0 hGrowA al34
  obtain ⟨u34,t34,r34,q34,ul34,tl34,rl34,uh35,th35,rh35,_pl34,pports34⟩ :=
    complementary_seven_column P U W L 33 hLW hP hU hT hR
      (by omega) hGrowP hPU hcU hcT hcR p33 u33 t33 r33 ul33 tl33 rl33 uh34 th34 rh34
  have match33 : Matched A V 33 5 := ⟨a33,al34⟩
  have transfer := same_matched_ancestor_transfer A P V 33 5 hA hi34A hGrowA hAP (by decide) match33
  have back34 := row_high A V 34 hA hi34A
  have bit35 := row_bit A V (V-35) hA (Nat.sub_le V 35)
  obtain ⟨p34,a34,al35⟩ := five_port (A 34) (carry A 35) (carry A (V-33))
    (carry A (V-34)) (carry A (V-35)) (P 34) (hA.2.2.1 34 hi34A) bit35 back34 transfer
    (by rcases pports34 with h | h; exact Or.inl h.1; exact Or.inr h.1)
  have hi35A := matched_successor_interior A V 34 hi34A hA0 hGrowA al35
  have v36 : 36≤V := hi35A
  have l38 : 38≤L := by omega
  have qb := row_bit (Q U L) L (L-29) hQ (Nat.sub_le L 29)
  obtain ⟨ql32,qh32,b32,bl32,cl32⟩ := future32 q32
  have f32 := future_nine_step_with_polarity (Q U L) L 32 (carry (Q U L) (L-29))
    hQ hB h33L hcQ hcB hcC hsmall qb q32 ql32 qh32 b32 bl32
    (by intro h; simpa only [h,Nat.sub_zero] using cl32)
  obtain ⟨ql33,qh33,b33,bl33,cl33⟩ := f32.2.2.2.2 q33
  have f33 := future_nine_step_with_polarity (Q U L) L 33 (carry (Q U L) (L-29))
    hQ hB h34L hcQ hcB hcC hsmall qb q33 ql33 qh33 b33 bl33
    (by intro h; simpa only [h,Nat.sub_zero] using cl33)
  obtain ⟨ql34,qh34,b34,bl34,cl34⟩ := f33.2.2.2.2 q34
  exact ⟨v36,l38,p33,a33,al34,p34,a34,al35,t33,r33,q33,u34,t34,r34,q34,
    ul34,tl34,rl34,uh35,th35,rh35,ql34,qh34,b34,bl34,cl34⟩
'''.replace('CALL',call)
proof2=''' := by
  intro u28 u29 u31 u32 u33
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nine31⟩ :=
    same_u26_one_complementary_rows31 CALL u28 u29
  obtain ⟨_,_,_,_,_,_,ports31,_,_,_,_,_,_,_⟩ := nine31 u31
  rcases ports31 with ⟨p7,_⟩ | ⟨p16,_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,later⟩ :=
      same_u26_one_complementary_seven32 CALL u28 u29 u31 p7
    exact later u33
  · exact same_u26_one_sixteen_path_converges34 CALL u28 u29 u31 p16 u32 u33
'''.replace('CALL',call)
s=prefix+header1+proof1+'\n'+header2+proof2+'\n#print axioms '+name1+'\n#print axioms '+name2+'\nend P196.Research.'+m+'\n';P.joinpath(m+'.lean').write_text(s)
args=' '.join(x.group(1) for x in re.finditer(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*)\s*:',head))
ahs=[h.replace('theorem '+n,'theorem audit_'+n,1) for h,n in [(header1,name1),(header2,name2)]]
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nset_option autoImplicit false\nset_option Elab.async false\n'
for ah,n in zip(ahs,[name1,name2]):a+=ah+' :=\n  P196.Research.'+m+'.'+n+' '+args+'\n#print axioms audit_'+n+'\n'
a+='end P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
r=(p3/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneComplementaryThreeRows32'","module = '"+m+"'").replace('assert len(groups)==2','assert len(groups)==4');deps={}
for n in ast.parse(r).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
deps[str(p3/'SeventeenOneU26OneComplementaryThreeRows32.olean')]='1e83baccb5c419340fa426f3e1dba2289d938387806d27fd77bdca77de7bf1d2'
deps[str(p7/'SeventeenOneU26OneComplementarySeven32.olean')]='36067584c1b786d9b7dc69c74abde923fb3169a45c2b0d610a9e7c3615910381'
r=re.sub(r'^dependency_objects = .*$', 'dependency_objects = '+repr(deps),r,flags=re.M)
r=re.sub(r"^env\['LEAN_PATH'\] = .*$", "env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(sorted({str(Path(x).parent) for x in deps}))+", str(foundation_root), str(runtime/'lean4/lib/lean')])",r,flags=re.M);P.joinpath('verify_three_stages.py').write_text(r)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_headers':[header1,header2],'complete_literal_audit_headers':ahs},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Same U26=1 history, U28=12,U29=9,U31=U32=U33=9. Both possible P31 histories converge at SAME P33=7/A33 base5 and P34=11/A34 base6, with V>=36,L>=38 and unchanged complementary future polarity.','uniform_nine_propagation':False,'whole_branch_exclusion':False,'originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'dependencies':len(deps)}))
