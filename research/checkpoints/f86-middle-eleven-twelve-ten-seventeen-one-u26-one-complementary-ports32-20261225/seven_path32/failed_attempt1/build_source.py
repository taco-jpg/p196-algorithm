from pathlib import Path
import ast,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementarySeven32';name='same_u26_one_complementary_seven32'
parent=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-rows31-0001')
old=(parent/'SeventeenOneU26OneComplementaryRows31.lean').read_text()
st=old.index('theorem same_u26_one_complementary_rows31\n');head=old[st:old.index(' :\n',st)+2].replace('same_u26_one_complementary_rows31',name)
call=re.search(r'same_u26_one_twelve_nine_enters_complementary30 (A P U[^\n]+) hu28 hu29',old).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('def ComplementaryRows17')]
scalars=old[old.index('private theorem finite_rows'):old.index('private theorem selected_q')]
nine=old[old.index('private theorem nine_row'):old.index('private theorem sixteen_tail')]
prefix='''import SeventeenOneU26OneComplementaryRows31
import ComplementaryNineSevenPorts

namespace P196.Research.SeventeenOneU26OneComplementarySeven32
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NineMatchedAncestorPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+scalars+nine+'''private theorem zero_base (a b : Nat) (h : a+7=7+9*b) : a=9*b := by omega

private theorem five_port (a low alpha beta delta p : Nat)
    (ha : a≤18) (hd : delta≤1) (hb : beta=(a+delta)/10)
    (ht : CarryTransfer 5 a low alpha beta delta p)
    (hp : p=2 ∨ p=11) : p=11 ∧ a=6+9*beta ∧ low=beta := by
  rcases ht with h | h | h
  · obtain ⟨eq,hl⟩ := h
    rcases hp with h2 | h11
    · rw [h2] at eq
      omega
    · exact ⟨h11,by omega,hl⟩
  · have eq := h.2.2.2.2.2
    rcases hp with hp | hp <;> omega
  · have eq := h.2.2.2.2.2
    rcases hp with hp | hp <;> omega

'''
concl='''
    U 28=12 → U 29=9 → U 31=9 → P 31=7 →
    34≤V ∧ 36≤L ∧ P 32=2 ∧
    A 32=2+9*carry A (V-32) ∧ carry A 33=carry A (V-32) ∧
    U 32=9 ∧ T U L 32=9 ∧ R U L 32=9 ∧ Q U L 32=9 ∧
    carry U 33=1 ∧ carry (T U L) 33=0 ∧ carry (R U L) 33=1 ∧
    (U 33,T U L 33,R U L 33,Q U L 33,
      carry U (L-34),carry (T U L) (L-34),carry (R U L) (L-34)) ∈ ComplementaryRows17 ∧
    carry (Q U L) 32=1 ∧ carry (Q U L) (L-32)=carry (Q U L) (L-29) ∧
    nextColumns (Q U L) L 32=(9+carry (Q U L) (L-29))%10 ∧
    carry (nextColumns (Q U L) L) 32=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 32=1-carry (Q U L) (L-29) ∧
    (U 33=9 →
      36≤V ∧ 38≤L ∧ P 33=7 ∧ A 33=5+9*carry A (V-33) ∧ carry A 34=carry A (V-33) ∧
      P 34=11 ∧ A 34=6+9*carry A (V-34) ∧ carry A 35=carry A (V-34) ∧
      T U L 33=9 ∧ R U L 33=9 ∧ Q U L 33=9 ∧
      U 34=9 ∧ T U L 34=9 ∧ R U L 34=9 ∧ Q U L 34=9 ∧
      carry U 34=1 ∧ carry (T U L) 34=0 ∧ carry (R U L) 34=1 ∧
      carry U (L-35)=0 ∧ carry (T U L) (L-35)=1 ∧ carry (R U L) (L-35)=0 ∧
      carry (Q U L) 34=1 ∧ carry (Q U L) (L-34)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 34=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 34=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 34=1-carry (Q U L) (L-29))'''
proof=''' := by
  intro u28 u29 u31 p31
  obtain ⟨v32,l34,p30,a30,al31,u30,t30,r30,q30,ul31,tl31,rl31,rows31,ql30,qh30,b30,bl30,cl30,nine31⟩ :=
    same_u26_one_complementary_rows31 CALL u28 u29
  obtain ⟨t31,r31,q31,uh32,th32,rh32,ports31,al32,a31bal,ql31,qh31,b31,bl31,cl31⟩ := nine31 u31
  have a31 : A 31=9*carry A (V-31) := zero_base _ _ (by simpa only [p31] using a31bal)
  obtain ⟨bound,p32,a32,al33,u32,t32,r32,q32,ul32,tl32,rl32,uh33,th33,rh33,pl32,ph32,pl33⟩ :=
    complementary_seven_zero_ancestor A P U V W L 31 hWV hLW hA hP hU hT hR
      (Nat.lt_of_lt_of_le (by decide : 31<32) v32) hGrowA hGrowP hcU hcT hcR hAP hPU
      hA0 a31 al32 p31 u31 t31 r31 ul31 tl31 rl31 uh32 th32 rh32
  change 33<V at bound
  have v34 : 34≤V := bound
  have l36 : 36≤L := by omega
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<36) l36
  have h32L : 32<L := Nat.lt_of_lt_of_le (by decide : 32<36) l36
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<36) l36
  have h34L : 34<L := Nat.lt_of_lt_of_le (by decide : 34<36) l36
  have qb := row_bit (Q U L) L (L-29) hQ (Nat.sub_le L 29)
  have f31 := future_nine_step_with_polarity (Q U L) L 31 (carry (Q U L) (L-29))
    hQ hB h32L hcQ hcB hcC hsmall qb q31 ql31 qh31 b31 bl31
    (by intro h; simpa only [h,Nat.sub_zero] using cl31)
  obtain ⟨ql32,qh32,b32,bl32,cl32⟩ := f31.2.2.2.2 q32
  have f32 := future_nine_step_with_polarity (Q U L) L 32 (carry (Q U L) (L-29))
    hQ hB h33L hcQ hcB hcC hsmall qb q32 ql32 qh32 b32 bl32
    (by intro h; simpa only [h,Nat.sub_zero] using cl32)
  have ul33 : carry U 33=1 := by rw [row_low U 32,u32,ul32]
  have tl33 : carry (T U L) 33=0 := by rw [row_low (T U L) 32,t32,tl32]
  have rl33 : carry (R U L) 33=1 := by rw [row_low (R U L) 32,r32,rl32]
  have ub34 := row_bit U L (L-34) hU (Nat.sub_le L 34)
  have tb34 := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
  have rb34 := row_bit (R U L) L (L-34) hR (Nat.sub_le L 34)
  have uh : (U 33+carry U (L-34))/10=0 := by
    simpa only [uh33] using (row_high U L 33 hU h33L).symm
  have th : (T U L 33+carry (T U L) (L-34))/10=1 := by
    simpa only [th33] using (row_high (T U L) L 33 hT h33L).symm
  have rh : (R U L 33+carry (R U L) (L-34))/10=0 := by
    simpa only [rh33] using (row_high (R U L) L 33 hR h33L).symm
  have et : T U L 33=(U 33+1)%10+(U 33+carry U (L-34))%10 := by
    simpa only [T,ul33] using row_ng U L 33 hU h33L hcU
  have er : R U L 33=T U L 33%10+(T U L 33+carry (T U L) (L-34))%10 := by
    simpa only [R,tl33,Nat.add_zero] using row_ng (T U L) L 33 hT h33L hcT
  have eq : Q U L 33=(R U L 33+1)%10+(R U L 33+carry (R U L) (L-34))%10 := by
    simpa only [Q,rl33] using row_ng (R U L) L 33 hR h33L hcR
  have rows := scalar_rows _ _ _ _ _ _ _ (hU.2.2.1 33 h33L) ub34 tb34 rb34 uh th rh et er eq
    f32.1 f32.2.1 f32.2.2.1 f32.2.2.2.1
  refine ⟨v34,l36,p32,a32,al33,u32,t32,r32,q32,ul33,tl33,rl33,rows,ql32,qh32,b32,bl32,cl32,?_⟩
  intro u33
  have rs := rows
  rw [u33] at rs
  obtain ⟨t33,r33,q33,uh34,th34,rh34⟩ := nine_row _ _ _ _ _ _ rs
  have match32 : Matched A V 32 2 := ⟨a32,al33⟩
  obtain ⟨ports,lowP33⟩ := same_two_phase_ancestor_ports A P U V W 32 2 hA hP hWV bound
    hGrowA hGrowP hAP hPU (by decide) match32 p32
  obtain ⟨_,_,_,_,_,ninePort⟩ := ports
  obtain ⟨p33,a33,al34,ph33⟩ := ninePort u33
  change A 33=5+9*carry A (V-33) at a33
  have hi34A := matched_successor_interior A V 33 bound hA0 hGrowA al34
  obtain ⟨u34,t34,r34,q34,ul34,tl34,rl34,uh35,th35,rh35,pl34,pports34⟩ :=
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
  obtain ⟨ql33,qh33,b33,bl33,cl33⟩ := f32.2.2.2.2 q33
  have f33 := future_nine_step_with_polarity (Q U L) L 33 (carry (Q U L) (L-29))
    hQ hB h34L hcQ hcB hcC hsmall qb q33 ql33 qh33 b33 bl33
    (by intro h; simpa only [h,Nat.sub_zero] using cl33)
  obtain ⟨ql34,qh34,b34,bl34,cl34⟩ := f33.2.2.2.2 q34
  exact ⟨v36,l38,p33,a33,al34,p34,a34,al35,t33,r33,q33,u34,t34,r34,q34,
    ul34,tl34,rl34,uh35,th35,rh35,ql34,qh34,b34,bl34,cl34⟩
'''.replace('CALL',call)
s=prefix+head+concl+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n'
P.joinpath(m+'.lean').write_text(s)
h=head+concl;args=' '.join(x.group(1) for x in re.finditer(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*)\s*:',head))
lst=old[old.index('def ComplementaryRows17'):old.index('private theorem finite_rows')].split(':=',1)[1].strip()
ah=h.replace('theorem '+name,'theorem audit_'+name,1).replace('∈ ComplementaryRows17','∈ '+lst)
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nset_option autoImplicit false\nset_option Elab.async false\n'+ah+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
runner=(parent/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneComplementaryRows31'","module = '"+m+"'")
deps={}
for node in ast.parse(runner).body:
 if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id=='dependency_objects':deps=ast.literal_eval(node.value)
deps[str(parent/'SeventeenOneU26OneComplementaryRows31.olean')]='0c6cb180b3047edc489fc75d1e58dc0cba7410cac44da394810824b6efbb7b60'
deps['/workspace/scratch/audit-complementary-nine-seven-ports-0001/ComplementaryNineSevenPorts.olean']='a74fe6f6cc6b058f35da5f5259f2c5f38e4663252e37070c1a13e8e9e4025a58'
runner=re.sub(r'^dependency_objects = .*$', 'dependency_objects = '+repr(deps),runner,flags=re.M)
runner=re.sub(r"^env\['LEAN_PATH'\] = .*$", "env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(sorted({str(Path(x).parent) for x in deps}))+", str(foundation_root), str(runtime/'lean4/lib/lean')])",runner,flags=re.M)
P.joinpath('verify_three_stages.py').write_text(runner)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':h,'complete_literal_audit_header':ah},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Exact existing50 SAME-history assumptions, selected U28=12/U29=9/U31=9/P31=7; matched complementary frame enters P32=2/A32 base2. U33=9 conditionally forces P33=7/base5 and P34=11/base6, with actual finite-width increases and preserved future polarity.','source_parent':'4cf1e3b87c67799296ea9a8a637039921e2d8a66','readback_parent':'2d52be14e174677697c642719c1461b96b79b17c','whole_branch_exclusion':False,'unconditional_nine_propagation':False,'full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'dependencies':len(deps)}))
