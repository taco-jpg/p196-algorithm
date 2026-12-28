from pathlib import Path
import ast,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementaryThreeRows32';name='same_u26_one_complementary_three_rows32'
parent=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-sixteen32-0001');old=(parent/'SeventeenOneU26OneComplementarySixteen32.lean').read_text()
st=old.index('theorem same_u26_one_complementary_sixteen32\n');en=old.index(' := by',st)
header=old[st:en].replace('same_u26_one_complementary_sixteen32',name).replace('∈ SixteenRows4','∈ ThreeRows32')
head=header[:header.index(' :\n')+2];call=re.search(r'same_u26_one_complementary_rows31 (A P U[^\n]+) u28 u29',old).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('private theorem finite_rows')]
lst='[(9,6,14,8,18,1,0,1),(9,6,14,9,9,1,1,0),(11,9,9,9,9,0,1,0)]'
prefix='''import SeventeenOneU26OneComplementarySixteen32
import ComplementaryFutureNineSixteenBound

namespace P196.Research.SeventeenOneU26OneComplementaryThreeRows32
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.SeventeenOneU26OneComplementarySixteen32
open P196.Research.ComplementaryFutureNineSixteenBound
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+'''def ThreeRows32 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := LIST

private theorem selected_sixteen (p u t r a b c : Nat)
    (h : (p,u,t,r,16,a,b,c) ∈ SixteenRows4) :
    p=9 ∧ u=6 ∧ t=13 ∧ r=7 ∧ a=0 ∧ b=1 ∧ c=1 := by
  simpa [SixteenRows4,Prod.mk.injEq] using h

private theorem remove_sixteen (p u t r q a b c : Nat)
    (h : (p,u,t,r,q,a,b,c) ∈ SixteenRows4) (h16 : q≠16) :
    (p,u,t,r,q,a,b,c) ∈ ThreeRows32 := by
  simp [SixteenRows4,Prod.mk.injEq] at h
  rcases h with h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [ThreeRows32,Prod.mk.injEq]

private theorem scalar_next_lower (u t r q a b c : Nat)
    (hu : 9≤u) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (huHigh : (u+a)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : 14≤q := by
  have un : u=9 := by omega
  have an : a=0 := by omega
  rw [un,an] at et
  have tn : t=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> omega

private theorem sixteen_high (a : Nat) (ha : a≤1) : (16+a)/10=1 := by omega

'''.replace('LIST',lst)
proof=''' := by
  intro u28 u29 u31 p31
  obtain ⟨v34,l36,al33,rows,data,nextLower,future32⟩ :=
    same_u26_one_complementary_sixteen32 CALL u28 u29 u31 p31
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<36) l36
  have h32L : 32<L := Nat.lt_of_lt_of_le (by decide : 32<36) l36
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<36) l36
  have qne16 : Q U L 32≠16 := by
    intro q32
    have chosen := rows
    rw [q32] at chosen
    obtain ⟨p32,u32,t32,r32,uh33,th33,rh33⟩ := selected_sixteen _ _ _ _ _ _ _ chosen
    obtain ⟨_,_,_,_,_,_,_,_,_,ul31,tl31,rl31,_,_,_,_,_,_,nine31⟩ :=
      same_u26_one_complementary_rows31 CALL u28 u29
    obtain ⟨t31,r31,q31,_,_,_,_,_,_,ql31,qh31,b31,bl31,_⟩ := nine31 u31
    have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
    have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
    have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
    have ul33 : carry U 33=0 := by rw [row_low U 32,u32,ul32]
    have tl33 : carry (T U L) 33=1 := by rw [row_low (T U L) 32,t32,tl32]
    have rl33 : carry (R U L) 33=0 := by rw [row_low (R U L) 32,r32,rl32]
    have unext := nextLower u32
    have ub34 := row_bit U L (L-34) hU (Nat.sub_le L 34)
    have tb34 := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
    have rb34 := row_bit (R U L) L (L-34) hR (Nat.sub_le L 34)
    have un : (U 33+carry U (L-34))/10=0 := by
      simpa only [uh33] using (row_high U L 33 hU h33L).symm
    have te : T U L 33=U 33%10+(U 33+carry U (L-34))%10 := by
      simpa only [T,ul33,Nat.add_zero] using row_ng U L 33 hU h33L hcU
    have re : R U L 33=(T U L 33+1)%10+(T U L 33+carry (T U L) (L-34))%10 := by
      simpa only [R,tl33] using row_ng (T U L) L 33 hT h33L hcT
    have qe : Q U L 33=R U L 33%10+(R U L 33+carry (R U L) (L-34))%10 := by
      simpa only [Q,rl33,Nat.add_zero] using row_ng (R U L) L 33 hR h33L hcR
    have qlower : 14≤Q U L 33 := scalar_next_lower _ _ _ _ _ _ _ unext ub34 tb34 rb34 un te re qe
    have qbit := row_bit (Q U L) L (L-33) hQ (Nat.sub_le L 33)
    have qhe := row_high (Q U L) L 32 hQ h32L
    rw [q32] at qhe
    have qh32one : carry (Q U L) (L-32)=1 := qhe.trans (sixteen_high _ qbit)
    have qhe31 := row_high (Q U L) L 31 hQ h31L
    rw [q31,qh32one] at qhe31
    have qh31one : carry (Q U L) (L-31)=1 := qhe31
    have bone : carry (Q U L) (L-29)=1 := qh31.symm.trans qh31one
    have bz : nextColumns (Q U L) L 31=0 := by
      simpa only [bone,Nat.reduceAdd,Nat.reduceMod] using b31
    have qupper := future_nine_sixteen_next_bound (Q U L) L 31 hQ hB h33L
      hcQ hcB hcC hsmall q31 q32 ql31 bz bl31
    omega
  exact ⟨v34,l36,al33,remove_sixteen _ _ _ _ _ _ _ _ rows qne16,data,nextLower,future32⟩
'''.replace('CALL',call)
s=prefix+header+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n';P.joinpath(m+'.lean').write_text(s)
args=' '.join(x.group(1) for x in re.finditer(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*)\s*:',head))
ah=header.replace('theorem '+name,'theorem audit_'+name,1).replace('∈ ThreeRows32','∈ '+lst)
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nset_option autoImplicit false\nset_option Elab.async false\n'+ah+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
runner=(parent/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneComplementarySixteen32'","module = '"+m+"'")
deps={}
for node in ast.parse(runner).body:
 if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id=='dependency_objects':deps=ast.literal_eval(node.value)
deps[str(parent/'SeventeenOneU26OneComplementarySixteen32.olean')]='0da4f48c87b604d743b18229d66cfed2953a18e2bbec7a43f7c692a9ba0f42ab'
deps['/workspace/scratch/audit-complementary-future-nine-sixteen-bound-0001/ComplementaryFutureNineSixteenBound.olean']='68cf40c07e8bbf670413fedfaf32c89b5faa51aea42bbdec0d64b894b5224a1b'
runner=re.sub(r'^dependency_objects = .*$', 'dependency_objects = '+repr(deps),runner,flags=re.M)
runner=re.sub(r"^env\['LEAN_PATH'\] = .*$", "env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(sorted({str(Path(x).parent) for x in deps}))+", str(foundation_root), str(runtime/'lean4/lib/lean')])",runner,flags=re.M)
P.joinpath('verify_three_stages.py').write_text(runner)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':ah},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Same50 hypotheses and selected P31=16. Actual q31=9/q32=16 future forces q33≤11, while the correlated incoming frame forces q33≥14. Removes exactly that fourth row; three32 rows remain.','whole_branch_exclusion':False,'originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'dependencies':len(deps)}))
