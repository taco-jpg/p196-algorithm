from pathlib import Path
import ast,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneEighteen32Nine33Exclusion';name='same_u26_one_eighteen32_excludes_nine33'
parent=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-three-rows32-0001');old=(parent/'SeventeenOneU26OneComplementaryThreeRows32.lean').read_text()
start=old.index('theorem same_u26_one_complementary_three_rows32\n');head=old[start:old.index(' :\n',start)+2].replace('same_u26_one_complementary_three_rows32',name)
header=head+'\n    U 28=12 → U 29=9 → U 31=9 → P 31=16 → Q U L 32=18 → U 33≠9'
call=re.search(r'same_u26_one_complementary_sixteen32 (A P U[^\n]+) u28 u29 u31 p31',old).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('def ThreeRows32')]
prefix='''import SeventeenOneU26OneComplementaryThreeRows32
import ComplementaryFutureNineEighteenNine

namespace P196.Research.SeventeenOneU26OneEighteen32Nine33Exclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.SeventeenOneU26OneComplementaryThreeRows32
open P196.Research.ComplementaryFutureNineEighteenNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+'''private theorem selected_eighteen (p u t r a b c : Nat)
    (h : (p,u,t,r,18,a,b,c) ∈ ThreeRows32) :
    p=9 ∧ u=6 ∧ t=14 ∧ r=8 ∧ a=1 ∧ b=0 ∧ c=1 := by
  simpa [ThreeRows32,Prod.mk.injEq] using h

private theorem eighteen_high (a : Nat) (ha : a≤1) : (18+a)/10=1 := by omega
private theorem nine_high_one (a : Nat) (ha : a≤1) (h : 1=(9+a)/10) : a=1 := by omega
private theorem nine_high_zero (a : Nat) (ha : a≤1) (h : 0=(9+a)/10) : a=0 := by omega

private theorem finite_dual : ∀ (u : Fin 19) (a b c : Fin 2),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    (u.val+a.val)/10=1 → (t+b.val)/10=0 → (r+c.val)/10=1 →
    r%10+(r+c.val)%10≠18 := by decide

private theorem dual_no_eighteen (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q≠18 := by
  subst t r q
  exact finite_dual ⟨u,Nat.lt_succ_of_le hu⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ uh th rh

'''
proof=''' := by
  intro u28 u29 u31 p31 q32 u33
  obtain ⟨_v34,l36,_al33,rows,_data,_nextLower,_future32⟩ :=
    same_u26_one_complementary_three_rows32 CALL u28 u29 u31 p31
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<36) l36
  have h32L : 32<L := Nat.lt_of_lt_of_le (by decide : 32<36) l36
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<36) l36
  have h34L : 34<L := Nat.lt_of_lt_of_le (by decide : 34<36) l36
  rw [q32] at rows
  obtain ⟨_p32,u32,t32,r32,uh33,th33,rh33⟩ := selected_eighteen _ _ _ _ _ _ _ rows
  obtain ⟨_,_,_,_,_,_,_,_,_,ul31,tl31,rl31,_,_,_,_,_,_,nine31⟩ :=
    same_u26_one_complementary_rows31 CALL u28 u29
  obtain ⟨t31,r31,q31,_,_,_,_,_,_,ql31,qh31,b31,bl31,_⟩ := nine31 u31
  have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
  have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
  have ul33 : carry U 33=0 := by rw [row_low U 32,u32,ul32]
  have tl33 : carry (T U L) 33=1 := by rw [row_low (T U L) 32,t32,tl32]
  have rl33 : carry (R U L) 33=0 := by rw [row_low (R U L) 32,r32,rl32]
  have ub34 := row_bit U L (L-34) hU (Nat.sub_le L 34)
  have tb34 := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
  have rb34 := row_bit (R U L) L (L-34) hR (Nat.sub_le L 34)
  have uh34 : carry U (L-34)=1 := by
    have he : 1=(9+carry U (L-34))/10 := by
      simpa only [uh33,u33] using row_high U L 33 hU h33L
    exact nine_high_one _ ub34 he
  have t33 : T U L 33=9 := by
    simpa only [T,u33,ul33,uh34] using row_ng U L 33 hU h33L hcU
  have th34 : carry (T U L) (L-34)=0 := by
    have he : 0=(9+carry (T U L) (L-34))/10 := by
      simpa only [th33,t33] using row_high (T U L) L 33 hT h33L
    exact nine_high_zero _ tb34 he
  have r33 : R U L 33=9 := by
    simpa only [R,t33,tl33,th34] using row_ng (T U L) L 33 hT h33L hcT
  have rh34 : carry (R U L) (L-34)=1 := by
    have he : 1=(9+carry (R U L) (L-34))/10 := by
      simpa only [rh33,r33] using row_high (R U L) L 33 hR h33L
    exact nine_high_one _ rb34 he
  have q33 : Q U L 33=9 := by
    simpa only [Q,r33,rl33,rh34] using row_ng (R U L) L 33 hR h33L hcR
  have ul34 : carry U 34=0 := by rw [row_low U 33,u33,ul33]
  have tl34 : carry (T U L) 34=1 := by rw [row_low (T U L) 33,t33,tl33]
  have rl34 : carry (R U L) 34=0 := by rw [row_low (R U L) 33,r33,rl33]
  have qbit := row_bit (Q U L) L (L-33) hQ (Nat.sub_le L 33)
  have qhe := row_high (Q U L) L 32 hQ h32L
  rw [q32] at qhe
  have qh32one : carry (Q U L) (L-32)=1 := qhe.trans (eighteen_high _ qbit)
  have qhe31 := row_high (Q U L) L 31 hQ h31L
  rw [q31,qh32one] at qhe31
  have qh31one : carry (Q U L) (L-31)=1 := qhe31
  have bone : carry (Q U L) (L-29)=1 := qh31.symm.trans qh31one
  have bz : nextColumns (Q U L) L 31=0 := by
    simpa only [bone,Nat.reduceAdd,Nat.reduceMod] using b31
  have forced := future_nine_eighteen_nine_forces_eighteen (Q U L) L 31
    hQ hB h34L hcQ hcB hcC hsmall q31 q32 q33 ql31 bz bl31
  have uh : (U 34+carry U (L-35))/10=1 := by
    simpa only [uh34] using (row_high U L 34 hU h34L).symm
  have th : (T U L 34+carry (T U L) (L-35))/10=0 := by
    simpa only [th34] using (row_high (T U L) L 34 hT h34L).symm
  have rh : (R U L 34+carry (R U L) (L-35))/10=1 := by
    simpa only [rh34] using (row_high (R U L) L 34 hR h34L).symm
  have et : T U L 34=U 34%10+(U 34+carry U (L-35))%10 := by
    simpa only [T,ul34,Nat.add_zero] using row_ng U L 34 hU h34L hcU
  have er : R U L 34=(T U L 34+1)%10+(T U L 34+carry (T U L) (L-35))%10 := by
    simpa only [R,tl34] using row_ng (T U L) L 34 hT h34L hcT
  have eq : Q U L 34=R U L 34%10+(R U L 34+carry (R U L) (L-35))%10 := by
    simpa only [Q,rl34,Nat.add_zero] using row_ng (R U L) L 34 hR h34L hcR
  exact dual_no_eighteen _ _ _ _ _ _ _ (hU.2.2.1 34 h34L)
    (row_bit U L (L-35) hU (Nat.sub_le L 35))
    (row_bit (T U L) L (L-35) hT (Nat.sub_le L 35))
    (row_bit (R U L) L (L-35) hR (Nat.sub_le L 35)) uh th rh et er eq forced
'''.replace('CALL',call)
s=prefix+header+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n';P.joinpath(m+'.lean').write_text(s)
args=' '.join(x.group(1) for x in re.finditer(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*)\s*:',head))
ah=header.replace('theorem '+name,'theorem audit_'+name,1)
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nset_option autoImplicit false\nset_option Elab.async false\n'+ah+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
r=(parent/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneComplementaryThreeRows32'","module = '"+m+"'");deps={}
for n in ast.parse(r).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
deps[str(parent/'SeventeenOneU26OneComplementaryThreeRows32.olean')]='1e83baccb5c419340fa426f3e1dba2289d938387806d27fd77bdca77de7bf1d2'
deps['/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001/ComplementaryFutureNineEighteenNine.olean']='6e8efd77e0930d54b95f945083cd32d8b78faab6e7dbe6b3df751ee04031b1a5'
r=re.sub(r'^dependency_objects = .*$', 'dependency_objects = '+repr(deps),r,flags=re.M)
r=re.sub(r"^env\['LEAN_PATH'\] = .*$", "env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(sorted({str(Path(x).parent) for x in deps}))+", str(foundation_root), str(runtime/'lean4/lib/lean')])",r,flags=re.M);P.joinpath('verify_three_stages.py').write_text(r)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':ah},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'All SAME history hypotheses retained. Selected U28=12,U29=9,U31=9,P31=16,Q32=18 cannot have U33=9. The actual growing future forces Q34=18, while the dual incoming 010/101 frame excludes it.','whole_branch_exclusion':False,'originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'dependencies':len(deps)}))
