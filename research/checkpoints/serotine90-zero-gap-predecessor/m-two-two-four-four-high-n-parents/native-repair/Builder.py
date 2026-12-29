import pathlib,json,hashlib,re
R=pathlib.Path('/workspace/scratch/p196-root370-M2244-high-native-v113'); A=R/'attempt2-affine-context'; A.mkdir(exist_ok=False)
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
s=(R/'sources/P196/Direct196Nongrowth/MTwoTwoFourFourHighParents.lean').read_text()
helpers="""private theorem affine_two_after_eleven (x c b : Nat)
    (h : 2 + 10 * (c + 1) = x + 11 + 1 + b) :
    10 * c = x + b := by omega

private theorem affine_four_after_four (x c b : Nat)
    (h : 4 + 10 * (c + 0) = x + 4 + 0 + b) :
    10 * c = x + b := by omega

private theorem affine_four_after_thirteen (x c b : Nat)
    (h : 4 + 10 * (c + 1) = x + 13 + 1 + b) :
    10 * c = x + b := by omega

private theorem affine_nine_tail (u x c : Nat)
    (h : u + 10 * (c + 1) = x + 9 + 1 + 1) :
    u + 10 * (c + 1) = x + 11 := by omega

"""
marker='private theorem growing_third_profile'
assert s.count(marker)==1
t=s.replace(marker,helpers+marker)
old1="  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 := by omega"
new1="  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 :=\n    affine_two_after_eleven (q 1) (carry q 2) (backCarry q N 1) hEq1"
old2="    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 := by omega"
new2="    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 :=\n      affine_four_after_four (q 3) (carry q 4) (backCarry q N 3) hEq3"
new3="    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 :=\n      affine_four_after_thirteen (q 3) (carry q 4) (backCarry q N 3) hEq3"
old4="        q 4 + 11 := by omega"
new4="        q 4 + 11 :=\n      affine_nine_tail (nextColumns q N 4) (q 4) (carry q 5) hEq4"
assert t.count(old1)==1 and t.count(old2)==2 and t.count(old4)==1
t=t.replace(old1,new1).replace(old2,new2,1).replace(old2,new3,1).replace(old4,new4)
reverse=t.replace(helpers,'').replace(new1,old1).replace(new2,old2).replace(new3,old2).replace(new4,old4)
assert reverse==s
def heads(v):
 return {m.group(1):v[m.start():v.index(':= by',m.start())] for m in re.finditer(r'^theorem (\w+)',v,re.M)}
assert heads(s)==heads(t) and len(heads(t))==2
old=json.loads((R/'FROZEN_CONSTRUCTION_INPUT.json').read_text())
old['source']=t;old['source_git_blob']=pin(t)['git_blob'];old['claim']=json.loads(__import__('sys').argv[1])
old['peer']='Exact four private affine-context repairs after first-native errors; public heads and full5/12 audit byte-identical. Independent433 requested; source-only before this attempt.'
old['prior_failure']={'result':'7c1f1950c3b97825f6efa652f1279a58c52d3718','stdout':'5c38e56989b312c3972d8b247087f70fff4c0528','active_seconds':110.86914077799884,'cleanup_seconds':0,'native_calls':1}
old['family_bound']=300;old['remaining_active_seconds']=300-110.86914077799884
(A/'FROZEN_CONSTRUCTION_INPUT.json').write_text(json.dumps(old,indent=2)+'\n')
(A/'REPAIR_CHECK.json').write_text(json.dumps({'schema':'root370-M-high-four-affine-repair-v1','original':pin(s),'selected':pin(t),'audit':pin(old['audit']),'exact_inverse':True,'public_heads_identical':True,'public_count':2,'audit_identical':True,'private_insertions':4,'private_site_replacements':4,'old_native_result':old['prior_failure'],'remaining_active_seconds':old['remaining_active_seconds'],'new_native_calls':0},indent=2)+'\n')
(A/'SELECTED_SOURCE.lean').write_text(t)
prep=(R/'PREPARE_NATIVE.py').read_text()
prep=prep.replace("'prior_native_calls':0","'prior_native_calls':1").replace("'cumulative_active_seconds':300","'cumulative_active_seconds':189.13085922200116")
prep=prep.replace('First exact M2244-high raw5/canonical12 native; minimal accepted Prefix/Foundation closure, no provider replay or source/audit edits.','Second M2244-high native after four private affine-context repairs; public types and audit unchanged. Original110.86914077799884s retained, remaining189.13085922200116s under original300s cap. No provider replay.')
(A/'PREPARE_NATIVE.py').write_text(prep)
print(json.dumps({'root':str(A),'source':pin(t),'input':pin((A/'FROZEN_CONSTRUCTION_INPUT.json').read_bytes()),'repair':pin((A/'REPAIR_CHECK.json').read_bytes()),'remaining':old['remaining_active_seconds']}))
