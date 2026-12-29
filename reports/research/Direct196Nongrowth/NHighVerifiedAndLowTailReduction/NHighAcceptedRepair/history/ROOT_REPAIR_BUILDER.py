import pathlib,json,hashlib
root=pathlib.Path('/workspace/scratch/p196-root370-N1122-balance-repair-v117')
root.mkdir(exist_ok=True)
old=pathlib.Path('/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115/sources/P196/Direct196Nongrowth/NOneOneTwoTwoHighParents.lean')
b=old.read_bytes()
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
assert pin(b)['git_blob']=='a84482c676a766243dc33c533b774f435ab010f4'
s=b.decode()
needle="  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 := by omega"
repl="""  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 := by
    have hNumeralBalance :
        1 + 10 * (carry q 2 + 1) = q 1 + 10 + 1 + backCarry q N 1 := hEq1
    omega"""
assert s.count(needle)==1;s=s.replace(needle,repl)
needle2="    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 := by omega"
repls2=["""    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 := by
      have hNumeralBalance :
          2 + 10 * (carry q 4 + 0) = q 3 + 2 + 0 + backCarry q N 3 := hEq3
      omega""","""    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 := by
      have hNumeralBalance :
          2 + 10 * (carry q 4 + 1) = q 3 + 11 + 1 + backCarry q N 3 := hEq3
      omega"""]
assert s.count(needle2)==2
for r in repls2:s=s.replace(needle2,r,1)
aud=pathlib.Path('/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115/audit/ImportedAudit.lean').read_bytes()
assert pin(aud)['git_blob']=='32b55f11be531660043f285fde9f2f8385cfced0'
changes=[{'old':needle,'new':repl},*({'old':needle2,'new':r} for r in repls2)]
restored=s
for c in reversed(changes):
 assert restored.count(c['new'])==1;restored=restored.replace(c['new'],c['old'],1)
assert restored.encode()==b
files=[]
def save(n,x):
 p=root/n;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(x)
 assert p.read_bytes()==x
 files.append({'name':n,'path':str(p),**pin(x),'text':x.decode()})
save('NOneOneTwoTwoHighParents.lean',s.encode());save('ImportedAudit.lean',aud)
record={'schema':'root370-N1122-three-private-balance-repair-v1','status':'SOURCE_ONLY_UNCOMPILED','original_source':pin(b),'candidate_source':pin(s.encode()),'audit':pin(aud),'original_failure_result':'7f225e606c033af519687a1c4b37b622afad10cb','original_stdout':'d21613fe91312346c269dc319654f04e1ff2ddfd','failed_locations':[189,240,247],'changes':changes,'exact_inverse_to_original':True,'public_statements_changed':False,'public_endpoints_changed':False,'audit_changed':False,'diagnosis':'Candidate normalization of syntactically unreduced numeral carry indices in the three local omega cancellation goals. Explicitly typed scalar balances identify the same carry atoms. Successful compilation remains required.','native_executions':0,'preserved_new_attempt_active_seconds':'9.533385599','preserved_new_attempt_cleanup_seconds':'0.000594679','old51795_actual_active_seconds':None,'old51795_actual_cleanup_seconds':None,'old51795_actual_upper_bound_seconds':None,'cost_model':'UNKNOWN_OLD_PLUS_MEASURED_NEW','P196':'UNDECIDED'}
save('REPAIR_RECORD.json',(json.dumps(record,indent=2)+'\n').encode());print(json.dumps(files))
