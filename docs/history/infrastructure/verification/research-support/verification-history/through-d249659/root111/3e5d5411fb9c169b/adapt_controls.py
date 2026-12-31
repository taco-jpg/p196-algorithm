#!/usr/bin/env python3
from pathlib import Path
import difflib,json
W=Path(__file__).resolve().parent;H=W.parent/'root108-twelve-four-two-native-v1';C=json.loads((W/'controls/config.json').read_bytes())
s=(W/'reference/audit_common.py').read_text();original=s
changes={'BFourFourZeroTwoReturn':'BTwelveFourTwoObstruction','full2.audit.lean':'full1.audit.lean','p196.44.audit-only-continuation.v2':'p196.1242.audit-only-continuation.v2','original44_readonly_common':'original1242_readonly_common',"ORIGINAL=W/'original_context'":"ORIGINAL=Path("+repr(str(H))+")",'49b50afac271c6ba30de9d81e6b5954ad21c3bde':C['source']['git_blob'],'cf9152b00d3dfd2e19f3869d7800fa69e90003ba':C['selected_audit']['git_blob'],'e81fed2feedd2d77c992a093700e86cdf81b3754':C['selected_audit']['git_blob'],'1e40f7586493393b88e5ffe282c095a09200752a':C['original_outcome']['git_blob'],'7f65d6d4b0a0241caba956b1145fd4c9bf622aa1':C['original_manifest']['git_blob'],'48549e3343b29ebcccf74af4ac3b142bb984ef9a':C['object']['git_blob'],'2200024':str(C['object']['bytes']),'2656e14c92ba7691491f163a2ebc73447f0a430af152851365cd51628edd1f84':C['object']['sha256'],'68fc620755b866454ff15622ceec0c0fef9b1e87':C['original_config']['git_blob'],'19aea0b222a5715504f684932e3919a5525d987f':C['original_runner']['git_blob'],'controls/run_four_four.py':'controls/run_twelve_four_two.py',"[0,0,0,1] and all(a['wall_timeout'] is False for a in out['actions'])":"[0,0,0,-9] and [a['wall_timeout'] for a in out['actions']]==[False,False,False,True]","len(eps)==3":"len(eps)==1","==2 and out['definition_signatures']==C['definition_signatures']==C['definition_body_assertions']==1":"==1 and out['definition_signatures']==C['definition_signatures']==C['definition_body_assertions']==0","out['active_provider_count']==127":"out['active_provider_count']==125"}
for a,b in changes.items():assert a in s,a;s=s.replace(a,b)
start=s.index("    original_audit=read(C['original_audit']);repair=");end=s.index("    eps=out['endpoints'];",start)
s=s[:start]+'''    original_audit=read(C['original_audit']);selected=AUDIT.read_bytes()
    need(original_audit==selected==Path(out['audit']['path']).read_bytes(),'complete audit byte-identical; no type repair')
    A=Path(C['ram_audit_root']);ra=Path(C['ram_audit_path'])
    import os,stat
    need(A==Path('/dev/shm/p196-5c8c-root110-1242-audit-v2') and ra==A/'selected_audit.lean','fixed fresh RAM audit location')
    need(A.is_dir() and not A.is_symlink() and A.stat().st_uid==os.getuid() and stat.S_IMODE(A.stat().st_mode)==0o700,'owned real mode0700 RAM audit directory')
    need(list(A.iterdir())==[ra] and ra.is_file() and not ra.is_symlink(),'only exact audit file in private directory');exact(ra.read_bytes(),C['selected_audit'])
    need(any(l.split()[4]=='/dev/shm' and l.split(' - ')[1].split()[0]=='tmpfs' for l in Path('/proc/self/mountinfo').read_text().splitlines()),'actual tmpfs audit location')
    need(C['source_changed'] is False and C['audit_changed'] is False and C['provider_source_object_bytes_changed'] is False,'no source/audit/provider change')
    need(C['historical_boundaries']==old.C['historical_boundaries'],'original qualifications retained')
''' +s[end:]
s=s.replace("==3 and len(re.findall(r'^example\\b',selected.decode(),re.M))==1 and selected.decode().count(':= rfl')==1","==0 and len(re.findall(r'^example\\b',selected.decode(),re.M))==1 and selected.decode().count(':= rfl')==0")
s=s.replace("and action['LEAN_NUM_THREADS']=='1','original gate limits changed')","and action['LEAN_NUM_THREADS']=='1' and action['cpu_affinity']==[7],'original gate limits changed')")
s=s.replace("        if i in (0,2):", "        if i==3:need(log==b'','original failed audit empty log retained; cause undetermined')\n        if i in (0,2):")
start=s.index("    for e in C['repair_files']+C['peer_files']:");end=s.index("    need(C['new_planned_native_actions']",start)
s=s[:start]+"    need((ORIGINAL/'stage/attempts/BTwelveFourTwoObstruction/attempt01/outcome.json').read_bytes()==read(C['original_outcome']),'original failed outcome unchanged')\n"+s[end:]
s=s.replace('full2/predicate accounting differs','full1/no-predicate accounting differs').replace('complete three endpoints differ','complete single endpoint differs')
assert 'repair[' not in s and 'verify_audit_peer' not in s and 'BFourFour' not in s
(W/'controls/audit_common.py').write_text(s)
r=(W/'reference/run_audit_only.py').read_text();oldrunner=r
r=r.replace('BFourFourZeroTwoReturn','BTwelveFourTwoObstruction').replace('p196.44.audit-only-native.v2','p196.1242.audit-only-native.v2').replace('full_theorem_assertions=2','full_theorem_assertions=1').replace('definition_signatures=1','definition_signatures=0').replace('definition_body_assertions=1','definition_body_assertions=0').replace('axiom_endpoint_count=3','axiom_endpoint_count=1').replace("str(O/'selected_audit.lean')],O,env", "C['ram_audit_path']],O,env").replace('NEW_REPAIRED_FULL_TYPE_AUDIT','NEW_RETRIED_UNCHANGED_FULL_TYPE_AUDIT').replace('THREE_ORIGINAL_PASSES_PLUS_ONE_REPAIRED_AUDIT','THREE_ORIGINAL_PASSES_PLUS_ONE_UNCHANGED_FULL_TYPE_AUDIT')
assert r.count("action=u.run('full-type-audit'")==1 and "u.run('strict-build'" not in r
(W/'controls/run_audit_only.py').write_text(r)
(W/'control_adaptation.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),s.splitlines(True),fromfile='44/reference/audit_common.py',tofile='1242/controls/audit_common.py'))+'\n'+''.join(difflib.unified_diff(oldrunner.splitlines(True),r.splitlines(True),fromfile='44/reference/run_audit_only.py',tofile='1242/controls/run_audit_only.py')))
print(json.dumps({'status':'CONTROLS_WRITTEN_NO_NATIVE','audit_common_bytes':len(s.encode()),'runner_bytes':len(r.encode()),'new_actions':1,'reused_successes':3}))
