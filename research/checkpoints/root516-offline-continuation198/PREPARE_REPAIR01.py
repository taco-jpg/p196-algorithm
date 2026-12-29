from pathlib import Path
import ast,difflib,hashlib,json
r=Path('/workspace/scratch/root516-library-transport198');p=r/'packet';f=r/'prelaunch_failure01';t=Path('/workspace/scratch/cap-three-unrun-after-reflected195')
out=Path('/workspace/scratch/cap-three-library-repair-installer198-01');out.mkdir(exist_ok=True)
oldpath=Path('/workspace/scratch/cap-three-library-installer198/INSTALL_CURRENT_GRANT.py');baseline=oldpath.read_text();code=baseline;groups=[]
def pinbytes(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(p):return pinbytes(Path(p).read_bytes())
def change(old,new,n=1,label=''):
 global code
 assert code.count(old)==n,(label,code.count(old),n)
 code=code.replace(old,new);groups.append({'label':label,'before':old,'after':new,'occurrences':n})
needed=['GRANT_MANIFEST.json','GRANT_PUBLICATION.json','GRANT_READBACK.json','GRANT_ARCHIVE.json','PRELAUNCH_PUBLICATION.json','INSTALLATION_RECEIPT.json','LAUNCH_INTENT.json','LAUNCH_RECEIPT.json','NATIVE_TERMINAL.json','NATIVE_STDOUT.log','NATIVE_STDERR.log']
fpins={n:pin(f/n) for n in needed}
assert json.loads((f/'NATIVE_TERMINAL.json').read_text())['exit_code']==1
assert (f/'NATIVE_STDOUT.log').read_bytes()==b''
stderr=(f/'NATIVE_STDERR.log').read_text()
assert "line 265, in <module>" in stderr and "assert ledger['status']=='ROOT_THREE_UNRUN_AFTER_REFLECTED_LEDGER_BOUND'" in stderr and stderr.endswith('AssertionError\n')
oldmanifest=json.loads((f/'GRANT_MANIFEST.json').read_text());newmanifest=json.loads((r/'GRANT_MANIFEST.json').read_text())
assert len(oldmanifest['files'])==len(newmanifest['files'])==425
assert set(oldmanifest['files'])==set(newmanifest['files'])
changed=[n for n in oldmanifest['files'] if oldmanifest['files'][n]!=newmanifest['files'][n]]
allowed={'PRELAUNCH_AUTHORITY.json','CURRENT_TASK_SNAPSHOT.json','LATE_COLUMN_LEDGER.json','ROOT_CURRENT_CONTROL_REVIEW.json','ROOT_GRANT_DATA.json'}
assert set(changed)<=allowed and 'LATE_COLUMN_LEDGER.json' in changed
start=code.index("assert pin(target/'LOCAL_COMPLETE.json')")
end=code.index("inputs=json.loads((p/'INPUT_BINDINGS.json').read_text())",start)
oldguard=code[start:end]
newguard=r'''
failure_root=r/'prelaunch_failure01'
failure_pins=FAILURE_PINS
for name,expected in failure_pins.items():
 assert pin(failure_root/name)==expected,name
old_manifest=json.loads((failure_root/'GRANT_MANIFEST.json').read_text())
assert len(old_manifest['files'])==425
assert json.loads((failure_root/'INSTALLATION_RECEIPT.json').read_text())['whole_grant_files_installed']==425
assert json.loads((failure_root/'NATIVE_TERMINAL.json').read_text())['exit_code']==1
assert (failure_root/'NATIVE_STDOUT.log').read_bytes()==b''
assert (failure_root/'NATIVE_STDERR.log').read_text()==EXACT_TRACEBACK
# The first installed grant is the actual repair preimage; original238 checks do not apply here.
for name,expected in old_manifest['files'].items():
 part=pathlib.PurePosixPath(name)
 assert not part.is_absolute() and '..' not in part.parts and '\\' not in name
 assert not (target/name).is_symlink() and pin(target/name)==expected,name
assert pin(target/'PRELAUNCH_PUBLICATION.json')==failure_pins['PRELAUNCH_PUBLICATION.json']
assert pin(target/'LIBRARY_PRELAUNCH_READBACK.json')==failure_pins['GRANT_READBACK.json']
old_ledger=json.loads((target/'LATE_COLUMN_LEDGER.json').read_text())
assert old_ledger['status']=='ROOT_THREE_TARGET_SERIAL_LOWER_BOUND_LEDGER_BOUND'
new_ledger=json.loads((p/'LATE_COLUMN_LEDGER.json').read_text())
assert new_ledger['status']=='ROOT_THREE_UNRUN_AFTER_REFLECTED_LEDGER_BOUND' and new_ledger['root_serialization_review_complete'] is True
assert not (target/'ACTIVATION_CONSUMED.json').exists() and not (target/'LEAN_VERIFICATION.json').exists()
'''.replace('FAILURE_PINS',repr(fpins)).replace('EXACT_TRACEBACK',repr(stderr))
change(oldguard,newguard,label='Installed425 first-grant, exact failed trace and no activation/report replace obsolete original238 guard')
anchor="assert len(manifest['files'])==425\n"
extra=r'''
assert set(manifest['files'])==set(old_manifest['files'])
changed_grant_files={name for name in manifest['files'] if manifest['files'][name]!=old_manifest['files'][name]}
assert changed_grant_files<={'PRELAUNCH_AUTHORITY.json','CURRENT_TASK_SNAPSHOT.json','LATE_COLUMN_LEDGER.json','ROOT_CURRENT_CONTROL_REVIEW.json','ROOT_GRANT_DATA.json'}
assert 'LATE_COLUMN_LEDGER.json' in changed_grant_files
'''
change(anchor,anchor+extra,label='Only actual grant metadata changes; source/runner/input payload unchanged')
change("assert not (r/'INSTALLATION_RECEIPT.json').exists()","if (r/'INSTALLATION_RECEIPT.json').exists():assert pin(r/'INSTALLATION_RECEIPT.json')==failure_pins['INSTALLATION_RECEIPT.json']\nassert not (r/'INSTALLATION_REPAIR01_RECEIPT.json').exists()",label='Preserved first receipt and fresh repair receipt')
change("installation_history","installation_history_repair01",5,'Separate all current-preimage history paths')
oldblock="for name in ['LOCAL_COMPLETE.json','LOCAL_READBACK.json']:\n saved=r/'installation_history_repair01'/('ORIGINAL_'+name);assert not saved.exists();saved.write_bytes((target/name).read_bytes())\n"
newblock="for name in ['PRELAUNCH_PUBLICATION.json','LIBRARY_PRELAUNCH_READBACK.json']:\n saved=r/'installation_history_repair01'/name;assert not saved.exists();saved.write_bytes((target/name).read_bytes())\n"
change(oldblock,newblock,label='Retain first-install external pointer/readback before replacement')
change("'original_body_count':238,'original_full_packet':pin(target/'FULL_PACKET.json')","'previous_installed_grant_files':425,'previous_grant_manifest':failure_pins['GRANT_MANIFEST.json']",label='Preimage plan binds actual installed grant')
change('INSTALLATION_PREIMAGE_PLAN.json','INSTALLATION_REPAIR01_PREIMAGE_PLAN.json',2,'Distinct repair preimage plan')
change('.root198-installing','.root198-repair01-installing',2,'Distinct repair temporary paths')
change("'original_body_count':238,'preimage_plan':","'previous_installed_grant_files':425,'failed_preflight_traceback':failure_pins['NATIVE_STDERR.log'],'preimage_plan':",label='Current receipt retains failed traceback')
last="(r/'INSTALLATION_RECEIPT.json').write_text(json.dumps(result,indent=2)+'\\n');print(json.dumps(result))"
newlast="(r/'INSTALLATION_RECEIPT.json').write_text(json.dumps(result,indent=2)+'\\n');(r/'INSTALLATION_REPAIR01_RECEIPT.json').write_text(json.dumps(result,indent=2)+'\\n');print(json.dumps(result))"
change(last,newlast,label='Record repaired installation separately and at current Root receipt path')
assert 'ROOT_ADOPTION_REQUIREMENTS' not in code
assert "pin(target/'LOCAL_COMPLETE.json')" not in code and "pin(target/'LOCAL_READBACK.json')" not in code
assert "old_readback['files']" not in code
assert "assert len(bindings)==34" in code
ast.parse(code)
restored=code
for g in reversed(groups):
 assert restored.count(g['after'])==g['occurrences'],g['label']
 restored=restored.replace(g['after'],g['before'])
assert restored==baseline
assert not (t/'ACTIVATION_CONSUMED.json').exists() and not (t/'LEAN_VERIFICATION.json').exists()
def write(n,b):
 q=out/n;assert not q.exists(),str(q);q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b.encode() if isinstance(b,str) else b)
def js(o):return json.dumps(o,indent=2)+'\n'
write('INSTALL_CORRECTED_GRANT.py',code)
write('reference/FIRST_INSTALLER.py',baseline)
write('reference/FIRST_INSTALLER_DESCRIPTOR.json',(oldpath.parent/'LOCAL_COMPLETE.json').read_bytes())
write('REPAIR_INSTALLER_DELTA.json',js({'baseline':str(oldpath),'baseline_binding':pin(oldpath),'groups':groups,'complete_inverse_exact':True,'helper_invocations':0}))
write('REPAIR_INSTALLER.patch',''.join(difflib.unified_diff(baseline.splitlines(True),code.splitlines(True),fromfile='FIRST_INSTALLER.py',tofile='INSTALL_CORRECTED_GRANT.py')))
write('FAILED_PREFLIGHT_BINDINGS.json',js({'failure_root':str(f),'files':fpins,'stderr_complete':stderr,'first_installed_members':425,'activation_present':False,'report_present':False,'native_launched_by_this_preparation':0}))
write('CURRENT_GRANT_DELTA.json',js({'first_manifest':pin(f/'GRANT_MANIFEST.json'),'corrected_manifest':pin(r/'GRANT_MANIFEST.json'),'changed_files':changed,'all_other_files_exact':True,'resource_parser_sequence_source_runner_changes':0}))
write('PREPARATION_FAILURE01.json',js({'status':'PRESERVED_PREPARATION_ONLY_ASSERTION','tool_chunk':'ac7cac','exit_code':1,'actual_error':"AssertionError: ('Separate current-preimage history', 4, 6)",'candidate_files_written_before_failure':0,'helper_invoked':False,'correction':'Use all five actual installation_history substrings, including the external pointer path.','native':0}))
d={'schema':198,'status':'REPAIR_DATA_INSTALLER_READY_NOT_EXECUTED_ROOT_ONLY','root':str(out),'helper':{'file':'INSTALL_CORRECTED_GRANT.py',**pin(out/'INSTALL_CORRECTED_GRANT.py')},'baseline':str(oldpath),'baseline_binding':pin(oldpath),'failure_custody':str(f),'staging_packet':str(p),'installed_target':str(t),'old_grant_files':425,'new_preparation_files':423,'new_grant_files':425,'publication_AST_fields':34,'delta_groups':len(groups),'complete_inverse_exact':True,'AST_parse':'PASS','old238_guard_removed':True,'original_installer_unchanged':True,'preimage_history':str(r/'installation_history_repair01'),'helper_invocations':0,'target_mutations':0,'native':0,'old_suites':0,'Root_DATA_command':['python3',str(out/'INSTALL_CORRECTED_GRANT.py')]}
write('LOCAL_COMPLETE.json',js(d));files={str(q.relative_to(out)):pin(q) for q in sorted(out.rglob('*')) if q.is_file()};write('LOCAL_READBACK.json',js({'status':'PASS_EXACT_REPAIR_INSTALLER_FILES','files':files,'helper_invocations':0,'operational_changes':0,'native':0}));print(json.dumps(d))
