from pathlib import Path
import json,hashlib,shutil,zipfile
r=Path('/workspace/scratch/root516-library-transport198');p=r/'packet';h=r/'prelaunch_failure01';assert not h.exists();h.mkdir()
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
target=Path('/workspace/scratch/cap-three-unrun-after-reflected195')
assert not (target/'ACTIVATION_CONSUMED.json').exists() and not (target/'LEAN_VERIFICATION.json').exists()
error=(r/'NATIVE_STDERR.log').read_text()
assert "assert ledger['status']=='ROOT_THREE_UNRUN_AFTER_REFLECTED_LEDGER_BOUND'" in error and error.endswith('AssertionError\n')
assert (r/'NATIVE_STDOUT.log').read_bytes()==b''
names=['BUILD_GRANT_CODE.json','FRESH_TASK_RENEWAL.json','GRANT_ARCHIVE.json','GRANT_MANIFEST.json','GRANT_LIBRARY_SAVE.json','GRANT_PUBLICATION.json','GRANT_READBACK.json','GRANT_READBACK_CODE.json','INSTALL_GRANT_CODE.json','INSTALLATION_RECEIPT.json','INSTALLATION_PREIMAGE_PLAN.json','PRELAUNCH_PUBLICATION.json','LAUNCH_INTENT.json','LAUNCH_RECEIPT.json','NATIVE_TERMINAL.json','NATIVE_STDOUT.log','NATIVE_STDERR.log']
rows=[]
for n in names:
 f=r/n;assert f.is_file();(h/n).write_bytes(f.read_bytes());assert (h/n).read_bytes()==f.read_bytes();rows.append({'path':n,'binding':pin(f.read_bytes())})
packetnames=['PRELAUNCH_AUTHORITY.json','CURRENT_TASK_SNAPSHOT.json','LATE_COLUMN_LEDGER.json','ROOT_CURRENT_CONTROL_REVIEW.json','ROOT_GRANT_DATA.json','LIBRARY_PRELAUNCH_READBACK.json']
(h/'packet').mkdir()
for n in packetnames:
 f=p/n;assert f.is_file();(h/'packet'/n).write_bytes(f.read_bytes());rows.append({'path':'packet/'+n,'binding':pin(f.read_bytes())})
prep=json.loads((r/'PREPARATION_ARCHIVE.json').read_text())
with zipfile.ZipFile(prep['file']) as z:
 for n in packetnames[:4]:(p/n).write_bytes(z.read(n))
for n in ['ROOT_GRANT_DATA.json','LIBRARY_PRELAUNCH_READBACK.json']:(p/n).unlink()
result={'schema':198,'status':'PRE_NATIVE_CONTROLLER_REJECTION_RETAINED','cause':'Root grant ledger status spelling did not equal unchanged controller literal. No source/runner/Lean failure.','native_stages_started':0,'activation_consumed':False,'report_created':False,'expected_ledger_status':'ROOT_THREE_UNRUN_AFTER_REFLECTED_LEDGER_BOUND','actual_prior_ledger_status':'ROOT_THREE_TARGET_SERIAL_LOWER_BOUND_LEDGER_BOUND','retained_files':rows,'old_grant_archive_retained':json.loads((h/'GRANT_ARCHIVE.json').read_text()),'restored_preparation_controls':packetnames[:4],'P196':'UNDECIDED'}
(h/'FAILURE_CUSTODY.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':result['status'],'retained_files':len(rows),'restored_controls':4,'native_stages_started':0}))
