from pathlib import Path
import hashlib, json, shutil

ROOT=Path('/workspace/scratch/494839441414/semantic_terminal79_preparation')
HISTORY=ROOT/'history/pre_syntax_fix'
HISTORY.mkdir(parents=True, exist_ok=False)
def pin(data):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
files=['phase65_to79.js','BOUNDARY.json','prepare_static.py',
       'driver/run_terminal79_once.cjs','driver/monitor_once.py','driver/DRIVER_BINDINGS.json',
       'driver/WHOLE_CONTROL_INVERSE.json','driver/AUTHOR_CONTROLS.json',
       'driver/SYNTAX_phase65_to79.js.stdout.txt','driver/SYNTAX_phase65_to79.js.stderr.txt']
retained=[]
for name in files:
    src=ROOT/name; dst=HISTORY/name; dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dst)
    retained.append({'path':name,**pin(dst.read_bytes())})
old=(ROOT/'phase65_to79.js').read_text()
before='function decideTerminal65FourPrefixesThrough79(leftRows, limits = {}) {\n  "use strict";\n'
after='"use strict";\nfunction decideTerminal65FourPrefixesThrough79(leftRows, limits = {}) {\n'
assert old.count(before)==1
new=old.replace(before,after,1)
assert new.count(after)==1 and new.replace(after,before,1)==old
(ROOT/'phase65_to79.js').write_text(new)
failure={'schema':'p196-terminal79-original-syntax-failure-v1',
 'status':'SOURCE_NOT_EVALUATED_SYNTAX_REJECTED',
 'command':['/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin/node','--check',str(ROOT/'phase65_to79.js')],
 'checked_source':pin(old.encode()),'exit_code':1,
 'diagnostic':{'path':'history/pre_syntax_fix/driver/SYNTAX_phase65_to79.js.stderr.txt',
               **pin((HISTORY/'driver/SYNTAX_phase65_to79.js.stderr.txt').read_bytes())},
 'stdout':{'path':'history/pre_syntax_fix/driver/SYNTAX_phase65_to79.js.stdout.txt',
           **pin((HISTORY/'driver/SYNTAX_phase65_to79.js.stdout.txt').read_bytes())},
 'elapsed_seconds':None,'qualification':'The first preparation script exited immediately after preserving the exact diagnostic; it did not serialize its internal elapsed timer. No elapsed value is reconstructed.',
 'mathematical_invocations':0,'worker_invocations':0,'monitor_invocations':0,'Lean_invocations':0}
(HISTORY/'ORIGINAL_SYNTAX_FAILURE.json').write_text(json.dumps(failure,indent=2)+'\n')
correction={'schema':'p196-terminal79-strict-directive-correction-v1',
 'status':'WHOLE_TEXT_INVERSE_VERIFIED_QUERY_NOT_INVOKED',
 'prior_source':pin(old.encode()),'current_source':pin(new.encode()),
 'operations':[{'before':before,'after':after,'occurrences':1}],
 'whole_inverse_exact':True,'mathematical_body_after_opening_exact':old[len(before):]==new[len(after):],
 'default_parameter_and_function_name_unchanged':True,
 'reason':"JavaScript disallows an internal 'use strict' directive with a non-simple default-parameter list. The identical directive is now top-level and strictness is inherited by the same function.",
 'original_failure':{'path':'history/pre_syntax_fix/ORIGINAL_SYNTAX_FAILURE.json',**pin((HISTORY/'ORIGINAL_SYNTAX_FAILURE.json').read_bytes())},
 'retained_original_files':retained,'dependent_controls':'Only source/boundary/worker/binding/monitor hash literals will be rebound by the preserved control generator.',
 'query_invocations':0,'Lean_invocations':0}
(ROOT/'SYNTAX_CORRECTION.json').write_text(json.dumps(correction,indent=2)+'\n')
print(json.dumps({'source':pin(new.encode()),'correction':pin((ROOT/'SYNTAX_CORRECTION.json').read_bytes()),'original_failure':pin((HISTORY/'ORIGINAL_SYNTAX_FAILURE.json').read_bytes())}))
