#!/usr/bin/env python3
"""Reproduce only the named DATA checkers using current immutable packet text."""
import base64,gzip,hashlib,importlib.util,json,pathlib,subprocess,sys,tempfile
here=pathlib.Path(__file__).resolve().parent
packet=pathlib.Path(sys.argv[1]).resolve(strict=True)
destination=pathlib.Path(sys.argv[2]).absolute()
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def j(p):return json.loads(p.read_bytes())
recipe=j(here/'INDEPENDENT_INPUT_RECIPE.json');bound={r['path']:r for r in j(here/'WHOLE_CURRENT_TEXT_BINDINGS.json')['files']}
files={}
for name in recipe['whole_text_paths']:
 if name.startswith('/') or any(x in ('','.','..') or x.upper()=='TRANSFER_PRIVATE.JSON' for x in name.split('/')):raise ValueError('Unsafe DATA input')
 p=packet/name
 if not p.is_file() or p.is_symlink():raise ValueError('Nonregular DATA input '+name)
 b=p.read_bytes()
 if fp(b)!={k:bound[name][k] for k in ('bytes','sha256','git_blob_sha1','mode')}:raise ValueError('Changed complete DATA input '+name)
 files[name]=b.decode('utf8')
enc=j(here/'GIT_INPUT_ENCODING.json');raw=gzip.decompress(base64.b64decode((here/enc['file']).read_bytes(),validate=False))
if fp(raw)!=enc['raw']:raise ValueError('Changed complete saved Git DATA')
git=json.loads(raw)
with tempfile.TemporaryDirectory(prefix='cap_departure54_data_') as tmp:
 result=pathlib.Path(tmp)/'AUTHOR_DATA.json'
 proc=subprocess.run(['node',str(packet/'AUTHOR_REPRODUCE_DATA.cjs'),str(packet),str(result)],check=False)
 if proc.returncode:raise ValueError('Author DATA reproduction failed')
 a=result.read_bytes();expected=(packet/'AUTHOR_DATA_CHECKS.json').read_bytes();obj=json.loads(a)
 author={**fp(a),'check_count':obj['check_count'],'failed':obj['failed'],'exact_saved_report':a==expected}
 if author!=j(here/'AUTHOR_REPRODUCTION.json'):raise ValueError('Author full report or reproduction changed')
 spec=importlib.util.spec_from_file_location('current_independent_data',here/'INDEPENDENT_DATA_CHECKER.py');module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
 report=module.verify({'files':files,'git':git,'author_reproduction':author})
 b=(json.dumps(report,indent=2,ensure_ascii=False)+'\n').encode();destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(b)
 expected=j(here/'DATA_REPORT_ENCODING.json')
 if fp(b)!=expected['raw'] or report['failed']:raise ValueError('Independent complete report changed or failed')
 print(json.dumps({'independent_checks':report['check_count'],'author_checks':author['check_count'],'exact_complete_independent_report':True,'failed':0,'report':fp(b)}))
