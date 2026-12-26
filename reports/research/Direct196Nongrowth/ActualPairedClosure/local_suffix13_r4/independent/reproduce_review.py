#!/usr/bin/env python3
"""Reproduce the complete independent report from authenticated text inputs only."""
import argparse,base64,gzip,hashlib,importlib.util,json,sys
from pathlib import Path
sys.dont_write_bytecode=True
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def audit(event,args):
 if event in {'subprocess.Popen','os.system','os.exec','os.posix_spawn','socket.connect'}:raise RuntimeError('DATA-only replay forbids '+event)
sys.addaudithook(audit)
ap=argparse.ArgumentParser();ap.add_argument('--directory',type=Path,required=True);ap.add_argument('--proposal',type=Path,required=True);a=ap.parse_args();b=a.directory
manifest=json.loads((b/'REPRODUCTION.json').read_bytes());raw=a.proposal.read_bytes();assert pin(raw)==manifest['proposal']['pin']
for name,expected in manifest['files'].items():assert pin((b/name).read_bytes())==expected['pin'],name
data=gzip.decompress(base64.b64decode((b/'DATA_INPUTS.json.gz.b64').read_bytes(),validate=True));assert pin(data)==manifest['data_input']['pin']
spec=importlib.util.spec_from_file_location('suffix13_independent_checker',b/'review_controller.py');checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
report=checker.review(raw,data,(b/'SOURCE_OWNER_READBACK.json').read_bytes());result=checker.dumps(report);assert pin(result)==manifest['expected_report']['pin'];assert result==(b/'REVIEW.json').read_bytes()
(b/'REVIEW_REPLAY.json').write_bytes(result)
record={'status':'WHOLE_REPORT_BYTE_EXACT','report':pin(result),'check_count':report['check_count'],'rejection_case_count':report['rejection_case_count'],'finding_count':report['finding_count'],'native_processes':0,'provider_original_acquisitions':0,'ref_actions':0}
(b/'REPLAY_RESULT.json').write_bytes((json.dumps(record,ensure_ascii=False,indent=2)+'\n').encode());print(json.dumps(record))
