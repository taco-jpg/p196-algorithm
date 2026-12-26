#!/usr/bin/env python3
"""Reproduce independent original-evidence review without accessing binaries."""
import argparse,base64,gzip,hashlib,importlib.util,json,sys
from pathlib import Path
sys.dont_write_bytecode=True
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def audit(event,args):
 if event in {'subprocess.Popen','os.system','os.exec','os.posix_spawn','socket.connect'}:raise RuntimeError('DATA-only replay forbids '+event)
sys.addaudithook(audit)
ap=argparse.ArgumentParser();ap.add_argument('directory',type=Path);a=ap.parse_args();b=a.directory;m=json.loads((b/'REPRODUCTION.json').read_bytes())
for name,d in m['files'].items():assert pin((b/name).read_bytes())==d['pin'],name
raw=gzip.decompress(base64.b64decode((b/'ORIGINAL_INPUTS.json.gz.b64').read_bytes(),validate=True));assert pin(raw)==m['raw_inputs']['pin']
spec=importlib.util.spec_from_file_location('eight_odd_original_checker',b/'review_originals.py');c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c);r=c.review(raw);out=c.dumps(r);assert pin(out)==m['expected_report']['pin'];assert out==(b/'REVIEW.json').read_bytes();(b/'REVIEW_REPLAY.json').write_bytes(out)
result={'status':'ENTIRE_REPORT_BYTE_EXACT','report':pin(out),'checks':r['check_count'],'findings':r['finding_count'],'native_processes':0,'provider_original_acquisitions':0,'ref_actions':0};(b/'REPLAY_RESULT.json').write_bytes((json.dumps(result,indent=2)+'\n').encode());print(json.dumps(result))
