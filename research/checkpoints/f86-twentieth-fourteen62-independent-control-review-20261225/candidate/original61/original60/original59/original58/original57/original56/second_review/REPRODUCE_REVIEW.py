#!/usr/bin/env python3
"""Reproduce only the current independent source DATA report."""
import base64,gzip,hashlib,importlib.util,json,pathlib,sys
sys.dont_write_bytecode=True
if len(sys.argv)!=3:raise SystemExit('Usage: REPRODUCE_REVIEW.py CANDIDATE_PACKET OUTPUT_JSON')
root=pathlib.Path(__file__).resolve().parent;packet,out=map(pathlib.Path,sys.argv[1:])
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def exact(b,p):return all(fp(b)[k]==p[k] for k in ('bytes','sha256','git_blob_sha1'))
m=json.loads((root/'GIT_INPUT_ENCODING.json').read_bytes());enc=(root/m['file']).read_bytes()
assert exact(enc,m['encoded']) and enc.endswith(b'\n') and enc.count(b'\n')==1
comp=base64.b64decode(enc[:-1],validate=True);assert base64.b64encode(comp)+b'\n'==enc and exact(comp,m['compressed'])
raw=gzip.decompress(comp);assert len(raw)==m['decompression_limit'] and exact(raw,m['raw'])
git=json.loads(raw);files={r['path']:(packet/r['path']).read_bytes().decode('utf8') for r in git['RAW_TREE']['tree'] if r['type']=='blob'}
spec=importlib.util.spec_from_file_location('independent_source_data',root/'INDEPENDENT_DATA_CHECKER.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
r=mod.verify({'files':files,'git':git,'author_reproduced':(root/'AUTHOR_REPRODUCED.json').read_text(),'prior_genuine':(root/'prior_authority/GENUINE_A42_SOURCE_REVIEW.json').read_text()})
b=(json.dumps(r,indent=2,ensure_ascii=False)+'\n').encode();out.write_bytes(b)
same=b==(root/'INDEPENDENT_DATA_CHECKS.json').read_bytes()
print(json.dumps({'status':r['status'],'check_count':r['check_count'],'failed':r['failed'],'entire_report_byte_identical':same}))
sys.exit(bool(r['failed']) or not same)
