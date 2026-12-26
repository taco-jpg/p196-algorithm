#!/usr/bin/env python3
"""Reproduce the frozen four original-evidence reports from data only."""
import base64,gzip,hashlib,json,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def core(v):return {k:v[k] for k in ['bytes','sha256','git_blob']}
def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('Data-only replay blocks '+event)
def main():
 sys.addaudithook(guard);base=Path(sys.argv[1]);manifest=json.loads((base/'REPLAY_INPUT_PINS.json').read_bytes());checker=(base/'review_original.py').read_bytes();assert pin(checker)==core(manifest['checker']);ns={'__name__':'data_only_original_replay'};exec(compile(checker,'review_original.py','exec'),ns);results=[]
 for case,expected in manifest['cases'].items():
  directory=base/case;encoded=(directory/'INPUTS.json.gz.b64').read_bytes();assert pin(encoded)==core(expected['encoded_input']);raw=gzip.decompress(base64.b64decode(encoded,validate=True));assert pin(raw)==core(expected['decoded_input']);report=ns['review'](raw);body=ns['dumps'](report);assert pin(body)==core(expected['report']);assert body==(directory/'REVIEW.json').read_bytes();(directory/'REPLAY_REPORT.json').write_bytes(body);results.append({'case':case,'report':pin(body),'checks':report['check_count'],'findings':report['finding_count']})
 record={'status':'ALL_FOUR_WHOLE_ORIGINAL_REPORTS_REPRODUCED_EXACTLY','reports':results,'native_processes':0,'provider_original_requests':0};out=(json.dumps(record,ensure_ascii=False,indent=2)+'\n').encode();(base/'REPLAY_RESULT.json').write_bytes(out);print(json.dumps(record,sort_keys=True))
if __name__=='__main__':main()
