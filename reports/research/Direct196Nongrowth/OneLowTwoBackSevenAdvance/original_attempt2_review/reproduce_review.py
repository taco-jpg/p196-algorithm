#!/usr/bin/env python3
import argparse,base64,gzip,hashlib,json,subprocess,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--directory',required=True);a=ap.parse_args();p=Path(a.directory)
 raw=gzip.decompress(base64.b64decode((p/'INPUTS.json.gzip.base64.txt').read_bytes(),validate=True))
 if pin(raw)!={'bytes':3996789,'sha256':'e89ac62fcbaed36844805e003ca9babb83bb613791034fa9b9117ff636d9f123','git_blob':'282c86eeccfe7f64d83338af1e16a43cfefd14fc'}:raise ValueError('Input identity differs')
 if pin((p/'evidence_core.py').read_bytes())['git_blob']!='1a08193d613024cea0b6a82d972a3980cfcd0e31':raise ValueError('Existing core differs')
 (p/'INPUTS.recovered.json').write_bytes(raw)
 result=subprocess.run([sys.executable,str(p/'review_original.py'),'--inputs',str(p/'INPUTS.recovered.json'),'--output',str(p/'REVIEW_REPLAY.json')],capture_output=True,text=True,timeout=45)
 if result.returncode:raise ValueError(result.stdout+result.stderr)
 expected={'bytes':96869,'sha256':'2674e2c9b9730d07b0c19a7b44dd1d22f79629fe20b23aa8ef2ea723848c9061','git_blob':'8a3985edacc994d8926601974b8a2ff913a3dea4'}
 original=(p/'REVIEW.json').read_bytes();replay=(p/'REVIEW_REPLAY.json').read_bytes()
 if pin(replay)!=expected or replay!=original:raise ValueError('Whole original report differs')
 report={'status':'PASS_EXACT_WHOLE_REPORT','input':pin(raw),'report':pin(replay),'python_version':sys.version.split()[0],'native_processes':0,'provider_original_acquisitions':0,'ref_actions':0}
 (p/'REPLAY_RESULT.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
