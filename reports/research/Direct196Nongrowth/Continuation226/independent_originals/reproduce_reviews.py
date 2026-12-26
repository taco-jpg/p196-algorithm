#!/usr/bin/env python3
import argparse,base64,gzip,hashlib,importlib.util,json,platform,sys
from pathlib import Path
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def stable(d):return json.dumps(d,ensure_ascii=False,indent=2)+'\n'
INPUTS={'odd78': {'raw': {'bytes': 3740366, 'sha256': '0e8b7373f3b230f2e566ce84070d21c04f0fed9434199e75e72f4a86a829676f', 'git_blob': 'b4fce6ac82274632d3523687889f3bda982d1972'}, 'transport': {'bytes': 726281, 'sha256': '5f89896ea9e6d3de6056c5269483b769b1cbae74ea041b1dc7b175351d55c0f9', 'git_blob': '3e9c58e8104c438e6b68a9c635c33a06030f6506'}, 'file': 'INPUTS_odd78.json.gzip.base64.txt'}, 'seven4': {'raw': {'bytes': 4029507, 'sha256': '6f03a8c5b2594e902976075674a9194d0905ae3c1140f01505bd187d34c56003', 'git_blob': '842b35344cd4b445be67ddb68229980be6876884'}, 'transport': {'bytes': 772469, 'sha256': 'fb6b883ed3db8e4be79c8180cde6ffcb15e0b67b976ce2205300805c3e1e0fa4', 'git_blob': 'db01f466fe90b63b11310098d5f578e4af6a66ce'}, 'file': 'INPUTS_seven4.json.gzip.base64.txt'}}
REPORTS={'odd78': {'bytes': 66831, 'sha256': '24dd6bb4f396524a6d3e65209f39380eafd51e11c9c328230bbbc1d2eaa127e8', 'git_blob': '551ea6974fac766bd4decbb2b2ecc23ba6ff03f5'}, 'seven4': {'bytes': 91097, 'sha256': '02535d904020a5f67a036b3aff984cd1055836b0211a88014a9356fdd5fca723', 'git_blob': 'e92119c9239a38b1b4ccf7bf0d3d339e1bf54a35'}}
CHECKER={'bytes': 15688, 'sha256': 'b348a05e4b4a1bd0d05b30da0c0b37a9f76d86ae2a75a6d194e61099d663c65a', 'git_blob': '7e0d6839c49bd9a71319198f54b1c694a834dcdd'}
CORE={'bytes': 35227, 'sha256': '79325b68803ba540f73d2e9847e85c259ba2b73878489ec7febd707c9cfdcc2b', 'git_blob': '1a08193d613024cea0b6a82d972a3980cfcd0e31'}
ap=argparse.ArgumentParser();ap.add_argument('--directory',required=True);a=ap.parse_args();p=Path(a.directory);sys.path.insert(0,str(p))
assert pin((p/'review_original.py').read_bytes())==CHECKER
assert pin((p/'evidence_core.py').read_bytes())==CORE
sp=importlib.util.spec_from_file_location('review_original',p/'review_original.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);results={}
for lane,d in INPUTS.items():
 enc=(p/d['file']).read_bytes();assert pin(enc)==d['transport'];raw=gzip.decompress(base64.b64decode(enc));assert pin(raw)==d['raw'];r=m.review(raw);out=m.dumps(r);assert pin(out)==REPORTS[lane]
 if (p/('REVIEW_'+lane+'.json')).exists():assert out==(p/('REVIEW_'+lane+'.json')).read_bytes()
 (p/('REPLAY_'+lane+'.json')).write_bytes(out);results[lane]=dict(report=pin(out),inputs=pin(raw),checks=r['check_count'],findings=r['finding_count'])
result=dict(schema='p196-two-original-exact-reproduction-v1',status='BYTE_EXACT_PASS',python=platform.python_version(),checker=CHECKER,evidence_core=CORE,results=results,qualification='Frozen text inputs and collector-recorded whole binary reads; no new binary read or native invocation.',native=0,provider_original=0,refs=0)
(p/'REPLAY_RESULT.json').write_text(stable(result));print(stable(result))
