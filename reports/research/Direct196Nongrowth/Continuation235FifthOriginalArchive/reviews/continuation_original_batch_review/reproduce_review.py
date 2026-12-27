#!/usr/bin/env python3
"""Reproduce all four whole reports from frozen text inputs, without native execution."""
import argparse,base64,gzip,hashlib,importlib.util,json,platform,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(v):return (json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode()
def main():
 p=argparse.ArgumentParser();p.add_argument('--directory',type=Path,required=True);a=p.parse_args();d=a.directory;manifest=json.loads((d/'PINS.json').read_bytes())
 for name,want in manifest['files'].items():assert pin((d/name).read_bytes())==want,name
 sys.path.insert(0,str(d));spec=importlib.util.spec_from_file_location('frozen_original_review',d/'review_originals.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 encoded=(d/'INPUTS.json.gzip.base64.txt').read_bytes();assert pin(encoded)==m.COMPRESSED_PIN;raw=gzip.decompress(base64.b64decode(encoded));assert pin(raw)==m.RAW_PIN;x=json.loads(raw);sys.addaudithook(m.guard)
 outputs={}
 for key in m.CFG:
  report=m.review_lane(x,raw,key);b=dump(report);name='reports/'+key.upper()+'_REVIEW.json';assert b==(d/name).read_bytes(),name;outputs[name]={'pin':pin(b),'check_count':report['check_count'],'finding_count':report['finding_count'],'whole_report_byte_exact':True}
 result={'schema':'p196-four-original-review-actual-reproduction-v1','status':'PASS_ALL_FOUR_WHOLE_REPORTS_BYTE_EXACT','python':platform.python_version(),'input':pin(raw),'compressed_input':pin(encoded),'reports':outputs,'source_reproof':False,'native':0,'provider_original':0,'refs':0,'actual_new_binary_reads':0,'qualification':'Report replay reuses collector-recorded whole binary reads; no original proof or object replay is executed.'}
 (d/'REPRODUCTION_RESULT.json').write_bytes(dump(result));print(json.dumps(result))
if __name__=='__main__':main()
