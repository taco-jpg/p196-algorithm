#!/usr/bin/env python3
"""Reconstruct and replay the two pure independent reviewers. No native work."""
import argparse, hashlib, importlib.util, json, pathlib
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def require(b,m):
 if not b:raise ValueError(m)
def main(input_dir,output_dir):
 root=pathlib.Path(input_dir);out=pathlib.Path(output_dir);out.mkdir(parents=True,exist_ok=True)
 src=root/'SOURCE_INPUTS.json';raw=src.read_bytes();require(pin(raw)['sha256']=='f668c1d8542034bc627bf6da8e7028ab2be70c4b3f4f78704658beb54351824d','Source input pin')
 source_dir=out/'source-inputs';source_dir.mkdir(exist_ok=True)
 for n,d in json.loads(raw)['files'].items():
  b=d['content'].encode();require(pin(b)=={k:d[k] for k in ['bytes','sha256','git_blob']},'Source member pin')
  require(pathlib.PurePosixPath(n).name==n,'Source member path');(source_dir/n).write_bytes(b)
 manifest=json.loads((root/'ORIGINAL_INPUT_MANIFEST.json').read_bytes());pieces=[]
 for part in manifest['parts']:
  b=(root/'original_input_parts'/part['file']).read_bytes();require(pin(b)=={k:part[k] for k in ['bytes','sha256','git_blob']},'Original part pin');pieces.append(b)
 original=b''.join(pieces);require(pin(original)=={k:manifest['whole'][k] for k in ['bytes','sha256','git_blob']},'Joined original pin')
 original_path=out/'ORIGINAL_INPUTS.json';original_path.write_bytes(original)
 specs=[('review_nine_corridor.py','2c5f64bb08c35a3f7d597626df57e9dddb30ca85cbe63525018923f62981495e',source_dir,'SOURCE_REVIEW.json','ef12c26e7faa3a92780ca666cfab0862d960b85f371e1106a9ce8d015afb1a2f'),
 ('review_nine_original.py','8e204ffa35f0f9b5dbb4d182a6287a0ec2bc0eb40c777f2c87c7fd1dd24052a7',original_path,'ORIGINAL_REVIEW.json','03f93595c612767ad25fb7c45ccbdf85a8f6be5702e2ef004097f12ad6e8cecb')]
 results={}
 for i,(file,sha,argument,name,expected) in enumerate(specs):
  p=root/file;require(pin(p.read_bytes())['sha256']==sha,'Pure checker pin')
  spec=importlib.util.spec_from_file_location('independent_nine_replay_'+str(i),p);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
  dest=out/name;module.main(str(argument),str(dest));b=dest.read_bytes();require(pin(b)['sha256']==expected,'Whole report reproducibility');require(b==(root/name).read_bytes(),'Whole original report bytes')
  results[name]=pin(b)
 record=dict(schema='p196-nine-corridor-whole-independent-review-reproduction-v1',status='PASS_WHOLE_BOTH_REPORTS_EXACT',reports=results,native=0,provider_original_acquisitions=0,new_binary_reads=0,qualification='Only pinned pure review code and retained text/hash observations were replayed. The original collector measurements are not repeated.')
 b=(json.dumps(record,ensure_ascii=False,indent=2)+'\n').encode();(out/'REPRODUCTION_RESULT.json').write_bytes(b);print(json.dumps(record))
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input-dir',required=True);p.add_argument('--output-dir',required=True);a=p.parse_args();main(a.input_dir,a.output_dir)
