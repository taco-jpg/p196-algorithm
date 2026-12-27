#!/usr/bin/env python3
from pathlib import Path
import hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
packet=Path(sys.argv[1]); output=Path(sys.argv[2])
recipe=json.loads((root/'INDEPENDENT_INPUT_RECIPE.json').read_text())
def verify_pin(path,row):
 b=path.read_bytes(); actual={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
 assert all(actual[k]==row[k] for k in actual),(str(path),actual)
for row in recipe['current_packet_files']: verify_pin(packet/row['path'],row)
for row in recipe['support_files']: verify_pin(root/row['path'],row)
spec=importlib.util.spec_from_file_location('independent_data_checker',root/'INDEPENDENT_DATA_CHECKER.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
report=mod.verify(packet,root)
b=(json.dumps(report,indent=2,ensure_ascii=False)+'\n').encode()
output.write_bytes(b)
verify_pin(output,recipe['expected_report'])
assert b==(root/'INDEPENDENT_DATA_CHECKS.json').read_bytes()
assert report['failed']==[]
print(json.dumps({'status':'PASS_EXACT_INDEPENDENT_REPRODUCTION','check_count':report['check_count'],'failed':0,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))
