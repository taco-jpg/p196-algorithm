#!/usr/bin/env python3
"""Reproduce the independent DATA review; never import candidate project code."""
import base64,binascii,gzip,hashlib,importlib.util,json,sys
from pathlib import Path,PurePosixPath
sys.dont_write_bytecode=True

def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def safe(n):
 p=PurePosixPath(n)
 if p.is_absolute() or str(p)!=n or any(x in ('','.','..') for x in n.split('/')) or '\\' in n or 'TRANSFER_PRIVATE.JSON' in n.upper():raise ValueError('unsafe DATA path')
 return p
def read_regular(p):
 if not p.is_file() or p.is_symlink():raise ValueError('regular DATA file required: '+str(p))
 return p.read_bytes()
def check_pin(b,wanted):
 a=fp(b)
 if any(a[k]!=wanted[k] for k in a):raise ValueError('complete DATA identity mismatch')
 if 'crc32' in wanted and '%08x'%(binascii.crc32(b)&0xffffffff)!=wanted['crc32']:raise ValueError('saved object CRC mismatch')

if len(sys.argv)!=4:raise SystemExit('usage: REPRODUCE_REVIEW.py PACKET REVIEW_DIRECTORY OUTPUT_DIRECTORY')
packet,review,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
recipe=json.loads(read_regular(review/'DATA_INPUT_RECIPE.json'))
manifest=json.loads(read_regular(review/'ENCODED_DATA_MANIFEST.json'));decoded={}
for row in manifest['files']:
 encoded=read_regular(review/safe(row['file']));check_pin(encoded,row)
 if not encoded.endswith(b'\n') or b'\n' in encoded[:-1]:raise ValueError('canonical base64 plus one LF required')
 compressed=base64.b64decode(encoded[:-1],validate=True)
 if base64.b64encode(compressed)+b'\n'!=encoded:raise ValueError('noncanonical base64')
 b=gzip.decompress(compressed);check_pin(b,row['decoded']);decoded[row['decoded_file']]=b
for row in recipe['current_text_bindings']:check_pin(read_regular(packet/safe(row['path'])),row)
context=json.loads(decoded['INPUT_CONTEXT.json'])
if list(context)!=recipe['context_paths']:raise ValueError('exact context inventory/order differs')
ctx=out/'context';ctx.mkdir(exist_ok=True)
for name,text in context.items():
 p=ctx/safe(name);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(text.encode('utf-8'))
for row in recipe['object_inputs']:
 b=read_regular(review/safe(row['file']));check_pin(b,row['expected']);p=ctx/safe(row['context_file']);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
spec=importlib.util.spec_from_file_location('independent_equalities51_data',review/'INDEPENDENT_DATA_CHECKER.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
result=mod.verify(packet,ctx);body=(json.dumps(result,indent=2,ensure_ascii=False)+'\n').encode()
(out/'REPRODUCED_INDEPENDENT_DATA_CHECKS.json').write_bytes(body)
check_pin(body,recipe['expected_report'])
if body!=decoded['INDEPENDENT_DATA_CHECKS.json'] or result['failed']!=0:raise ValueError('full independent DATA report differs')
summary={'schema':1,'status':'PASS_EXACT_INDEPENDENT_EQUALITIES51_REPRODUCTION','check_count':result['check_count'],'failed':result['failed'],'whole_report':fp(body),'candidate':recipe['candidate_commit'],'whole_text_inputs':len(recipe['current_text_paths']),'complete_saved_object_inputs':len(recipe['object_inputs']),'project_native_or_model_execution':0}
(out/'REPRODUCTION.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary))
