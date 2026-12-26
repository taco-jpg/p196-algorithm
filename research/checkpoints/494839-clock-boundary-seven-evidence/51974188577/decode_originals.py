#!/usr/bin/env python3
"""Verify exact retained log texts and bounded-decode the seven original new objects."""
import base64
import hashlib
import json
from pathlib import Path
import re
import time
import zlib

ROOT=Path('/workspace/scratch/494839441414/runtime_native7_51974188577_intake')
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def require(x,message):
    if not x: raise RuntimeError(message)
def exact_write(path,b):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists(): require(path.read_bytes()==b,'existing bytes differ')
    else:
        with path.open('xb') as stream: stream.write(b)
    require(pin(path.read_bytes())==pin(b),'written byte identity')
def strict(raw):
    def pairs(rows):
        out={}
        for k,v in rows:
            require(k not in out,'duplicate JSON field')
            out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=pairs)

started=time.monotonic()
require(not (ROOT/'RAW_DECODE.json').exists(),'completed original decode must not repeat')
bundle=strict((ROOT/'INLINE_TEXT_BUNDLE.json').read_bytes())
require(bundle['schema']=='p196-native7-exact-inline-materialization-v1','bundle schema')
require(pin((ROOT/'ORIGINAL_JOB.log').read_bytes())==bundle['original_log'],'original log identity')
for name,row in bundle['files'].items():
    relative=Path(name)
    require(not relative.is_absolute() and '..' not in relative.parts,'confined text path')
    raw=row['raw'].encode()
    require(pin(raw)==row['pin'],'exact extracted text')
    exact_write(ROOT/relative,raw)
result=strict((ROOT/'RESULT.json').read_bytes())
require(pin((ROOT/'RESULT.json').read_bytes())==bundle['result'],'original result identity')
require(len(result['subjects'])==7 and result['native_invocations']==7,'seven original subjects')
records=[]
for row in result['subjects']:
    require(time.monotonic()-started<60,'bounded data-only intake')
    module=row['module']
    require(re.fullmatch(r'P196\.W20ScalarT240\.[A-Za-z0-9_]+',module),'fixed module namespace')
    require(row['status']=='OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS','original successful status')
    require(row['execution']['returncode']==0 and row['execution']['termination'] is None,'original process result')
    directory=ROOT/'subjects'/module
    envelope_raw=(directory/'ORIGINAL_OBJECT.json').read_bytes()
    envelope=strict(envelope_raw)
    require(envelope['module']==module and envelope['source']==row['source']
            and envelope['execution']==row['execution'] and envelope['original_object']==row['object'],
            'complete original envelope correspondence')
    require(envelope['encoding']=='gzip+base64','original transport encoding')
    require(0<envelope['compressed_bytes']<=64*1024*1024,'compressed byte bound')
    compressed=base64.b64decode(envelope['data'],validate=True)
    require(len(compressed)==envelope['compressed_bytes'] and hashlib.sha256(compressed).hexdigest()==envelope['compressed_sha256'],'compressed identity')
    expected=row['object']
    require(0<expected['bytes']<=64*1024*1024,'raw declared byte bound')
    decoder=zlib.decompressobj(16+zlib.MAX_WBITS)
    raw=decoder.decompress(compressed,expected['bytes']+1)
    require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,'single complete bounded gzip stream')
    require(pin(raw)==expected,'complete original raw identity')
    object_path=ROOT/'objects'/Path(*module.split('.')).with_suffix('.olean')
    gzip_path=ROOT/'transport'/(module+'.olean.gz')
    exact_write(object_path,raw);object_path.chmod(0o444)
    exact_write(gzip_path,compressed)
    for kind in ('stdout','stderr'):
        require(pin((directory/(kind.upper()+'.txt')).read_bytes())==row['execution'][kind],'complete original stream')
    records.append({'module':module,'source':row['source'],'original_execution':row['execution'],
        'printed_axioms':row['axioms'],'envelope':pin(envelope_raw),'transport':pin(compressed),
        'original_object':pin(raw),'raw_path':str(object_path),'transport_path':str(gzip_path),
        'status':'ORIGINAL_LOG_ENVELOPE_BOUNDED_GZIP_AND_RAW_IDENTITIES_VERIFIED',
        'new_compile':False,'proof_replay':False,'canonical_acceptance':False})
receipt={'schema':'p196-native7-original-object-bounded-decode-v1','status':'SEVEN_ORIGINALS_EXACT',
    'original_log':bundle['original_log'],'original_result':bundle['result'],'records':records,
    'original_raw_bytes':sum(x['original_object']['bytes'] for x in records),
    'original_gzip_bytes':sum(x['transport']['bytes'] for x in records),
    'elapsed_seconds':time.monotonic()-started,'decoder_source':pin(Path(__file__).read_bytes()),
    'original_log_requests':1,'original_artifact_acquisitions':0,'Lean_invocations':0,
    'new_proof_invocations':0,'old_proof_replays':0,'canonical_acceptance':False,
    'qualification':'Existing original outputs only. Their official compiler outcomes, exact costs and printed axioms remain the original run records. This data-only decode adds no proof invocation or ledger adoption.'}
exact_write(ROOT/'RAW_DECODE.json',(json.dumps(receipt,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({'status':receipt['status'],'objects':len(records),'raw_bytes':receipt['original_raw_bytes'],
                  'gzip_bytes':receipt['original_gzip_bytes'],'receipt':pin((ROOT/'RAW_DECODE.json').read_bytes())}))
