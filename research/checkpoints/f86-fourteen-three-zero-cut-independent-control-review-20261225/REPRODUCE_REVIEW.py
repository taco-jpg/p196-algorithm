#!/usr/bin/env python3
"""Reproduce independent DATA checks from exact already-materialized candidate texts."""
from pathlib import Path
import base64
import gzip
import hashlib
import importlib.util
import json
import sys

review_root=Path(__file__).resolve().parent
candidate_root=Path(sys.argv[1]).resolve(strict=True)
output=Path(sys.argv[2])
recipe=json.loads((review_root/'INDEPENDENT_INPUT_RECIPE.json').read_text())
files={}
for row in recipe['candidate_text_bindings']:
    name=row['path']
    if Path(name).is_absolute() or any(p in ('','.','..') for p in name.split('/')) or 'TRANSFER_PRIVATE' in name:
        raise ValueError('Unsafe DATA filename')
    path=candidate_root/name
    if not path.is_file() or path.is_symlink():raise ValueError('Expected regular DATA input: '+name)
    raw=path.read_bytes()
    actual={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
    if any(actual[k]!=row[k] for k in actual):raise ValueError('Changed complete DATA input: '+name)
    files[name]=raw.decode('utf8')
module_spec=importlib.util.spec_from_file_location('independent_data_review',review_root/'INDEPENDENT_DATA_CHECKER.py')
module=importlib.util.module_from_spec(module_spec)
module_spec.loader.exec_module(module)
data={'schema':1,'candidate':recipe['candidate'],'files':files,'rows':json.loads((review_root/recipe['actual_rows_file']).read_text()),'reviewed_code_markers':json.loads((review_root/recipe['reviewed_code_markers_file']).read_text())}
report=module.verify(data)
raw=(json.dumps(report,indent=2,ensure_ascii=False)+'\n').encode()
output.write_bytes(raw)
encoding=json.loads((review_root/'DATA_REPORT_ENCODING.json').read_text())
carrier=(review_root/encoding['file']).read_bytes()
if not carrier.endswith(b'\n') or b'\n' in carrier[:-1]:raise ValueError('Noncanonical DATA carrier')
compressed=base64.b64decode(carrier[:-1],validate=True)
if base64.b64encode(compressed)+b'\n'!=carrier:raise ValueError('Noncanonical DATA base64')
for value,key in ((carrier,'encoded'),(compressed,'compressed')):
    expected=encoding[key]
    if len(value)!=expected['bytes'] or hashlib.sha256(value).hexdigest()!=expected['sha256']:raise ValueError('Changed DATA carrier identity')
expected=gzip.decompress(compressed)
if len(expected)!=encoding['decompression_limit'] or hashlib.sha256(expected).hexdigest()!=encoding['raw']['sha256']:raise ValueError('Changed raw DATA report')
if raw!=expected:raise ValueError('Reproduced report differs from the complete published records')
print(json.dumps({'status':report['status'],'check_count':report['check_count'],'failed':report['failed'],'complete_report_byte_identical':True,'raw_report_sha256':hashlib.sha256(raw).hexdigest()}))
sys.exit(bool(report['failed']))
