#!/usr/bin/env python3
"""Recover exact public immutable Git blobs; never execute their contents."""
import base64
import hashlib
import json
from pathlib import Path
import time
import urllib.request

ROOT = Path('/workspace/scratch/efe76f9f3d86/original12_preparation/source_carriers')
PINS = [
    ('e670f22ba1d3542b5e05686ca3c059f37b1cf9ad', 696952, '1ff418eea123460f34fe70eb3a61375c7beab4c3454877736aaf9ffffb726b0f'),
    ('f82b2ff2b48ebb047cd0b7513c7da08e1fd1c004', 7327, 'c7b39c99a02999ce69f5d5e18f25a01b10a7937bb0d0e9bc72dd01565f1c5195'),
    ('b11aee4c45ca87da74916cd0b33df3b6f7bd9d06', 3900998, '672e67419fe0404b806517768e8054f8059f527e31e368137d58c3b45c53ed07'),
    ('e46d1caefb54eafb2ae428a76b040bd192baa94a', 523972, '2d8090984192d8f92d0fead7a394616c8ae10434cb7c823f0f4c8e37b75b9d16'),
]

def identity(body):
    return (len(body), hashlib.sha256(body).hexdigest(),
            hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest())

ROOT.mkdir(parents=True, exist_ok=True)
records = []
for git_blob, size, digest in PINS:
    target = ROOT / (git_blob + '.json')
    started = time.monotonic()
    if target.exists():
        data = target.read_bytes()
        action = 'REUSED_EXACT_EXISTING_COPY'
    else:
        url = 'https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/' + git_blob
        req = urllib.request.Request(url, headers={'Accept':'application/vnd.github+json','User-Agent':'P196-exact-data-recovery'})
        with urllib.request.urlopen(req, timeout=45) as response:
            if response.status != 200:
                raise RuntimeError('Immutable blob response was not 200')
            envelope = json.load(response)
        if envelope.get('sha') != git_blob or envelope.get('encoding') != 'base64':
            raise RuntimeError('Unexpected immutable blob envelope')
        encoded = ''.join(envelope['content'].split())
        data = base64.b64decode(encoded, validate=True)
        action = 'RETAINED_PUBLIC_GIT_BLOB_READ'
    if identity(data) != (size, digest, git_blob):
        raise RuntimeError('Exact blob identity mismatch: '+git_blob)
    if not target.exists():
        with target.open('xb') as stream:
            stream.write(data)
    records.append({'path':str(target),'git_blob':git_blob,'bytes':size,'sha256':digest,'action':action,'seconds':time.monotonic()-started})
    print(json.dumps(records[-1]), flush=True)
receipt = {'schema':'manager257-original12-four-public-blob-recovery-v1','status':'PASS','records':records,'native_proof_calls':0,'original_artifact_provider_calls':0,'tls_verification_disabled':False}
(ROOT/'RECOVERY_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
