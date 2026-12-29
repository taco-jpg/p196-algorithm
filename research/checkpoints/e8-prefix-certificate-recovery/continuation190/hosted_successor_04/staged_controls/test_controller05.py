import ast,base64,hashlib,json,pathlib,re,zlib
root=pathlib.Path('/workspace/scratch/e8e69f9d0f3e/p196-hosted-staging')
src=(root/'controller05.py').read_text()
selected=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name in ('digest','git_hash','pin','blob')]
calls=[];fixtures={}
def api(path):
    calls.append(path)
    sha=path.rsplit('/',1)[-1]
    return {'sha':sha,'encoding':'base64','content':base64.b64encode(fixtures[sha]).decode()}
env={'base64':base64,'hashlib':hashlib,'json':json,'re':re,'zlib':zlib,'MAX_BLOB':64*1024*1024,'api':api}
exec(compile(ast.Module(body=selected,type_ignores=[]),'<controller05-functions>','exec'),env)
pin=env['pin'];blob=env['blob']
chunks=[bytes(range(256)),b'\x00\xff\x13'*91,b'final raw part\x00']
whole=b''.join(chunks);wp=pin(whole);parts=[];offset=0
for b in chunks:
    p=pin(b);fixtures[p['git_blob']]=b;parts.append({'offset':offset,**p});offset+=len(b)
candidate={**wp,'raw_parts':parts}
assert blob(candidate)==whole
assert '/git/blobs/'+wp['git_blob'] not in calls
checks=['exact_raw_parts_roundtrip','whole_logical_identity_never_requested']
def rejects(name,p):
    try:blob(p)
    except (AssertionError,KeyError,ValueError):checks.append(name)
    else:raise AssertionError('accepted invalid input '+name)
clone=lambda p:json.loads(json.dumps(p))
bad=clone(candidate);bad['raw_parts'][1]['offset']+=1;rejects('offset_gap_rejected',bad)
bad=clone(candidate);bad['raw_parts'].pop();rejects('missing_part_rejected',bad)
bad=clone(candidate);bad['sha256']='0'*64;rejects('wrong_final_sha256_rejected',bad)
bad=clone(candidate);bad['git_blob']='0'*40;rejects('wrong_logical_git_identity_rejected',bad)
bad=clone(candidate);bad['raw_parts'][0]['raw_parts']=[];rejects('nested_transport_rejected',bad)
bad=clone(candidate);bad['packed_transport']=pin(b'x');rejects('ambiguous_transport_rejected',bad)
bad=clone(candidate);bad['raw_parts'][0]['bytes']=len(whole)+1;rejects('oversized_part_rejected_before_get',bad)
bad=clone(candidate);bad['raw_parts'][0]['sha256']='0'*64;rejects('part_integrity_mismatch_rejected',bad)
direct=chunks[0];assert blob(pin(direct))==direct;checks.append('ordinary_blob_branch_unchanged')
compressed=zlib.compress(whole)
transport={'schema':'p196.original-object-transport.v1','encoding':'zlib-base64','original':wp,'compressed_bytes':len(compressed),'compressed_sha256':hashlib.sha256(compressed).hexdigest(),'data':base64.b64encode(compressed).decode()}
tb=(json.dumps(transport)+'\n').encode();tp=pin(tb);fixtures[tp['git_blob']]=tb
assert blob({**wp,'packed_transport':tp})==whole;checks.append('packed_transport_branch_unchanged')
assert '/git/blobs/'+wp['git_blob'] not in calls
out={'schema':'p196.root190.controller05.functional.v1','status':'PASS','checks':checks,'controller':pin(src.encode()),'native_or_original_requests':0,'fixture_policy':'Synthetic byte fixtures only; actual accepted raw parts are checked during future native restoration.'}
(root/'controller05_test_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
