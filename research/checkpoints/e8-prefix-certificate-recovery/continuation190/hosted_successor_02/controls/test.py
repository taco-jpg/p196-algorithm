import ast,base64,hashlib,io,json,pathlib,re,urllib.request,urllib.error,zlib
root=pathlib.Path('/workspace/scratch/e8e69f9d0f3e/p196-hosted-staging')
old=ast.parse((root/'controller03.py').read_text());new=ast.parse((root/'controller04.py').read_text())
of={n.name:n for n in old.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
nf={n.name:n for n in new.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
assert set(of)==set(nf)
changed=[n for n in of if ast.dump(of[n])!=ast.dump(nf[n])]
assert changed==['api','blob','put_blob'],changed
skip=lambda n:isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.Import)) or isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in ('IMMUTABLE_METADATA','VERIFIED_PUTS') for t in n.targets)
assert [ast.dump(n) for n in old.body if not skip(n)]==[ast.dump(n) for n in new.body if not skip(n)]
ns={'base64':base64,'hashlib':hashlib,'json':json,'re':re,'zlib':zlib,'MAX_BLOB':67108864,'VERIFIED_PUTS':{}}
chosen=[nf[n] for n in ['digest','git_hash','pin','blob','put_blob']]
exec(compile(ast.Module(body=chosen,type_ignores=[]),'controller04-functions','exec'),ns)
transport_raw=(root/'run52466136091-root-original/derived/MiddleFourth.original-object.transport.json').read_bytes()
transport=json.loads(transport_raw);tp=ns['pin'](transport_raw)
original=(root/'run52466136091-root-original/extracted/new_objects/P196/NeutralNineCap/EightBulkSeventeenMiddleFourthRestriction.olean').read_bytes()
def transport_api(path,data=None):
 assert data is None and path=='/git/blobs/'+tp['git_blob']
 return {'sha':tp['git_blob'],'encoding':'base64','content':base64.b64encode(transport_raw).decode()}
ns['api']=transport_api
spec={**transport['original'],'packed_transport':tp}
assert ns['blob'](spec)==original
bad_original={**spec,'bytes':spec['bytes']-1}
try:ns['blob'](bad_original);raise RuntimeError('accepted wrong original size')
except AssertionError:pass
bad_nested={**spec,'packed_transport':{**tp,'packed_transport':tp}}
try:ns['blob'](bad_nested);raise RuntimeError('accepted nested transport')
except AssertionError:pass
calls=[];repository={}
def put_api(path,data=None):
 calls.append((path,data is not None))
 if data is not None:
  b=base64.b64decode(data['content']);p=ns['pin'](b);repository[p['git_blob']]=b
  return {'sha':p['git_blob']}
 sha=path.rsplit('/',1)[1];b=repository[sha]
 return {'sha':sha,'encoding':'base64','content':base64.b64encode(b).decode()}
ns['api']=put_api
a=ns['put_blob'](b'original exact publication')
b=ns['put_blob'](b'original exact publication')
assert a==b and len(calls)==2
a['bytes']=0
assert ns['put_blob'](b'original exact publication')['bytes']>0 and len(calls)==2
ns['put_blob'](b'different exact publication')
assert len(calls)==4
meta={'json':json,'re':re,'urllib':urllib,'MAX_BLOB':67108864,'TOKEN':'','API':'https://example.invalid','IMMUTABLE_METADATA':{}}
exec(compile(ast.Module(body=[nf['api']],type_ignores=[]),'controller04-api','exec'),meta)
network=[]
class Response:
 def __enter__(self):return self
 def __exit__(self,*_):return False
 def read(self,n):return b'{"sha":"abc","tree":[]}'
def urlopen(req,timeout):
 network.append((req.full_url,req.data))
 return Response()
saved=urllib.request.urlopen;urllib.request.urlopen=urlopen
try:
 first=meta['api']('/git/trees/'+'a'*40);first['tree'].append('mutated')
 assert meta['api']('/git/trees/'+'a'*40)['tree']==[] and len(network)==1
 meta['api']('/git/trees',{});meta['api']('/git/trees',{})
 meta['api']('/git/refs/heads/test');meta['api']('/git/refs/heads/test')
 assert len(network)==5
 def denied(req,timeout):raise urllib.error.HTTPError(req.full_url,403,'Forbidden',{'X-RateLimit-Remaining':'0'},io.BytesIO(b'private body omitted'))
 urllib.request.urlopen=denied
 try:meta['api']('/git/blobs/'+'b'*40);raise AssertionError('missing failure')
 except RuntimeError as exc:
  msg=str(exc);assert '"http_status": 403' in msg and 'private body' not in msg
finally:urllib.request.urlopen=saved
out={'schema':'p196.controller04.functional-verification.v1','changed_functions':changed,'unchanged_functions':len(of)-3,'other_control_statements_unchanged':True,'original_packed_object_restored_exactly':len(original),'rejects_wrong_size':True,'rejects_nested_transport':True,'put_cache_verified_only':True,'cache_mutation_isolated':True,'only_immutable_tree_commit_gets_cached':True,'post_and_ref_requests_not_cached':True,'safe_http_status_retained':True,'network_requests':0,'proof_rebuilds':0,'proof_replays':0}
(root/'controller04_test_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
