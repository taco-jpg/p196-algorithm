from pathlib import Path
import ast,tokenize,io,json,re,difflib,hashlib
P=Path('/tmp/p196_accepted364_intake_preparation');F=P/'frozen'
old=(F/'prior352/intake_reuse352.py').read_text()
cfg=json.loads((F/'cohort_binding.json').read_bytes())
H=lambda b:hashlib.sha256(b).hexdigest()
nums={352:364,337:352,328:337,51701830893:51707429543,159824839353:159843161435,
17814918344:17816883640,213179101:226564757,31:26,72:62,368:378,116:115,
1154513:1137556,26:31,242:305,1993:2250,143:142,15:12,33:31,4:6,12:8,
365:427,375:437,35:44,36:45}
ids={'352':'364','337':'352','328':'337'}
def labels(text):
 text=re.sub(r'352|337|328',lambda m:ids[m.group()],text)
 return re.sub(r'([Cc]ompletion)(23|22)',lambda m:m.group(1)+str(int(m.group(2))+1),text)
tokens=[]
for t in tokenize.generate_tokens(io.StringIO(old).readline):
 v=t.string
 if t.type==tokenize.NAME:v=labels(v)
 elif t.type==tokenize.NUMBER and v.isdecimal() and int(v) in nums:v=str(nums[int(v)])
 elif t.type==tokenize.STRING:
  try:x=ast.literal_eval(v)
  except (ValueError,SyntaxError):x=None
  if isinstance(x,str) and not re.fullmatch('[a-f0-9]{40,64}',x):
   changed=labels(x)
   if changed!=x:v=repr(changed)
 tokens.append(t._replace(string=v))
s=tokenize.untokenize(tokens)
constants={'CONFIG_SHA':H((F/'cohort_binding.json').read_bytes()),'CORE364_SHA':cfg['core364_sha256'],
'BASE352_ADAPTER_SHA':cfg['prior352_adapter_sha256'],'GATE_SHA':cfg['cohort']['files']['gate_receipt.json']['sha256'],
'ARTIFACT_ID':cfg['artifact']['id'],'ARTIFACT_BYTES':cfg['artifact']['bytes'],
'ARTIFACT_SHA':cfg['artifact']['sha256'],'ORIGINAL_BINDINGS_SHA':cfg['preserved_original_bindings_sha256']}
for name in ['PARSER_RELATIVE','BUILDER_RELATIVE']:
 node=next(n for n in ast.parse(old).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
 constants[name]='prior352/'+ast.literal_eval(node.value)
for name,value in constants.items():
 s,n=re.subn(r'^'+name+r' = .+$',name+' = '+repr(value),s,count=1,flags=re.M);assert n==1,name
replacements={
'791a06c7a41d482bba3deb0f59484bb0ecdf7e42':'987d91285f86538f853be878f3915c0be5fec802',
'e5038d8a6064d18d1dcc58534195b414ca837719':'0199296cb3cab764de58462bca6678873c319412',
'b93e736d36c6c1061e5219f63e5aba0dbb755060':'5a6c1a3f25450301c3ed171f548f0efe589a7883',
'a728028e96bf80b1b6338c29e67cde1130b87a5b':'a60a30e26f50216d2190395a869e7c9fc82a8f82',
'fe021b6e3d400d3b590f59bbe1569a9ae4fdcf53':'1e7fbe29b918012c237e514b9677054064e9fc39',
'ALL116_EXACT_ACTUAL_TREE_BINDINGS_PASS':'ALL115_EXACT_ACTUAL_TREE_BINDINGS_PASS',
'Original complete116 publication differs':'Original complete115 publication differs',
'tree["new_registry_roots"] == 9':'tree["new_registry_roots"] == 10',
'["new_original_passes"] == 9':'["new_original_passes"] == 15',
'["new_original_endpoint_audits"] == 20':'["new_original_endpoint_audits"] == 33'
}
for a,b in replacements.items():
 assert a in s,a;s=s.replace(a,b)
start=s.index('    actual_tree = json_pin(');end=s.index('    static = data["actual_hosted_static_validation.json"]',start)
s=s[:start]+(P/'wrapper_contract.txt').read_text()+s[end:]
ast.parse(s)
(F/'intake_reuse364.py').write_text(s)
(P/'adapter_metadata_delta.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='accepted352/intake_reuse352.py',tofile='accepted364/intake_reuse364.py')))
(P/'rendered.json').write_text(json.dumps({'adapter_sha256':H(s.encode()),'bytes':len(s.encode()),
'config_sha256':constants['CONFIG_SHA'],'AST':'PARSE_ONLY_PASS','adapter_imports':0,
'prepare_calls':0,'read_intake_calls':0,'proof_calls':0},sort_keys=True,indent=2)+'\n')
print((P/'rendered.json').read_text())
