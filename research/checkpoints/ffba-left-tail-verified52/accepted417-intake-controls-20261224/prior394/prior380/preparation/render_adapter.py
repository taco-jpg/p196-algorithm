from pathlib import Path
import ast,tokenize,io,json,re,difflib,hashlib
P=Path('/tmp/p196_accepted380_intake_preparation');F=P/'frozen'
old=(F/'prior364/intake_reuse364.py').read_text()
cfg=json.loads((F/'cohort_binding.json').read_bytes())
H=lambda b:hashlib.sha256(b).hexdigest()
nums={364:380,352:364,337:352,51707429543:51714347724,159843161435:159865672109,
17816883640:17820976277,226564757:249564181,26:32,62:59,378:396,115:219,
1137556:1928658,305:379,2250:2490,142:246,12:16,31:33,8:10,
437:615,427:605,430:608,44:34,45:35}
ids={'364':'380','352':'364','337':'352'}
def labels(text):
 text=re.sub(r'364|352|337',lambda m:ids[m.group()],text)
 return re.sub(r'([Cc]ompletion)(24|23)',lambda m:m.group(1)+str(int(m.group(2))+1),text)
tokens=[]
for t in tokenize.generate_tokens(io.StringIO(old).readline):
 v=t.string
 if t.type==tokenize.NAME:v=labels(v)
 elif t.type==tokenize.NUMBER and v.isdecimal() and int(v) in nums:v=str(nums[int(v)])
 elif t.type==tokenize.STRING:
  try:x=ast.literal_eval(v)
  except (ValueError,SyntaxError):x=None
  if isinstance(x,str) and not re.fullmatch('[a-f0-9]{40,64}',x):
   y=labels(x)
   if y!=x:v=repr(y)
 tokens.append(t._replace(string=v))
s=tokenize.untokenize(tokens)
constants={'CONFIG_SHA':H((F/'cohort_binding.json').read_bytes()),'CORE380_SHA':cfg['core380_sha256'],
'BASE364_ADAPTER_SHA':cfg['prior364_adapter_sha256'],'GATE_SHA':cfg['cohort']['files']['gate_receipt.json']['sha256'],
'ARTIFACT_ID':cfg['artifact']['id'],'ARTIFACT_BYTES':cfg['artifact']['bytes'],
'ARTIFACT_SHA':cfg['artifact']['sha256'],'ORIGINAL_BINDINGS_SHA':cfg['preserved_original_bindings_sha256']}
for name in ['PARSER_RELATIVE','BUILDER_RELATIVE']:
 node=next(n for n in ast.parse(old).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
 constants[name]='prior364/'+ast.literal_eval(node.value)
for name,value in constants.items():
 s,n=re.subn(r'^'+name+r' = .+$',name+' = '+repr(value),s,count=1,flags=re.M);assert n==1,name
replacements={
'987d91285f86538f853be878f3915c0be5fec802':'2a50f44ed2fc3669dc1e34027b0c5534081c85d0',
'0199296cb3cab764de58462bca6678873c319412':'890225ef19967826894963973714bc9c7c4cbc11',
'5a6c1a3f25450301c3ed171f548f0efe589a7883':'1654531737d2dfb46d5258329a7c180c9c20ff21',
'a60a30e26f50216d2190395a869e7c9fc82a8f82':'271696d9e22dbcd5ce2aa5778c50de1d25cbcd26',
'1e7fbe29b918012c237e514b9677054064e9fc39':'57598be240b147cb7e806261773c87cfb64eb332',
'ALL115_EXACT_ACTUAL_TREE_BINDINGS_PASS':'ALL219_EXACT_ACTUAL_TREE_BINDINGS_PASS',
'Original complete115 publication differs':'Original complete219 publication differs',
'tree["accepted_direct_dependencies"] == 33':'tree["accepted_direct_dependencies"] == 21',
'["new_original_passes"] == 15':'["new_original_passes"] == 12',
'["new_original_endpoint_audits"] == 33':'["new_original_endpoint_audits"] == 31',
'== (364, 32, 59, 33)':'== (364, 32, 59, 21)',
'len(review["accepted_direct_dependencies"]) == 33':'len(review["accepted_direct_dependencies"]) == 21',
'== (605, 219, 379, 364, 32, 59, 33)':'== (605, 219, 379, 364, 32, 59, 21)'
}
for a,b in replacements.items():
 assert a in s,a;s=s.replace(a,b)
start=s.index('    actual_tree = json_pin(');end=s.index('    static = data["actual_hosted_static_validation.json"]',start)
s=s[:start]+(P/'wrapper_contract.txt').read_text()+s[end:]
ast.parse(s)
with (F/'intake_reuse380.py').open('x') as f:f.write(s)
(P/'adapter_metadata_delta.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='accepted364/intake_reuse364.py',tofile='accepted380/intake_reuse380.py')))
(P/'rendered.json').write_text(json.dumps({'adapter_sha256':H(s.encode()),'bytes':len(s.encode()),
'config_sha256':constants['CONFIG_SHA'],'AST':'PARSE_ONLY_PASS','adapter_imports':0,
'prepare_calls':0,'read_intake_calls':0,'proof_calls':0},sort_keys=True,indent=2)+'\n')
print((P/'rendered.json').read_text())

