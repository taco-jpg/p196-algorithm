from pathlib import Path
import ast,tokenize,io,json,re,difflib,hashlib
P=Path('/tmp/p196_accepted394_intake_preparation');F=P/'frozen'
old=(F/'prior380/intake_reuse380.py').read_text();cfg=json.loads((F/'cohort_binding.json').read_bytes())
H=lambda b:hashlib.sha256(b).hexdigest()
start=old.index('    actual_tree = json_pin(');end=old.index('    static = data["actual_hosted_static_validation.json"]',start)
body=old[:start]+'    # CURRENT_PEER_CONTRACT_INSERTION\n'+old[end:]
nums={380:394,364:380,352:364,51714347724:51719063285,159865672109:159881058905,
17820976277:17822782833,249564181:275462570,32:28,59:49,219:154,1928658:1648951,
379:449,2490:2860,246:181,396:408,605:610}
ids={'380':'394','364':'380','352':'364'}
def labels(text):
 text=re.sub(r'380|364|352',lambda m:ids[m.group()],text)
 return re.sub(r'([Cc]ompletion)(25|24)',lambda m:m.group(1)+str(int(m.group(2))+1),text)
tokens=[]
for t in tokenize.generate_tokens(io.StringIO(body).readline):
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
constants={'CONFIG_SHA':H((F/'cohort_binding.json').read_bytes()),'CORE394_SHA':cfg['core394_sha256'],
 'BASE380_ADAPTER_SHA':cfg['prior380_adapter_sha256'],'GATE_SHA':cfg['cohort']['files']['gate_receipt.json']['sha256'],
 'ARTIFACT_ID':cfg['artifact']['id'],'ARTIFACT_BYTES':cfg['artifact']['bytes'],'ARTIFACT_SHA':cfg['artifact']['sha256'],
 'ORIGINAL_BINDINGS_SHA':cfg['preserved_original_bindings_sha256']}
for name in ['PARSER_RELATIVE','BUILDER_RELATIVE']:
 node=next(n for n in ast.parse(old).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
 constants[name]='prior380/'+ast.literal_eval(node.value)
for name,value in constants.items():
 s,n=re.subn(r'^'+name+r' = .+$',name+' = '+repr(value),s,count=1,flags=re.M);assert n==1,name
replacements={
'2a50f44ed2fc3669dc1e34027b0c5534081c85d0':'497da5c5c78ecca84a68b4b003f41da006f919de',
'890225ef19967826894963973714bc9c7c4cbc11':'782d4a4c0966ac6be397adf81e3750c7915ad189',
'1654531737d2dfb46d5258329a7c180c9c20ff21':'1ad43942815ce23debfa91c5ea755a990dcd3849',
'271696d9e22dbcd5ce2aa5778c50de1d25cbcd26':'474a7c204656fc4ea3168fa2eff930335c26d975',
'57598be240b147cb7e806261773c87cfb64eb332':'078f03b68bace1a1130fd597fc4303c0ed60147a',
'ALL219_EXACT_ACTUAL_TREE_BINDINGS_PASS':'ALL154_EXACT_ACTUAL_TREE_BINDINGS_PASS',
'Original complete219 publication differs':'Original complete154 publication differs',
'== (28, 49, 16, 33, 6, 10)':'== (28, 49, 14, 24, 6, 8)',
'tree["new_registry_roots"] == 10':'tree["new_registry_roots"] == 9',
'tree["accepted_direct_dependencies"] == 21':'tree["accepted_direct_dependencies"] == 20',
'== (380, 28, 49, 21)':'== (380, 28, 49, 20)',
'len(review["accepted_direct_dependencies"]) == 21':'len(review["accepted_direct_dependencies"]) == 20',
'== (610, 154, 449, 380, 28, 49, 21)':'== (610, 154, 449, 380, 28, 49, 20)',
'gate["new_objects_checked"] == 16 and gate["endpoint_audits_checked"] == 33':'gate["new_objects_checked"] == 14 and gate["endpoint_audits_checked"] == 24',
'sum(len(r["endpoints"]) for r, _ in passed) == 33':'sum(len(r["endpoints"]) for r, _ in passed) == 24',
'core["individual_passes"] == 16 and core["individual_endpoint_audits"] == 33':'core["individual_passes"] == 14 and core["individual_endpoint_audits"] == 24',
'bindings["published_peer_review_files"] == 34':'bindings["published_peer_review_files"] == 31',
'len(bindings["accepted_new_modules"]) == 16':'len(bindings["accepted_new_modules"]) == 14',
'"individual_passes":16, "individual_endpoint_audits":33':'"individual_passes":14, "individual_endpoint_audits":24',
'"individual_passes_reused":16, "individual_endpoint_audits_preserved":33':'"individual_passes_reused":14, "individual_endpoint_audits_preserved":24',
'"original_blocked_targets_preserved":10':'"original_blocked_targets_preserved":8',
'"supplemental_git_activation_files":34':'"supplemental_git_activation_files":31',
"['new_original_passes'] == 12":"['new_original_passes'] == 16",
"['new_original_endpoint_audits'] == 31":"['new_original_endpoint_audits'] == 33",
}
# Field tokens retain their original double quotes even when surrounding cohort names changed.
replacements['["new_original_passes"] == 12']='["new_original_passes"] == 16'
replacements['["new_original_endpoint_audits"] == 31']='["new_original_endpoint_audits"] == 33'
for a,b in replacements.items():
 if a.startswith("['new_original_"):continue
 assert a in s,a
 s=s.replace(a,b)
s=s.replace('    # CURRENT_PEER_CONTRACT_INSERTION\n',(P/'wrapper_contract.txt').read_text())
ast.parse(s)
with (F/'intake_reuse394.py').open('x') as f:f.write(s)
(P/'adapter_metadata_delta.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='accepted380/intake_reuse380.py',tofile='accepted394/intake_reuse394.py')))
report={'adapter_sha256':H(s.encode()),'bytes':len(s.encode()),'config_sha256':constants['CONFIG_SHA'],
 'AST':'PARSE_ONLY_PASS','adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}
(P/'rendered.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n');print(json.dumps(report))
