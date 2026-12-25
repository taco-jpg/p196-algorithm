from pathlib import Path
import ast,tokenize,io,json,re,difflib,hashlib
P=Path('/workspace/scratch/ffba608bf883/provenance/accepted352_intake_preparation');F=P/'frozen';old=(F/'prior337/intake_reuse337.py').read_text();cfg=json.loads((F/'cohort_binding.json').read_bytes())
H=lambda b:hashlib.sha256(b).hexdigest()
nums={337:352,328:337,321:328,51696466392:51701830893,159807220276:159824839353,17813351885:17814918344,198315132:213179101,25:31,57:72,353:368,121:116,1079639:1154513,7:9,30:26,194:242,1767:1993,146:143,14:16,9:15,20:33,13:20,11:12,322:365}
ids={'337':'352','328':'337','321':'328'}
def labels(text):
 text=re.sub(r'337|328|321',lambda m:ids[m.group()],text)
 return re.sub(r'([Cc]ompletion)(22|21)',lambda m:m.group(1)+str(int(m.group(2))+1),text)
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
constants={'CONFIG_SHA':H((F/'cohort_binding.json').read_bytes()),'CORE352_SHA':cfg['core352_sha256'],'BASE337_ADAPTER_SHA':cfg['prior337_adapter_sha256'],'GATE_SHA':cfg['cohort']['files']['gate_receipt.json']['sha256'],'ARTIFACT_ID':cfg['artifact']['id'],'ARTIFACT_BYTES':cfg['artifact']['bytes'],'ARTIFACT_SHA':cfg['artifact']['sha256'],'ORIGINAL_BINDINGS_SHA':cfg['preserved_original_bindings_sha256']}
for name in ['PARSER_RELATIVE','BUILDER_RELATIVE']:
 node=next(n for n in ast.parse(old).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name);constants[name]='prior337/'+ast.literal_eval(node.value)
for name,value in constants.items():s,n=re.subn(r'^'+name+r' = .+$',name+' = '+repr(value),s,count=1,flags=re.M);assert n==1,name
replacements={'41b0206705f7f69c39455ad44f14d1c2a5709208':'791a06c7a41d482bba3deb0f59484bb0ecdf7e42','576bd4606dab1964ee97202e0a71885e32bab5ca':'e5038d8a6064d18d1dcc58534195b414ca837719','b0b9d0e3d499530e706b653d61688ffde7f086fa':'b93e736d36c6c1061e5219f63e5aba0dbb755060','be75ba02ab79a5a11561a4ddd4b4fd657f607fe9':'a728028e96bf80b1b6338c29e67cde1130b87a5b','987d63b2904ea069d1ee6ef89aa8b04eb31d00ef':'fe021b6e3d400d3b590f59bbe1569a9ae4fdcf53','ALL121_EXACT_ACTUAL_TREE_BINDINGS_PASS':'ALL116_EXACT_ACTUAL_TREE_BINDINGS_PASS','== (31, 72, 15, 33, 5, 12)':'== (31, 72, 15, 33, 4, 12)','"original_failed_targets_preserved":5':'"original_failed_targets_preserved":4','"preserved_preflight_history_files":3':'"preserved_preflight_history_files":0','"supplemental_git_activation_files":19':'"supplemental_git_activation_files":35'}
for a,b in replacements.items():assert a in s,a;s=s.replace(a,b)
s=s.replace('sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 3','sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0')
s,n=re.subn(r'and derived_roots == \{.*?\},','and derived_roots == set(CONFIG["new_registry_roots"]),',s,count=1,flags=re.S);assert n==1
start=s.index('    actual_tree = json_pin(');end=s.index('    static = data["actual_hosted_static_validation.json"]',start)
s=s[:start]+(P/'wrapper_contract.txt').read_text()+s[end:]
s=s.replace('bindings["published_peer_review_files"] == 0','bindings["published_peer_review_files"] == 35')
s=s.replace('[r["module"] for r in bindings["failed_modules"]] == COHORT["failed"]','bindings["failed_modules"] == COHORT["failed"]')
a=s.index('    by_name = {r["module"]:r for r in gate["targets"]}',s.index('def accepted_rows'))
b=s.index('    return rows',a)
s=s[:a]+(P/'failed_binding_contract.txt').read_text()+s[b:]
s=s.replace('Original complete121 publication differs','Original complete116 publication differs')
ast.parse(s)
(F/'intake_reuse352.py').write_text(s)
(P/'adapter_metadata_delta.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='accepted337/intake_reuse337.py',tofile='accepted352/intake_reuse352.py')))
print(json.dumps({'adapter_sha256':H(s.encode()),'bytes':len(s.encode()),'config_sha256':constants['CONFIG_SHA'],'AST':'PARSE_ONLY_PASS','adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}))
