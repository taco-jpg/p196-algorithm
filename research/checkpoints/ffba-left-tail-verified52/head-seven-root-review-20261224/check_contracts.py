from pathlib import Path
import hashlib,json,re
r=Path('/workspace/scratch/ffba608bf883/p196-runtime/root45/head_seven_root_review')
b=json.loads((r/'input_bundle.json').read_text())
H=lambda s:hashlib.sha256(s.encode()).hexdigest()
checks=[]
def check(name,ok):
 checks.append({'name':name,'passed':bool(ok)})
 if not ok: raise AssertionError(name)
s=b['source'];parent=b['parent_source'];d=b['dependencies']
check('new_source_sha256',H(s)=='00f9d7ee366d9b17a9ee6535122855a64ce4693999e681574688230baeade097')
check('parent_source_sha256',H(parent)=='d209bfd12d727069cb5efb900fda5fca5250ebac17b2bae013dbfd24bcb732f5')
cores={n:{x['module']:x for x in json.loads((r.parents[1]/f'accepted{n}_original_annex/core{n}.json').read_text())['pairs']} for n in (534,537)}
sources={};pending=[];accepted=0
base=Path('/workspace/library-files/.p196-ffba-runtime39-private/continuation535')
for row in d['source_api_snapshots']:
 m=row['module'];text=None
 if row['source_sha256']==H(parent):text=parent
 else:
  for p in [base/'lean'/Path(*m.split('.')).with_suffix('.lean'),base/Path(*m.split('.')).with_suffix('.lean'),r/'supports'/Path(row['path']).name]:
   if p.exists() and H(p.read_text())==row['source_sha256']:text=p.read_text();break
 pair=row.get('accepted_pair')
 if pair:
  check('exact534_pair:'+m,cores[534].get(m)==pair)
  check('same_current537_pair:'+m,cores[537].get(m)==pair);accepted+=1
 if text is None:pending.append(row);continue
 check('source_sha:'+m,H(text)==row['source_sha256'])
 check('source_size:'+m,len(text.encode())==row['utf8_bytes'])
 check('source_imports:'+m,re.findall(r'^import (\S+)',text,re.M)==row['imports'])
 sources[row['path']]=text
for row in d['complete_api_contracts']:
 check('api_header_hash:'+row['name'],H(row['header'])==row['header_sha256'])
 if row['path'] in sources:check('complete_api_header:'+row['name'],row['header'] in sources[row['path']])
for row in b['definitions']['contracts']:
 check('definition_hash:'+row['declaration'],H(row['text'])==row['sha256'])
 if row['path'] in sources:check('complete_definition:'+row['declaration'],row['text'] in sources[row['path']])
for row in b['headers']['headers']:
 check('own_header_hash:'+row['name'],H(row['header'])==row['header_sha256'])
 check('own_header_literal:'+row['name'],row['header'] in s)
check('four_endpoint_audits',len(re.findall(r'^#print axioms ',s,re.M))==4)
check('no_unjustified_proof_tokens',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M))
old=b['headers']['parent_complete_header'];new=b['headers']['headers'][-1]['header']
mark='    PhaseTenTwelveOneTwoFourTrace Q V B ∧'
old_type=old[old.index(mark):].removesuffix(' :=');new_type=new[new.index(mark):].removesuffix(' :=')
check('literal_parent_conclusion_prefix',new_type.startswith(old_type+' ∧'))
body=re.findall(r'exact ⟨([^⟨⟩]*)⟩',s,re.S)[-1];names=[x.strip() for x in body.split(',')]
check('same78_constructor_entries',names[:78]==b['headers']['inherited_constructor_entries'])
check('79_constructor_entries',len(names)==79)
out={'schema':'p196-head-seven-root-contract-review/v1','status':'PASS' if not pending else 'PENDING_EXACT_SUPPORT_READS','checks':len(checks),'results':checks,'pending_source_snapshots':pending,'accepted_tuples':accepted,'source_snapshots_checked':len(sources),'compiler_calls':0,'replay_calls':0}
(r/'contract_checks.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='results'},indent=2))

