"""Check exact source and API identities; does not execute Lean or enumerate cases."""
from pathlib import Path
import hashlib,json,re
B=Path('/workspace/library-files/.p196-ffba-runtime39-private');D=B/'root59/review76'
H=lambda b:hashlib.sha256(b).hexdigest();checks=[]
def ck(name,value):
 checks.append({'name':name,'passed':bool(value)})
 assert value,name
source=(D/'RootEightPhaseFortyThreeFiveZeroRefinement.lean').read_bytes();text=source.decode()
binding=json.loads((D/'author_binding.json').read_text());apis=json.loads((D/'api_contracts.json').read_text())
ck('author source exact',H(source)==binding['source']['sha256']=='76a4fa881fe296ff22f8aa4fed731ce76b6978b51cd0bc472bb4b6cfa77776bb' and len(source)==21769)
ck('fixed author binding',H((D/'author_binding.json').read_bytes())=='3bec0b24caa235e76c8573057219211d5c3276474d50cd8ad57fc2db308096d1')
ck('exact API record',H((D/'api_contracts.json').read_bytes())=='49a059169eb55f667e3650935e6e61c0c1d2367b9073e8866384eb7c5b0d459a')
A=B/'accepted593_original_annex';origins=json.loads((A/'accepted593_origins.json').read_text());by_hash={o['source_sha256']:o for o in origins};suppliers={};inventory=[]
for f in binding['files']:
 if not f['path'].startswith('support/'):continue
 if f['sha256'] in by_hash:
  o=by_hash[f['sha256']];p=Path(o['source']);status='ACCEPTED_ORIGINAL_REUSED';module=o['module']
 else:
  ck('only pending supplier',f['sha256']=='a84b7a557db7bf9177385aff102bff23702efa5d321586f5500138a2d00942af')
  p=B/'root59/pending/k5_zero_base/RootEightPhaseFortyThreeFiveZeroSources.lean';status='COMPLETE_INDEPENDENT_SOURCE_PEER_NATIVE_PENDING';module='P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroSources'
 data=p.read_bytes();ck('complete supplier identity '+f['path'],H(data)==f['sha256'] and len(data)==f['bytes'])
 suppliers[module]=data.decode();inventory.append({'module':module,'path':str(p),'source_sha256':H(data),'bytes':len(data),'status':status})
ck('nineteen complete supplier identities',len(inventory)==19)
for c in apis['contracts']:
 full=suppliers[c['module']]
 ck('API header '+c['module']+'.'+c['name'],c['header'] in full)
 if 'complete_declaration' in c:ck('complete API declaration '+c['module']+'.'+c['name'],c['complete_declaration'] in full)
ck('thirty-four contracts',len(apis['contracts'])==34)
headers=re.findall(r'^(?:private )?theorem [\s\S]*?:= by',text,re.M)
ck('fifteen complete new theorem headers',len(headers)==15)
audits=re.findall(r'^#print axioms (\S+)',text,re.M)
ck('five public audits',len(audits)==5 and len(set(audits))==5)
ck('no proof escape',not re.search(r'\b(?:sorry|admit|native_decide)\b',text) and not re.search(r'^\s*(?:private\s+)?axiom\s',text,re.M))
ck('resource guard retained','set_option maxHeartbeats 4000000\n' in text and 'set_option Elab.async false\n' in text)
ck('two exact imports',re.findall(r'^import (\S+)',text,re.M)==['P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroSources','P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation'])
out={'status':'PASS_EXACT_INPUT_IDENTITIES_AND_API_CONTRACTS','checks':checks,'supplier_inventory':inventory,'complete_headers':headers,'public_audits':audits,'source_sha256':H(source),'validator_sha256':H(Path(__file__).read_bytes()),'compiler_calls':0,'checker_calls':0,'proof_replays':0,'numerical_census_calls':0,'staging_note':'The three input files were written correctly and hashed before a mismatched heredoc terminator produced a NameError. Their exact saved bytes were subsequently verified; no source transformation or native action occurred in that staging command.'}
(D/'checks.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'checks':len(checks),'suppliers':len(inventory),'headers':len(headers),'public_audits':audits,'checks_sha256':H((D/'checks.json').read_bytes())}))
