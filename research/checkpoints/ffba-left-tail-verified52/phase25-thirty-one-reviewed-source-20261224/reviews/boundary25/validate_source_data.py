from pathlib import Path
import hashlib,json,re
ROOT=Path('/workspace/scratch/ffba608bf883/provenance')
OUT=Path('/tmp/p196_phase25_head_exclusion_static_review_04242455');OUT.mkdir()
BASE=Path('/tmp/p196_completion25_terminal_51714347724/extracted_metadata/lean')
CORE=Path('/tmp/p196_accepted380_intake_preparation/frozen/accepted380_core.json')
H=lambda b:hashlib.sha256(b).hexdigest()
def snap(p,rel,expected=None):
 b=p.read_bytes()
 if expected is not None: assert H(b)==expected,(str(p),H(b),expected)
 q=OUT/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 return {'path':rel,'source_path':str(p),'sha256':H(b),'bytes':len(b)}
source=snap(ROOT/'phase25_head_exclusion_candidate/RootEightPhaseTwentyFiveHeadExclusion.lean','source/RootEightPhaseTwentyFiveHeadExclusion.lean','04242455434abd1f7c3f3bf6b655db4e191309c98ecdc55f4b4c96c6c73731ae')
s=(OUT/source['path']).read_text()
endpoints=['phase28_previous_head_ne_nine','phase25_head_boundary_exclusion','returning_phase12_two_phase25_head_exclusion']
assert re.findall(r'^theorem\s+(\w+)',s,re.M)==endpoints
assert re.findall(r'^#print axioms\s+(\S+)',s,re.M)==endpoints
assert re.findall(r'^import\s+(\S+)',s,re.M)==['P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical']
assert 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in s
assert 'set_option autoImplicit false' in s and 'set_option Elab.async false' in s
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|conv_lhs|by_contra)\b',s)
pending=[]
for directory,name,pin in [('phase27_thirty_one_source_candidate','RootEightPhaseTwentyEightPrefix.lean','759a5ca20e3e226b10616d7c46db760970e162356ad34a4083eaed89466cb002'),('phase27_thirty_one_source_candidate','RootEightPhaseTwentyEightPhysical.lean','7dbde40cd6cdebe24165dfa4591e68536d7774d1f9842844626850ea9ac80a0d'),('phase23_twenty_seven_source_candidate','RootEightPhaseTwentyFourPrefix.lean','332735d3aba112413259ee0c01e2c109734635c47b0a0a15019c1764cc788dd1'),('phase23_twenty_seven_source_candidate','RootEightPhaseTwentyFourPhysical.lean','5edc77a1b89b85116195b3f6a1f59332d6ca4dce0d7087ff309778e1894fc987')]:
 pending.append(snap(ROOT/directory/name,'pending/'+name,pin))
assert H(CORE.read_bytes())=='3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
core={r['module']:r for r in json.loads(CORE.read_bytes())['pairs']}
accepted=[]
for module in ['P196.N152CarrySeparation.NeutralRunInverse','P196.UniformCapAccounting.LeftPhase','P196.UniformCapGluing.Core']:
 row=core[module];rec=snap(BASE/(module.replace('.','/')+'.lean'),'accepted_API/'+module.replace('.','/')+'.lean.txt',row['source_sha256']);accepted.append({'tuple':row,'snapshot':rec})
bindings={'schema':'p196-phase25-head-exclusion-source-bindings/v1','source':source,'imports':['P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical'],'endpoints':['UniformCapLeftTailDynamics.'+x for x in endpoints],'accepted380_core_sha256':H(CORE.read_bytes()),'accepted_API':accepted,'pending_sources':pending,'previous_phase23_review':{'commit':'b49b7599eea36dcb1203e8cff3e741f84cad1fc6','path':'research/checkpoints/ffba-left-tail-verified52/phase23-twenty-seven-source-20261224/review_evidence/review.json','sha256':'239031f5173917b4fafb3fb8dccd400909790d1a3188fee698b9f3f428073201'},'object_bytes_read':0}
(OUT/'dependency_bindings.json').write_text(json.dumps(bindings,indent=2,sort_keys=True)+'\n')
report={'status':'PASS_SOURCE_HASH_HEADERS_AND_API_BINDINGS_DATA_ONLY','modules':1,'endpoints':3,'source_hashes_checked':8,'pending_dependency_sources':4,'accepted_API_source_snapshots':3,'compiler_calls':0,'checker_calls':0,'queries':0,'adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'object_bytes_read':0,'source_mutations':0}
(OUT/'validation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
(OUT/'validate_source_data.py').write_bytes(Path(__file__).read_bytes())
print(json.dumps({'directory':str(OUT),'dependency_bindings_sha256':H((OUT/'dependency_bindings.json').read_bytes()),'validation_sha256':H((OUT/'validation.json').read_bytes())}))
