from pathlib import Path
import hashlib,json,re
ROOT=Path('/workspace/scratch/ffba608bf883/provenance')
OUT=Path('/tmp/p196_phase25_head_states_static_review_18ea3cd7');OUT.mkdir()
BASE=Path('/tmp/p196_completion25_terminal_51714347724/extracted_metadata/lean')
CORE=Path('/tmp/p196_accepted380_intake_preparation/frozen/accepted380_core.json')
H=lambda b:hashlib.sha256(b).hexdigest()
def snap(p,rel,expected=None):
 b=p.read_bytes()
 if expected is not None: assert H(b)==expected,(str(p),H(b),expected)
 q=OUT/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 return {'path':rel,'source_path':str(p),'sha256':H(b),'bytes':len(b)}
src=snap(ROOT/'phase25_head_states_candidate/RootEightPhaseTwentySevenHeads.lean','source/RootEightPhaseTwentySevenHeads.lean','18ea3cd70fc516b4f0df240fe3656f3f685303ed504fee67802078915ff402d5')
s=(OUT/src['path']).read_text()
names=['phase28_head_states','phase26_head_states','phase25_twenty_nine_head_states','returning_phase12_two_phase25_head_states']
assert re.findall(r'^theorem\s+(\w+)',s,re.M)==names
assert re.findall(r'^#print axioms\s+(\S+)',s,re.M)==names
assert re.findall(r'^import\s+(\S+)',s,re.M)==['P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFiveHeadExclusion']
assert 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in s
assert 'set_option autoImplicit false' in s and 'set_option Elab.async false' in s
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|conv_lhs|by_contra)\b',s)
pending=[]
for directory,name,pin in [('phase25_head_exclusion_candidate','RootEightPhaseTwentyFiveHeadExclusion.lean','04242455434abd1f7c3f3bf6b655db4e191309c98ecdc55f4b4c96c6c73731ae'),('phase27_thirty_one_source_candidate','RootEightPhaseTwentyEightPrefix.lean','759a5ca20e3e226b10616d7c46db760970e162356ad34a4083eaed89466cb002'),('phase27_thirty_one_source_candidate','RootEightPhaseTwentyEightPhysical.lean','7dbde40cd6cdebe24165dfa4591e68536d7774d1f9842844626850ea9ac80a0d'),('phase23_twenty_seven_source_candidate','RootEightPhaseTwentyFourPrefix.lean','332735d3aba112413259ee0c01e2c109734635c47b0a0a15019c1764cc788dd1'),('phase23_twenty_seven_source_candidate','RootEightPhaseTwentyFourPhysical.lean','5edc77a1b89b85116195b3f6a1f59332d6ca4dce0d7087ff309778e1894fc987')]:
 pending.append(snap(ROOT/directory/name,'pending/'+name,pin))
assert H(CORE.read_bytes())=='3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
core={r['module']:r for r in json.loads(CORE.read_bytes())['pairs']}
accepted=[]
for module in ['P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic','P196.N152CarrySeparation.NeutralRunInverse','P196.UniformCapAccounting.LeftPhase']:
 row=core[module];rec=snap(BASE/(module.replace('.','/')+'.lean'),'accepted_API/'+module.replace('.','/')+'.lean.txt',row['source_sha256']);accepted.append({'tuple':row,'snapshot':rec})
parent_review=snap(Path('/tmp/p196_phase25_head_exclusion_static_review_04242455/review.json'),'prior_reviews/boundary_exclusion.json','3baa6b050f2388e59b5039118dd8d6b26290b29f9db9a03c4bcdc5138bbb2085')
raw_review=snap(ROOT/'phase27_thirty_raw_static_review_759a/review.json','prior_reviews/phase27_thirty_raw.json','94e17070b37b22eb9c171bc6b06d9f034c485b73e15258e48c3def154b555df6')
bindings={'schema':'p196-phase25-head-states-source-bindings/v1','source':src,'endpoints':['UniformCapLeftTailDynamics.'+n for n in names],'accepted380_core_sha256':H(CORE.read_bytes()),'accepted_API':accepted,'pending_sources':pending,'prior_reviews':[parent_review,raw_review],'classification':'Six rows are necessary same-word states, not realizations. No arithmetic enumeration or Lean proof was executed.','object_bytes_read':0}
(OUT/'dependency_bindings.json').write_text(json.dumps(bindings,indent=2,sort_keys=True)+'\n')
report={'status':'PASS_SOURCE_HASH_HEADERS_AND_API_BINDINGS_DATA_ONLY','modules':1,'endpoints':4,'pending_source_snapshots':5,'accepted_API_source_snapshots':3,'compiler_calls':0,'checker_calls':0,'numeric_or_cap_queries':0,'finite_enumerations':0,'adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'object_bytes_read':0,'source_mutations':0}
(OUT/'validation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
(OUT/'validate_source_data.py').write_bytes(Path(__file__).read_bytes())
print(json.dumps({'directory':str(OUT),'dependency_bindings_sha256':H((OUT/'dependency_bindings.json').read_bytes()),'validation_sha256':H((OUT/'validation.json').read_bytes())}))
