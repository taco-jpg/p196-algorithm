from pathlib import Path
import hashlib,json,re,difflib
P=Path('/workspace/scratch/ffba608bf883/provenance/phase23_twenty_seven_source_candidate')
O=Path('/tmp/p196_phase23_twenty_seven_static_review_3327_5edc');O.mkdir()
B=Path('/tmp/p196_completion25_terminal_51714347724/extracted_metadata/lean')
H=lambda b:hashlib.sha256(b).hexdigest()
def snap(p,rel):
 b=p.read_bytes();q=O/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 return {'path':rel,'sha256':H(b),'bytes':len(b)}
raw=P/'RootEightPhaseTwentyFourPrefix.lean';phy=P/'RootEightPhaseTwentyFourPhysical.lean';old=P/'RootEightPhaseTwentyFourPhysical.lean.original'
assert H(raw.read_bytes())=='332735d3aba112413259ee0c01e2c109734635c47b0a0a15019c1764cc788dd1'
assert H(phy.read_bytes())=='5edc77a1b89b85116195b3f6a1f59332d6ca4dce0d7087ff309778e1894fc987'
assert H(old.read_bytes())=='76139a4dd925dd710d231dd0cd4c506e71fb3c79c13ee70032876cb88c65d1a5'
before=old.read_text();after=phy.read_text();a='    simp [hz,exitCarry] at hc';z='    simp [hz,exitCarry] at hr'
assert before.count(a)==1 and before.replace(a,z)==after
snap(old,'history/physical_before_76139a4d.lean.txt')
(O/'history/proof_only.diff').write_text(''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile='before/RootEightPhaseTwentyFourPhysical.lean',tofile='after/RootEightPhaseTwentyFourPhysical.lean')))
sources=[]
for p,namespace,names in [(raw,'UniformCapLeftTailDynamics.PhaseTwentyFourPrefix',['phase23_ten_prefix','phase25_four_prefix','phase24_two_prefix','phase26_eight_prefix']),(phy,'UniformCapLeftTailDynamics',['returning_phase23_twenty_seven_prefix','returning_phase12_two_twenty_seven_trace'])]:
 s=p.read_text();decls=re.findall(r'^theorem\s+(\w+)',s,re.M);prints=re.findall(r'^#print axioms\s+(\S+)',s,re.M)
 assert decls==names and set(prints)==set(names) and len(prints)==len(names)
 assert not re.search(r'\b(sorry|admit|unsafe|native_decide|conv_lhs|by_contra)\b',s)
 assert 'set_option autoImplicit false' in s and 'set_option Elab.async false' in s
 sources.append({**snap(p,'sources/'+p.name),'module':'P196.UniformCapLeftTailDynamics.'+p.stem,'imports':re.findall(r'^import\s+(\S+)',s,re.M),'endpoints':[namespace+'.'+n for n in prints]})
corepath=Path('/tmp/p196_accepted380_intake_preparation/frozen/accepted380_core.json')
assert H(corepath.read_bytes())=='3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
core={r['module']:r for r in json.loads(corepath.read_bytes())['pairs']}
accepted=[]
for module in ['P196.UniformCapGluing.Core','P196.UniformCapAccounting.LeftPhase','P196.N152CarrySeparation.NeutralRunInverse','P196.N76LiteralBridge.Adapter','P196.N76WidthFourExclusion.WidthFourFrames','P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix','P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix']:
 p=B/(module.replace('.','/')+'.lean');assert H(p.read_bytes())==core[module]['source_sha256'];accepted.append(core[module]);snap(p,'accepted_API/'+module.replace('.','/')+'.lean.txt')
literal=(B/'P196/N76WidthFourExclusion/WidthFourFrames.lean').read_text()
rows=re.findall(r'^  \{ lowIn :=.*\},?$',literal,re.M);assert len(rows)==76
def fields(row):return dict(re.findall(r'(\w+) := (\[[^\]]*\]|true|false|\d+)',row))
frames={str(i):fields(rows[i]) for i in [13,17,23,24,25,26]}
for a,b in [('23','17'),('25','13')]:
 for key in ['lowIn','highLeft0','highLeft1','prefix0','prefix1','targetLeft']:assert frames[a][key]==frames[b][key]
 for key in ['highRight0','highRight1','targetRight']:
  assert re.fullmatch(r'\[\d+\]',frames[a][key]) and re.fullmatch(r'\[\d+\]',frames[b][key])
for k,v in {'lowIn':'0','highLeft0':'[1]','highLeft1':'[2]','highRight0':'[]','highRight1':'[]','targetLeft':'[]'}.items():assert frames['24'][k]==v
for k,v in {'lowIn':'0','highLeft0':'[9]','highLeft1':'[0]','highRight0':'[]','highRight1':'[]','targetLeft':'[]','prefix0':'false','prefix1':'true'}.items():assert frames['26'][k]==v
pending=Path('/workspace/scratch/ffba608bf883/provenance/phase19_head_source_candidate/RootEightPhaseNineteenHeadPhysical.lean')
pending_pin=snap(pending,'pending/'+pending.name)
bindings={'schema':'p196-phase23-27-static-source-bindings/v1','sources':sources,'accepted380_core_sha256':H(corepath.read_bytes()),'accepted_API':accepted,'pending_predecessor':pending_pin,'literal_frames':frames,'frame_alias_comparison':'Source fields only; leftFrame overwrites the differing scalar-pad values while preserving equal singleton lengths. No forward query or Lean reduction executed.','object_bytes_read':0}
(O/'dependency_bindings.json').write_text(json.dumps(bindings,indent=2,sort_keys=True)+'\n')
report={'status':'PASS_SOURCE_HASH_API_AND_LITERAL_FIELD_DATA_ONLY','sources':2,'endpoints':6,'sole_delta':'Physical nil-case contradiction uses the actual reverse guard hr instead of the tautological forward hc.','compiler_calls':0,'checker_calls':0,'numeric_or_cap_queries':0,'adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'object_bytes_read':0,'source_mutations':0}
(O/'validation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
(O/'validate_source_data.py').write_bytes(Path(__file__).read_bytes())
print(json.dumps({'directory':str(O),'bindings_sha256':H((O/'dependency_bindings.json').read_bytes()),'validation_sha256':H((O/'validation.json').read_bytes()),'pending':pending_pin}))

