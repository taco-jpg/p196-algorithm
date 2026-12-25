from pathlib import Path
import json,hashlib,re
P=Path('/workspace/scratch/ffba608bf883/provenance');S=P/'phase12_thirteen_prefix_candidate';D=Path('/tmp/p196_phase12_thirteen_static_review_cbb1d59d_e287c108');L=P/'completion23_terminal_51701830893/increment/original_artifact/lean'
H=lambda b:hashlib.sha256(b).hexdigest();E=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
corefile=P/'accepted352_intake_preparation/frozen/accepted352_core.json';core=json.loads(corefile.read_bytes());assert H(corefile.read_bytes())=='bf74f3f68e72b78098d356a1d29288ca2ca94ff83902f8f65c540a2f4ebfa405';by={r['module']:r for r in core['pairs']}
manifest=json.loads((S/'manifest.json').read_bytes());reg=json.loads((S/'registry.json').read_bytes());rows=[]
for r in manifest['modules']:
 b=(S/r['path']).read_bytes();assert H(b)==r['source_sha256'] and len(b)==r['source_bytes'];text=b.decode();assert re.findall(r'^import (\S+)',text,re.M)==r['imports'];eps=re.findall(r'^#print axioms (\S+)',text,re.M);assert [e.rsplit('.',1)[-1] for e in r['endpoints']]==eps
 assert 'set_option autoImplicit false' in text and 'set_option Elab.async false' in text
 assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b',text) and not re.search(r'^\s*(axiom|opaque|#eval|#reduce)\b',text,re.M)
 (D/r['path']).write_bytes(b);rows.append({**r,'exact_source_readback':True,'local_path':str(S/r['path'])})
assert reg['modules']==[r['module'] for r in rows] and reg['endpoints']==[e for r in rows for e in r['endpoints']] and reg['endpoint_modules']=={e:r['module'] for r in rows for e in r['endpoints']};assert len(rows)==2 and len(reg['endpoints'])==3;assert H((S/'registry.json').read_bytes())==manifest['registry_sha256']
mods=['P196.UniformCapGluing.Core','P196.N152CarrySeparation.NeutralRunInverse','P196.UniformCapAccounting.LeftPhase','P196.N76LiteralBridge.Adapter','P196.N76WidthFourExclusion.WidthFourFrames','P196.N152CarrySeparation.RenewalPrefixBarrier','P196.N152CarrySeparation.SevenFrameLiteralBridge','P196.N152CarrySeparation.TraceExit','P196.N152CarrySeparation.CarrySeparation','P196.UniformCapAccounting.Charge']
deps=[]
for m in mods:
 r=by[m];f=L/(m.replace('.','/')+'.lean');b=f.read_bytes();assert H(b)==r['source_sha256'];deps.append({**r,'source_utf8_bytes':len(b),'source_path':str(f),'source_bytes_read_and_matched':True,'object_bytes_read':False})
(D/'dependency_bindings.json').write_bytes(E({'accepted352_core_sha256':H(corefile.read_bytes()),'direct_accepted_modules':mods[:3],'support_source_bindings':deps,'pending_import':'P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix','object_files_read':0,'proof_calls':0}))
(D/'source_readbacks.json').write_bytes(E({'schema':'p196-phase12-thirteen-static-readbacks/v1','status':'EXACT_SOURCES_AND_METADATA_MATCH','manifest_sha256':H((S/'manifest.json').read_bytes()),'registry_sha256':H((S/'registry.json').read_bytes()),'source_bindings':rows,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'source_mutations':0}))
for n in ['manifest.json','registry.json']:(D/n).write_bytes((S/n).read_bytes())
print(json.dumps({'status':'EXACT_SOURCE_DATA_CHECKS_PASS','sources':len(rows),'endpoints':len(reg['endpoints']),'support_sources':len(deps),'dependency_bindings_sha256':H((D/'dependency_bindings.json').read_bytes()),'source_readbacks_sha256':H((D/'source_readbacks.json').read_bytes()),'compiler_calls':0,'checker_calls':0,'queries':0}))
