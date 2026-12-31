"""Extend exact127 accepted custody by the core's actual four gates inside a partial context."""
import importlib.util,json
from pathlib import Path
PINS=json.loads(r'''{
  "base_helper": {
    "bytes": 24173,
    "sha256": "90348e848e0f5b94eb6768f7f38ecefbd542533d3074f31a32c663a9a978e6b0",
    "git_blob": "415a79027c1212b0566ad4b2f509af3edf55dfbe"
  },
  "base_config": {
    "bytes": 361738,
    "sha256": "8bc60d8a639aa29219b487efbf3856ee4fb6529d7af34fd4e551ecf3362f65d5",
    "git_blob": "0624e6949bc75dffdf46acd0fe445aed1e9d6ff2"
  },
  "base_inventory": {
    "bytes": 666977,
    "sha256": "73dc038a41335ec4785f3ce3353fab2be08dd7953ae65377fcd86914aeaffe10",
    "git_blob": "553d8a8bdab54099efeff228d435584934c8885c"
  },
  "base_manifest": {
    "bytes": 210812,
    "sha256": "79bffb82e7ae7036f5ca5c68337b3288ebd76e1954262d856737378a61632be1",
    "git_blob": "f903938f0c5aca0bccc926eb191dc1dd1c07fd8b"
  },
  "publication": {
    "bytes": 13456,
    "sha256": "55f18368ca147e9ddc81ead5470e540e24df925750fa114d1fd03946fb5a04fa",
    "git_blob": "2c91a9f7f8acacbebf5a209203eff647b85e472d"
  },
  "outcome": {
    "bytes": 179847,
    "sha256": "1206d87a3af64904f2a228d510fc7e2b0d760dafa9bffa1d18d7944a3428b133",
    "git_blob": "79e79568c8aea8b2a7075bc35a8cd4b78dc03c86"
  },
  "registry": {
    "bytes": 2432,
    "sha256": "b2db79eecf71aca286a7f69394424d16c03a0f54259919b31756fd1b62bbde18",
    "git_blob": "32c520786b255c51ea567b06d02d72b2387a5688"
  },
  "capture": {
    "bytes": 2640,
    "sha256": "34cc17e0b7ac55eca2dfce2468134c9fd8201fa12a4982bd7d781f602604508b",
    "git_blob": "2d57bc7d93d4708ed5045507f5c0e39ec9cf59e7"
  },
  "thin_failure": {
    "bytes": 176155,
    "sha256": "3123250f6a73b98b471ed027c9419ffb322db462aa7ba68fd3b335b0bb29a17d",
    "git_blob": "56ccf0f3e394ee95b6d9da33426a78ba9e9d98d1"
  }
}''')
CORE='P196.Direct196Overflow.BSixFourteenFifteenBoundary'
THIN='P196.Direct196Overflow.BThirteenNineElevenBoundary'
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    W,R=Path(W),Path(R);D=W/'input/inherited_boundary';Q=W/'input/accepted_core'
    def check(v,m):need(bool(v),'partial boundary core authority: '+m)
    def read(p,wanted):
        b=p.read_bytes();exact(b,wanted);return b
    oldC=json.loads(read(D/'controls/config.json',PINS['base_config']))
    oldP=json.loads(read(D/'input/providers.json',PINS['base_inventory']))
    read(D/'controls/manifest.json',PINS['base_manifest'])
    binding=C['provider_authority']
    check(binding['inherited_root']=='input/inherited_boundary'
        and binding['exact_parent_roots']=={'core':'input/accepted_core'}
        and binding['accepted_dependency_rebuilds']==binding['accepted_dependency_replays']==C['accepted_proof_replays']==0,'owned metadata and no accepted proof calls')
    check(len(binding['inherited_helpers'])==1 and normal(binding['inherited_helpers'][0])==PINS['base_helper'],'literal base helper binding')
    helper=D/'controls/provider_authority.py';read(helper,PINS['base_helper'])
    spec=importlib.util.spec_from_file_location('boundary_literal127_provider_authority',helper)
    old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    old.verify_provider_authority(oldC,oldP,D,R,L,K,exact,need,sha,pin)
    check(len(oldP['providers'])==127 and len(P['providers'])==128
        and all(P['providers'].get(n)==row for n,row in oldP['providers'].items())
        and set(P['providers'])-set(oldP['providers'])=={CORE},'127 entire original rows plus one accepted core')
    check(all(C[k]==P[k]==oldC[k]==oldP[k] for k in ('runtime','limits','allowed_axioms'))
        and C['runtime_paths']==oldC['runtime_paths'],'literal runtime/resource/axiom policy')
    check(str(L)==oldC['runtime_paths']['compiler'] and str(K)==oldC['runtime_paths']['checker'],'same compiler/checker paths')
    check(sha(L)==C['runtime']['compiler_sha256'] and sha(K)==C['runtime']['checker_sha256'],'same runtime bytes')
    publication=json.loads(read(Q/'publication_map.json',PINS['publication']))
    check(isinstance(publication,list) and len(publication)==26 and len({x['relative_path'] for x in publication})==26,'complete actual26 publication')
    for row in publication:
        check(row['remote_blob']==row['git_blob'] and row['whole_body_readback'] is True,'physical original publication status')
        read(Q/row['relative_path'],row)
    capture=json.loads(read(Q/'capture.json',PINS['capture']))
    check(capture['schema']=='p196.root104.boundary-core.partial-context-capture.v1'
        and capture['status']=='CORE_FOUR_GATE_ACCEPTANCE_THIN_STRICT_FAILED'
        and capture['accepted_modules']==[CORE] and capture['unaccepted_modules']==[THIN],'actual partial context')
    check(capture['whole_context_completion_exists'] is False and capture['completion_imputed'] is False
        and capture['core_replays_by_capture']==capture['native_actions_by_capture']==0
        and not (Q/'completion.json').exists(),'no completion invented')
    O=Q/'attempts/BSixFourteenFifteenBoundary/attempt01'
    o=json.loads(read(O/'outcome.json',PINS['outcome']))
    registry=json.loads(read(Q/'accepted.json',PINS['registry']))
    check(set(registry)=={CORE},'literal partial accepted registry')
    accepted=registry[CORE]
    check(o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['module']==CORE and o['all_actions']==4
        and [x['name'] for x in o['actions']]==list(ACTIONS),'actual four-gate core acceptance')
    check(o['source']==accepted['source'] and o['audit']==accepted['audit'] and o['object']==accepted['object']
        and accepted['axioms']==o['axioms'],'complete core source/audit/object/axiom join')
    check(normal(o['contract'])==PINS['base_config'] and normal(o['control_manifest'])==PINS['base_manifest']
        and normal(o['input_closure'])==PINS['base_inventory'],'original exact controller custody')
    check(o['source']==oldC['targets'][0]['source'] and o['audit']==oldC['targets'][0]['audit']
        and oldC['targets'][0]['module']==CORE and o['imports']==oldC['targets'][0]['imports'],'selected original core contract')
    check(o['runtime']==C['runtime'] and o['historical_qualifications']==oldC['historical_boundaries']
        and o['accepted_dependency_compilation'] is False and o['accepted_dependency_replay'] is False
        and o['p196_status']=='UNDECIDED','original acceptance qualifications literal')
    check(o['full_theorem_assertions']==accepted['full_theorem_assertions']==5
        and o['definition_signatures']==accepted['definition_signatures']==2
        and o['axiom_endpoint_count']==accepted['axiom_endpoint_count']==len(o['endpoints'])==7,'actual core full5/two predicates/seven endpoints')
    check(o['endpoints']==oldC['targets'][0]['endpoints']==o['source_endpoints']
        and set(o['axioms'])==set(o['endpoints'])
        and all(set(xs)<=set(C['allowed_axioms']) for xs in o['axioms'].values()),'all actual permitted endpoint axioms')
    source=read(O/'selected_source.lean',o['source']);read(O/'selected_audit.lean',o['audit'])
    root=Path(o['control_manifest']['path']).parent.parent
    object_path=root/'stage/lib'/Path(CORE.replace('.','/')+'.olean')
    source_path=root/'stage/sources'/Path(CORE.replace('.','/')+'.lean')
    original_attempt=root/'stage/attempts/BSixFourteenFifteenBoundary/attempt01'
    expected=[
        [str(L),'-j1','-DwarningAsError=true','-o',str(object_path),str(source_path)],
        [str(K),CORE],
        [str(L),'-j1','-DwarningAsError=true',str(original_attempt/'ImportedAudit.lean')],
        [str(L),'-j1','-DwarningAsError=true',str(original_attempt/'selected_audit.lean')]]
    utility=W/'controls/reference_gate_utility.py'
    check(sha(utility)==C['utility']['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9','unchanged log parser utility')
    uspec=importlib.util.spec_from_file_location('partial_core_log_parser_only',utility)
    u=importlib.util.module_from_spec(uspec);uspec.loader.exec_module(u)
    for i,a in enumerate(o['actions']):
        ap=O/(a['name']+'.json');lp=O/(a['name']+'.log')
        check(json.loads(ap.read_bytes())==a and sha(lp)==a['log_sha256'],'whole original action/log '+a['name'])
        check(a['status']=='passed' and a['exit_code']==0 and a['wall_timeout'] is False
            and a['cpu_limit_seconds']==a['wall_limit_seconds']==1200
            and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1'
            and a['cpu_affinity']==[7],'original action limits and success '+a['name'])
        check(a['command']==expected[i] and a['cwd']==str(root/'stage/sources')
            and a['LEAN_PATH']==str(root/'stage/lib'),'original same-object command '+a['name'])
        if i in (0,2,3):check(u.audit_axioms(lp.read_text(),o['endpoints'])==o['axioms'],'original full axiom log '+a['name'])
    check((O/'ImportedAudit.lean').read_text()=='import '+CORE+'\n'+''.join('#print axioms '+e+'\n' for e in o['endpoints']),'exact imported audit content')
    failure=json.loads(read(Q/'attempts/BThirteenNineElevenBoundary/attempt01/outcome.json',PINS['thin_failure']))
    check(failure['status']=='FAILED_PRESERVED' and failure['module']==THIN
        and len(failure['actions'])==1 and failure['actions'][0]['name']=='strict-build'
        and failure['actions'][0]['exit_code']==1,'later thin failure preserved')
    for key,p in [('original_registry',PINS['registry']),('core_outcome',PINS['outcome']),('thin_failure',PINS['thin_failure'])]:
        check(normal(capture[key])==p,'original capture '+key)
    check(normal(capture['core_object'])==normal(o['object']),'raw object capture identity')
    read(Q/'objects/BSixFourteenFifteenBoundary.olean.zlib.b64',capture['core_object_carrier'])
    core=dict(source=o['source'],audit=o['audit'],object=o['object'],imports=o['imports'],
        verification_status='SCOPED_RESEARCH_ACCEPTANCE',
        origin='ACTUAL_FOUR_GATE_TARGET_ACCEPTANCE_IN_PARTIAL_BOUNDARY_CONTEXT',
        original_accepted_record=accepted,acceptance=dict(kind='ACTUAL_FOUR_GATES_PARTIAL_CONTEXT',
        outcome=PINS['outcome'],registry=PINS['registry'],original_manifest=PINS['base_manifest'],
        publication_map=PINS['publication'],completion=None,whole_context_completion=False))
    check(P['providers'][CORE]==core,'entire added core provider row')
    read(R/'sources'/Path(CORE.replace('.','/')+'.lean'),o['source'])
    read(R/'lib'/Path(CORE.replace('.','/')+'.olean'),o['object'])
    retained=C['retained_acceptances']
    check(set(retained)=={CORE},'only one newly retained core acceptance')
    r=retained[CORE]
    for key,p in [('outcome',PINS['outcome']),('registry',PINS['registry']),('contract',PINS['base_config']),
                  ('manifest',PINS['base_manifest']),('publication',PINS['publication'])]:
        check(normal(r[key])==p,'retained exact '+key)
    check(r['completion'] is None and r['whole_context_completion'] is False
        and r['source']==o['source'] and r['audit']==o['audit'] and r['object']==o['object'],'retained original object, no global completion')
    for row in r['files']:read(W/row['relative_path'],row)
    check(len(r['actions'])==4,'four retained action descriptors')
    for item,a in zip(r['actions'],o['actions']):
        check(json.loads(read(W/item['record']['relative_path'],item['record']))==a,'retained action record')
        read(W/item['log']['relative_path'],item['log'])
    check(C['historical_boundaries']==dict(inherited127=oldC['historical_boundaries'],additive_core_four_gates=1,
        original_partial_context_preserved=True,whole_context_completion_imputed=False,
        historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),'literal inherited qualifications')
    return dict(status='BOUND_LITERAL127_PLUS_ACTUAL_PARTIAL_CORE_FOUR_GATES',providers=128,
        native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,whole_context_completion_imputed=False)
