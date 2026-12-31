"""Pure99 authority adapter: literal inherited97 validator plus two original acceptances.
No Lean/checker invocation, provider rebuild, replay, restoration, or object read.
The caller separately verifies current stage bytes through its unchanged input checks.
"""
from pathlib import Path
import json,re

PARENTS=(('61414','P196.Direct196Overflow.BSixFourteenFourteenReturn',2,2),
         ('1518','P196.Direct196Overflow.BFifteenEightFamilyReturn',4,2))
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
HELPER_PIN=dict(bytes=10171,sha256='4d8886e927fbbdd302c683a8f41019d74c7ac45921e7759d0cf714f0ab6b75cd',git_blob='62e4ddad9f6e935e0cffa9551d1a61e9d7f59ce1')

def normal(p):
    return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    W=Path(W)
    authority=C['provider_authority']
    expected_roots={tag:'input/accepted'+tag for tag,_,_,_ in PARENTS}
    need(authority['inherited_root']=='input/inherited61414' and authority['exact_parent_roots']==expected_roots,'fixed authority roots changed')
    need(authority['accepted_dependency_rebuilds']==authority['accepted_dependency_replays']==0,'new provider proof action claimed')
    need(len(P['providers'])==99 and set(C['retained_acceptances'])=={m for _,m,_,_ in PARENTS},'exact99/two-parent boundary changed')
    need(C['historical_boundaries']==dict(original84=84,additional_historical=13,additional_scoped_parents=2,original_historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),'historical qualification changed')

    def owned(relative):
        relative=Path(relative)
        need(not relative.is_absolute() and '..' not in relative.parts,'non-owned authority path')
        p=W/relative
        need(p.is_file() and not p.is_symlink(),'missing or symbolic authority file '+str(relative))
        return p
    def descriptor(e):
        p=owned(e['relative_path']);b=p.read_bytes();exact(b,e);return p,b
    def frozen(manifest,relative,b):
        rows=[x for x in manifest['files'] if x['relative_path']==relative]
        need(len(rows)==1,'missing or duplicate original manifest binding '+relative)
        exact(b,rows[0])

    D=W/authority['inherited_root']
    C97=json.loads((D/'controls/config.json').read_bytes())
    b97=(D/'input/providers.json').read_bytes()
    need(normal(pin(D/'input/providers.json'))['git_blob']=='17282469929399b245590098bdad5769f8f18c3a','exact inherited97 inventory changed')
    P97=json.loads(b97)
    need(len(P97['providers'])==97 and set(P['providers'])-set(P97['providers'])=={m for _,m,_,_ in PARENTS},'97 plus two parent partition changed')
    need(all(P['providers'].get(m)==row for m,row in P97['providers'].items()),'original97 provider record changed')
    need(all(C[k]==C97[k] and P[k]==P97[k] for k in ('runtime','limits','allowed_axioms')),'runtime limits or axioms differ from inherited97')
    need(C['original_runtime_manifest']==C97['original_runtime_manifest'] and C['runtime_paths']==C97['runtime_paths'],'original runtime binding changed')
    helper_path=D/'controls/subset_authority.py'
    helper=helper_path.read_bytes();exact(helper,HELPER_PIN)
    need(len(authority['inherited_helpers'])==1,'inherited helper selection changed')
    listed_path,listed_bytes=descriptor(authority['inherited_helpers'][0])
    need(listed_path==helper_path and listed_bytes==helper,'literal97 helper descriptor changed')
    M97=json.loads((D/'controls/manifest.json').read_bytes())
    for relative in ('controls/config.json','input/providers.json','controls/subset_authority.py'):
        frozen(M97,relative,(D/relative).read_bytes())
    PORT=json.loads((D/'input/portable136.json').read_bytes())
    OLD=json.loads((D/'input/original84.json').read_bytes())
    need(all(P97['providers'].get(m)==row for m,row in OLD['providers'].items()),'original84 literal partition differs')
    inherited_namespace={'__name__':'p196_literal97_authority','__file__':str(helper_path)}
    exec(compile(helper,str(helper_path),'exec'),inherited_namespace)
    inherited_namespace['verify_subset_authority'](C97,P97,PORT,OLD,D,R,L,K,exact,need,sha,pin)

    for tag,module,full,definitions in PARENTS:
        parent_root=W/expected_roots[tag]
        retained=C['retained_acceptances'][module]
        files={e['relative_path']:e for e in retained['files']}
        need(len(files)==len(retained['files']) and all(Path(e).is_relative_to(Path(expected_roots[tag])) for e in files),'parent owned-file selection changed')
        for e in retained['files']:descriptor(e)
        bodies={}
        for key,relative in [('contract','controls/config.json'),('manifest','controls/manifest.json'),('registry','stage/accepted.json'),('completion','stage/completion.json')]:
            p,b=descriptor(retained[key]);need(p==parent_root/relative,'parent '+key+' locator differs');bodies[key]=b
        config=json.loads(bodies['contract']);manifest=json.loads(bodies['manifest'])
        registry=json.loads(bodies['registry']);completion=json.loads(bodies['completion'])
        need(set(registry)=={module},'original parent registry expanded')
        record=registry[module];row=P['providers'][module]
        need(row['original_accepted_record']==record,'literal original accepted record differs')
        for key in ('source','audit','object'):
            need(normal(row[key])==normal(record[key])==normal(retained[key]),'parent '+key+' identity differs')
        for key in ('registry','outcome','completion'):
            need(normal(row['evidence'][key])==normal(retained[key]),'author parent evidence differs')
        target=config['targets'][0]
        need(len(config['targets'])==1 and target['module']==module and config['retained_acceptances']=={},'original parent scope differs')
        need(config['limits']==C['limits'] and config['runtime']==C['runtime'] and config['allowed_axioms']==C['allowed_axioms'],'parent runtime/limits differ')
        need(config['accepted_proof_replays']==0 and manifest['accepted_dependency_replays']==manifest['accepted_dependency_rebuilds']==0,'parent reused proofs')
        need((manifest['provider_count'],manifest['target_count'],manifest['graph_count'])==(97,1,98),'parent original graph differs')
        parent_providers=(parent_root/'input/providers.json').read_bytes()
        need(parent_providers==b97,'parent original97 inventory differs')
        for relative,b in [('controls/config.json',bodies['contract']),('input/providers.json',parent_providers)]:frozen(manifest,relative,b)
        for key,relkey in [('source','source_path'),('audit','audit_path')]:
            p=parent_root/target[relkey];b=p.read_bytes();exact(b,row[key]);frozen(manifest,target[relkey],b)
        source=(parent_root/target['source_path']).read_text()
        need(re.findall(r'^import (\S+)',source,re.M)==row['imports']==target['imports'],'parent source import tuple differs')
        op,ob=descriptor(retained['outcome']);o=json.loads(ob)
        attempt=parent_root/'stage/attempts'/module.rsplit('.',1)[1]/'attempt01'
        need(op==attempt/'outcome.json' and o['module']==module and o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4,'parent complete acceptance missing')
        need((o['historical_provider_count'],o['additional_historical_provider_count'],o['retained_native_provider_count'],o['active_provider_count'])==(84,13,0,97),'parent historical boundary changed')
        need(o['accepted_dependency_compilation'] is False and o['accepted_dependency_replay'] is False and o['old_intake_actions']==0,'parent accepted proof work was repeated')
        need(o['runtime']==C['runtime'] and o['imports']==row['imports'],'parent outcome runtime/imports differ')
        for key in ('source','audit','object'):need(normal(o[key])==normal(record[key]),'parent outcome '+key+' differs')
        for key,bodykey in [('contract','contract'),('control_manifest','manifest')]:exact(bodies[bodykey],o[key])
        exact(parent_providers,o['input_closure'])
        need(tuple(x['name'] for x in o['actions'])==ACTIONS and len(retained['actions'])==4,'four original parent gates incomplete')
        summaries=[]
        for action,refs in zip(o['actions'],retained['actions']):
            ap,ab=descriptor(refs['record']);lp,lb=descriptor(refs['log'])
            need(ap==attempt/(action['name']+'.json') and lp==attempt/(action['name']+'.log'),'original action/log path changed')
            need(json.loads(ab)==action,'complete original action record differs')
            need(action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False,'original parent action not passed')
            need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1','original parent action limits changed')
            need(sha(lp)==action['log_sha256'],'original parent log differs')
            summaries.append({k:action[k] for k in ('name','exit_code','status','log_sha256')})
        need(summaries==row['evidence']['original_actions'],'author original four-gate summaries differ')
        need(o['axioms']==record['axioms'] and set(o['axioms'])==set(target['endpoints']) and all(set(xs)<=set(C['allowed_axioms']) for xs in o['axioms'].values()),'parent axiom endpoint evidence differs')
        need(o['endpoints']==o['source_endpoints']==target['endpoints'],'parent source/audit endpoint list differs')
        need((o['full_theorem_assertions'],o['definition_signatures'],o['axiom_endpoint_count'])==(full,definitions,full+definitions),'parent outcome endpoint counts differ')
        need(completion['status']=='SCOPED_RESEARCH_ACCEPTANCE' and completion['targets']==[module] and completion['successful_proof_actions']==4,'original completion incomplete')
        need((completion['full_theorem_assertions'],completion['definition_signatures'],completion['definition_body_assertions'],completion['axiom_endpoint_count'])==(full,definitions,definitions,full+definitions),'original completion full audit differs')
        exact(bodies['registry'],completion['accepted_registry']);exact(bodies['manifest'],completion['control_manifest'])
        need(completion['accepted_dependency_compilations']==completion['accepted_dependency_replays']==0,'parent completion replay boundary differs')
        if tag=='61414':
            need(bodies['contract']==(D/'controls/config.json').read_bytes() and bodies['manifest']==(D/'controls/manifest.json').read_bytes(),'inherited97 original authority does not match accepted61414')
    return dict(status='EXACT_ORIGINAL_97_PLUS_TWO_ACCEPTANCES_VERIFIED_READ_ONLY',providers=99,inherited_historical=97,scoped_parents=2,native_actions=0,provider_object_reads=0,accepted_rebuilds=0,accepted_replays=0)
