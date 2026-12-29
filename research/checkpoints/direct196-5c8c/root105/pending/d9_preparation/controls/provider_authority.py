"""Pure D9 custody join: unchanged132/127 verifiers, exact135 union, three actual parents.

No compiler, checker, provider object decoder, old runner or old common is invoked.
The accepted boundary core is qualified at target level inside its partially failed
original batch; the sibling thin must have a distinct complete actual acceptance.
"""
import hashlib,json,re
from pathlib import Path,PurePosixPath

TARGETS=('P196.Direct196Overflow.BSixFourteenFifteenFourthSelected',
         'P196.Direct196Overflow.BThirteenNineElevenFourthSelected')
PARENTS={'fourth':'P196.Direct196Overflow.BSixFourteenFifteenFourth',
         'boundary':'P196.Direct196Overflow.BSixFourteenFifteenBoundary',
         'thin':'P196.Direct196Overflow.BThirteenNineElevenBoundary'}
ROOTS={'fourth':'input/inherited_fourth','boundary':'input/inherited_boundary',
       'thin':'input/accepted_boundary_thin'}
COUNTS={'fourth':(132,6,2),'boundary':(127,5,2),'thin':(128,2,1)}
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
PLAN=dict(bytes=798028,sha256='f406e70d196e583f3af388173478196b495ce4ff5852d413734efac103865b24',git_blob='3bc61e7f1ca350e4b5b5a2282e8c74c24b8bb0eb')
COMPAT=dict(bytes=19073,sha256='4d99d22145b96bf68c866c25e7849f433e6909180a59859f181d5fd678ae83bb',git_blob='7890734af27919650794d6bcb02ed0417dd70689')

def normal(p):
    return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    W=Path(W)
    def require(value,message):
        need(bool(value),'D9 authority: '+message)
        if not value:raise ValueError(message)
    def owned(relative):
        require(isinstance(relative,str) and bool(relative),'empty metadata path')
        rel=PurePosixPath(relative)
        require(not rel.is_absolute() and '..' not in rel.parts and '\\' not in relative,'metadata path escape')
        p=W
        for part in rel.parts:
            p=p/part;require(not p.is_symlink(),'metadata symlink')
        return p
    def read(pointer):
        b=owned(pointer['relative_path']).read_bytes();exact(b,pointer);return b
    def load(pointer):return json.loads(read(pointer))
    def exact_json(relative,expected):
        raw=owned(relative).read_bytes();exact(raw,expected);return json.loads(raw)
    binding=C['provider_authority']
    require(binding['inherited_roots']=={k:ROOTS[k] for k in ('fourth','boundary')}
            and binding['exact_parent_roots']==ROOTS,'fixed original context roots')
    require(binding['accepted_dependency_rebuilds']==binding['accepted_dependency_replays']
            ==C['accepted_proof_replays']==0,'accepted proof action boundary')
    require(tuple(t['module'] for t in C['targets'])==TARGETS,'fixed new target order')
    plan=exact_json('input/source_packet/dependency_plan.json',PLAN)
    compatibility=exact_json('input/parent_repair_compatibility.json',COMPAT)
    join=load(binding['additive_parent_join'])
    base_join=load(binding['base_inventory_join'])
    require((plan['accepted_provider_count'],plan['pending_parent_count'],plan['new_target_count'],plan['graph_count'])
            ==(135,3,2,140),'frozen source graph count')
    require(len(P['providers'])==138 and all(P['providers'].get(n)==row for n,row in plan['accepted_providers'].items())
            and set(P['providers'])-set(plan['accepted_providers'])==set(PARENTS.values()),'literal135 plus three parents only')
    require((join['accepted_provider_count_before'],join['accepted_provider_count_after'],join['node_count'],join['new_target_count'])
            ==(135,138,140,2) and join['original_pending_labels_preserved'] is True
            and join['original_accepted_provider_records_changed']==0,'additive acceptance scope')
    require(all(join[k]==0 for k in ('native_actions','provider_rebuilds','provider_replays')),'join is metadata only')
    require(normal(join['frozen_plan'])==PLAN and normal(join['parent_repair_compatibility'])==COMPAT,'join original source/repair pin')
    require(compatibility['passed']==61 and compatibility['failed']==0
            and len(compatibility['checks'])==61 and all(x['passed'] for x in compatibility['checks']),
            'completed exact parent-repair checks')
    require(set(compatibility['parents'])==set(plan['pending_parents'])==set(PARENTS.values()),'three frozen pending parents')

    old={}
    for tag in ('fourth','boundary'):
        descriptor=binding['original_contexts'][tag];root=ROOTS[tag];D=owned(root)
        require(descriptor['root']==root,'original context root changed')
        for field,relative in [('config','controls/config.json'),('manifest','controls/manifest.json'),
                               ('providers','input/providers.json'),('helper','controls/provider_authority.py')]:
            require(descriptor[field]['relative_path']==root+'/'+relative,'original context pointer')
        config=load(descriptor['config']);manifest=load(descriptor['manifest']);inventory=load(descriptor['providers'])
        helper=read(descriptor['helper']);mf={f['relative_path']:f for f in manifest['files']}
        require(len(mf)==len(manifest['files']),'original manifest duplicate path')
        for rel in ('controls/config.json','input/providers.json','controls/provider_authority.py'):
            require(rel in mf,'original manifest required metadata');exact((D/rel).read_bytes(),mf[rel])
        require(len(inventory['providers'])==COUNTS[tag][0],'original provider count')
        require(all(config[k]==C[k]==P[k] for k in ('runtime','limits','allowed_axioms')),'original runtime/limits/axioms')
        require(config['runtime_paths']==C['runtime_paths'] and config['original_runtime_manifest']==C['original_runtime_manifest']
                and normal(config['runtime_manifest'])==normal(C['runtime_manifest']),'original runtime identity and path')
        ns={'__name__':'_literal_d9_'+tag+'_authority','__file__':str(D/'controls/provider_authority.py')}
        exec(compile(helper,ns['__file__'],'exec'),ns)
        ns['verify_provider_authority'](config,inventory,D,R,L,K,exact,need,sha,pin)
        old[tag]=(config,inventory,manifest)
    tables={tag:value[1]['providers'] for tag,value in old.items()}
    require(set(plan['accepted_providers'])==set(tables['fourth'])|set(tables['boundary']),'exact base union')
    differences=[];whole={}
    for tag,table in tables.items():
        whole[tag]=0
        for module,row in table.items():
            frozen=plan['accepted_providers'][module]
            require(all(normal(row[k])==normal(frozen[k]) for k in ('source','object'))
                    and row['imports']==frozen['imports'],'shared source/object/import identity '+module)
            if row==frozen:whole[tag]+=1
            else:differences.append(dict(module=module,base=tag,frozen_row=frozen,original_base_row=row,
                                         source_object_import_identity=True,whole_row_equality=False))
    require(whole==base_join['whole_equal_counts']==dict(fourth=131,boundary=123)
            and differences==base_join['metadata_representation_differences'] and len(differences)==5,
            'all original metadata representations retained')
    require(C['historical_boundaries']==dict(inherited_fourth=old['fourth'][0]['historical_boundaries'],
            inherited_boundary=old['boundary'][0]['historical_boundaries'],original_accepted_union=135,
            additive_actual_parents=3,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),
            'all original historical qualifications nested unchanged')
    require(tuple(C['retained_acceptances'])==tuple(PARENTS.values()),'exact three actual parent descriptors')
    require(set(join['parents'])==set(PARENTS.values()),'exact three additive parent records')

    for tag,module in PARENTS.items():
        root=ROOTS[tag];D=owned(root);descriptor=C['retained_acceptances'][module]
        row=P['providers'][module];frozen=plan['pending_parents'][module];j=join['parents'][module]
        require(j['original_pending_row']==row['frozen_pending_parent']==frozen
                and j['selected_row']==row,'literal original pending row and selected row')
        require(row['status']=='EXACT_SCOPED_RESEARCH_ACCEPTANCE_ADDED_AFTER_SOURCE_FREEZE'
                and frozen['status']=='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE','historical/current status separation')
        for k,v in frozen.items():
            if k not in ('source','audit','status'):require(row[k]==v,'unchanged original pending field '+k)
        files={x['relative_path']:x for x in descriptor['files']}
        require(len(files)==len(descriptor['files']),'actual parent copied-file duplicates')
        for relative,e in files.items():
            require(PurePosixPath(relative).is_relative_to(PurePosixPath(root))
                    and not relative.endswith('.olean'),'metadata parent path boundary')
            read(e)
        def parent_file(key):
            e=descriptor[key]
            require(e['relative_path'] in files and normal(files[e['relative_path']])==normal(e),
                    'parent descriptor missing from owned metadata '+key)
            return read(e)
        outcome=json.loads(parent_file('outcome'));registry=json.loads(parent_file('registry'))
        config=json.loads(parent_file('contract'));manifest=json.loads(parent_file('manifest'))
        inventory=json.loads(parent_file('providers'))
        require(module in registry and registry[module]==row['original_accepted_record'],'complete actual registry row')
        original=registry[module];mf={f['relative_path']:f for f in manifest['files']}
        require(len(mf)==len(manifest['files']),'parent frozen file duplicates')
        require(outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE' and outcome['module']==module
                and outcome['all_actions']==4,'actual complete four target gates')
        targets={t['module']:t for t in config['targets']};require(module in targets,'original parent target')
        target=targets[module];provider_count,full,predicates=COUNTS[tag]
        require(len(inventory['providers'])==provider_count and outcome['active_provider_count']==provider_count,
                'actual original active provider count')
        for n,r in inventory['providers'].items():
            require(n in P['providers'] and all(normal(r[k])==normal(P['providers'][n][k]) for k in ('source','object'))
                    and r['imports']==P['providers'][n]['imports'],'actual parent dependency source/object/import identity')
        require(j['original_parent_inventory']==inventory,'complete original parent table retained')
        require(j['parent_metadata_whole_row_mismatches']==[n for n,r in inventory['providers'].items() if r!=P['providers'][n]],
                'parent table metadata representation differences retained')
        for key in ('source','audit','object'):
            require(normal(row[key])==normal(original[key])==normal(outcome[key])==normal(descriptor[key]),
                    'actual selected parent '+key+' identity')
        for key,path_key in (('source','source_path'),('audit','audit_path')):
            rel=target[path_key];require(rel in mf,'selected parent body absent from original manifest')
            body=(D/rel).read_bytes();exact(body,target[key]);exact(body,outcome[key]);exact(body,mf[rel])
            require(normal(target[key])==normal(row[key]),'actual parent frozen selected body tuple')
            selected=compatibility['parents'][module]['selected_'+key]
            exact(body,selected)
        comp=compatibility['parents'][module]
        require(comp['original_pending_parent']==frozen,'repair compatibility original pending parent')
        for key in ('source','audit'):
            before=read(comp['original_'+key]);after=read(comp['selected_'+key]);actual=before
            for edit in comp[key+'_edits']:
                a,b=edit['old'].encode(),edit['new'].encode();i=edit['offset']
                require(actual[i:i+len(a)]==a,'exact compatibility forward fragment')
                actual=actual[:i]+b+actual[i+len(a):]
            require(actual==after,'whole parent compatibility forward')
            for edit in reversed(comp[key+'_edits']):
                a,b=edit['old'].encode(),edit['new'].encode();i=edit['offset']
                require(actual[i:i+len(b)]==b,'exact compatibility inverse fragment')
                actual=actual[:i]+a+actual[i+len(b):]
            require(actual==before,'whole parent compatibility inverse')
            require(normal(comp['original_'+key])==normal(frozen[key]) and normal(comp['selected_'+key])==normal(row[key]),
                    'original and selected repair body join')
        for e in comp['repair_records']+comp['independent_reviews']:read(e)
        for e in comp['independent_reviews']:
            review=load(e);require(review['reviewer']=='/root' and review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING',
                                   'completed independent parent delta required')
        require(outcome['imports']==target['imports']==row['imports'] and outcome['runtime']==config['runtime']==C['runtime']
                and config['limits']==C['limits'] and config['allowed_axioms']==C['allowed_axioms'],'parent runtime/import contract')
        require(outcome['historical_qualifications']==config['historical_boundaries']
                and outcome['retained_provider_acceptances']==config['retained_acceptances'],'original nested authority unchanged')
        for key,rel in [('contract','controls/config.json'),('control_manifest','controls/manifest.json'),
                        ('input_closure','input/providers.json'),('runner','controls/'+Path(outcome['runner']['path']).name),
                        ('runtime_readiness','input/runtime_readiness.json')]:
            exact((D/rel).read_bytes(),outcome[key])
            if rel in mf:exact((D/rel).read_bytes(),mf[rel])
        require((outcome['full_theorem_assertions'],outcome['definition_signatures'],outcome['axiom_endpoint_count'])
                ==(full,predicates,full+predicates),'actual full public scope')
        require((target['full_theorem_assertions'],target['definition_signatures'],target['definition_body_assertions'])
                ==(full,predicates,predicates),'original complete audit body scope')
        require(outcome['endpoints']==outcome['source_endpoints']==target['endpoints']
                and outcome['theorem_endpoints']==target['theorem_endpoints']
                and outcome['definition_endpoints']==target['definition_endpoints']
                and outcome['axioms']==original['axioms'] and set(outcome['axioms'])==set(target['endpoints'])
                and all(set(xs)<=set(C['allowed_axioms']) for xs in outcome['axioms'].values()),
                'complete actual endpoint and axiom binding')
        origin=Path(outcome['contract']['path']).parent.parent
        attempt=Path('stage/attempts')/module.rsplit('.',1)[1]/'attempt01'
        require(descriptor['outcome']['relative_path']==root+'/'+str(attempt/'outcome.json'),'actual attempt path')
        for kind in ('source','audit'):exact((D/attempt/('selected_'+kind+'.lean')).read_bytes(),row[kind])
        actions=outcome['actions'];require(tuple(a['name'] for a in actions)==ACTIONS and len(descriptor['actions'])==4,
                                          'four actual actions in fixed order')
        commands=[[config['runtime_paths']['compiler'],'-j1','-DwarningAsError=true','-o',outcome['object']['path'],
                   str(origin/'stage/sources'/(module.replace('.','/')+'.lean'))],
                  [config['runtime_paths']['checker'],module],
                  [config['runtime_paths']['compiler'],'-j1','-DwarningAsError=true',str(origin/attempt/'ImportedAudit.lean')],
                  [config['runtime_paths']['compiler'],'-j1','-DwarningAsError=true',str(origin/attempt/'selected_audit.lean')]]
        for a,pointers,command in zip(actions,descriptor['actions'],commands):
            require(pointers['record']['relative_path']==root+'/'+str(attempt/(a['name']+'.json'))
                    and pointers['log']['relative_path']==root+'/'+str(attempt/(a['name']+'.log')),'actual action/log path')
            raw=read(pointers['log']);record=load(pointers['record'])
            require(record==a and hashlib.sha256(raw).hexdigest()==a['log_sha256'],'complete original action/log identity')
            require(a['status']=='passed' and a['exit_code']==0 and a['wall_timeout'] is False
                    and a['cpu_limit_seconds']==a['wall_limit_seconds']==1200
                    and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1',
                    'actual successful gate resource contract')
            require(a['command']==command and a['LEAN_PATH']==str(origin/'stage/lib')
                    and a['cwd']==str(origin/'stage/sources'),'actual strict/replay/imported/full commands')
        require((D/attempt/'ImportedAudit.lean').read_text()=='import '+module+'\n'
                +''.join('#print axioms '+e+'\n' for e in target['endpoints']),'whole imported axiom audit')
        require(outcome['accepted_dependency_compilation'] is False and outcome['accepted_dependency_replay'] is False
                and outcome['old_intake_actions']==0,'original accepted dependency work boundary')
        if tag=='boundary':
            require(set(registry)=={module} and len(config['targets'])==2 and descriptor['completion'] is None
                    and not (D/'stage/completion.json').exists(),'partial batch: no global completion or sibling acceptance')
            failed=load(descriptor['later_sibling_failure'])
            require(failed['module']==PARENTS['thin'] and failed['status']=='FAILED_PRESERVED'
                    and len(failed['actions'])==1 and failed['actions'][0]['name']=='strict-build'
                    and failed['actions'][0]['status']=='failed','preserved original thin failure')
            require(j['qualification']=='FOUR_TARGET_GATES_ACCEPTED_IN_PARTIALLY_FAILED_BATCH_NO_GLOBAL_COMPLETION',
                    'partial-batch qualification preserved')
        else:
            completion=json.loads(parent_file('completion'))
            require(set(registry)=={module} and len(config['targets'])==1
                    and completion['status']=='SCOPED_RESEARCH_ACCEPTANCE' and completion['targets']==[module]
                    and completion['successful_proof_actions']==4,'actual singleton completion')
            exact(parent_file('registry'),completion['accepted_registry']);exact(parent_file('manifest'),completion['control_manifest'])
            require((completion['full_theorem_assertions'],completion['definition_signatures'],
                     completion['definition_body_assertions'],completion['axiom_endpoint_count'])
                    ==(full,predicates,predicates,full+predicates),'actual singleton full-audit completion counts')
            require(completion['accepted_dependency_compilations']==completion['accepted_dependency_replays']==0,
                    'actual singleton accepted dependency boundary')
    return dict(status='EXACT135_UNION_PLUS_THREE_ACTUAL_PARENT_ACCEPTANCES',providers=138,nodes=140,
                original_metadata_representations_preserved=True,partial_batch_qualification_preserved=True,
                parent_repairs_checked_additively=True,historical_fourth_gate_imputed=False,
                canonical_adoption_imputed=False,native_actions=0,provider_rebuilds=0,provider_replays=0,
                provider_object_reads=0)
