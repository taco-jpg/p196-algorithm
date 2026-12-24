#!/usr/bin/env python3
"""Three frozen consumers; 391 existing accepted pairs; no dependency proof actions."""
import argparse, base64, gzip, hashlib, io, json, os, re, shutil, signal, sys, tarfile, time
from pathlib import Path
import urllib.request
import reviewed_runner as reviewed
from runtime_reuse import SafeRedirect, digest, file_sha, require, save_json
from lean_source import strip as strip_lean, imports, banned_matches, meta_matches
Hold, utc_now, parse_axioms = reviewed.Hold, reviewed.utc_now, reviewed.parse_axioms
LIMITS, ALLOWED_AXIOMS = reviewed.LIMITS, reviewed.ALLOWED_AXIOMS
GATE_WALL_BUDGET_SECONDS = reviewed.GATE_WALL_BUDGET_SECONDS
PREFIX = 'P196.UniformSixRelaxationProbe.'
MODULES = [PREFIX + x for x in ['PeriodicObservedCore','PeriodicFourthCheckerCore','ClosedTwelvePhysicalCore']]
SOURCE_PINS = dict(zip(MODULES, [
 (8294,'48f3a8cd23f7c388cfe3a260e3047c7920725bc935863e3ba19be3ff85fdeb17'),
 (2716,'bd4cdb0d16c9af424c5e7ba356b61b63895132590768fdae17289eadd531e8dc'),
 (5376,'9b20783416e067f6b7e063c034b58707a9abe4903581a3fb0904c35ffbca4348')]))
ENDPOINTS = {m:[m.removeprefix('P196.')+'.'+n for n in ns] for m,ns in zip(MODULES,[
 ['coherent_twelve_periodic_triple','coherent_twelve_in_saved_core','coherent_ge_twelve_in_saved_core','coherent_twenty_in_saved_core','coherent_every_horizon_in_saved_core'],
 ['check_in_saved_core','check_false_of_outside_core'],
 ['coherent_closed_twelve_in_saved_core','fields_closed_twelve_in_saved_core']])}
REVIEWED_RUNNER_SHA256 = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
RANK_COMMIT = '562b55481033c84a502b604869606ed896037f56'
RANK_SOURCE_COMMIT = '166cf83d7efb55562122d201d8449ee8d36156b7'
FOURTH_COMMIT = 'a4fa883d231a2fe4d982c5b78de7e8ea90f65cbb'
FOURTH_SOURCE_COMMIT = '8dd48c805784238bed8eee1053e69772c4d5f96f'
OLD_TWO = {'P196.N228OddCellJoin.Basic','P196.N228OddRowSupport.Paths'}
META = {
 'evidence/coherent_pins.json':'2374d5e07d4810bdbe75946c98dbfa1956803cfad7aa039098632fe1a592e8c7',
 'evidence/rank/accepted_modules.json':'5150bef074bb53f694e2b3385f82b1f88a705d3f63fe33d872a5480443d54ae0',
 'evidence/rank/execution.json':'873db868595c67e754784af6accc881495d138c8166754cde1e7a1efd57db9ab',
 'evidence/rank/intake.json':'2ed059eceb96822129455e568c91d8a858410145d1229a27560571fc835b7d5d',
 'evidence/rank/source_pins.json':'06f061b968e8d995d717875ee7b4ea6075862cd55e1007d7f3b2090bba4d01b5',
 'evidence/fourth/six_accepted_binding.json':'a3174fff5e35d084e949347f797da8be4edd0b70ab99f13eab5b3d3f5beaaec0',
 'evidence/fourth/source_pins.json':'7605e944a7837edb8c5804792b8737b7a61edc6d11bbbc84b7e4ee6ff747957a',
 'evidence/fourth_old_inputs/COPY_ONLY_PROVENANCE.json':'bf7146906ee4bfd09da3fe85e45805a9f9a0b4c73c82dcc5219be1684d4c3704',
 'evidence/tailbridge/strict-object-verification.json':'ee1fe1c96430712622b6223bf944d58415019033e75f9c8a3353e24dbaba1947'}

class PeriodicCoreGate(reviewed.Gate):
    def frozen_json(self, name):
        data = self.packet_file(name).read_bytes()
        return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)

    def runtime_identity(self):
        return {'compiler_sha256':self.p['runtime']['compiler_sha256'],
                'checker_sha256':self.p['runtime']['checker_sha256'],
                'checker_commit':self.p['runtime']['checker_source_commit'],'toolchain':self.p['toolchain']}

    def preflight(self):
        require(self.p['schema']=='p196-r62-periodic-three-consumer-gate-v1' and
                self.p['repository']=='taco-jpg/p196-algorithm', 'fixed scope')
        require(self.p['module_count']==3 and self.p['endpoint_count']==9 and
                [r['module'] for r in self.p['modules']]==MODULES, 'three ordered targets and nine endpoints')
        require(self.p['resource_limits']==LIMITS and self.p['allowed_axioms']==ALLOWED_AXIOMS and
                self.p['whole_gate_wall_budget_seconds']==GATE_WALL_BUDGET_SECONDS and
                self.p['workflow_timeout_minutes']==360, 'unchanged native caps and axiom policy')
        require(file_sha(self.packet_file('reviewed_runner.py'))==REVIEWED_RUNNER_SHA256 and
                file_sha(self.packet_file('runtime_reuse.py'))=='ddcf8d8518789c86b4e333348c3eaf17576179557ec5aaed8f8648f78939c368' and
                file_sha(self.packet_file('lean_source.py'))=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764',
                'unchanged reviewed process/runtime/lexer implementations')
        require('controller.py' in self.p['prepared_files'], 'controller is pinned')
        for name,h in {**self.p['prepared_files'],**META}.items():
            require(file_sha(self.packet_file(name))==h, 'frozen file: '+name)
        original=self.frozen_json('evidence/coherent_pins.json')
        require(self.p['runtime']==original['runtime'] and self.p['compiler_version']==original['compiler_version'] and
                self.p['toolchain']==original['toolchain']=='leanprover/lean4:v4.19.0', 'original official runtime')
        require(self.p['dependency_compilations']==self.p['dependency_replays']==0, 'no dependency proof actions')
        self.sources={}
        for i,row in enumerate(self.p['modules']):
            m=row['module'];data=self.packet_file(row['source_file']).read_bytes();source=data.decode();clean=strip_lean(source)
            require((len(data),digest(data))==SOURCE_PINS[m]==(row['source_bytes'],row['source_sha256']), 'exact frozen source')
            require(not list(banned_matches(clean)) and not list(meta_matches(clean)) and not re.search(r'\bsorryAx\b',clean), 'checked proof mechanisms')
            require(row['namespace']==m.removeprefix('P196.') and row['endpoints']==ENDPOINTS[m] and
                    row['imports']==imports(source), 'exact source interface')
            require(all(x not in MODULES or x in MODULES[:i] for x in row['imports']), 'target dependencies precede consumers')
            require(re.findall(r'^#print axioms (\S+)$',clean,re.M)==[x.removeprefix(row['namespace']+'.') for x in ENDPOINTS[m]],
                    'all exact source axiom prints')
            audit=('import '+m+'\n'+''.join('#print axioms '+x+'\n' for x in ENDPOINTS[m])).encode()
            require(self.packet_file(row['audit_file']).read_bytes()==audit and digest(audit)==row['audit_sha256'], 'exact imported axiom audit')
            self.sources[m]=source
        require(file_sha(self.packet_file('dependency_manifest.json.gz'))==self.p['dependency_manifest_sha256'], 'frozen import manifest')
        self.manifest=self.frozen_json('dependency_manifest.json.gz');self.rows=self.manifest['dependencies']
        require(self.manifest['targets']==self.p['modules'] and len(self.rows)==391 and not set(MODULES)&set(self.rows), '391 accepted inputs only')
        require(self.manifest['counts']=={'accepted_pairs':391,'coherent_original':128,'rank_old':55,'rank_new':199,'tailbridge':1,
                'fourth_accepted':6,'fourth_old':2,'target_modules':3,'target_endpoints':9,'source_modules_including_targets':394}, 'exact closure counts')
        self.dependencies={r['module']:r for r in original['dependencies']}
        for m,r in self.dependencies.items():
            require(self.rows[m]['group']=='COHERENT128' and all(self.rows[m][k]==r[k] for k in ['imports','lean','olean']), 'exact original128 pair')
        self.validate_original_provenance()
        self.validate_acceptance_maps()
        self.dependencies=self.rows
        seen,active,order=set(),set(),[]
        def visit(m):
            if not m.startswith('P196.') or m in seen:return
            require(m in self.rows and m not in active, 'closed acyclic accepted graph')
            active.add(m)
            for child in self.rows[m]['imports']:visit(child)
            active.remove(m);seen.add(m);order.append(m)
        for row in self.p['modules']:
            for child in row['imports']:
                if child not in MODULES:visit(child)
        require(seen==set(self.rows) and order==self.manifest['dependency_order'], 'exact reachable391 order')
        for m,row in self.rows.items():
            require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+',m) is not None, 'canonical module')
            for kind in ['lean','olean']:
                e=row[kind];prefix='sources/' if kind=='lean' else 'objects/'
                require(e['member']==prefix+m.replace('.','/')+'.'+kind and isinstance(e['bytes'],int) and e['bytes']>0 and
                        re.fullmatch('[0-9a-f]{64}',e['sha256']) is not None, 'canonical exact input member')
        self.report.update(local_source_and_acceptance_metadata_passed=True,recorded_accepted_dependency_pairs=391,
            accepted_dependency_tree_materialized=False,requested_endpoint_count=9,
            imported_audit_scope='Exact endpoint axiom prints; types bound by frozen declarations, strict compilation, and source/API review')
        self.save()

    def validate_acceptance_maps(self):
        registry=self.frozen_json('evidence/rank/accepted_modules.json')
        execution=self.frozen_json('evidence/rank/execution.json')
        intake=self.frozen_json('evidence/rank/intake.json')
        producer=self.frozen_json('evidence/rank/source_pins.json')
        require(producer['runtime']==self.runtime_identity() and producer['accepted_modules']==intake['accepted_modules'],
                'original producer runtime and accepted inputs')
        require(execution['status']=='passed' and execution['source_commit']==RANK_SOURCE_COMMIT and
                str(execution['workflow_run'])=='51652895996' and execution['workflow_attempt']==1 and
                len(execution['targets'])==200 and len(registry)==256 and len(intake['accepted_modules'])==56 and
                set(execution['completed_targets'])==set(execution['targets']) and
                not execution['existing_pairs_compilation'] and not execution['existing_pairs_replay'], 'actual original256 acceptance')
        tree=self.frozen_json('evidence/rank/module_tree.json');st=self.frozen_json('evidence/rank/input_source_tree.json')
        ot=self.frozen_json('evidence/rank/input_object_tree.json')
        require(tree['sha']=='28d4ae51a5e87ad6b0eabce2472aee11365d4f82' and not tree['truncated'] and tree['commit']==RANK_COMMIT and
                st['sha']=='c9480eec1341161d548cf49a276d436643124ab2' and st['commit']==ot['commit']==RANK_SOURCE_COMMIT, 'original immutable input/report trees')
        fs={r['path']:r for r in tree['entries']};ss={r['path']:r for r in st['entries']};os_={r['path']:r for r in ot['entries']}
        counts={'RANK_OLD55':0,'RANK_NEW199':0}
        for m,row in self.rows.items():
            if row['group'] not in counts:continue
            a=registry[m];src=ss[m.removeprefix('P196.').replace('.','/')+'.lean.txt']
            require(row['lean']['sha256']==a['source_sha256'] and row['olean']['sha256']==a['object_sha256'] and
                    row['imports']==a['imports'] and row['endpoints']==a['endpoints'] and
                    row['source_locator']['git_blob']==a['source_git_blob']==src['sha'] and row['lean']['bytes']==src['size'],
                    'original accepted rank source/object/interface')
            if row['group']=='RANK_OLD55':
                old=intake['accepted_modules'][m];obj=os_[m+'.olean.gz.b64']
                require(a==old==row['acceptance']['original_record'] and row['olean']['bytes']==old['object_bytes'] and
                        row['object_locator']['git_blob']==old['object_transport_git_blob']==obj['sha'] and
                        row['object_locator']['bytes']==obj['size'] and row['object_locator']['sha256']==old['object_transport_sha256'] and
                        row['acceptance']['original_provenance']==old['provenance'], 'unchanged original old input provenance')
            else:
                done=execution['targets'][m];leaf=m.split('.')[-1];obj=fs[leaf+'/object.olean.gz.b64'];master=fs[leaf+'/evidence/execution.json']
                require(done['status']=='passed' and done==row['acceptance']['global_record'] and done['source_sha256']==row['lean']['sha256'] and
                        done['object_sha256']==row['olean']['sha256'] and done['object_bytes']==row['olean']['bytes'] and
                        fs[leaf+'/source.lean.txt']['sha']==row['source_locator']['git_blob'] and
                        row['object_locator']['git_blob']==obj['sha'] and row['object_locator']['bytes']==obj['size'] and
                        row['acceptance']['module_master']['git_blob']==master['sha'] and row['acceptance']['module_master']['bytes']==master['size'] and
                        row['acceptance']['module_master']['sha256']==done['receipt_sha256'], 'actual accepted target and original receipt transport')
            counts[row['group']]+=1
        require(counts=={'RANK_OLD55':55,'RANK_NEW199':199}, 'exact254 Core closure')
        tail=self.frozen_json('evidence/tailbridge/strict-object-verification.json')
        ti=self.frozen_json('evidence/tailbridge/intake.json');row=self.rows[PREFIX+'StationaryTripleTailBridge']
        require(tail['status']=='passed' and tail['module']==row['module'] and tail['source_sha256']==row['lean']['sha256']==ti['source_sha256'] and
                tail['object_sha256']==row['olean']['sha256']==ti['object_sha256'] and tail['object_bytes']==row['olean']['bytes'] and
                tail['same_object_replayed'] and tail['source_unchanged'] and tail['accepted_imports_unchanged'] and
                tail['compiler_sha256']==self.p['runtime']['compiler_sha256'] and tail['checker_sha256']==self.p['runtime']['checker_sha256'] and
                tail['endpoints']==row['endpoints'] and tail['compile_axioms']==tail['imported_axioms'] and
                set(tail['imported_axioms'])==set(row['endpoints']) and all(set(x)<=set(ALLOWED_AXIOMS) for x in tail['imported_axioms'].values()),
                'actual original TailBridge acceptance and runtime')
        require(len(tail['actions'])==3, 'three actual TailBridge stages')
        for action in tail['actions']:
            log=self.packet_file('evidence/tailbridge/'+action['log']).read_bytes()
            require(action['status']=='passed' and action['passed'] and action['exit_code']==0 and not action['wall_timeout'] and
                    digest(log)==action['log_sha256'], 'original TailBridge raw evidence')
            if action['label']=='official-same-object-replay':require(action['command'][-1]==row['module'], 'exact replay module')
            else:require('-DwarningAsError=true' in action['command'] and parse_axioms(log.decode())==tail['imported_axioms'], 'strict original audit')
        require(row['source_locator']['git_blob']=='8f70eab7911b99785a4a141c957157a681ab597c' and row['lean']['bytes']==4046 and
                row['object_locator']['git_blob']==ti['object_transport_git_blob'] and row['object_locator']['sha256']==ti['object_transport_sha256'] and
                row['object_locator']['bytes']==ti['object_transport_bytes'], 'existing original TailBridge transport')
        six=self.frozen_json('evidence/fourth/six_accepted_binding.json');fourth=self.frozen_json('evidence/fourth/source_pins.json')
        require(six['runtime']==fourth['runtime']==self.runtime_identity() and six['status']=='ACCEPTED_SIX_ORIGINAL_TARGETS' and
                six['source_commit']==FOURTH_SOURCE_COMMIT and six['final_checkpoint']==FOURTH_COMMIT and
                str(six['workflow_run'])=='51661752539' and six['workflow_attempt']==1 and six['accepted_module_count']==6 and
                six['accepted_endpoint_count']==21 and not six['errors'] and six['prior_input_compilations']==six['prior_input_replays']==0,
                'original six accepted targets')
        require(len(fourth['accepted_modules'])==132 and len(set(fourth['accepted_modules'])-OLD_TWO)==130, 'exact prior132 context')
        for m,a in fourth['accepted_modules'].items():
            row=self.rows[m]
            require(row['lean']['sha256']==a['source_sha256'] and row['olean']['sha256']==a['object_sha256'] and row['imports']==a['imports'], 'exact prior input overlap')
        selected={m for m,r in self.rows.items() if r['group']=='FOURTH_ACCEPTED6'}
        require(selected==set(six['accepted_modules'])==set(fourth['targets']) and len(selected)==6, 'exact six added accepted modules')
        for m in selected:
            row=self.rows[m];a=six['accepted_modules'][m]
            require(row['lean']['sha256']==a['source_sha256']==fourth['targets'][m]['source_sha256'] and row['lean']['bytes']==a['source_bytes'] and
                    row['olean']['sha256']==a['object_sha256'] and row['olean']['bytes']==a['object_bytes'] and row['imports']==a['imports'] and
                    row['endpoints']==a['endpoints'] and row['acceptance']['original_record']==a and
                    row['acceptance']['module_master']==a['receipt_evidence']['execution'] and
                    row['source_locator']['git_blob']==a['source_git_blob'] and row['object_locator']['git_blob']==a['object_transport_git_blob'] and
                    row['object_locator']['bytes']==a['object_transport_bytes'] and row['object_locator']['sha256']==a['object_transport_sha256'],
                    'original accepted extra pair and transports')
            require(a['verification_status']=='ACCEPTED_ORIGINAL_THREE_STAGE_GATE' and a['original_source_unchanged'] and
                    a['strict_object_and_replayed_object_identical'] and set(a['axioms'])==set(a['endpoints']) and
                    all(set(x)<=set(ALLOWED_AXIOMS) for x in a['axioms'].values()), 'actual original extra endpoint audit')
            phases=a['receipt_evidence']['phases']
            require([x['phase'] for x in phases]==['build','replay','endpoint_audit'] and
                    all(x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'] for x in phases), 'actual original successful stages')
        prefix='evidence/fourth_old_inputs/';prov=self.frozen_json(prefix+'COPY_ONLY_PROVENANCE.json')
        require(set(prov['modules'])==OLD_TWO=={m for m,r in self.rows.items() if r['group']=='FOURTH_OLD2'}, 'exact two historical inputs')
        preserved={'COPY_ONLY_PROVENANCE.json'}
        for m,a in prov['modules'].items():
            row=self.rows[m]
            require(row['acceptance']['original_record']==a and row['lean']['sha256']==a['source_sha256'] and
                    row['olean']['sha256']==a['object_sha256'] and row['olean']['bytes']==a['object_bytes'] and row['imports']==a['imports'], 'original old pair binding')
            for entry in a['files']:
                data=self.packet_file(prefix+entry['relative_path']).read_bytes()
                require(len(data)==entry['bytes'] and digest(data)==entry['sha256'], 'original old payload/receipt bytes')
                preserved.add(entry['relative_path'])
            for stage in ['build','replay']:
                stem=prefix+'evidence/'+m+'.'+stage;rec=self.frozen_json(stem+'.json');log=self.packet_file(stem+'.log').read_bytes()
                require(rec['module']==m and rec['mode']==stage and rec['exit_code']==0 and rec['source_identity_unchanged'] and
                        rec['source_sha256']==row['lean']['sha256'] and rec['olean_sha256']==row['olean']['sha256'] and
                        digest(log)==rec['log_sha256'], 'original actual old build/replay')
                if stage=='replay':require(rec['args'][-1]==m, 'original exact-module replay')
            for role,kind in [('source','lean'),('object','olean')]:
                spec=row[role+'_locator'];data=self.packet_file(spec['file']).read_bytes()
                require(spec['kind']=='FROZEN_PACKET_FILE' and spec['encoding']=='raw' and spec['file'].startswith(prefix) and
                        len(data)==spec['bytes']==row[kind]['bytes'] and digest(data)==spec['sha256']==row[kind]['sha256'] and
                        hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==spec['git_blob'], 'raw original frozen input')
        actual={q.relative_to(self.packet/prefix).as_posix() for q in (self.packet/prefix).rglob('*') if q.is_file()}
        require(actual==preserved and len(preserved)==13, 'thirteen exact original files only')
        self.report['accepted_proof_reuse']={'coherent':128,'rank_old':55,'rank_new_original_acceptances':199,'tailbridge':1,
            'fourth_six':6,'fourth_old':2,'dependency_compilations':0,'dependency_replays':0,
            'original_receipts_rewritten':False,'historical_old_two_imported_audits_fabricated':False,
            'original_receipt_locators_preserved':True}

    def release_and_dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Source/control packet held before dependency retrieval or native execution')
        require(isinstance(self.p['release_reference'],str) and
                self.p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'), 'recorded exact3/9 release')
        require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1', 'one isolated hosted attempt')
        require(self.p['prior_run_policy']=='HOLD_ON_ANY_PRIOR_RUN_PENDING_EXPLICIT_EVIDENCE_REVIEW', 'no duplicate automatic runs')
        current=int(os.environ['GITHUB_RUN_ID'])
        runs=self.api('/actions/workflows/'+self.p['workflow_file']+'/runs?per_page=100')
        prior=[x for x in runs['workflow_runs'] if x['id']!=current]
        if prior or runs.get('total_count',0)>100:
            self.report['prior_workflow_runs']=[{'id':x['id'],'status':x['status'],'conclusion':x['conclusion']} for x in prior]
            self.save()
            raise Hold('Review actual prior workflow evidence before another attempt')

    def fetch_blob(self,spec,label):
        require(re.fullmatch('[0-9a-f]{40}',spec['git_blob']) is not None, 'immutable Git identity')
        if spec.get('kind')=='FROZEN_PACKET_FILE':
            data=self.packet_file(spec['file']).read_bytes()
        else:
            result=self.api('/git/blobs/'+spec['git_blob'])
            require(result['sha']==spec['git_blob'] and result['encoding']=='base64', 'actual Git blob response')
            data=base64.b64decode(''.join(result['content'].split()),validate=True)
            require(len(data)==result['size'], 'actual response size')
        require(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==spec['git_blob'], 'exact retrieved bytes: '+label)
        if spec.get('bytes') is not None:require(len(data)==spec['bytes'], 'pinned byte count: '+label)
        if spec.get('sha256') is not None:require(digest(data)==spec['sha256'], 'pinned digest: '+label)
        return data

    def save_dependency_file(self,entry,data):
        require(len(data)==entry['bytes'] and digest(data)==entry['sha256'], 'exact accepted source/object bytes')
        require(entry['member'] not in self.archive_members, 'no duplicate or shadowed accepted member')
        path=self.dependency_root/entry['member'];path.parent.mkdir(parents=True,exist_ok=True)
        require(not path.exists(), 'accepted input is never overwritten')
        path.write_bytes(data);self.archive_members[entry['member']]=entry

    def restore_accepted_dependencies(self):
        self.dependency_root=self.work/'accepted_dependencies';self.dependency_root.mkdir()
        self.archive_members,self.source_map={},{}
        spec=self.manifest['transports']['coherent'];original=self.frozen_json('evidence/coherent_pins.json')
        archive,transport=spec['archive'],spec['parts']
        require(spec['commit']=='ca0afa15290ad0c3edae058a381a1f0a67b5006d' and
                archive==original['accepted_archive'] and transport==original['archive_transport'], 'original archive/transport')
        require(file_sha(self.packet_file(transport['manifest_file']))==transport['manifest_sha256'], 'original chunk manifest')
        parts=self.frozen_json(transport['manifest_file'])['parts']
        require(parts==transport['parts'] and len(parts)==transport['part_count']==35 and
                [x['path'] for x in parts]==['accepted_dependency_parts/part-'+str(i).zfill(3) for i in range(35)], 'ordered original35 chunks')
        path=self.work/'original128.tar.gz';h=hashlib.sha256();size=0
        with path.open('xb') as out:
            for part in parts:
                data=self.fetch_blob({'git_blob':part['git_blob_sha'],'bytes':part['bytes'],'sha256':part['sha256']},'original archive chunk')
                out.write(data);h.update(data);size+=len(data)
        require(size==archive['bytes']==18120827 and h.hexdigest()==archive['sha256']==
                'f1b06444b8f1a60c3d468d35141d27003ee3f75297d635d69bbbbde4f12942b8', 'original whole archive')
        expected={row[kind]['member']:row[kind] for row in self.rows.values() if row['group']=='COHERENT128' for kind in ['lean','olean']}
        seen,total=set(),0
        with tarfile.open(path,'r:gz') as tf:
            for member in tf:
                require(member.isfile() and not member.issym() and not member.islnk() and member.name in expected and member.name not in seen,
                        'only exact regular original archive members')
                entry=expected[member.name];require(member.size==entry['bytes'], 'original member size')
                data=tf.extractfile(member).read();self.save_dependency_file(entry,data)
                if member.name.startswith('sources/'):
                    self.source_map[member.name[len('sources/'):].removesuffix('.lean').replace('/','.')]=data.decode()
                seen.add(member.name);total+=len(data)
        require(seen==set(expected) and len(seen)==archive['member_count']==256 and total==archive['uncompressed_file_bytes'], 'all original128 pairs')
        self.report['restored_dependency_pairs']=128
        self.save()
        for module in self.manifest['dependency_order']:
            row=self.rows[module]
            if row['group']=='COHERENT128':continue
            source=self.fetch_blob({**row['source_locator'],'bytes':row['lean']['bytes'],'sha256':row['lean']['sha256']},'accepted source')
            require(imports(source.decode())==row['imports'], 'actual original source imports')
            encoded=self.fetch_blob(row['object_locator'],'accepted object')
            if row['group']=='FOURTH_OLD2':
                require(row['object_locator']['encoding']=='raw', 'original raw old object')
                obj=encoded
            else:
                compressed=base64.b64decode(b''.join(encoded.split()),validate=True)
                with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
                    obj=stream.read(row['olean']['bytes']+1)
            self.save_dependency_file(row['lean'],source);self.save_dependency_file(row['olean'],obj)
            self.source_map[module]=source.decode();self.report['restored_dependency_pairs']+=1
            if self.report['restored_dependency_pairs']%10==0:self.save()
        require(self.report['restored_dependency_pairs']==len(self.source_map)==391 and len(self.archive_members)==782, 'all391 exact pairs')
        for module,source in self.source_map.items():
            require(imports(source)==self.rows[module]['imports'], 'every actual source matches accepted closure')
        self.object_root=self.dependency_root/'objects';self.check_dependency_bytes()
        require(set(self.object_root.rglob('*.olean'))=={self.dependency_root/row['olean']['member'] for row in self.rows.values()}, 'no unaccepted objects')
        self.report.update(verified_dependency_pairs=391,accepted_dependency_tree_materialized=True,
            source_preflight_passed=True,complete_source_closure_count=394)
        shutil.copyfile(self.pins_path,self.output/'pins.json')
        for name in self.p['prepared_files']:
            dest=self.output/'frozen_packet'/name;dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(self.packet_file(name),dest)
        self.save()

    def __init__(self, args):
        self.started_monotonic = time.monotonic()
        self.pins_path = Path(args.pins).resolve()
        self.packet = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        require(len({self.packet, self.work, self.output}) == 3,
                'packet, work, and evidence directories are distinct')
        require(not self.work.exists() or not any(self.work.iterdir()), 'fresh work directory')
        require(not self.output.exists() or not any(self.output.iterdir()), 'fresh evidence directory')
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.report = {
            'schema': self.p['schema'], 'status': 'PREPARING', 'phase': 'local_source_preflight',
            'started_at_utc': utc_now(), 'workflow_commit': os.environ.get('GITHUB_SHA'),
            'workflow_run': os.environ.get('GITHUB_RUN_ID'),
            'workflow_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'runner_sha256': file_sha(__file__), 'pins_sha256': file_sha(self.pins_path),
            'reviewed_native_controller_sha256': file_sha(self.packet / 'reviewed_runner.py'),
            'target_modules': MODULES, 'target_source_sha256': {module: SOURCE_PINS[module][1] for module in MODULES},
            'modules': [], 'completed_modules': [], 'artifacts': {}, 'steps': [],
            'native_processes_started': 0, 'target_compilations': 0, 'target_replays': 0,
            'imported_audits': 0, 'dependency_compilations': 0, 'dependency_replays': 0,
            'all_target_endpoints_verified': False, 'accepted_endpoint_count': 0,
            'canonical_whole_project_pass': False, 'p196_proved_or_disproved': False,
            'physical_cap_claimed': False, 'ordinary_reverse_add_return_claimed': False,
            'scope': self.p['scope']}
        self.extra_payload = {}
        self.source_map = {}
        self.save()

    def verify_targets(self):
        # Lean and the official checker need one real namespace tree. New
        # sources and objects share this root with391 accepted objects.
        candidate = self.object_root
        accepted_objects = {candidate / member.removeprefix('objects/')
                            for member in self.archive_members if member.startswith('objects/')}
        require(len(accepted_objects) == 391 and set(candidate.rglob('*.olean')) == accepted_objects,
                'exactly391 accepted objects before new compilation')
        require(all(not path.is_symlink() for path in candidate.rglob('*')),
                'one real directory tree without object or directory symlinks')
        require(all(a != b and not a.startswith(b) and not b.startswith(a)
                    for i, a in enumerate(MODULES) for b in MODULES[i + 1:]),
                'official checker prefixes identify one explicit new target each')
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(candidate), LEAN_SYSROOT=str(self.sysroot), LEAN_NUM_THREADS='1',
                   KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        version = self.run_native('runtime_identity', [lean, '--version'], candidate, env)
        require(version.read_text().strip() == self.p['compiler_version'], 'actual pinned compiler version')
        completed_objects = {}
        for index, row in enumerate(self.p['modules']):
            module, short = row['module'], row['module'].split('.')[-1]
            source = candidate / (module.replace('.', '/') + '.lean')
            obj = source.with_suffix('.olean')
            record = {
                'module': module, 'source_sha256': row['source_sha256'],
                'expected_endpoints': ENDPOINTS[module], 'status': 'SOURCE_ONLY', 'verified': False,
                'stages': {name: {'status': 'NOT_REQUESTED', 'process_started': False}
                           for name in ['strict_compile', 'official_same_object_replay', 'imported_endpoint_audit']},
                'prior_completed_modules': list(self.report['completed_modules'])}
            self.report['modules'].append(record)
            current_stage = None
            self.save_module(record)
            try:
                expected_before = accepted_objects | set(completed_objects)
                require(set(candidate.rglob('*.olean')) == expected_before,
                        'only accepted dependencies and earlier verified targets before compilation')
                self.check_dependency_bytes()
                require(all(file_sha(path) == h for path, h in completed_objects.items()),
                        'earlier verified target objects unchanged')
                source.parent.mkdir(parents=True, exist_ok=True)
                require(not source.exists() and not obj.exists(), 'one new source and output; no replacement')
                source.write_bytes(self.packet_file(row['source_file']).read_bytes())
                audit_root = self.work / 'imported_audits' / short
                audit_root.mkdir(parents=True)
                audit = audit_root / 'ImportedAudit.lean'
                audit.write_bytes(self.packet_file(row['audit_file']).read_bytes())
                self.preserve_target_bytes(record, source, obj)
                current_stage = 'strict_compile'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record.update(status='IN_PROGRESS', stage=current_stage)
                self.save_module(record)
                compile_log = self.run_native(label,
                    [lean, '-j1', '-DwarningAsError=true', '--root=' + str(candidate),
                     '-o', str(obj), str(source)], candidate, env, counter='target_compilations')
                require(obj.is_file() and not obj.is_symlink(), 'actual regular compiler output')
                object_hash = file_sha(obj)
                record.update(object_sha256_before_replay=object_hash, object_bytes=obj.stat().st_size)
                self.preserve_target_bytes(record, source, obj)
                require(set(candidate.rglob('*.olean')) == expected_before | {obj},
                        'exactly one new object for this stage')
                require(file_sha(source) == row['source_sha256'], 'unchanged source after compile')
                self.check_dependency_bytes()
                record['stages'][current_stage]['status'] = 'PASSED'
                self.save_module(record)

                current_stage = 'official_same_object_replay'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record['stage'] = current_stage
                self.save_module(record)
                self.run_native(label, [str(self.checker), module], candidate, env, counter='target_replays')
                require(file_sha(obj) == object_hash, 'official replay used unchanged compiled object')
                record['object_sha256_after_replay'] = object_hash
                record['stages'][current_stage]['status'] = 'PASSED'
                self.save_module(record)

                current_stage = 'imported_endpoint_audit'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record['stage'] = current_stage
                self.save_module(record)
                audit_log = self.run_native(label,
                    [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audit_root), str(audit)],
                    audit_root, env, counter='imported_audits')
                findings = parse_axioms(audit_log.read_text())
                require(set(findings) == set(ENDPOINTS[module]), 'all exact imported endpoints audited')
                require(all(set(xs) <= set(ALLOWED_AXIOMS) for xs in findings.values()),
                        'only original standard axioms in imported endpoints')
                require(parse_axioms(compile_log.read_text()) == findings,
                        'compile and independent imported endpoint audits agree exactly')
                require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                        'same source and object after every gate')
                require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                        file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                        'unchanged official compiler and checker')
                require(set(candidate.rglob('*.olean')) == expected_before | {obj} and
                        not list(audit_root.rglob('*.olean')), 'no extra compiler outputs')
                self.check_dependency_bytes()
                require(all(file_sha(path) == h for path, h in completed_objects.items()),
                        'earlier accepted target objects unchanged')
                record['stages'][current_stage]['status'] = 'PASSED'
                record.update(status='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED',
                              stage='complete', verified=True, same_object=True,
                              object_sha256_after_audit=object_hash, source_unchanged=True,
                              imported_axioms=findings, dependency_bytes_unchanged=True)
                completed_objects[obj] = object_hash
                self.report['completed_modules'].append(module)
                self.report['status'] = 'PARTIAL_TARGET_PROGRESS_SAVED'
            except Exception as exc:
                record.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc))
                if current_stage and record['stages'][current_stage]['status'] == 'REQUESTED':
                    record['stages'][current_stage]['status'] = 'FAILED_OR_NOT_STARTED'
                raise
            finally:
                for stage in record['stages'].values():
                    step = next((item for item in self.report['steps']
                                 if item['label'] == stage.get('native_label')), None)
                    if step is not None:
                        stage.update(process_started='pid' in step, native_status=step['status'])
                        for key in ['exit_code', 'log_sha256', 'wall_timeout']:
                            if key in step:
                                stage[key] = step[key]
                try:
                    self.preserve_target_bytes(record, source, obj)
                finally:
                    record['saved_at_utc'] = utc_now()
                    self.save_module(record)
        require(self.report['completed_modules'] == MODULES, 'all three frozen consumer targets independently completed')
        self.report.update(status='THREE_PERIODIC_CONSUMERS_NINE_ENDPOINTS_PASSED',
                           phase='complete', all_target_endpoints_verified=True,
                           accepted_endpoint_count=9, dependency_bytes_unchanged=True)
        self.save()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--pins',required=True)
    parser.add_argument('--work',required=True)
    parser.add_argument('--output',required=True)
    parser.add_argument('--validate-only',action='store_true')
    args=parser.parse_args()
    gate=PeriodicCoreGate(args)
    try:
        if not args.validate_only:
            for signum in reviewed.NATIVE_STOP_SIGNALS:
                signal.signal(signum,reviewed.native_signal_handler)
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='LOCAL_SOURCE_ACCEPTANCE_METADATA_ONLY_NO_NATIVE',phase='complete')
        else:
            gate.release_and_dedup()
            gate.restore_accepted_dependencies()
            gate.restore_runtime()
            gate.verify_targets()
        gate.report['finished_at_utc']=utc_now()
        gate.save()
        print(gate.report['status'])
        return 0
    except Hold as exc:
        gate.report.update(status='HELD_NO_NATIVE',error=str(exc),finished_at_utc=utc_now())
        gate.save()
        print(str(exc),file=sys.stderr)
        return 2
    except Exception as exc:
        gate.report.update(status='FAILED',error=type(exc).__name__+': '+str(exc),finished_at_utc=utc_now())
        gate.save()
        print(gate.report['error'],file=sys.stderr)
        return 1

if __name__=='__main__':
    sys.exit(main())
