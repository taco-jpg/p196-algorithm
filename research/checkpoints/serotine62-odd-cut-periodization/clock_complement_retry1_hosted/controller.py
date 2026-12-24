#!/usr/bin/env python3
"""Held proof-only retry of two clock consumers; exact344 accepted inputs; one reviewed prior failure."""
import argparse, base64, gzip, hashlib, io, json, os, re, shutil, signal, sys, tarfile, time
from pathlib import Path
import urllib.request
import reviewed_runner as reviewed
from runtime_reuse import SafeRedirect, digest, file_sha, require, save_json
from lean_source import strip as strip_lean, imports, banned_matches, meta_matches
Hold, utc_now, parse_axioms = reviewed.Hold, reviewed.utc_now, reviewed.parse_axioms
LIMITS, ALLOWED_AXIOMS = reviewed.LIMITS, reviewed.ALLOWED_AXIOMS
GATE_WALL_BUDGET_SECONDS = reviewed.GATE_WALL_BUDGET_SECONDS
MODULES = ['P196.UniformSixRelaxationProbe.StationaryClockComplement',
           'P196.UniformSixRelaxationProbe.StationaryClockCore']
SOURCE_PINS = {"P196.UniformSixRelaxationProbe.StationaryClockComplement": (10699, "c5d7ba81b388ad503414a9fd4864d9a2b30597392f606451335eef5ac4803306"), "P196.UniformSixRelaxationProbe.StationaryClockCore": (4379, "7dcb81c0d15d991b722eb6b65dda23e97835955fe3c087cd3d97c3bb8c1ec220")}
ENDPOINTS = {"P196.UniformSixRelaxationProbe.StationaryClockComplement":["UniformSixRelaxationProbe.StationaryClockComplement.three_tail_complement","UniformSixRelaxationProbe.StationaryClockComplement.normalized_three_tail","UniformSixRelaxationProbe.StationaryClockComplement.normalized_step","UniformSixRelaxationProbe.StationaryClockComplement.normalized_project"],"P196.UniformSixRelaxationProbe.StationaryClockCore":["UniformSixRelaxationProbe.StationaryClockCore.finite_three_tail_in_saved_core","UniformSixRelaxationProbe.StationaryClockCore.finite_three_tail_in_saved_core_with_terminal_edge"]}
AUDIT_PINS = {"P196.UniformSixRelaxationProbe.StationaryClockComplement":"c3cbf4e6de50d7166248e4a9e0d8cc4747968122cb5c1e85b8e314f1ac17f411","P196.UniformSixRelaxationProbe.StationaryClockCore":"dd0aeac7b8ff311748a569471f0bdf05e93621dc3ff52716831b30cbd14a48e7"}
TYPE_REVIEW_PINS = {"P196.UniformSixRelaxationProbe.StationaryClockComplement":["source_reviews/StationaryClockComplement.repair.independent_review.json","07d4e02128ab2024d4be3fe31f2431ed7736446822fac7a19878ddf047c6a8ec"],"P196.UniformSixRelaxationProbe.StationaryClockCore":["source_reviews/StationaryClockCore.root_review.json","fbc622b67180210a5bdc9cc448a4485a80164589bf04593382b203d49e8793c3"]}
REVIEWED_RUNNER_SHA256 = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
CONTEXT_SHA256 = '43b397f070e77701a5fdfaaf63c17df37c9baca31ddf2dcf1a5a3f222a856ae2'
ACCEPTED_RECEIPT_SHA256 = '2d2ad9c90697de99d067b8707ce960e20e19736a2d3018d34dd63b645182db11'
ACCEPTED_PINS_SHA256 = '716bfb78cfb39c25e11ab2f285f114c2e5805fb0568aa33880cf823154c0a80b'

ORIGINAL_CLOCK_CONTROLLER_SHA256 = 'ce43349dbb85cd9e9a4054c8da8b490623036d542f9be7060c4738d816bf01fa'
PRIOR_FAILED_RUN = 51677682805
PRIOR_FAILED_HEAD = '83c6021376b102e4700bfb85e8d1dd7215b9c216'
PRIOR_FAILED_CHECKPOINT = 'de71635c953704e0f92cd7d6727ab61226c60704'
PRIOR_RUN_POLICY = 'ALLOW_ONLY_REVIEWED_FAILED_RUN_51677682805_HEAD_83C602'
PRIOR_FAILURE_PINS = {'retry_evidence/receipt.json': 'ad3a48022ed020142b34e1d86e8dbf6aa2a7c9c6ffd48b2d0a683ffa831da9fa', 'retry_evidence/module_receipt.json': '3b7949ff7e0806603c7443f67e1dbab587318b305d2b40d223260a1dbaab7940', 'retry_evidence/pins.json': '5c3108920785fce61ea5d8286c70589855c9efa42f7f69595e6a72488f259ec7', 'retry_evidence/strict_compile.log': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855', 'retry_evidence/runtime_identity.log': '5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b', 'retry_evidence/independent_failure_review.json': '1f948c7b0b6d0c3afcda7c36503c6eab344c57e0312d3882ccc76f74a93e74e8', 'retry_evidence/original_job.log': 'a8f4578d13420d1bd12dd49882380f46ddb144d37e068116e09c957373335740', 'retry_evidence/independent_member_manifest.json': 'c7d5b73f23ad09eed5a2b974d5be81f604fc8ccc6c6478f638c3a4b78b599f14', 'retry_evidence/original_source.lean.txt': 'c88d13a01c82bd97306c62f0dbca88f3756b69850b417440cb3a37f3982cf2eb', 'retry_evidence/failed_attempt_binding.json': 'd7ec760563c989b288f533855c894e157650a51f689185992e9fa4fb5c5c9cb6'}
REPAIR_REVIEW_SHA256 = '07d4e02128ab2024d4be3fe31f2431ed7736446822fac7a19878ddf047c6a8ec'
ROOT_REPAIR_REVIEW_SHA256 = 'd27c24aaeb192a2f8633e79a79b4f21f0a7eb42f930c5fe5acf58cd5776df599'

class ClockComplementGate(reviewed.Gate):
    def frozen_json(self, name):
        data = self.packet_file(name).read_bytes()
        return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)

    def runtime_identity(self):
        return {'compiler_sha256':self.p['runtime']['compiler_sha256'],
                'checker_sha256':self.p['runtime']['checker_sha256'],
                'checker_commit':self.p['runtime']['checker_source_commit'],'toolchain':self.p['toolchain']}

    def preflight(self):
        require(self.p['schema']=='p196-r62-stationary-clock-two-consumer-gate-v1' and
                self.p['repository']=='taco-jpg/p196-algorithm', 'fixed clock scope')
        if self.p.get('source_freeze_status')!='FROZEN_REVIEWED_SOURCE_INPUTS':
            raise Hold('Final author source and full intended-type audit inputs are not frozen')
        require(self.p['module_count']==2 and self.p['endpoint_count']==6 and
                [r['module'] for r in self.p['modules']]==MODULES, 'two ordered targets and six endpoints')
        require(self.p['resource_limits']==LIMITS and self.p['allowed_axioms']==ALLOWED_AXIOMS and
                self.p['whole_gate_wall_budget_seconds']==GATE_WALL_BUDGET_SECONDS and
                self.p['workflow_timeout_minutes']==360, 'unchanged native caps and axiom policy')
        require(file_sha(self.packet_file('reviewed_runner.py'))==REVIEWED_RUNNER_SHA256 and
                file_sha(self.packet_file('runtime_reuse.py'))=='ddcf8d8518789c86b4e333348c3eaf17576179557ec5aaed8f8648f78939c368' and
                file_sha(self.packet_file('lean_source.py'))=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764',
                'unchanged reviewed process/runtime/lexer implementations')
        require('controller.py' in self.p['prepared_files'], 'controller is pinned')
        for name,h in self.p['prepared_files'].items():
            require(file_sha(self.packet_file(name))==h, 'frozen file: '+name)
        require(self.p['dependency_compilations']==self.p['dependency_replays']==0, 'no dependency proof actions')
        self.validate_reviewed_prior_failure()
        self.validate_accepted_context()
        self.validate_words_acceptance()
        self.sources={}
        audit_spec=self.frozen_json('intended_types.json')
        require(list(audit_spec['modules'])==MODULES, 'ordered full intended-type audit specifications')
        for i,row in enumerate(self.p['modules']):
            m=row['module'];data=self.packet_file(row['source_file']).read_bytes();source=data.decode();clean=strip_lean(source)
            require((len(data),digest(data))==SOURCE_PINS[m]==(row['source_bytes'],row['source_sha256']), 'exact author-frozen source')
            require(not list(banned_matches(clean)) and not list(meta_matches(clean)) and not re.search(r'\bsorryAx\b',clean), 'checked proof mechanisms')
            require(row['namespace']==m.removeprefix('P196.') and row['endpoints']==ENDPOINTS[m] and
                    row['imports']==imports(source), 'exact source interface')
            require(all(x not in MODULES or x in MODULES[:i] for x in row['imports']), 'new targets precede consumers')
            require(re.findall(r'^#print axioms (\S+)$',clean,re.M)==[x.removeprefix(row['namespace']+'.') for x in ENDPOINTS[m]],
                    'all exact source axiom prints')
            spec=audit_spec['modules'][m]
            require([a['endpoint'] for a in spec['assertions']]==ENDPOINTS[m] and
                    spec['source_sha256']==row['source_sha256'], 'source-bound complete intended types')
            require(spec['independently_reviewed'] and spec['review_reference']==TYPE_REVIEW_PINS[m][0] and
                    file_sha(self.packet_file(spec['review_reference']))==TYPE_REVIEW_PINS[m][1],
                    'exact independently reviewed intended-type evidence')
            audit=self.packet_file(row['audit_file']).read_bytes()
            require(digest(audit)==row['audit_sha256']==spec['audit_sha256']==AUDIT_PINS[m], 'exact independently frozen full-type audit')
            require(imports(audit.decode())==[m], 'audit imports only its accepted target')
            aclean=strip_lean(audit.decode())
            require(not list(banned_matches(aclean)) and not list(meta_matches(aclean)) and not re.search(r'\bsorryAx\b',aclean),
                    'checked imported audit mechanisms')
            declarations=[x.strip() for x in re.findall(r'^example\b.*?(?=^example\b|^#print\b|^end\b|\Z)',aclean,re.M|re.S)]
            require(declarations==[a['declaration'].strip() for a in spec['assertions']] and
                    len(declarations)==len(ENDPOINTS[m]) and
                    re.findall(r'^#print axioms (\S+)$',aclean,re.M)==ENDPOINTS[m] and not re.search(r'^\s*#check\b',aclean,re.M),
                    'one exact complete intended-type assertion and axiom print per named endpoint')
            require(all(':=' in a['declaration'] and a['declaration'].count(a['endpoint'])==1 for a in spec['assertions']),
                    'each independently reviewed assertion directly names its endpoint')
            self.sources[m]=source
        selection=self.frozen_json('dependency_selection.json')
        seen,active,order=set(),set(),[]
        def visit(m):
            if not m.startswith('P196.') or m in seen:return
            require(m in self.context_rows and m not in active, 'closed acyclic accepted import graph')
            active.add(m)
            for child in self.context_rows[m]['imports']:visit(child)
            active.remove(m);seen.add(m);order.append(m)
        for row in self.p['modules']:
            for child in row['imports']:
                if child not in MODULES:visit(child)
        require(selection['accepted_context_sha256']==CONTEXT_SHA256 and selection['dependency_count']==344 and
                len(seen)==344 and order==selection['dependency_order'] and not set(MODULES)&seen,
                'exact344 reachable accepted inputs; no earlier consumer imported')
        self.rows={m:self.context_rows[m] for m in order}
        self.dependency_order=order
        self.dependencies=self.rows
        require({group:sum(r['group']==group for r in self.rows.values()) for group in
                 ['COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2']}==
                {'COHERENT128':87,'RANK_OLD55':55,'RANK_NEW199':199,'TAILBRIDGE1':1,'WORDS_ACCEPTED2':2},
                'exact source-bound selected groups')
        require(all(r['group'] in {'COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2'} for r in self.rows.values()), 'no unused fourth inputs')
        for m,row in self.rows.items():
            require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+',m) is not None, 'canonical module')
            for kind in ['lean','olean']:
                e=row[kind];prefix='sources/' if kind=='lean' else 'objects/'
                require(e['member']==prefix+m.replace('.','/')+'.'+kind and isinstance(e['bytes'],int) and e['bytes']>0 and
                        re.fullmatch('[0-9a-f]{64}',e['sha256']) is not None, 'canonical exact input member')
        self.report.update(local_source_and_acceptance_metadata_passed=True,recorded_accepted_context_pairs=393,recorded_prior_context_pairs=391,
            recorded_accepted_dependency_pairs=344,unused_context_pairs_not_materialized=49,
            accepted_dependency_tree_materialized=False,requested_endpoint_count=6,
            imported_audit_scope='Explicit complete intended-type assertions and exact named-endpoint axiom inventories',
            imported_full_type_assertions_requested=6)
        self.save()

    def validate_accepted_context(self):
        require(file_sha(self.packet_file('accepted_context_manifest.json.gz'))==CONTEXT_SHA256, 'unchanged accepted391 manifest')
        require(file_sha(self.packet_file('evidence/accepted_three_receipt.json'))==ACCEPTED_RECEIPT_SHA256 and
                file_sha(self.packet_file('evidence/accepted_three_pins.json'))==ACCEPTED_PINS_SHA256,
                'exact permanent original accepted run evidence')
        prior=self.frozen_json('evidence/accepted_three_receipt.json')
        pins=self.frozen_json('evidence/accepted_three_pins.json')
        require(prior['status']=='THREE_PERIODIC_CONSUMERS_NINE_ENDPOINTS_PASSED' and
                str(prior['workflow_run'])=='51668830869' and str(prior['workflow_attempt'])=='1' and
                prior['workflow_commit']=='084957e594ce9c2badfc2e85b574f01dc388042b' and
                prior['accepted_endpoint_count']==9 and prior['all_target_endpoints_verified'] and
                prior['verified_dependency_pairs']==391 and prior['dependency_bytes_unchanged'] and
                prior['dependency_compilations']==prior['dependency_replays']==0 and
                prior['pins_sha256']==ACCEPTED_PINS_SHA256, 'actual accepted3/9 and unchanged391 inputs')
        require(len(prior['modules'])==3 and all(r['verified'] and r['same_object'] and
                r['source_unchanged'] and r['dependency_bytes_unchanged'] and
                r['object_sha256_before_replay']==r['object_sha256_after_replay']==r['object_sha256_after_audit']
                for r in prior['modules']), 'original accepted same-object receipts')
        require(pins['dependency_manifest_sha256']==pins['prepared_files']['dependency_manifest.json.gz']==CONTEXT_SHA256 and
                pins['accepted_dependency_pairs']==391 and
                self.p['runtime']==pins['runtime'] and self.p['compiler_version']==pins['compiler_version'] and
                self.p['toolchain']==pins['toolchain']=='leanprover/lean4:v4.19.0' and
                self.p['resource_limits']==pins['resource_limits'] and
                self.p['reviewed_runner_provenance']==pins['reviewed_runner_provenance'], 'same original map/runtime/process policy')
        self.manifest=self.frozen_json('accepted_context_manifest.json.gz')
        self.context_rows=self.manifest['dependencies']
        require(len(self.context_rows)==391 and self.manifest['counts']['accepted_pairs']==391 and
                len(self.manifest['dependency_order'])==391 and set(self.manifest['dependency_order'])==set(self.context_rows) and
                not self.manifest['identity_conflicts'] and not self.manifest['missing_accepted_dependency_pairs'],
                'unchanged complete accepted input registry')
        self.report['accepted_proof_reuse']={'original_commit':'4de0ca2e68cb989cfdfb6885c99d12177bf5fb15',
            'original_run':51668830869,'original_context_pairs':391,'selected_pairs':342,
            'original_receipt_sha256':ACCEPTED_RECEIPT_SHA256,'original_pins_sha256':ACCEPTED_PINS_SHA256,
            'original_context_sha256':CONTEXT_SHA256,'dependency_compilations':0,'dependency_replays':0,
            'original_receipts_rewritten':False,'prior_imported_full_type_checks_claimed':False,
            'inherited_qualification':self.manifest['qualification']}

    def validate_words_acceptance(self):
        transport=self.frozen_json('words_transport.json')
        require(file_sha(self.packet_file('words_transport.json'))==self.p['words_transport_sha256'] and
                transport['schema']=='p196-r62-words-two-pair-transport-v1' and
                transport['new_native_calls']==0 and not transport['original_receipts_rewritten'],
                'frozen original Words transport; no new proof acceptance')
        for entry in transport['files']:
            data=self.packet_file(entry['path']).read_bytes()
            require(len(data)==entry['bytes'] and digest(data)==entry['sha256'], 'exact original Words evidence transport')
            original=gzip.decompress(data) if entry['gzip'] else data
            require(len(original)==entry['original_bytes'] and digest(original)==entry['original_sha256'],
                    'unchanged original Words evidence bytes')
        require(file_sha(self.packet_file('words_evidence/original_dependency_rows.json'))==
                'cc85f58d5498619a8872dd4a004fda08ada57b81831721e4519a22f3141cd07f', 'independently checked original input map')
        intake=self.frozen_json('words_evidence/original_dependency_rows.json')
        require(intake['status']=='EXACT_ACCEPTED_WORDS_CLOSURE_INTAKE_PASSED_NO_NATIVE' and
                intake['existing_context_manifest_sha256']==CONTEXT_SHA256 and
                intake['new_pair_count']==2 and intake['selected_existing_count']==342 and
                intake['selected_dependency_count']==344 and intake['native_calls']==0, 'exact two added pairs')
        raw=gzip.decompress(self.packet_file('words_evidence/original_official_report.json.gz').read_bytes())
        require(len(raw)==4009636 and digest(raw)=='8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d',
                'original official historical report')
        official=json.loads(raw)
        require(official['status']=='passed' and official['mode']=='full' and not official['errors'] and
                official['source_commit']=='92af573a93dc23479019fd189ca711318fb086a1' and
                official['toolchain']==self.p['toolchain'] and official['compiler_version']==self.p['compiler_version'] and
                set(official['allowed_axioms'])==set(ALLOWED_AXIOMS) and
                all(official['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms']),
                'original full rules/build/kernel/axiom acceptance')
        verifier=self.packet_file('words_evidence/original_verify.py.txt').read_bytes()
        require(digest(verifier)==official['verification_script_sha256']==
                '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9' and
                intake['replay_key_provenance']['function_source'] in verifier.decode(), 'original key serialization source, never executed')
        toolchain=self.packet_file('words_evidence/lean-toolchain').read_text().strip()
        require(toolchain==self.p['toolchain'], 'original key toolchain bytes')
        master=self.frozen_json('words_evidence/recovery_master.json.gz')
        require(master['status']=='failed' and master['source_commit']=='eca2eb8df327b912504d9348db7aac3a8e86f4af' and
                master['stages']['03_prerequisite_reconstruction']['status']=='passed' and
                master['stages']['04_all_dependency_freshness']['status']=='passed' and
                master['stages']['05_build_new']['status']=='failed' and
                master['stages']['06_canonical']['status']=='not-started', 'failed recovery master stays failed')
        ledger=self.frozen_json('words_evidence/replay_ledger.json')
        reconstruction=self.frozen_json('words_evidence/reconstruction.json.gz')
        expected={'P196.PaperCarryCentralizer.Classification':'fbbd2fef53326a10ff4e374ed9432a493e567f4b044e34a13584d5ce87303966',
                  'P196.PaperCarryCentralizer.Words':'a285ed521cbb3ab781328e89efc2cadb2c8215d4d2737fc9ae056e96b2f21c80'}
        require(set(transport['dependencies'])==set(intake['dependencies'])==set(expected) and
                not set(expected)&set(self.context_rows), 'no new name collision or surplus added input')
        for module,row in transport['dependencies'].items():
            original=intake['dependencies'][module]
            require(row['module']==module and row['group']=='WORDS_ACCEPTED2' and
                    all(row[k]==original[k] for k in ['imports','lean','olean','trace','acceptance']), 'unaltered original pair identity and acceptance')
            data={}
            for role,kind in [('source','lean'),('object','olean'),('trace','trace')]:
                spec=row[role+'_locator'];b=self.packet_file(spec['file']).read_bytes()
                require(spec['kind']=='FROZEN_PACKET_FILE' and spec['encoding']=='raw' and
                        len(b)==spec['bytes']==row[kind]['bytes'] and digest(b)==spec['sha256']==row[kind]['sha256'] and
                        hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==spec['git_blob']==row[kind]['computed_git_blob_sha'],
                        'exact raw accepted source/object/trace')
                data[role]=b
            require(imports(data['source'].decode())==row['imports'] and
                    digest(data['source'])==official['source_modules_sha256'][module], 'original accepted source and imports')
            h=hashlib.sha256(toolchain.encode());h.update(data['object']);h.update(data['trace']);key=h.hexdigest()
            receipt=self.frozen_json(row['receipt_file']);buildlog=self.packet_file(row['build_log_file']).read_bytes()
            require(key==expected[module]==ledger[module]==master['all_dependency_keys'][module]==
                    reconstruction['all_dependency_keys'][module]==official['phases']['kernel_replay']['accepted_module_keys'][module]==
                    row['acceptance']['key']==receipt['key']==receipt['acceptance']['key'], 'same original official accepted key')
            require(receipt['module']==module and receipt['toolchain']==toolchain and
                    receipt['source_sha256']==row['lean']['sha256'] and
                    receipt['acceptance']['kind']=='historical-key-reuse' and
                    receipt['acceptance']['provenance']=={'kind':'original-official-acceptance',
                        'report_sha256':'8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d','run':51571338698},
                    'original historical acceptance is preserved')
            for facet,kind in [('.olean','olean'),('.trace','trace')]:
                require(receipt['facets'][facet]==master['facets_at_end'][module][facet]==
                        {'bytes':row[kind]['bytes'],'sha256':row[kind]['sha256']}, 'original end-of-run object/trace binding')
            require(receipt['build']['status']=='passed' and receipt['build']['returncode']==0 and
                    not receipt['build']['timed_out'] and not receipt['build']['interrupted'] and
                    digest(buildlog)==receipt['build']['log_sha256'] and len(buildlog)==receipt['build']['log_bytes'],
                    'actual original successful prerequisite reconstruction record')
            self.context_rows[module]=row
        a120='P196.Drafts.Agent120NeutralBandCalibration.A120Base'
        require(master['facets_at_end'][a120]['.olean']==
                {'bytes':self.context_rows[a120]['olean']['bytes'],'sha256':self.context_rows[a120]['olean']['sha256']},
                'existing accepted391 A120 object remains the reuse anchor')
        require(len(self.context_rows)==393, 'original391 plus exactly two accepted pairs')
        self.report['words_input_reuse']={'new_pairs':2,'historical_official_run':51571338698,
            'historical_report_sha256':'8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d',
            'recovery_run':51667300680,'recovery_master_status':'failed','historical_key_reuse_only':True,
            'dependency_compilations':0,'dependency_replays':0,'historical_checker_binary_hash_not_serialized':True,
            'a120_basis':'Existing accepted391 source/object context; older report key is not reassigned'}

    def validate_reviewed_prior_failure(self):
        require(self.p.get('retry_revision')==1 and self.p['prior_run_policy']==PRIOR_RUN_POLICY and
                self.p.get('reviewed_prior_run_ids')==[PRIOR_FAILED_RUN] and
                self.p.get('failed_attempt_checkpoint_commit')==PRIOR_FAILED_CHECKPOINT,
                'one explicitly reviewed failed attempt, no blanket retry exemption')
        require(file_sha(self.packet_file('reference/original_clock_controller.py'))==ORIGINAL_CLOCK_CONTROLLER_SHA256,
                'original frozen native orchestration reference')
        for name,expected in PRIOR_FAILURE_PINS.items():
            require(file_sha(self.packet_file(name))==expected, 'original failed evidence bytes: '+name)
        binding=self.frozen_json('retry_evidence/failed_attempt_binding.json')
        require(binding['failed_checkpoint_commit']==PRIOR_FAILED_CHECKPOINT and
                binding['run_id']==PRIOR_FAILED_RUN and binding['source_commit']==PRIOR_FAILED_HEAD and
                binding['run_attempt']==1 and binding['authorized_prior_runs']==[PRIOR_FAILED_RUN] and
                binding['all_other_prior_runs']=='HOLD', 'immutable single-failure binding')
        old=self.frozen_json('retry_evidence/receipt.json')
        target=self.frozen_json('retry_evidence/module_receipt.json')
        oldpins=self.frozen_json('retry_evidence/pins.json')
        require(str(old['workflow_run'])==str(PRIOR_FAILED_RUN) and old['workflow_commit']==PRIOR_FAILED_HEAD and
                str(old['workflow_attempt'])=='1' and old['status']=='FAILED' and
                old['accepted_endpoint_count']==0 and not old['all_target_endpoints_verified'] and
                old['completed_modules']==[] and old['modules']==[target] and old['target_modules']==MODULES,
                'actual failed cohort with zero accepted endpoints and Core unattempted')
        require(old['target_compilations']==1 and old['target_replays']==old['imported_audits']==0 and
                old['dependency_compilations']==old['dependency_replays']==0 and
                old['recorded_accepted_dependency_pairs']==344 and old['native_processes_started']==2,
                'only first target compilation and runtime identity were attempted')
        require(target['module']==MODULES[0] and target['status']=='FAILED' and target['verified'] is False and
                target['stage']=='strict_compile' and target['object_present_at_exit'] is False and
                target['partial_object_preserved'] is False and target['prior_completed_modules']==[],
                'no failed or partial object can become an accepted dependency')
        require(target['source_sha256']==old['target_source_sha256'][MODULES[0]]==
                'c88d13a01c82bd97306c62f0dbca88f3756b69850b417440cb3a37f3982cf2eb' and
                target['source_at_exit']['sha256']==target['source_sha256'] and target['source_at_exit']['bytes']==9002,
                'actual failed source identity preserved')
        stages=target['stages']
        require(stages['strict_compile']['process_started'] and stages['strict_compile']['exit_code']==-9 and
                stages['official_same_object_replay']=={'process_started':False,'status':'NOT_REQUESTED'} and
                stages['imported_endpoint_audit']=={'process_started':False,'status':'NOT_REQUESTED'},
                'actual stop at the first strict compilation')
        require(len(old['steps'])==2 and old['steps'][0]['label']=='runtime_identity' and
                old['steps'][0]['status']=='PASSED', 'original two native processes only')
        step=old['steps'][1]
        require(step['label']=='01_StationaryClockComplement_strict_compile' and step['status']=='FAILED' and
                step['exit_code']==-9 and not step['wall_timeout'] and step['child_reaped'] and
                step['control_errors']==step['cleanup_errors']==[] and step['limits']==LIMITS and
                self.packet_file('retry_evidence/strict_compile.log').read_bytes()==b'' and
                step['log_sha256']==digest(b''), 'raw empty-log failed compile and unchanged limits')
        require(old['runner_sha256']==ORIGINAL_CLOCK_CONTROLLER_SHA256 and
                old['reviewed_native_controller_sha256']==REVIEWED_RUNNER_SHA256 and
                old['pins_sha256']==PRIOR_FAILURE_PINS['retry_evidence/pins.json'] and
                oldpins['runtime']==self.p['runtime'] and oldpins['resource_limits']==self.p['resource_limits'] and
                oldpins['publisher_branch']==self.p['publisher_branch'] and
                oldpins['workflow_file']==self.p['workflow_file'] and
                oldpins['whole_gate_wall_budget_seconds']==self.p['whole_gate_wall_budget_seconds'],
                'same original runtime, finite publisher, workflow and native limits')
        for index,row in enumerate(self.p['modules']):
            previous=oldpins['modules'][index]
            for key in ['module','namespace','imports','endpoints','audit_file','audit_sha256','imported_type_assertion_count']:
                require(row[key]==previous[key], 'unchanged public interface and complete audit: '+key)
        require(self.p['modules'][1]==oldpins['modules'][1], 'Core source and complete two-endpoint audit unchanged')
        review=self.frozen_json('source_reviews/StationaryClockComplement.repair.independent_review.json')
        rootreview=self.frozen_json('source_reviews/StationaryClockComplement.repair.root_review.json')
        require(file_sha(self.packet_file('source_reviews/StationaryClockComplement.repair.independent_review.json'))==REPAIR_REVIEW_SHA256 and
                file_sha(self.packet_file('source_reviews/StationaryClockComplement.repair.root_review.json'))==ROOT_REPAIR_REVIEW_SHA256 and
                review['status']=='SOURCE_ONLY_REPAIR_REVIEW_PASSED_UNCOMPILED' and review['blockers']==[] and
                review['source']['sha256']==SOURCE_PINS[MODULES[0]][1] and
                rootreview['repaired']['sha256']==SOURCE_PINS[MODULES[0]][1] and
                rootreview['all_four_public_statements_byte_identical'] and
                rootreview['all_six_public_definitions_byte_identical'] and rootreview['imports_byte_identical'],
                'genuine source-only repair reviews; no new acceptance inferred')
        interface=review['unchanged_interface']
        require(interface['public_theorem_headers_byte_identical']==[x.rsplit('.',1)[1] for x in ENDPOINTS[MODULES[0]]] and
                interface['imports_exactly_identical'] and interface['accepted_dependency_selection_unchanged'] and
                interface['added_project_dependencies']==0 and
                [r['sha256'] for r in interface['complete_imported_audits']]==[AUDIT_PINS[m] for m in MODULES] and
                [r['assertions'] for r in interface['complete_imported_audits']]==[4,2] and
                all(r['byte_identical_to_original'] for r in interface['complete_imported_audits']),
                'all six original complete intended-type audits retain their reviewed meanings')
        self.report['reviewed_prior_failure']={
            'run_id':PRIOR_FAILED_RUN,'source_commit':PRIOR_FAILED_HEAD,'checkpoint_commit':PRIOR_FAILED_CHECKPOINT,
            'status':'FAILED','accepted_endpoints':0,'object_present':False,'core_attempted':False,
            'raw_master_sha256':PRIOR_FAILURE_PINS['retry_evidence/receipt.json'],
            'raw_target_sha256':PRIOR_FAILURE_PINS['retry_evidence/module_receipt.json'],
            'actual_compile_exit_code':-9,'compiler_diagnostic_present':False,
            'exact_stalled_declaration_known':False,'post_success_dependency_hash_check_claimed':False,
            'unchanged_public_types':6,'same_native_limits':True,
            'all_other_prior_runs':'HOLD','retry_release_authorized':False}

    def release_and_dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Reviewed proof repair held before dependency retrieval or native execution')
        require(isinstance(self.p['release_reference'],str) and
                self.p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'), 'recorded exact2/6 retry release')
        require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1' and
                os.environ.get('GITHUB_REF_NAME')==self.p['publisher_branch'], 'one attempt on the same finite publisher')
        require(self.p['prior_run_policy']==PRIOR_RUN_POLICY, 'one source-bound reviewed failure exception')
        current=int(os.environ['GITHUB_RUN_ID'])
        require(current!=PRIOR_FAILED_RUN, 'never rerun the original failed attempt')
        runs=self.api('/actions/workflows/'+self.p['workflow_file']+'/runs?per_page=100')
        listed=runs['workflow_runs']
        current_rows=[x for x in listed if x['id']==current]
        prior=[x for x in listed if x['id']!=current]
        self.report['prior_workflow_runs']=[{'id':x['id'],'head_sha':x.get('head_sha'),
            'status':x.get('status'),'conclusion':x.get('conclusion'),'run_attempt':x.get('run_attempt')} for x in prior]
        self.save()
        if runs.get('total_count')!=2 or len(listed)!=2 or len(current_rows)!=1 or len(prior)!=1 or prior[0]['id']!=PRIOR_FAILED_RUN:
            raise Hold('Only the one source-bound reviewed failure may precede this exact retry')
        previous=self.api('/actions/runs/'+str(PRIOR_FAILED_RUN))
        active=current_rows[0]
        if not (previous['id']==PRIOR_FAILED_RUN and previous.get('head_sha')==PRIOR_FAILED_HEAD and
                previous.get('run_attempt')==1 and previous.get('status')=='completed' and
                previous.get('conclusion')=='failure' and
                previous.get('head_branch')==self.p['publisher_branch'] and
                previous.get('path')=='.github/workflows/'+self.p['workflow_file'] and
                previous.get('workflow_id')==active.get('workflow_id') and
                isinstance(previous.get('workflow_id'),int)):
            raise Hold('Prior workflow identity or failed outcome differs from the reviewed original evidence')
        if not (active.get('head_sha')==os.environ.get('GITHUB_SHA') and active.get('run_attempt')==1 and
                active.get('head_branch')==self.p['publisher_branch'] and
                active.get('path')=='.github/workflows/'+self.p['workflow_file']):
            raise Hold('Current run differs from the frozen workflow and finite publisher')
        self.report['reviewed_prior_failure']['retry_release_authorized']=True
        self.report['reviewed_prior_failure']['live_original_failed_run_confirmed']=True
        self.report['reviewed_prior_failure']['current_retry_run']=current
        self.save()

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
        spec=self.manifest['transports']['coherent'];archive,transport=spec['archive'],spec['parts']
        require(spec['commit']=='ca0afa15290ad0c3edae058a381a1f0a67b5006d', 'original immutable archive commit')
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
        expected={row[kind]['member']:row[kind] for row in self.context_rows.values() if row['group']=='COHERENT128' for kind in ['lean','olean']}
        selected={row[kind]['member']:row[kind] for row in self.rows.values() if row['group']=='COHERENT128' for kind in ['lean','olean']}
        require(len(expected)==256 and len(selected)==174 and set(selected)<=set(expected), 'exact87 of original128 pairs selected')
        seen,total=set(),0
        with tarfile.open(path,'r:gz') as tf:
            for member in tf:
                require(member.isfile() and not member.issym() and not member.islnk() and member.name in expected and member.name not in seen,
                        'only exact regular original archive members')
                entry=expected[member.name];require(member.size==entry['bytes'], 'original member size')
                data=tf.extractfile(member).read()
                require(len(data)==entry['bytes'] and digest(data)==entry['sha256'], 'every original archive member hash')
                if member.name in selected:
                    self.save_dependency_file(entry,data)
                    if member.name.startswith('sources/'):
                        self.source_map[member.name[len('sources/'):].removesuffix('.lean').replace('/','.')]=data.decode()
                seen.add(member.name);total+=len(data)
        require(seen==set(expected) and len(seen)==archive['member_count']==256 and total==archive['uncompressed_file_bytes'] and
                len(self.source_map)==87 and len(self.archive_members)==174, 'original archive validated; exactly87 pairs materialized')
        self.report['restored_dependency_pairs']=87
        self.save()
        for module in self.dependency_order:
            row=self.rows[module]
            if row['group']=='COHERENT128':continue
            source=self.fetch_blob({**row['source_locator'],'bytes':row['lean']['bytes'],'sha256':row['lean']['sha256']},'accepted source')
            require(imports(source.decode())==row['imports'], 'actual original source imports')
            encoded=self.fetch_blob(row['object_locator'],'accepted object')
            if row['group']=='WORDS_ACCEPTED2':
                require(row['object_locator']['encoding']=='raw', 'exact original raw Words/Classification object')
                obj=encoded
            else:
                compressed=base64.b64decode(b''.join(encoded.split()),validate=True)
                with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
                    obj=stream.read(row['olean']['bytes']+1)
            self.save_dependency_file(row['lean'],source);self.save_dependency_file(row['olean'],obj)
            self.source_map[module]=source.decode();self.report['restored_dependency_pairs']+=1
            if self.report['restored_dependency_pairs']%10==0:self.save()
        require(self.report['restored_dependency_pairs']==len(self.source_map)==344 and len(self.archive_members)==688, 'all344 exact selected pairs')
        for module,source in self.source_map.items():
            require(imports(source)==self.rows[module]['imports'], 'every actual source matches selected accepted closure')
        self.object_root=self.dependency_root/'objects';self.check_dependency_bytes()
        require(set(self.object_root.rglob('*.olean'))=={self.dependency_root/row['olean']['member'] for row in self.rows.values()}, 'no unaccepted or unused objects')
        self.report.update(verified_dependency_pairs=344,accepted_dependency_tree_materialized=True,
            source_preflight_passed=True,complete_source_closure_count=346)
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
        # sources and objects share this root with344 accepted objects.
        candidate = self.object_root
        accepted_objects = {candidate / member.removeprefix('objects/')
                            for member in self.archive_members if member.startswith('objects/')}
        require(len(accepted_objects) == 344 and set(candidate.rglob('*.olean')) == accepted_objects,
                'exactly344 accepted objects before new compilation')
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
                              imported_axioms=findings, dependency_bytes_unchanged=True,
                              imported_full_type_assertions=True, imported_type_assertion_count=len(ENDPOINTS[module]),
                              imported_audit_source_sha256=row['audit_sha256'])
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
        require(self.report['completed_modules'] == MODULES, 'both frozen clock targets independently completed')
        self.report.update(status='TWO_CLOCK_CONSUMERS_SIX_ENDPOINTS_PASSED',
                           phase='complete', all_target_endpoints_verified=True,
                           accepted_endpoint_count=6, dependency_bytes_unchanged=True,
                           imported_full_type_assertions_verified=6)
        self.save()

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--pins',required=True)
    parser.add_argument('--work',required=True)
    parser.add_argument('--output',required=True)
    parser.add_argument('--validate-only',action='store_true')
    args=parser.parse_args()
    gate=ClockComplementGate(args)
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
