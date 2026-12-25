#!/usr/bin/env python3
"""Held selective physical retry: two targets,371 accepted inputs; no old proof actions."""
import argparse, base64, gzip, hashlib, io, json, os, re, shutil, signal, sys, tarfile, time, zipfile
from pathlib import Path
import urllib.request
import reviewed_runner as reviewed
from runtime_reuse import SafeRedirect, digest, file_sha, require, save_json
from lean_source import strip as strip_lean, imports, banned_matches, meta_matches
Hold, utc_now, parse_axioms = reviewed.Hold, reviewed.utc_now, reviewed.parse_axioms
LIMITS, ALLOWED_AXIOMS = reviewed.LIMITS, reviewed.ALLOWED_AXIOMS
GATE_WALL_BUDGET_SECONDS = reviewed.GATE_WALL_BUDGET_SECONDS
MODULES = ["P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore","P196.UniformSixRelaxationProbe.StationaryThreeReturnControl"]
SOURCE_PINS = {"P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore":(3252,"b98493d6adb350c21397402680963a1a83d8c74eed39c9fe6b2c5bdf183acd6f"),"P196.UniformSixRelaxationProbe.StationaryThreeReturnControl":(1539,"bb7aab106b7c5b15ad665cfe7f403a1a060af928378548d1ad3faa5ecdfa169a")}
ENDPOINTS = {"P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore":["UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core"],"P196.UniformSixRelaxationProbe.StationaryThreeReturnControl":["UniformSixRelaxationProbe.StationaryThreeReturnControl.three_return_without_quotient_return"]}
AUDIT_PINS = {"P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore":"d6bb00b10a56266399020287fcd3417513ceb4e5f79bbbfff6fde873ff2e21ae","P196.UniformSixRelaxationProbe.StationaryThreeReturnControl":"fd78a82e0c5a7091150ec65ee98fc22e6fc514dccff2002dac71b7cf9753679e"}
TYPE_REVIEW_PINS = {"P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore":["source_reviews/PhysicalFourVisibleReturnCore.repair1.independent_review.json","e667e0b229635ed406ae39c9eb34714c3a6d869ad6bc3ffa29c5e816ea39ebef"],"P196.UniformSixRelaxationProbe.StationaryThreeReturnControl":["source_reviews/StationaryThreeReturnControl.source_review.json","c63587a4000867ac672a57743c2a39e4faec8f814be523e206b27399b1b4ffb4"]}
APPLICATION_REFERENCES = {"P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore":["UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core"],"P196.UniformSixRelaxationProbe.StationaryThreeReturnControl":["UniformSixRelaxationProbe.StationaryThreeReturnControl.three_return_without_quotient_return"]}
PHYSICAL_PREFIX_MODULES = ["P196.UniformSixRelaxationProbe.PhysicalThreeTailStep","P196.UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore"]
PHYSICAL_PREFIX_SOURCE_PINS = {"P196.UniformSixRelaxationProbe.PhysicalThreeTailStep":(8171,"7919fa847b2017c5e5053f685127bc9049df20c05e8f6993c494e0a0f92783fc"),"P196.UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore":(4756,"21c2bf48a3e3e067e743f7494415322f02eea6a518f4fa2d7dd6102accca755b")}
PHYSICAL_PREFIX_ENDPOINTS = {"P196.UniformSixRelaxationProbe.PhysicalThreeTailStep":["UniformSixRelaxationProbe.PhysicalThreeTailStep.fields_three_tail_step"],"P196.UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore":["UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore.fields_three_visible_return_in_saved_core"]}
PHYSICAL_PREFIX_OBJECT_PINS = {"P196.UniformSixRelaxationProbe.PhysicalThreeTailStep":"ca71ad796e20f66fc17f45016db6850eb9dba5b2a76f07ced5a997fa863da7d9","P196.UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore":"928327d4cab2b50132efa5094b2d0d0088fd3b937f4a13bcc15e53f6510b7f71"}
PERIODIC_ENDPOINTS = ["UniformSixRelaxationProbe.PeriodicSegment.repeat_periodic","UniformSixRelaxationProbe.PeriodicSegment.repeat_offset","UniformSixRelaxationProbe.PeriodicSegment.repeat_next","UniformSixRelaxationProbe.PeriodicSegment.phase_preserved","UniformSixRelaxationProbe.PeriodicSegment.even_two_offset_bound","UniformSixRelaxationProbe.PeriodicSegment.repeat_next_two","UniformSixRelaxationProbe.PeriodicSegment.repeat_states","UniformSixRelaxationProbe.PeriodicSegment.repeat_edges","UniformSixRelaxationProbe.PeriodicSegment.repeat_odd_guards","UniformSixRelaxationProbe.PeriodicSegment.periodic_extension"]
CLOCK_ENDPOINTS = ["UniformSixRelaxationProbe.StationaryClockComplement.three_tail_complement","UniformSixRelaxationProbe.StationaryClockComplement.normalized_three_tail","UniformSixRelaxationProbe.StationaryClockComplement.normalized_step","UniformSixRelaxationProbe.StationaryClockComplement.normalized_project"]
REVIEWED_RUNNER_SHA256 = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
CONTEXT_SHA256 = '43b397f070e77701a5fdfaaf63c17df37c9baca31ddf2dcf1a5a3f222a856ae2'
ACCEPTED_RECEIPT_SHA256 = '2d2ad9c90697de99d067b8707ce960e20e19736a2d3018d34dd63b645182db11'
ACCEPTED_PINS_SHA256 = '716bfb78cfb39c25e11ab2f285f114c2e5805fb0568aa33880cf823154c0a80b'

class PhysicalVisibleReturnGate(reviewed.Gate):
    def frozen_json(self, name):
        data = self.packet_file(name).read_bytes()
        return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)

    def runtime_identity(self):
        return {'compiler_sha256':self.p['runtime']['compiler_sha256'],
                'checker_sha256':self.p['runtime']['checker_sha256'],
                'checker_commit':self.p['runtime']['checker_source_commit'],'toolchain':self.p['toolchain']}

    def preflight(self):
        require(self.p['schema']=='p196-r62-physical-visible-return-selective-retry-v1' and
                self.p['repository']=='taco-jpg/p196-algorithm', 'fixed selective two-consumer retry scope')
        if self.p.get('source_freeze_status')!='FROZEN_REVIEWED_SOURCE_INPUTS':
            raise Hold('Final author source and full intended-type audit inputs are not frozen')
        require(self.p['module_count']==2 and self.p['endpoint_count']==2 and
                [r['module'] for r in self.p['modules']]==MODULES, 'two ordered remaining targets and two unchanged endpoints')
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
        self.validate_accepted_context()
        self.validate_words_acceptance()
        self.prepare_extra_input_rows()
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
            require([a['application_reference'] for a in spec['assertions']]==APPLICATION_REFERENCES[m] and
                    all(':=' in a['declaration'] and
                        a['application_reference'] in {a['endpoint'],a['endpoint'].removeprefix('UniformSixRelaxationProbe.')} and
                        a['declaration'].count(a['application_reference'])==1 for a in spec['assertions']),
                    'each exact independently reviewed assertion names its canonical endpoint reference')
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
        require(selection['accepted_context_sha256']==CONTEXT_SHA256 and selection['dependency_count']==371 and
                len(seen)==371 and order==selection['dependency_order'] and not set(MODULES)&seen,
                'exact371 reachable accepted inputs; no earlier consumer imported')
        self.rows={m:self.context_rows[m] for m in order}
        self.dependency_order=order
        self.dependencies=self.rows
        require({group:sum(r['group']==group for r in self.rows.values()) for group in
                 ['COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2','PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1','CLOCK_ABSOLUTE_INPUT1','PHYSICAL_ACCEPTED_PREFIX2']}==
                {'COHERENT128':109,'RANK_OLD55':55,'RANK_NEW199':199,'TAILBRIDGE1':1,'WORDS_ACCEPTED2':2,'PERIODIC_SEGMENT_ACCEPTED1':1,'CLOCK_COMPLEMENT_INPUT1':1,'CLOCK_ABSOLUTE_INPUT1':1,'PHYSICAL_ACCEPTED_PREFIX2':2},
                'exact source-bound selected groups')
        require(all(r['group'] in {'COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2','PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1','CLOCK_ABSOLUTE_INPUT1','PHYSICAL_ACCEPTED_PREFIX2'} for r in self.rows.values()), 'no unused fourth inputs')
        self.report.update(local_target_source_and_full_type_metadata_passed=True,
            complete_source_closure_count=373,requested_dependency_pairs=371,
            known_accepted_dependency_pairs=371-len(self.pending_extra_modules),
            pending_accepted_input_receipts=self.pending_extra_modules)
        self.save()
        if self.pending_extra_modules:
            raise Hold('Exact accepted Complement and Absolute objects or original receipts are still unresolved; no retrieval or native work')
        for m,row in self.rows.items():
            require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+',m) is not None, 'canonical module')
            for kind in ['lean','olean']:
                e=row[kind];prefix='sources/' if kind=='lean' else 'objects/'
                require(e['member']==prefix+m.replace('.','/')+'.'+kind and isinstance(e['bytes'],int) and e['bytes']>0 and
                        re.fullmatch('[0-9a-f]{64}',e['sha256']) is not None, 'canonical exact input member')
        self.report.update(local_source_and_acceptance_metadata_passed=True,recorded_accepted_context_pairs=398,recorded_prior_context_pairs=391,
            recorded_accepted_dependency_pairs=371,unused_context_pairs_not_materialized=27,
            accepted_dependency_tree_materialized=False,requested_endpoint_count=2,
            imported_audit_scope='Explicit complete intended-type assertions and exact named-endpoint axiom inventories',
            imported_full_type_assertions_requested=2)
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
            'original_run':51668830869,'original_context_pairs':391,'selected_pairs':364,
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

    def validate_original_module_receipt(self, transport, source_identity, endpoints, imported_full_types):
        require(transport['native_calls']==0 and not transport['original_receipts_rewritten'],
                'copy-only original accepted evidence; no new dependency proof actions')
        row=transport['dependency'];module=row['module'];files=transport['files'];data={}
        for role,spec in files.items():
            b=self.packet_file(spec['file']).read_bytes()
            require(spec['kind']=='FROZEN_PACKET_FILE' and spec['encoding']=='raw' and
                    len(b)==spec['bytes'] and digest(b)==spec['sha256'] and
                    hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==spec['git_blob'],
                    'exact original reused module bytes: '+role)
            data[role]=b
        require((len(data['source']),digest(data['source']))==source_identity and
                imports(data['source'].decode())==row['imports'] and
                row['source_locator']==files['source'] and row['object_locator']==files['object'],
                'source-bound accepted pair and original imports')
        for role,kind in [('source','lean'),('object','olean')]:
            e=row[kind];prefix='sources/' if kind=='lean' else 'objects/'
            require(e['member']==prefix+module.replace('.','/')+'.'+kind and
                    len(data[role])==e['bytes'] and digest(data[role])==e['sha256'],
                    'canonical exact reused source/object pair')
        master=json.loads(data['master']);target=json.loads(data['module_receipt']);pins=json.loads(data['pins'])
        origin=transport['expected_original']
        require(str(master['workflow_run'])==str(origin['run_id']) and
                str(master['workflow_attempt'])==str(origin['run_attempt']) and
                master['workflow_commit']==origin['source_commit'] and
                master['status']==origin['master_status'] and master['completed_modules']==origin['completed_modules'],
                'actual original producer and unchanged enclosing status')
        require(master['pins_sha256']==digest(data['pins']) and
                pins['toolchain']==self.p['toolchain'] and pins['runtime']==self.p['runtime'] and
                pins['resource_limits']==LIMITS and master['dependency_compilations']==master['dependency_replays']==0,
                'original pins and exact runtime; no old replay')
        reuse=master['runtime_reuse']
        require(reuse['compiler_sha256']==self.p['runtime']['compiler_sha256'] and
                reuse['checker_sha256']==self.p['runtime']['checker_sha256'] and
                reuse['checker_source_commit']==self.p['runtime']['checker_source_commit'],
                'actual original official runtime identities')
        require(not reuse['runtime_rebuilt'] and not reuse['checker_rebuilt'], 'original accepted runtime reuse')
        matches=[r for r in master['modules'] if r['module']==module]
        require(matches==[target] and module in master['completed_modules'] and
                target['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED' and
                target['verified'] and target['same_object'] and target['source_unchanged'] and target['dependency_bytes_unchanged'],
                'original target receipt equals passed master entry')
        require(target['source_sha256']==row['lean']['sha256'] and target['object_bytes']==row['olean']['bytes'] and
                target['object_sha256_before_replay']==target['object_sha256_after_replay']==
                target['object_sha256_after_audit']==row['olean']['sha256'],
                'same original emitted object through all successful stages')
        require(target['expected_endpoints']==endpoints and
                target['source_present_at_exit'] and target['object_present_at_exit'] and
                target['source_at_exit']=={'artifact':'target_sources/'+module.replace('.','/')+'.lean',
                    'bytes':row['lean']['bytes'],'sha256':row['lean']['sha256']} and
                target['object_at_exit']=={'artifact':'target_objects/'+module.replace('.','/')+'.olean',
                    'bytes':row['olean']['bytes'],'sha256':row['olean']['sha256']},
                'preserved original source/object endpoint evidence')
        source_pin=[r for r in pins['modules'] if r['module']==module]
        require(len(source_pin)==1 and source_pin[0]['source_sha256']==row['lean']['sha256'] and
                source_pin[0]['source_bytes']==row['lean']['bytes'] and source_pin[0]['imports']==row['imports'] and
                source_pin[0]['endpoints']==endpoints and
                pins['prepared_files'][source_pin[0]['audit_file']]==digest(data['audit_source']),
                'original exact source and audit pins')
        audit=data['audit_source'].decode();audit_clean=strip_lean(audit)
        require(imports(audit)==[module] and re.findall(r'^#print axioms (\S+)$',audit_clean,re.M)==endpoints,
                'original named imported endpoints')
        require(not list(banned_matches(audit_clean)) and not list(meta_matches(audit_clean)) and
                not re.search(r'\bsorryAx\b',audit_clean), 'original imported audit mechanisms')
        if imported_full_types:
            require(target.get('imported_full_type_assertions') is True and
                    target.get('imported_type_assertion_count')==len(endpoints) and
                    target.get('imported_audit_source_sha256')==digest(data['audit_source']),
                    'actual original complete intended-type audit receipt')
        else:
            require(not target.get('imported_full_type_assertions',False),
                    'historical axiom-only audit is never relabeled as full-type')
        findings=parse_axioms(data['audit_log'].decode())
        require(findings==target['imported_axioms']==parse_axioms(data['compile_log'].decode()) and
                set(findings)==set(endpoints) and all(set(xs)<=set(ALLOWED_AXIOMS) for xs in findings.values()),
                'actual original imported axioms and compile log agree')
        stages=[]
        for stage,role in [('strict_compile','compile_log'),('official_same_object_replay','replay_log'),
                           ('imported_endpoint_audit','audit_log')]:
            summary=target['stages'][stage]
            steps=[r for r in master['steps'] if r['label']==summary['native_label']]
            require(len(steps)==1, 'one original native stage record')
            step=steps[0]
            require(summary['status']==summary['native_status']==step['status']=='PASSED' and
                    summary['process_started'] and summary['exit_code']==step['exit_code']==0 and
                    not summary['wall_timeout'] and not step['wall_timeout'] and
                    summary['log_sha256']==step['log_sha256']==digest(data[role]) and
                    step['limits']==LIMITS and step['child_reaped'] and step['child_wait_attempted'] and
                    step['process_group_cleanup_attempted'] and not step['cleanup_errors'] and not step['control_errors'],
                    'original successful serial stage, exact raw log and cleanup')
            require(step['requested_at_utc']<=step['started_at_utc']<=step['finished_at_utc'], 'actual stage timestamps')
            if stages:require(stages[-1]['finished_at_utc']<=step['requested_at_utc'], 'original compile/replay/audit sequence')
            stages.append(step)
        build,replay,audit_stage=stages
        env=build['environment'];objroot=env['LEAN_PATH'];sysroot=env['LEAN_SYSROOT']
        require(all(s['environment']==env for s in stages) and
                env['LEAN_NUM_THREADS']==env['KERNEL_REPLAY_JOBS']==env['KERNEL_REPLAY_BATCH_SIZE']=='1',
                'same original import context and one native worker')
        lean=sysroot+'/bin/lean';source_path=objroot+'/'+module.replace('.','/')+'.lean'
        object_path=source_path[:-5]+'.olean'
        require(build['cwd']==replay['cwd']==objroot and
                build['command']==[lean,'-j1','-DwarningAsError=true','--root='+objroot,'-o',object_path,source_path] and
                len(replay['command'])==2 and Path(replay['command'][0]).name=='lean4checker' and replay['command'][1]==module and
                audit_stage['command']==[lean,'-j1','-DwarningAsError=true','--root='+audit_stage['cwd'],
                    audit_stage['cwd']+'/ImportedAudit.lean'], 'actual original strict/same-object/imported-audit commands')
        self.report.setdefault('additional_accepted_input_reuse',{})[module]={
            'original_run':origin['run_id'],'original_source_commit':origin['source_commit'],
            'original_master_status':master['status'],'original_module_status':target['status'],
            'source_sha256':row['lean']['sha256'],'object_sha256':row['olean']['sha256'],
            'original_master_sha256':digest(data['master']),'original_module_receipt_sha256':digest(data['module_receipt']),
            'original_imported_full_type_assertions':imported_full_types,
            'dependency_compilations':0,'dependency_replays':0,'original_receipts_rewritten':False}
        return row

    def prepare_extra_input_rows(self):
        bindings=self.frozen_json('pending_input_bindings.json')
        require(bindings['schema']=='p196-r62-physical-visible-extra-input-bindings-v1' and
                bindings['new_native_calls']==0, 'explicit extra input contract')
        transport=self.frozen_json(bindings['periodic_transport_file'])
        require(file_sha(self.packet_file(bindings['periodic_transport_file']))==bindings['periodic_transport_sha256']==
                self.p['periodic_transport_sha256'], 'exact recovered PeriodicSegment evidence')
        require(transport['schema']=='p196-r62-periodicsegment-original-accepted-transport-v1' and
                transport['files']['master']['sha256']=='dab2ba205ce010576bca8fa6a9ac8cb2981b24d60aa7d9490b5dfddd7ef09b14' and
                transport['files']['module_receipt']['sha256']=='a5ed8e5c7d13d35b30038176bc237228ec956093a792b7a6fada38a20b86cf82' and
                transport['files']['pins']['sha256']=='dc737b50df6049f9d1832783b287cc8822f5006c5b818365b973cec4acce5db8' and
                transport['expected_original']['run_id']==51655714232 and
                transport['expected_original']['master_status']=='FAILED',
                'fixed original accepted target within its honestly failed cohort')
        periodic='P196.UniformSixRelaxationProbe.PeriodicSegment'
        row=self.validate_original_module_receipt(transport,(5528,'f1e3bc7bebc94162b1247e300e7e6a44033ba303a5fd6985316abc59c3ca6369'),
                                                  PERIODIC_ENDPOINTS,False)
        require(row['module']==periodic and row['imports']==['Init.Omega'] and
                row['group']=='PERIODIC_SEGMENT_ACCEPTED1' and periodic not in self.context_rows,
                'one accepted periodic helper with no added project imports')
        self.context_rows[periodic]=row
        clock=bindings['clock_complement'];module='P196.UniformSixRelaxationProbe.StationaryClockComplement'
        require(clock['module']==module and module not in self.context_rows and
                (clock['source_bytes'],clock['source_sha256'])==(10699,'c5d7ba81b388ad503414a9fd4864d9a2b30597392f606451335eef5ac4803306') and
                clock['source_git_blob']=='de869372fa9abaea58ebb06e31effd35e50db7c8',
                'exact author-reviewed prerequisite source; no accepted object inferred')
        b=self.packet_file(clock['source_file']).read_bytes()
        require(len(b)==clock['source_bytes'] and digest(b)==clock['source_sha256'] and
                hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==clock['source_git_blob'] and
                imports(b.decode())==clock['imports'], 'actual pending prerequisite source and imports')
        self.pending_extra_modules=[]
        if clock['accepted_transport'] is None:
            require(all(clock[k] is None for k in ['artifact','object','master_receipt','module_receipt']) and
                    bindings['accepted_clock_endpoints_claimed']==0, 'unresolved receipt/object slots remain null')
            self.pending_extra_modules=[module]
            self.context_rows[module]={'module':module,'group':'CLOCK_COMPLEMENT_INPUT1','imports':clock['imports'],
                'lean':{'member':'sources/'+module.replace('.','/')+'.lean','bytes':clock['source_bytes'],'sha256':clock['source_sha256']},
                'olean':None,'acceptance':None,'status':'PENDING_ACTUAL_ACCEPTANCE'}
        else:
            require(all(clock[k] is not None for k in ['artifact','object','master_receipt','module_receipt']),
                    'all genuine prerequisite object/receipt bindings are required together')
            spec=clock['accepted_transport']
            require(isinstance(spec,dict) and set(spec)=={'file','sha256'} and
                    file_sha(self.packet_file(spec['file']))==spec['sha256'], 'frozen actual prerequisite transport')
            transport=self.frozen_json(spec['file'])
            observed=clock['observed_current_run']
            require(transport['expected_original']['run_id']==observed['run_id'] and
                    transport['expected_original']['source_commit']==observed['source_commit'] and
                    transport['expected_original']['run_attempt']==1 and
                    transport['artifact']==clock['artifact'] and
                    transport['files']['object']==clock['object'] and
                    transport['files']['master']==clock['master_receipt'] and
                    transport['files']['module_receipt']==clock['module_receipt'],
                    'actual producer, artifact and raw receipt bindings; no speculative acceptance')
            row=self.validate_original_module_receipt(transport,
                (clock['source_bytes'],clock['source_sha256']),CLOCK_ENDPOINTS,True)
            require(row['module']==module and row['imports']==clock['imports'] and
                    row['group']=='CLOCK_COMPLEMENT_INPUT1' and bindings['accepted_clock_endpoints_claimed']==4,
                    'reuse only the actually accepted four-endpoint prerequisite')
            self.context_rows[module]=row
        absolute=bindings['absolute_visible_cycle']
        module='P196.UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute'
        require(absolute['module']==module and module not in self.context_rows and
                (absolute['source_bytes'],absolute['source_sha256'])==(7372,'05c059925d1d6adf9a8b74e0678f9017f3afaa7d98842d847aa2fb0994a21bc5') and
                absolute['source_git_blob']=='309b3ed05fa067cdad5d48488a73b0d5739095bc',
                'exact separately reviewed Absolute source; no accepted object inferred')
        b=self.packet_file(absolute['source_file']).read_bytes()
        require(len(b)==absolute['source_bytes'] and digest(b)==absolute['source_sha256'] and
                hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==absolute['source_git_blob'] and
                imports(b.decode())==absolute['imports'], 'actual pending Absolute source and imports')
        if absolute['accepted_transport'] is None:
            require(all(absolute[k] is None for k in ['observed_current_run','artifact','object','master_receipt','module_receipt']) and
                    bindings['accepted_absolute_endpoints_claimed']==0, 'unresolved Absolute producer/object/receipt slots remain null')
            self.pending_extra_modules.append(module)
            self.context_rows[module]={'module':module,'group':'CLOCK_ABSOLUTE_INPUT1','imports':absolute['imports'],
                'lean':{'member':'sources/'+module.replace('.','/')+'.lean','bytes':absolute['source_bytes'],'sha256':absolute['source_sha256']},
                'olean':None,'acceptance':None,'status':'PENDING_ACTUAL_ACCEPTANCE'}
        else:
            require(all(absolute[k] is not None for k in ['observed_current_run','artifact','object','master_receipt','module_receipt']),
                    'all genuine Absolute producer/object/receipt bindings are required together')
            spec=absolute['accepted_transport']
            require(isinstance(spec,dict) and set(spec)=={'file','sha256'} and
                    file_sha(self.packet_file(spec['file']))==spec['sha256'], 'frozen actual Absolute transport')
            transport=self.frozen_json(spec['file']);observed=absolute['observed_current_run']
            require(isinstance(observed['run_id'],int) and observed['run_id']>0 and
                    re.fullmatch('[0-9a-f]{40}',observed['source_commit']) is not None and
                    transport['expected_original']['run_id']==observed['run_id'] and
                    transport['expected_original']['source_commit']==observed['source_commit'] and
                    transport['expected_original']['run_attempt']==1 and
                    transport['artifact']==absolute['artifact'] and transport['files']['object']==absolute['object'] and
                    transport['files']['master']==absolute['master_receipt'] and
                    transport['files']['module_receipt']==absolute['module_receipt'],
                    'actual Absolute producer, artifact and raw receipt bindings')
            row=self.validate_original_module_receipt(transport,
                (absolute['source_bytes'],absolute['source_sha256']),
                ['UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute.three_visible_return_in_saved_core'],True)
            require(row['module']==module and row['imports']==absolute['imports'] and
                    row['group']=='CLOCK_ABSOLUTE_INPUT1' and bindings['accepted_absolute_endpoints_claimed']==1,
                    'reuse only the actually accepted one-endpoint Absolute prerequisite')
            self.context_rows[module]=row
        self.prepare_physical_prefix_rows()
        require(len(self.context_rows)==398, '393 accepted-context names plus three earlier inputs and two genuine physical inputs')
        require(self.p['required_dependency_pairs']==371 and
                self.p['accepted_dependency_pairs']==371-len(self.pending_extra_modules) and
                self.p['pending_accepted_dependency_pairs']==len(self.pending_extra_modules) and
                self.p['accepted_extended_context_pairs']==398-len(self.pending_extra_modules),
                'accepted counts exclude each unresolved prerequisite receipt')
        self.report.update(recorded_source_context_pairs=398,recorded_accepted_context_pairs=398-len(self.pending_extra_modules),
                           pending_accepted_input_receipts=self.pending_extra_modules)

    def prepare_physical_prefix_rows(self):
        transport_file='physical_prefix_transport.json'
        require(file_sha(self.packet_file(transport_file))==self.p['physical_prefix_transport_sha256'],
                'frozen genuine physical-prefix transport')
        transport=self.frozen_json(transport_file)
        require(transport['schema']=='p196-r62-physical-prefix-original-accepted-transport-v1' and
                transport['native_calls']==0 and not transport['original_receipts_rewritten'] and
                transport['checkpoint_commit']=='cee780ed7289616c1d7bf46c2266a13455c11c29',
                'two genuine original accepted inputs within the failed physical cohort')
        handoff_spec=transport['original_handoff']
        handoff_bytes=self.packet_file(handoff_spec['file']).read_bytes()
        require(len(handoff_bytes)==51929==handoff_spec['bytes'] and
                digest(handoff_bytes)==handoff_spec['sha256']=='feb53977a2552207e7d08fcd7c67d34e802f04007c170520c7f416456721dccd' and
                hashlib.sha1(b'blob '+str(len(handoff_bytes)).encode()+b'\0'+handoff_bytes).hexdigest()==
                handoff_spec['git_blob']=='4cf5b1b59910bd0cb29f2ad73cecf1502c3220b1',
                'exact permanent original-prefix handoff')
        handoff=json.loads(handoff_bytes)
        require(handoff['producer']=={'run_id':51689239710,'job_id':159783316770,
                    'artifact_id':17809524373,'run_attempt':1,'workflow_id':467448764,
                    'source_commit':'b0276b14769035f254ccaa1211caadb32c28a1e0',
                    'held_checkpoint':'a51420b975958e27785984fdf0d599c37aaf9bb1',
                    'status':'completed','conclusion':'failure'} and
                handoff['original_master_status']=='FAILED' and
                handoff['original_master_aggregate_accepted_count']==0 and
                list(handoff['accepted_dependency_rows'])==PHYSICAL_PREFIX_MODULES and
                len(transport['module_transports'])==2,
                'original failed aggregate is retained; only the actual first two passed modules are reused')
        for module,item in zip(PHYSICAL_PREFIX_MODULES,transport['module_transports']):
            expected=dict(handoff['accepted_dependency_rows'][module])
            expected['source_locator']=item['files']['source']
            expected['object_locator']=item['files']['object']
            require(item['dependency']==expected and module not in self.context_rows and
                    item['expected_original']=={'run_id':51689239710,'run_attempt':1,
                      'source_commit':'b0276b14769035f254ccaa1211caadb32c28a1e0',
                      'master_status':'FAILED','completed_modules':PHYSICAL_PREFIX_MODULES} and
                    item['files']['master']['sha256']=='3a698f5754851071d1e1f302830f3c0857779fd57dbc71224d53944fde5f8ac9' and
                    item['files']['pins']['sha256']=='ca2a526cb50b08480de0c9c1b38600dc94dbb3990415fb3bc3d11900b857f9ff',
                    'exact original per-module acceptance and unchanged producer context')
            row=self.validate_original_module_receipt(item,PHYSICAL_PREFIX_SOURCE_PINS[module],
                    PHYSICAL_PREFIX_ENDPOINTS[module],True)
            require(row['group']=='PHYSICAL_ACCEPTED_PREFIX2' and
                    row['olean']['sha256']==PHYSICAL_PREFIX_OBJECT_PINS[module] and
                    row['acceptance']['per_module_dependency_postcheck_at_acceptance'] is True and
                    row['acceptance']['final_global_postfailure_checksum_claimed'] is False and
                    row['acceptance']['canonical_replay_key'] is None,
                    'reuse original target objects without a fabricated whole-cohort acceptance or final checksum')
            self.context_rows[module]=row
        self.validate_prior_physical_failure(transport)
        self.report['physical_prefix_input_reuse']={
            'checkpoint_commit':transport['checkpoint_commit'],'original_run':51689239710,
            'original_master_status':'FAILED','original_aggregate_accepted_count':0,
            'accepted_modules':PHYSICAL_PREFIX_MODULES,'accepted_endpoints':2,
            'per_module_dependency_postchecks_at_acceptance':True,
            'global_postfailure_dependency_checksum_claimed':False,
            'dependency_compilations':0,'dependency_replays':0}

    def validate_prior_physical_failure(self, transport):
        prior=transport['original_failure'];data={}
        for role,spec in prior['files'].items():
            b=self.packet_file(spec['file']).read_bytes()
            require(spec['kind']=='FROZEN_PACKET_FILE' and spec['encoding']=='raw' and
                    len(b)==spec['bytes'] and digest(b)==spec['sha256'] and
                    hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==spec['git_blob'],
                    'exact original physical failure bytes: '+role)
            data[role]=b
        require(len(data['zip'])==2822890 and
                digest(data['zip'])=='a2d0ec742bd05091bb2f6b72b6e9cd5f7cbd7277b9d90764c039a8650a26b24d' and
                digest(data['master'])=='3a698f5754851071d1e1f302830f3c0857779fd57dbc71224d53944fde5f8ac9' and
                digest(data['failed_module_receipt'])=='691cedb3953b6af60aebc2a1afd7e79ce7378eb242a963f20249c3e9ade4d3d1' and
                digest(data['failed_log'])=='0df5e60d835aa3e151cd2a131b6067ca8ee8864db49d8cfe97df4abb22e5d255' and
                digest(data['failed_source'])=='11fb053637d15d6ea9c96085b509b7bc59dda1e5d66f95fb3d75f3ab5259bff5',
                'one immutable reviewed failed attempt, never a generalized resume allowance')
        master=json.loads(data['master']);failed=json.loads(data['failed_module_receipt'])
        pins=json.loads(data['pins'])
        require(master['status']=='FAILED' and master['workflow_run']=='51689239710' and
                master['workflow_attempt']=='1' and
                master['workflow_commit']=='b0276b14769035f254ccaa1211caadb32c28a1e0' and
                master['completed_modules']==PHYSICAL_PREFIX_MODULES and
                master['target_modules']==PHYSICAL_PREFIX_MODULES+MODULES and
                [x['module'] for x in master['modules']]==PHYSICAL_PREFIX_MODULES+[MODULES[0]] and
                master['modules'][2]==failed and master['accepted_endpoint_count']==0 and
                not master['all_target_endpoints_verified'] and
                'dependency_bytes_unchanged' not in master and
                master['native_processes_started']==8 and master['target_compilations']==3 and
                master['target_replays']==master['imported_audits']==2 and
                master['dependency_compilations']==master['dependency_replays']==0,
                'exact original failed prefix: two passed triples, one failed compile, fourth unattempted')
        require(master['runner_sha256']=='27e4e40c06c987deb9e38a989e03871bc461d61f6c39b5482b4c2b3b044b955b' and
                master['reviewed_native_controller_sha256']==REVIEWED_RUNNER_SHA256 and
                master['pins_sha256']==digest(data['pins'])==
                'ca2a526cb50b08480de0c9c1b38600dc94dbb3990415fb3bc3d11900b857f9ff' and
                pins['runtime']==self.p['runtime'] and pins['resource_limits']==LIMITS and
                pins['workflow_file']==self.p['workflow_file'] and
                pins['publisher_branch']==self.p['publisher_branch'],
                'same original workflow, native engine, limits and official runtime')
        require(failed['module']==MODULES[0] and failed['status']=='FAILED' and not failed['verified'] and
                failed['source_sha256']=='11fb053637d15d6ea9c96085b509b7bc59dda1e5d66f95fb3d75f3ab5259bff5' and
                failed['prior_completed_modules']==PHYSICAL_PREFIX_MODULES and
                failed['source_present_at_exit'] and not failed['object_present_at_exit'] and
                not failed['partial_object_preserved'] and
                not any(k.startswith('object_sha256') for k in failed) and
                all(failed['stages'][stage]=={'status':'NOT_REQUESTED','process_started':False}
                    for stage in ['official_same_object_replay','imported_endpoint_audit']),
                'failed third source is unaccepted and has no emitted object, replay or audit')
        stage=failed['stages']['strict_compile']
        require(stage=={'status':'FAILED_OR_NOT_STARTED','process_started':True,
                       'native_label':'03_PhysicalFourVisibleReturnCore_strict_compile',
                       'native_status':'FAILED','exit_code':1,'wall_timeout':False,
                       'log_sha256':digest(data['failed_log'])},
                'actual strict compiler failure, with no control or resource-limit failure inferred')
        expected_labels=['runtime_identity']
        for index,module in enumerate(PHYSICAL_PREFIX_MODULES,1):
            expected_labels.extend(str(index).zfill(2)+'_'+module.split('.')[-1]+'_'+stage
                for stage in ['strict_compile','official_same_object_replay','imported_endpoint_audit'])
        expected_labels.append('03_PhysicalFourVisibleReturnCore_strict_compile')
        require([step['label'] for step in master['steps']]==expected_labels,
                'exact original eight serial native processes')
        for index,step in enumerate(master['steps']):
            require(step['limits']==LIMITS and step['child_reaped'] and step['child_wait_attempted'] and
                    step['process_group_cleanup_attempted'] and not step['cleanup_errors'] and
                    not step['control_errors'] and not step['wall_timeout'] and
                    step['requested_at_utc']<=step['started_at_utc']<=step['finished_at_utc'] and
                    step['status']==('FAILED' if index==7 else 'PASSED') and
                    step['exit_code']==(1 if index==7 else 0), 'original actual status, timestamps and clean reaping')
            if index:
                require(master['steps'][index-1]['finished_at_utc']<=step['requested_at_utc'],
                        'original first-failure run remained serial')
        require(data['runtime_log'].decode().strip()==self.p['compiler_version'] and
                master['steps'][0]['log_sha256']==digest(data['runtime_log']) and
                master['steps'][-1]['log_sha256']==digest(data['failed_log']),
                'original runtime and failed raw log hashes')
        with zipfile.ZipFile(io.BytesIO(data['zip'])) as archive:
            entries=archive.infolist();names=[x.filename for x in entries]
            require(len(names)==len(set(names))==144 and
                    all(not x.is_dir() and not x.filename.startswith('/') and
                        '..' not in Path(x.filename).parts and
                        ((x.external_attr>>16)&0o170000) in {0,0o100000} for x in entries),
                    'exact regular original artifact members; no extraction or symlink inputs')
            require(archive.read('receipt.json')==data['master'] and
                    archive.read('pins.json')==data['pins'] and
                    archive.read('module_receipts/PhysicalFourVisibleReturnCore.json')==data['failed_module_receipt'] and
                    archive.read('logs/03_PhysicalFourVisibleReturnCore_strict_compile.log')==data['failed_log'] and
                    archive.read('target_sources/'+MODULES[0].replace('.','/')+'.lean')==data['failed_source'] and
                    archive.read('logs/runtime_identity.log')==data['runtime_log'],
                    'copied failure evidence is byte-identical to the unchanged original artifact')
            require(digest(archive.read('frozen_packet/controller.py'))==master['runner_sha256'] and
                    digest(archive.read('frozen_packet/reviewed_runner.py'))==REVIEWED_RUNNER_SHA256 and
                    archive.read('frozen_packet/audits/PhysicalFourVisibleReturnCoreImportedAudit.lean.txt')==
                        self.packet_file(self.p['modules'][0]['audit_file']).read_bytes() and
                    archive.read('frozen_packet/'+self.p['modules'][1]['source_file'])==
                        self.packet_file(self.p['modules'][1]['source_file']).read_bytes() and
                    archive.read('frozen_packet/'+self.p['modules'][1]['audit_file'])==
                        self.packet_file(self.p['modules'][1]['audit_file']).read_bytes(),
                    'unchanged original controls, fourth target, and both complete intended-type audits')
            require({n for n in names if n.startswith('target_objects/')}==
                    {'target_objects/'+m.replace('.','/')+'.olean' for m in PHYSICAL_PREFIX_MODULES} and
                    {n for n in names if n.startswith('module_receipts/')}==
                    {'module_receipts/'+m.split('.')[-1]+'.json' for m in PHYSICAL_PREFIX_MODULES+[MODULES[0]]},
                    'original artifact contains only the two accepted objects and three attempted-module receipts')
            for item in transport['module_transports']:
                module=item['dependency']['module'];short=module.split('.')[-1]
                members={'source':'target_sources/'+module.replace('.','/')+'.lean',
                         'object':'target_objects/'+module.replace('.','/')+'.olean',
                         'master':'receipt.json','module_receipt':'module_receipts/'+short+'.json',
                         'pins':'pins.json','audit_source':'frozen_packet/audits/'+short+'ImportedAudit.lean.txt'}
                for stage,role in [('strict_compile','compile_log'),('official_same_object_replay','replay_log'),
                                   ('imported_endpoint_audit','audit_log')]:
                    target=next(x for x in master['modules'] if x['module']==module)
                    members[role]='logs/'+target['stages'][stage]['native_label']+'.log'
                require(set(members)==set(item['files']) and
                        all(archive.read(member)==self.packet_file(item['files'][role]['file']).read_bytes()
                            for role,member in members.items()),
                        'all original accepted-prefix source/object/receipt/type/log roles match the same ZIP')
        repaired=self.packet_file(self.p['modules'][0]['source_file']).read_bytes()
        old=b'Nat.mod_self,Nat.add_zero,'
        new=b'Nat.mod_self,Nat.add_zero,Nat.zero_add,'
        require(repaired.count(new)==1 and repaired.replace(new,old)==data['failed_source'],
                'sole proof-only Nat.zero_add repair of the actual failed source')
        require(self.p['prior_failed_run']=={
            'run_id':51689239710,'run_attempt':1,'source_commit':'b0276b14769035f254ccaa1211caadb32c28a1e0',
            'status':'completed','conclusion':'failure','artifact_id':17809524373,
            'artifact_sha256':'a2d0ec742bd05091bb2f6b72b6e9cd5f7cbd7277b9d90764c039a8650a26b24d',
            'master_sha256':'3a698f5754851071d1e1f302830f3c0857779fd57dbc71224d53944fde5f8ac9',
            'checkpoint_commit':'cee780ed7289616c1d7bf46c2266a13455c11c29'},
            'only the explicitly reviewed failed run can be an allowed prior attempt')
        self.report['prior_failed_run_validation']={
            'validated':True,'run_id':51689239710,'original_master_status':'FAILED',
            'original_aggregate_accepted_count':0,'accepted_prefix_modules':PHYSICAL_PREFIX_MODULES,
            'failed_compile_module':MODULES[0],'unattempted_module':MODULES[1],
            'original_artifact_sha256':digest(data['zip']),
            'original_master_sha256':digest(data['master']),
            'original_failed_log_sha256':digest(data['failed_log']),
            'whole_original_artifact_checked':True,'original_receipts_rewritten':False,
            'global_postfailure_dependency_checksum_claimed':False,
            'dependency_compilations':0,'dependency_replays':0}

    def release_and_dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Source/control packet held before dependency retrieval or native execution')
        require(isinstance(self.p['release_reference'],str) and
                self.p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'),
                'recorded exact two-target selective retry release')
        require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1',
                'one isolated hosted attempt')
        require(self.p['prior_run_policy']=='ALLOW_ONLY_EXACT_REVIEWED_FAILED_PHYSICAL_PREFIX_ATTEMPT' and
                self.report['prior_failed_run_validation']['validated'] is True,
                'no prior attempt is allowed without the exact original failed artifact validation')
        require(self.p['workflow_file']=='serotine62-physical-visible-return.yml' and
                self.p['publisher_branch']=='research/serotine62-periodic-core-verify-20261224' and
                self.p['prior_run_scope']=={'workflow_file':self.p['workflow_file'],
                    'original_target_modules':PHYSICAL_PREFIX_MODULES+MODULES,'target_modules':MODULES},
                'the same original workflow and finite publisher guard the selective retry')
        current=int(os.environ['GITHUB_RUN_ID'])
        runs=self.api('/actions/workflows/'+self.p['workflow_file']+'/runs?per_page=100')
        records=runs['workflow_runs'];prior=[x for x in records if x['id']!=current]
        self.report['prior_workflow_runs']=[{k:x.get(k) for k in
            ['id','run_attempt','head_sha','head_branch','status','conclusion']} for x in prior]
        self.save()
        if (runs.get('total_count')!=2 or len(records)!=2 or
                {x['id'] for x in records}!={current,51689239710} or current==51689239710 or
                len(prior)!=1):
            raise Hold('Only the current run and the one explicitly reviewed failed physical attempt are allowed')
        previous=prior[0];active=next(x for x in records if x['id']==current)
        if not (previous.get('run_attempt')==1 and previous.get('status')=='completed' and
                previous.get('conclusion')=='failure' and
                previous.get('head_sha')=='b0276b14769035f254ccaa1211caadb32c28a1e0' and
                previous.get('head_branch')==self.p['publisher_branch'] and
                active.get('run_attempt')==1 and active.get('head_sha')==os.environ.get('GITHUB_SHA') and
                active.get('head_branch')==self.p['publisher_branch'] and active.get('status')=='in_progress'):
            raise Hold('Actual workflow history does not match the exact reviewed prior failure and current attempt')
        self.report['prior_run_guard_passed']={'reviewed_failed_run':51689239710,'current_run':current,
            'same_workflow':self.p['workflow_file'],'same_branch':self.p['publisher_branch'],
            'all_other_prior_runs_rejected':True}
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
        require(len(expected)==256 and len(selected)==218 and set(selected)<=set(expected), 'exact109 of original128 pairs selected')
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
                len(self.source_map)==109 and len(self.archive_members)==218, 'original archive validated; exactly109 pairs materialized')
        self.report['restored_dependency_pairs']=109
        self.save()
        for module in self.dependency_order:
            row=self.rows[module]
            if row['group']=='COHERENT128':continue
            source=self.fetch_blob({**row['source_locator'],'bytes':row['lean']['bytes'],'sha256':row['lean']['sha256']},'accepted source')
            require(imports(source.decode())==row['imports'], 'actual original source imports')
            encoded=self.fetch_blob(row['object_locator'],'accepted object')
            if row['group'] in {'WORDS_ACCEPTED2','PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1','CLOCK_ABSOLUTE_INPUT1','PHYSICAL_ACCEPTED_PREFIX2'}:
                require(row['object_locator']['encoding']=='raw', 'exact original raw accepted extra input object')
                obj=encoded
            else:
                compressed=base64.b64decode(b''.join(encoded.split()),validate=True)
                with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
                    obj=stream.read(row['olean']['bytes']+1)
            self.save_dependency_file(row['lean'],source);self.save_dependency_file(row['olean'],obj)
            self.source_map[module]=source.decode();self.report['restored_dependency_pairs']+=1
            if self.report['restored_dependency_pairs']%10==0:self.save()
        require(self.report['restored_dependency_pairs']==len(self.source_map)==371 and len(self.archive_members)==742, 'all371 exact selected pairs')
        for module,source in self.source_map.items():
            require(imports(source)==self.rows[module]['imports'], 'every actual source matches selected accepted closure')
        self.object_root=self.dependency_root/'objects';self.check_dependency_bytes()
        require(set(self.object_root.rglob('*.olean'))=={self.dependency_root/row['olean']['member'] for row in self.rows.values()}, 'no unaccepted or unused objects')
        self.report.update(verified_dependency_pairs=371,accepted_dependency_tree_materialized=True,
            source_preflight_passed=True,complete_source_closure_count=373)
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
        # sources and objects share this root with371 accepted objects.
        candidate = self.object_root
        accepted_objects = {candidate / member.removeprefix('objects/')
                            for member in self.archive_members if member.startswith('objects/')}
        require(len(accepted_objects) == 371 and set(candidate.rglob('*.olean')) == accepted_objects,
                'exactly371 accepted objects before new compilation')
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
        require(self.report['completed_modules'] == MODULES, 'both remaining physical and return-control targets independently completed')
        self.report.update(status='PHYSICAL_REMAINING_TWO_ENDPOINTS_PASSED_WITH_TWO_REUSED_TARGETS',
                           phase='complete', all_target_endpoints_verified=True,
                           accepted_endpoint_count=2, dependency_bytes_unchanged=True,
                           imported_full_type_assertions_verified=2)
        self.save()

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--pins',required=True)
    parser.add_argument('--work',required=True)
    parser.add_argument('--output',required=True)
    parser.add_argument('--validate-only',action='store_true')
    args=parser.parse_args()
    gate=PhysicalVisibleReturnGate(args)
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
