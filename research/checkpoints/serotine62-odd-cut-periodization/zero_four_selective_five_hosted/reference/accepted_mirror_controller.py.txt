#!/usr/bin/env python3
"""Held scalar and original-word mirror consumers; exact91 accepted inputs; no old proof actions."""
import argparse, base64, gzip, hashlib, io, json, os, re, shutil, signal, sys, tarfile, time, zipfile
from pathlib import Path
import urllib.request
import reviewed_runner as reviewed
from runtime_reuse import SafeRedirect, digest, file_sha, require, save_json
from lean_source import strip as strip_lean, imports, banned_matches, meta_matches
Hold, utc_now, parse_axioms = reviewed.Hold, reviewed.utc_now, reviewed.parse_axioms
LIMITS, ALLOWED_AXIOMS = reviewed.LIMITS, reviewed.ALLOWED_AXIOMS
GATE_WALL_BUDGET_SECONDS = reviewed.GATE_WALL_BUDGET_SECONDS
MODULES = ["P196.UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility","P196.UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility"]
SOURCE_PINS = {"P196.UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility":(3250,"8e29d154726c583fa56f112b0e9656bd87bb68f1b72cefa1124a520c29f40386"),"P196.UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility":(4518,"19f29f6d6ba5e70ea9ff528b98ba9ab6777dba9ada219d3249de805ed0c3343e")}
ENDPOINTS = {"P196.UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility":["UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility.no_two_consecutive_mirrored_outer_edges"],"P196.UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility":["UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility.no_original_word_mirrored_edges"]}
AUDIT_PINS = {"P196.UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility":"e50a9533930c3ae9bdeed23bf9fa4b15b1822669f8c171f49f7704b736b61b05","P196.UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility":"d78d13a35a821aac5037e7a1e4a8078368137246507c9953d57e78d0b4b827e5"}
TYPE_REVIEW_PINS = {"P196.UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility":["source_reviews/MirroredOuterThreeIncompatibility.root_source_review.json","9ee20d58e17cc18eda350c6c7098b766f071bb96ffff40858886346986c533eb"],"P196.UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility":["source_reviews/MirroredOuterThreeWordIncompatibility.root_source_review.json","b3fba918bb3b626929a2dc62f3dd45581c49833599b6168362fb320eb8d3ad38"]}
REVIEWED_RUNNER_SHA256 = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
CONTEXT_SHA256 = '43b397f070e77701a5fdfaaf63c17df37c9baca31ddf2dcf1a5a3f222a856ae2'
ACCEPTED_RECEIPT_SHA256 = '2d2ad9c90697de99d067b8707ce960e20e19736a2d3018d34dd63b645182db11'
ACCEPTED_PINS_SHA256 = '716bfb78cfb39c25e11ab2f285f114c2e5805fb0568aa33880cf823154c0a80b'

SUPPORT_ARCHIVE = {"repository":"taco-jpg/p196-algorithm","ref":"6b3e77826252ea2b23e487a397769c4bd9d2acec","path":"research/checkpoints/serotine92-outer11-support/evidence/run-51668700440-1/actual-evidence.tar.gz","git_blob":"faf41914f9aa0b4d08c8a8cdb40227fbccf0899b","bytes":6608039,"sha256":"ac081c490eaa10d1140d4a4251a1041df3611e5cfeee3202843bde6d5e3a25af"}
SUPPORT_KEYS = {"P196.Actual196NongrowthAdjacency.OuterElevenSupport":"438c4ad9dd302e09a05ea9dab08ab6c6a4dd080f44643535e9dd3cd669e87449","P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix":"ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction":"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9","P196.Foundations.LychrelDigitSums":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"}
SUPPORT_EVIDENCE_PINS = {"support_evidence/ImportedAudit.lean.txt":"79f9aca573661196231d6c04ceb445240d69650013be2fdd9099ab17f0447ba4","support_evidence/SHA256SUMS.json":"60a11122a9501e4ad8a7dcb140b22571459a5a16143f2df1b8c761bf5b06c4dd","support_evidence/acceptance.json":"f9663e02fbb5faccaa930a6144fb36be4300d88eb4bd41441a216c9490e5ab17","support_evidence/accepted_carrier_handoff.json":"5af9a41f87bc5f73f08e5f9d27532585000c767e3065244348155ee55d0c7453","support_evidence/archive_selection.json":"43e4190ac946c6bdce7b0f4d5495821c74123b0d700194549687543947ab4422","support_evidence/dependency-acceptance.json":"0a1fc50f1110f901b99440817f3a845f1ac7154668100ce66dde0ff56f510aad","support_evidence/four_pair_delta.json":"2e20f75eaa0e7854ec956b086126c8ef6d146521894801c03da7eb5daf9f603d","support_evidence/import-intake.json":"b065b82664799f8299272a4bb8c719f5732e7e52f1ba39d3959a211418cdc77b","support_evidence/incoming-acceptance.json":"cfc0e597a13413d718897de4652330d61aaa734f36808ca5b48c87a0a9f833e9","support_evidence/official-checker-identity.json":"9f0dffdd8cecd078af1e276a6c65b762d85e9715b9be7ca996847e9983407dcf","support_evidence/prebuilt-progress.json":"6d38c7fa73fee500afc615d66dae2d168e43e1bd14e9b9a9e65044ba83b3adce","support_evidence/verification.json":"0877455831ab1b4665bee71b770a8cda46c10f282ed747e2bceb8bbd342f16a3","support_evidence/original_verify.py.txt":"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"}

FOUNDATION_EVIDENCE_PINS = {'foundation_evidence/independent_review.json': '46a33894b36cd1358310440aac36117157820d70407d5c6d1c5e353b0eccfbf0', 'foundation_evidence/kernel-replay-ok.json': '5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09', 'foundation_evidence/lean/P196/Foundations/LychrelDigitSums.lean': 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57', 'foundation_evidence/lean/P196/Foundations/LychrelDigitSums.trace': '9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea', 'foundation_evidence/lean/lean-toolchain': '55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea', 'foundation_evidence/manifest.json': '15bf3c147a4502a6e533c18ecfb3e73bf8c775b5ba72e84f059cc15e1bcc3bf1', 'foundation_evidence/native_replay_ledger_binding.json': '2282659c4ea2c7ca21fb07786578bb902efb135052998daccf70fa40b873e758', 'foundation_evidence/original_92af_verification.json': '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d', 'foundation_evidence/original_incoming_only_ledger.json': 'b2f3bf6a3a48d9f00bc5d783cc8b966ac3ccad65f7a384a9d81942cea8c67a00', 'foundation_evidence/original_recovery_receipt.json': '8a52a2fa64973206f43828c9ffae7ab92604f022b3a58b04e5a42234aa424bcd', 'foundation_evidence/verification.json': 'b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81'}
PRIOR_FAILURE_PINS = {'retry_evidence/original_artifact.zip': '0b88a2cad9e49a11e21af8519243fcf5f590b16fcc8e97527ab4322e7d0dfbe7', 'retry_evidence/provider_run.json': '4d0908448cd318bd5ef7f6f87401e1f78590fee42b79796ba52a9d480fe308eb', 'retry_evidence/provider_jobs.json': '9044bf7e865674a2175a1e26c193b305a8beccf6dc277539368dd0109b1c5dba', 'retry_evidence/provider_artifacts.json': '4c28bfe28beae7372cc722de2651764f06eb6ca807c2993a740c30474225637c', 'retry_evidence/receipt.json': '3f983751d951300bb0c0140a1d33be58186b32c48306994716ef6a532714abc2', 'retry_evidence/pins.json': 'e7f4fea2714e428a67cd9d62c86999da4c64adbb597b2d61a34f85ac845f82d3'}

class MirroredOuterThreeWordGate(reviewed.Gate):
    def frozen_json(self, name):
        data = self.packet_file(name).read_bytes()
        return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)

    def runtime_identity(self):
        return {'compiler_sha256':self.p['runtime']['compiler_sha256'],
                'checker_sha256':self.p['runtime']['checker_sha256'],
                'checker_commit':self.p['runtime']['checker_source_commit'],'toolchain':self.p['toolchain']}

    def preflight(self):
        require(self.p['schema']=='p196-r62-mirrored-outer-three-two-gate-v1' and
                self.p['repository']=='taco-jpg/p196-algorithm', 'fixed mirrored outer-three scope')
        if self.p.get('source_freeze_status')!='FROZEN_REVIEWED_SOURCE_INPUTS':
            raise Hold('Final author source and full intended-type audit inputs are not frozen')
        require(self.p['module_count']==2 and self.p['endpoint_count']==2 and
                [r['module'] for r in self.p['modules']]==MODULES, 'two ordered frozen targets and two endpoints')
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
        self.validate_support_acceptance()
        self.validate_foundation_original_acceptance()
        self.validate_reviewed_prior_failure()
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
        require(selection['accepted_context_sha256']==CONTEXT_SHA256 and selection['dependency_count']==91 and
                len(seen)==91 and order==selection['dependency_order'] and not set(MODULES)&seen,
                'exact91 reachable accepted inputs; no earlier consumer imported')
        self.rows={m:self.context_rows[m] for m in order}
        self.dependency_order=order
        self.dependencies=self.rows
        require({group:sum(r['group']==group for r in self.rows.values()) for group in
                 ['COHERENT128','ORIGINAL_SUPPORT_FOUR']}=={'COHERENT128':87,'ORIGINAL_SUPPORT_FOUR':4}, 'exact source-bound selected groups')
        require(all(r['group'] in {'COHERENT128','ORIGINAL_SUPPORT_FOUR'} for r in self.rows.values()), 'only the two original accepted input groups')
        for m,row in self.rows.items():
            require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+',m) is not None, 'canonical module')
            for kind in ['lean','olean']:
                e=row[kind];prefix='sources/' if kind=='lean' else 'objects/'
                require(e['member']==prefix+m.replace('.','/')+'.'+kind and isinstance(e['bytes'],int) and e['bytes']>0 and
                        re.fullmatch('[0-9a-f]{64}',e['sha256']) is not None, 'canonical exact input member')
        self.report.update(local_source_and_acceptance_metadata_passed=True,recorded_accepted_context_pairs=395,recorded_prior_context_pairs=391,
            recorded_accepted_dependency_pairs=91,unused_context_pairs_not_materialized=304,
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
            'original_run':51668830869,'original_context_pairs':391,'selected_pairs':87,
            'original_receipt_sha256':ACCEPTED_RECEIPT_SHA256,'original_pins_sha256':ACCEPTED_PINS_SHA256,
            'original_context_sha256':CONTEXT_SHA256,'dependency_compilations':0,'dependency_replays':0,
            'original_receipts_rewritten':False,'prior_imported_full_type_checks_claimed':False,
            'inherited_qualification':self.manifest['qualification']}

    def validate_support_acceptance(self):
        require(file_sha(self.packet_file('support_transport.json'))==self.p['support_transport_sha256'],
                'exact original Support transport metadata')
        transport=self.frozen_json('support_transport.json')
        require(transport['schema']=='p196-r62-original-support-four-pair-transport-v1' and
                transport['archive']==SUPPORT_ARCHIVE and transport['new_native_calls']==0 and
                not transport['archive_bytes_recovered_during_preparation'] and
                not transport['original_receipts_rewritten'], 'immutable original carrier; metadata-only preparation')
        for name,h in SUPPORT_EVIDENCE_PINS.items():
            require(file_sha(self.packet_file(name))==h, 'exact original Support receipt: '+name)
        original=self.frozen_json('support_evidence/four_pair_delta.json')
        handoff=self.frozen_json('support_evidence/accepted_carrier_handoff.json')
        sums=self.frozen_json('support_evidence/SHA256SUMS.json')
        selection=self.frozen_json('support_evidence/archive_selection.json')
        acceptance=self.frozen_json('support_evidence/acceptance.json')
        official=self.frozen_json('support_evidence/verification.json')
        intake=self.frozen_json('support_evidence/import-intake.json')
        incoming=self.frozen_json('support_evidence/incoming-acceptance.json')
        prefix=self.frozen_json('support_evidence/dependency-acceptance.json')
        prebuilt=self.frozen_json('support_evidence/prebuilt-progress.json')
        checker=self.frozen_json('support_evidence/official-checker-identity.json')
        require(handoff['archive_locator']==selection['archive_locator']==SUPPORT_ARCHIVE and
                handoff['actual_run']==51668700440 and handoff['attempt']==1 and
                handoff['verification_mode']=='changed' and handoff['native_calls']==handoff['old_proof_replays']==0 and
                selection['archive_materialized_by_this_intake'] is False and
                selection['member_count']==len(selection['members'])==41 and
                sum(e['bytes'] for e in selection['members'].values())==selection['selected_uncompressed_bytes'],
                'source-bound original carrier intake without reconstructed acceptance')
        require(set(transport['dependencies'])==set(original)==set(SUPPORT_KEYS) and
                not set(original)&set(self.context_rows), 'exact four additional input names; no overlap')
        require(acceptance['status']=='passed' and
                acceptance['source_commit']==official['source_commit']=='7ddb93b2069664517a3324249e8b98f556d5a933' and
                official['status']=='passed' and official['mode']=='changed' and not official['errors'] and
                official['toolchain']==self.p['toolchain'] and official['compiler_version']==self.p['compiler_version'] and
                set(official['allowed_axioms'])==set(ALLOWED_AXIOMS) and
                all(official['phases'][phase]['status']=='passed' for phase in ['rules','build','kernel_replay','axioms']),
                'original successful changed-module verification, not full-project verification')
        replay=official['phases']['kernel_replay']
        require(official['phases']['build']['returncode']==0 and official['phases']['build']['selected_module_count']==4 and
                replay['requested_replay_count']==replay['module_count']==4 and replay['incomplete_count']==0 and
                replay['accepted_module_keys']==acceptance['target_keys'] and
                official['phases']['axioms']['endpoint_entries_checked']==11 and
                official['endpoint_audits']['Actual196OuterElevenSupport']['observed_axioms']==acceptance['axioms'] and
                set(acceptance['endpoints'])==set(acceptance['axioms']) and
                all(set(xs)<=set(ALLOWED_AXIOMS) for xs in acceptance['axioms'].values()),
                'original target replay keys and exact named-endpoint axiom scope')
        verifier=self.packet_file('support_evidence/original_verify.py.txt').read_bytes()
        require(digest(verifier)==official['verification_script_sha256']==
                '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9' and
                transport['replay_key_function_source'] in verifier.decode(),
                'unaltered original replay-key serialization source; never executed')
        require(checker['toolchain']==self.p['toolchain'] and checker['tracked_tree_clean'] and
                checker['source_commit']==self.p['runtime']['checker_source_commit'] and
                checker['executable_sha256']==self.p['runtime']['checker_sha256'],
                'original official checker identity agrees with reused runtime')
        foundation='P196.Foundations.LychrelDigitSums'
        prefix_module='P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction'
        incoming_module='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
        support='P196.Actual196NongrowthAdjacency.OuterElevenSupport'
        require(acceptance['reused_import_keys']=={m:SUPPORT_KEYS[m] for m in [foundation,prefix_module,incoming_module]} and
                acceptance['target_keys'][support]==SUPPORT_KEYS[support] and
                incoming['status']=='passed' and incoming['target_key']==SUPPORT_KEYS[incoming_module] and
                incoming['foundation_key']==SUPPORT_KEYS[foundation] and incoming['prefix_key']==SUPPORT_KEYS[prefix_module] and
                prefix['status']=='freshly-checked-regeneration' and prefix['prefix_key']==SUPPORT_KEYS[prefix_module] and
                not prefix['ledger_manually_changed'] and prefix['new_mathematical_credit']==0,
                'original prerequisite acceptance keys, without a new Foundation receipt')
        require(intake['status']=='passed' and intake['old_modules_built']==intake['old_modules_replayed']==[] and
                not intake['ledger_manually_changed'] and intake['original_ledger_sha256']==
                sums['original-kernel-replay-ok.json']['sha256'] and
                prebuilt['status']=='compiled-pending-replay' and not prebuilt['native_acceptance'] and
                prebuilt['official_replay_and_endpoint_audit_required'] and
                prebuilt['object_trace_keys'][support]==SUPPORT_KEYS[support],
                'historical pending build remains historical; later acceptance is the qualifying record')
        for name,e in transport['evidence_files'].items():
            b=self.packet_file(name).read_bytes()
            require(len(b)==e['bytes'] and digest(b)==e['sha256'], 'unchanged raw receipt bytes')
            if e.get('archive_member'):
                require(sums[e['archive_member']]=={'bytes':len(b),'sha256':digest(b)},
                        'receipt bytes match the original archive member')
        for member,e in selection['members'].items():
            require(sums[member]==e, 'selected member bound to original SHA256SUMS')
        for module,row in transport['dependencies'].items():
            old=original[module]
            require(row['module']==module and row['group']==old['group']=='ORIGINAL_SUPPORT_FOUR' and
                    row['imports']==old['imports'] and row['accepted_key']==old['accepted_key']==SUPPORT_KEYS[module] and
                    row['archive_locator']==old['archive_locator']==SUPPORT_ARCHIVE and
                    row['acceptance']==old['acceptance'] and row['trace']==old['trace'],
                    'unaltered original four-pair identities and provenance')
            for kind,prefix_name in [('lean','sources/'),('olean','objects/')]:
                expected={**old[kind],'archive_member':old[kind]['member'],
                          'member':prefix_name+module.replace('.','/')+'.'+kind}
                require(row[kind]==expected and
                        sums[old[kind]['member']]=={'bytes':old[kind]['bytes'],'sha256':old[kind]['sha256']},
                        'original member maps to one canonical source/object destination')
            require(sums[row['trace']['member']]=={'bytes':row['trace']['bytes'],'sha256':row['trace']['sha256']},
                    'original trace identity')
            source=self.packet_file(row['source_file']).read_bytes()
            require(len(source)==row['lean']['bytes'] and digest(source)==row['lean']['sha256']==
                    official['source_modules_sha256'][module] and imports(source.decode())==row['imports'] and
                    hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()==row['lean']['git_blob'],
                    'exact original source bytes and dependency imports')
            if module==support:
                require(acceptance['source_modules_sha256'][module]==row['lean']['sha256'] and
                        prebuilt['source_modules_sha256'][module]==row['lean']['sha256'], 'accepted Support source binding')
                restored=prebuilt['restored_files']
            else:
                restored=intake['restored_files']
            for kind in ['olean','trace']:
                member=old[kind]['member'].removeprefix('actual-files/')
                require(restored[member]=={'bytes':old[kind]['bytes'],'sha256':old[kind]['sha256']},
                        'original restored object/trace facets')
            if module==prefix_module:
                require(prefix['source_sha256']==row['lean']['sha256'] and
                        prefix['object_sha256']==row['olean']['sha256'] and
                        prefix['trace_sha256']==row['trace']['sha256'], 'original Prefix receipt binding')
            if module==incoming_module:
                require(incoming['source_sha256']==row['lean']['sha256'], 'original Incoming source receipt')
            self.context_rows[module]=row
        require(len(self.context_rows)==395, 'original391 plus exactly four accepted inputs')
        self.support_transport,self.support_sums,self.support_selection=transport,sums,selection
        self.report['support_input_reuse']={
            'original_commit':SUPPORT_ARCHIVE['ref'],'original_run':51668700440,'original_mode':'changed',
            'new_pairs':4,'source_object_archive_materialized':False,'old_proof_compilations':0,'old_proof_replays':0,
            'earlier_prebuilt_status':'compiled-pending-replay','earlier_prebuilt_native_acceptance':False,
            'later_original_target_acceptance':'passed','original_receipts_rewritten':False,
            'foundation_original_key_and_ledger_reference_only':True,
            'transport_preparation_limitation':'Normal fetch_file encoding=base64 returned Transport closed twice; no archive bytes recovered locally',
            'qualification':handoff['qualifications']}

    def validate_foundation_original_acceptance(self):
        transport=self.frozen_json('foundation_original_transport.json')
        require(file_sha(self.packet_file('foundation_original_transport.json'))==
                self.p['foundation_original_transport_sha256'], 'exact original Foundation evidence transport')
        require(transport['schema']=='p196-r62-original-foundation-A6-and-92af-binding-v1' and
                transport['new_native_calls']==0 and not transport['original_records_rewritten'],
                'original Foundation acceptance is reused without a new proof action')
        for name,h in FOUNDATION_EVIDENCE_PINS.items():
            data=self.packet_file(name).read_bytes(); entry=transport['files'][name]
            require(digest(data)==h==entry['sha256'] and len(data)==entry['bytes'] and
                    hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==entry['git_blob'],
                    'exact original Foundation evidence bytes and Git identity')
        foundation='P196.Foundations.LychrelDigitSums'
        incoming='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
        ledger=self.frozen_json('foundation_evidence/kernel-replay-ok.json')
        binding=self.frozen_json('foundation_evidence/native_replay_ledger_binding.json')
        manifest=self.frozen_json('foundation_evidence/manifest.json')
        report=self.frozen_json('foundation_evidence/verification.json')
        original=self.frozen_json('foundation_evidence/original_92af_verification.json')
        recovery=self.frozen_json('foundation_evidence/original_recovery_receipt.json')
        toolchain=self.packet_file('foundation_evidence/lean/lean-toolchain').read_bytes()
        require(toolchain.decode().strip()==self.p['toolchain'] and len(ledger)==6981 and
                ledger[foundation]==SUPPORT_KEYS[foundation], 'genuine original A6 Foundation ledger entry')
        require(binding=={
            'accepted_selected_modules':16,'entries_created_or_modified':False,
            'ledger_sha256':'5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09',
            'report_sha256':'b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81',
            'run_id':'51635700482','source_commit':'b22aec9e3fb24a372f956535e3ce1804ea1648ae',
            'status':'EXACT_OFFICIAL_LEDGER_COPY'}, 'unchanged original A6 ledger/report binding')
        require(report['status']=='passed' and not report['errors'] and
                report['source_commit']==binding['source_commit'] and
                report['toolchain']==self.p['toolchain'] and
                report['compiler_version']==self.p['compiler_version'] and
                report['verification_script_sha256']==
                '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
                'original A6 report identity and unchanged canonical verifier')
        selected=report['phases']['kernel_replay']
        require(selected['status']=='passed' and not selected['errors'] and
                selected['module_count']==16 and selected['requested_replay_count']==15 and
                selected['accepted_unchanged_count']==1 and selected['incomplete_count']==0 and
                len(selected['accepted_module_keys'])==16 and
                all(ledger[m]==key for m,key in selected['accepted_module_keys'].items()) and
                foundation not in selected['accepted_module_keys'] and
                foundation not in report['requested_build_modules'],
                'A6 selected sixteen remain distinct from inherited Foundation acceptance')
        require(original['status']=='passed' and original['mode']=='full' and not original['errors'] and
                original['source_commit']=='92af573a93dc23479019fd189ca711318fb086a1' and
                original['toolchain']==self.p['toolchain'] and
                original['compiler_version']==self.p['compiler_version'] and
                original['verification_script_sha256']==report['verification_script_sha256'] and
                foundation in original['requested_build_modules'] and
                all(original['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms']),
                'genuine original full report explicitly selected Foundation')
        original_replay=original['phases']['kernel_replay']
        require(not original_replay['errors'] and original_replay['incomplete_count']==0 and
                original_replay['module_count']==6784 and original_replay['requested_replay_count']==463 and
                original_replay['accepted_unchanged_count']==6321 and
                original_replay['accepted_module_keys'][foundation]==ledger[foundation],
                'original 92af accepted Foundation key, without claiming its replay was fresh in that run')
        require(manifest['source_commit']==manifest['github_sha']==manifest['report_source_commit']==binding['source_commit'] and
                manifest['run_id']==binding['run_id'] and manifest['run_attempt']=='1' and
                manifest['gate_status']==manifest['reported_gate_status']=='passed' and
                manifest['report_sha256']==binding['report_sha256'] and
                manifest['toolchain']==self.p['toolchain'] and
                manifest['toolchain_file_sha256']==digest(toolchain), 'original A6 manifest identity')
        candidates=[r for r in manifest['modules'] if r['module']==foundation]
        require(len(candidates)==1, 'exactly one original Foundation manifest record')
        old=candidates[0]; row=self.context_rows[foundation]
        require(old['computed_kernel_key']==row['accepted_key']==ledger[foundation] and
                old['current_gate_kernel_acceptance'] is False and old['selected_by_report'] is False and
                old['reported_kernel_key'] is None and old['fresh_replay_status']=='not_claimed' and
                old['verification_status']=='present_unselected_cache_object' and
                old['source_matches_report'] is True and old['imports']==[] and
                [m for m in row['imports'] if m.startswith('P196.')]==old['imports'] and
                row['imports']==['Std'],
                'preserve original unselected A6 cache qualification')
        files={x['path']:x for x in old['files']}
        for kind, suffix in [('lean','.lean'),('olean','.olean'),('trace','.trace')]:
            path='lean/P196/Foundations/LychrelDigitSums'+suffix
            require(files[path]=={'path':path,'bytes':row[kind]['bytes'],'sha256':row[kind]['sha256']},
                    'A6 and Support exact Foundation source/object/trace identities agree')
        require(report['source_modules_sha256'][foundation]==original['source_modules_sha256'][foundation]==
                old['source_sha256']==row['lean']['sha256'] and old['olean_sha256']==row['olean']['sha256'],
                'both original reports bind the same Foundation source and object identity')
        require(self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.lean').read_bytes()==
                self.packet_file(row['source_file']).read_bytes() and
                file_sha(self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.trace'))==
                row['trace']['sha256'], 'exact original A6 source and trace retained')
        require(recovery['actual_run']==51635700482 and recovery['artifact_id']==17788453198 and
                recovery['archive_sha256']=='a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1' and
                recovery['archive_bytes']==22153212 and recovery['archive_members']==426 and
                recovery['computed_original_object_trace_key']==recovery['foundation_original_ledger_key']==ledger[foundation] and
                recovery['foundation_is_fresh_target_of_A6'] is False and
                recovery['new_native_calls']==recovery['new_mathematical_credit']==0 and
                recovery['original_ledger_rewritten'] is False, 'data-only exact original A6 artifact recovery')
        one_target=self.packet_file('foundation_evidence/original_incoming_only_ledger.json').read_bytes()
        require(digest(one_target)==self.support_sums['original-kernel-replay-ok.json']['sha256'] and
                len(one_target)==self.support_sums['original-kernel-replay-ok.json']['bytes'] and
                json.loads(one_target)=={incoming:SUPPORT_KEYS[incoming]},
                'original Incoming ledger remains one-target evidence without a Foundation insertion')
        self.foundation_original_key=ledger[foundation]
        self.report['support_input_reuse'].update(
            foundation_original_key_and_ledger_reference_only=False,
            foundation_acceptance={
                'status':'ORIGINAL_92AF_REPORT_AND_INHERITED_A6_LEDGER_BOUND',
                'original_report_source':'92af573a93dc23479019fd189ca711318fb086a1',
                'original_report_sha256':digest(self.packet_file('foundation_evidence/original_92af_verification.json').read_bytes()),
                'A6_run':51635700482,'A6_source':binding['source_commit'],
                'A6_ledger_sha256':binding['ledger_sha256'],'key':ledger[foundation],
                'fresh_replay_in_A6_claimed':False,'fresh_replay_in_92af_claimed':False,
                'new_native_actions':0,'original_ledgers_rewritten':False})
        self.save()

    def restore_support_inputs(self):
        archive=self.fetch_blob(SUPPORT_ARCHIVE,'original immutable Support evidence archive')
        archive_path=self.work/'original_support_actual_evidence.tar.gz'
        with archive_path.open('xb') as out:out.write(archive)
        selected=self.support_selection['members']
        expected=self.support_sums
        seen,captured=set(),{}
        manifest_bytes=self.packet_file('support_evidence/SHA256SUMS.json').read_bytes()
        with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tf:
            for member in tf:
                parts=Path(member.name).parts
                require(not member.name.startswith('/') and '..' not in parts,
                        'only safe relative original archive paths')
                name=Path(member.name).as_posix()
                if member.isdir():continue
                require(member.isfile() and not member.issym() and not member.islnk() and
                        name not in seen and (name in expected or name=='SHA256SUMS.json'),
                        'only exact regular original Support members; no duplicates')
                spec=expected.get(name,{'bytes':len(manifest_bytes),'sha256':digest(manifest_bytes)})
                require(member.size==spec['bytes'], 'original Support member size')
                b=tf.extractfile(member).read()
                require(len(b)==spec['bytes'] and digest(b)==spec['sha256'],
                        'every original Support archive member hash')
                if name=='SHA256SUMS.json':require(b==manifest_bytes, 'unchanged original archive manifest')
                if name in selected:captured[name]=b
                seen.add(name)
        require(seen-{'SHA256SUMS.json'}==set(expected) and set(captured)==set(selected),
                'whole original member inventory and all exact selected bytes verified')
        for name,e in self.support_transport['evidence_files'].items():
            member=e.get('archive_member')
            if member in captured:
                require(captured[member]==self.packet_file(name).read_bytes(),
                        'restored original evidence equals frozen raw receipt')
        foundation='P196.Foundations.LychrelDigitSums'
        support='P196.Actual196NongrowthAdjacency.OuterElevenSupport'
        original_ledger=json.loads(captured['original-kernel-replay-ok.json'])
        actual_ledger=json.loads(captured['actual-kernel-replay-ok.json'])
        incoming='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
        require(captured['original-kernel-replay-ok.json']==
                self.packet_file('foundation_evidence/original_incoming_only_ledger.json').read_bytes() and
                original_ledger=={incoming:SUPPORT_KEYS[incoming]} and
                actual_ledger[support]==SUPPORT_KEYS[support],
                'original Incoming-only ledger and later actual Support ledger retain distinct scopes')
        foundation_row=self.context_rows[foundation]
        require(captured[foundation_row['lean']['archive_member']]==
                self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.lean').read_bytes() and
                captured[foundation_row['trace']['member']]==
                self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.trace').read_bytes(),
                'Support materialization retains exact original A6 Foundation source and trace')
        original_keys={}
        for module in self.dependency_order:
            row=self.rows[module]
            if row['group']!='ORIGINAL_SUPPORT_FOUR':continue
            source=captured[row['lean']['archive_member']]
            obj=captured[row['olean']['archive_member']]
            trace=captured[row['trace']['member']]
            require(source==self.packet_file(row['source_file']).read_bytes() and
                    imports(source.decode())==row['imports'], 'same original source before materialization')
            h=hashlib.sha256(self.p['toolchain'].strip().encode());h.update(obj);h.update(trace)
            require(h.hexdigest()==row['accepted_key']==SUPPORT_KEYS[module],
                    'original accepted replay key from exact old object and trace; no replay')
            if module==foundation:
                require(h.hexdigest()==self.foundation_original_key,
                        'restored Foundation object and trace match original92af/A6 acceptance')
            original_keys[module]=h.hexdigest()
            self.save_dependency_file(row['lean'],source)
            self.save_dependency_file(row['olean'],obj)
            self.source_map[module]=source.decode()
            self.report['restored_dependency_pairs']+=1
        evidence_root=self.output/'reused_support_original_evidence'
        for member,b in captured.items():
            if member.startswith('actual-files/'):continue
            dest=evidence_root/member;dest.parent.mkdir(parents=True,exist_ok=True)
            require(not dest.exists(), 'original evidence is never overwritten')
            dest.write_bytes(b)
        self.report['support_input_reuse'].update(
            source_object_archive_materialized=True,archive_sha256=digest(archive),
            original_archive_file_count=len(seen),selected_original_member_count=len(captured),
            actual_original_keys=original_keys,old_proof_compilations=0,old_proof_replays=0)
        self.save()

    def validate_reviewed_prior_failure(self):
        for name,h in PRIOR_FAILURE_PINS.items():
            require(file_sha(self.packet_file(name))==h, 'unchanged original failed-attempt evidence')
        run=self.frozen_json('retry_evidence/provider_run.json')
        jobs=self.frozen_json('retry_evidence/provider_jobs.json')
        artifacts=self.frozen_json('retry_evidence/provider_artifacts.json')
        failure=self.frozen_json('retry_evidence/receipt.json')
        released=self.frozen_json('retry_evidence/pins.json')
        require(run['id']==51693785964 and run['head_sha']=='f4f2072f4fc990124746c7adc37ccc15a9ef6a60' and
                run['head_branch']==self.p['publisher_branch'] and run['run_attempt']==1 and
                run['status']=='completed' and run['conclusion']=='failure' and
                run['workflow_id']==467472250 and
                run['path']=='.github/workflows/'+self.p['workflow_file'], 'exact original terminal failed run')
        require(len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==159798381196 and
                jobs['jobs'][0]['run_id']==run['id'] and jobs['jobs'][0]['status']=='completed' and
                jobs['jobs'][0]['conclusion']=='failure', 'original failed job identity')
        require(len(artifacts['artifacts'])==1, 'exact original failed artifact inventory')
        artifact=artifacts['artifacts'][0]
        require(artifact['id']==17812390807 and artifact['size_in_bytes']==2402 and
                artifact['digest']=='sha256:0b88a2cad9e49a11e21af8519243fcf5f590b16fcc8e97527ab4322e7d0dfbe7' and
                artifact['workflow_run']['id']==run['id'] and
                artifact['workflow_run']['head_sha']==run['head_sha'], 'original failed artifact identity')
        raw=self.packet_file('retry_evidence/original_artifact.zip').read_bytes()
        require(len(raw)==2402 and digest(raw)=='0b88a2cad9e49a11e21af8519243fcf5f590b16fcc8e97527ab4322e7d0dfbe7',
                'whole genuine original failure ZIP')
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            entries=z.infolist()
            require(len(entries)==1 and entries[0].filename=='receipt.json' and
                    not entries[0].is_dir() and entries[0].file_size==5661 and
                    z.read(entries[0])==self.packet_file('retry_evidence/receipt.json').read_bytes(),
                    'original one-member ZIP contains the exact failed receipt')
        require(failure['status']=='FAILED' and
                failure['error']=="KeyError: 'P196.Foundations.LychrelDigitSums'" and
                failure['workflow_run']=='51693785964' and failure['workflow_attempt']=='1' and
                failure['workflow_commit']==run['head_sha'] and
                failure['runner_sha256']=='533d9c63feb761eea84c1c4438fe9261cbea0e1e8fce7858b0d163b1645b07a5' and
                failure['pins_sha256']=='e7f4fea2714e428a67cd9d62c86999da4c64adbb597b2d61a34f85ac845f82d3' and
                failure['reviewed_native_controller_sha256']==REVIEWED_RUNNER_SHA256,
                'actual failure was the original Foundation lookup before native stages')
        require(file_sha(self.packet_file('retry_evidence/pins.json'))==failure['pins_sha256'] and
                released['modules']==self.p['modules'] and released['runtime']==self.p['runtime'] and
                released['resource_limits']==self.p['resource_limits'] and
                released['scope']==self.p['scope'] and released['module_count']==released['endpoint_count']==2 and
                released['accepted_dependency_pairs']==91 and not released['preparation_hold'] and
                released['workflow_file']==self.p['workflow_file'] and
                released['publisher_branch']==self.p['publisher_branch'],
                'original released pins preserve the same mathematical scope and native controls')
        require(failure['target_modules']==MODULES and failure['scope']==self.p['scope'] and
                failure['target_source_sha256']=={m:SOURCE_PINS[m][1] for m in MODULES} and
                failure['recorded_accepted_dependency_pairs']==91 and
                failure['recorded_accepted_context_pairs']==395 and
                failure['restored_dependency_pairs']==87 and
                not failure['accepted_dependency_tree_materialized'] and
                not failure['support_input_reuse']['source_object_archive_materialized'] and
                failure['steps']==failure['modules']==failure['completed_modules']==[] and
                failure['artifacts']=={} and not failure['all_target_endpoints_verified'] and
                all(failure[k]==0 for k in ['native_processes_started','target_compilations',
                    'target_replays','imported_audits','dependency_compilations','dependency_replays','accepted_endpoint_count']),
                'only the original zero-native failure qualifies; no partial target acceptance')
        require(self.p['prior_run_scope']=={
                'workflow_file':self.p['workflow_file'],'target_modules':MODULES,
                'allowed_original_failed_run':51693785964,
                'allowed_original_failed_head':'f4f2072f4fc990124746c7adc37ccc15a9ef6a60',
                'allowed_original_attempt':1,'allowed_original_workflow_id':467472250},
                'exact same-workflow one-prior-failure policy')
        self.prior_failure_validated=True
        self.report['reviewed_prior_failure']={
            'run':51693785964,'job':159798381196,'artifact':17812390807,
            'head':'f4f2072f4fc990124746c7adc37ccc15a9ef6a60','attempt':1,
            'original_status':'FAILED','original_native_calls':0,'original_acceptance':False,
            'failure_zip_sha256':digest(raw),'raw_receipt_sha256':file_sha(self.packet_file('retry_evidence/receipt.json')),
            'original_records_rewritten':False,'live_prior_run_check_required':True}
        self.save()

    def release_and_dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Source/control packet held before dependency retrieval or native execution')
        require(isinstance(self.p['release_reference'],str) and
                self.p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'), 'recorded exact2/2 release')
        require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1', 'one isolated hosted attempt')
        require(self.p['prior_run_policy']=='ALLOW_ONLY_EXACT_REVIEWED_ZERO_NATIVE_FAILURE_51693785964' and
                self.prior_failure_validated, 'only the reviewed zero-native prior failure may be reused')
        current=int(os.environ['GITHUB_RUN_ID'])
        runs=self.api('/actions/workflows/'+self.p['workflow_file']+'/runs?per_page=100')
        prior=[x for x in runs['workflow_runs'] if x['id']!=current]
        permitted=(runs.get('total_count',0)==len(runs['workflow_runs'])==2 and
            sum(x.get('id')==current for x in runs['workflow_runs'])==1 and len(prior)==1 and
            prior[0].get('id')==51693785964 and
            prior[0].get('head_sha')=='f4f2072f4fc990124746c7adc37ccc15a9ef6a60' and
            prior[0].get('head_branch')==self.p['publisher_branch'] and
            prior[0].get('status')=='completed' and prior[0].get('conclusion')=='failure' and
            prior[0].get('run_attempt')==1 and prior[0].get('workflow_id')==467472250)
        if not permitted:
            self.report['prior_workflow_runs']=[{'id':x.get('id'),'head_sha':x.get('head_sha'),
                'status':x.get('status'),'conclusion':x.get('conclusion'),'run_attempt':x.get('run_attempt')} for x in prior]
            self.save()
            raise Hold('Any additional, changed, successful, pending, repeated, or missing prior run requires explicit review')
        self.report['reviewed_prior_failure']['live_prior_run_guard_passed']=True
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
        self.restore_support_inputs()
        require(self.report['restored_dependency_pairs']==len(self.source_map)==91 and len(self.archive_members)==182, 'all91 exact selected pairs')
        for module,source in self.source_map.items():
            require(imports(source)==self.rows[module]['imports'], 'every actual source matches selected accepted closure')
        self.object_root=self.dependency_root/'objects';self.check_dependency_bytes()
        require(set(self.object_root.rglob('*.olean'))=={self.dependency_root/row['olean']['member'] for row in self.rows.values()}, 'no unaccepted or unused objects')
        self.report.update(verified_dependency_pairs=91,accepted_dependency_tree_materialized=True,
            source_preflight_passed=True,complete_source_closure_count=93)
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
        # sources and objects share this root with91 accepted objects.
        candidate = self.object_root
        accepted_objects = {candidate / member.removeprefix('objects/')
                            for member in self.archive_members if member.startswith('objects/')}
        require(len(accepted_objects) == 91 and set(candidate.rglob('*.olean')) == accepted_objects,
                'exactly91 accepted objects before new compilation')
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
        require(self.report['completed_modules'] == MODULES, 'both frozen mirrored outer-three targets independently completed')
        self.report.update(status='MIRRORED_OUTER_THREE_TWO_ENDPOINTS_PASSED',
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
    gate=MirroredOuterThreeWordGate(args)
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


