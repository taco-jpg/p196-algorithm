#!/usr/bin/env python3
"""Bind the exact accepted nineteen-import subset and genuine Concrete21 source/API record."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("/workspace/scratch/41adaf5a294f")
MODULE = json.loads("\"P196.FoldedDFAMonitor.NativeRefinements.Candidate110Concrete21Checkpoint\"")
SOURCE_PIN = json.loads("{\"bytes\":21139,\"sha256\":\"648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0\",\"git_blob\":\"9b8edf9e593e4c2adcce0c947472d915d2380f87\"}")
SOURCE_COMMIT = json.loads("\"b80f6811e05daf32a884756b5189a49798518f0f\"")
SOURCE_PATH = json.loads("\"compile_source/Candidate110Concrete21Checkpoint.lean.txt\"")
SOURCE_API = json.loads("{\"path\":\"compile_source/independent_source_API_review.json\",\"bytes\":5613,\"sha256\":\"d63f4ddf923616c99c1a8970b06600aab4a33dd99d26b3ba12fa10785e10b033\",\"git_blob\":\"b9bbe613e867768361543f038d74c77dea8c254f\"}")
ROOT_API = json.loads("{\"path\":\"reference/current_source_Root_API_adoption.json\",\"bytes\":5613,\"sha256\":\"d63f4ddf923616c99c1a8970b06600aab4a33dd99d26b3ba12fa10785e10b033\",\"git_blob\":\"b9bbe613e867768361543f038d74c77dea8c254f\"}")
SOURCE_API_COMMIT = json.loads("\"fd0b9af8830053d82ff46a671b7589bdb62cb3a1\"")
SOURCE_API_EXPECTED = json.loads("{\"schema\":\"p196.root.concrete21.source_API_adoption.recovery.v1\",\"status\":\"ACCEPTED_SOURCE_API_UNCOMPILED\",\"source_review_status\":\"PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_SOURCE_API\",\"source_commit\":\"b80f6811e05daf32a884756b5189a49798518f0f\",\"source_tree\":\"d640b4075cb8b795b940d4bbc3e42967b9dcf75c\",\"source_package\":\"reproduction/actual196_candidate110_split21_41ada/concrete_search_checkpoint_0001_novelty_correction\",\"source\":{\"bytes\":21139,\"git_blob\":\"9b8edf9e593e4c2adcce0c947472d915d2380f87\",\"sha256\":\"648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0\"},\"module\":\"P196.FoldedDFAMonitor.NativeRefinements.Candidate110Concrete21Checkpoint\",\"target_source\":\"anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/NativeRefinements/Candidate110Concrete21Checkpoint.lean\",\"target_object\":\"anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/NativeRefinements/Candidate110Concrete21Checkpoint.olean\",\"namespace\":\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint\",\"endpoints\":[\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.safe\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.finite_sample_check\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.new_physical_edges_checked\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.accepts_actual196_seed\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.not_closed\"],\"direct_imports\":[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\",\"P196.FoldedDFAMonitor.SafetyRows\"],\"accepted_imports\":19,\"total_closure\":20,\"completed_review\":{\"current_source_API_checks\":38,\"retained_literal_comparisons\":6,\"all_passed\":true,\"prior_source_path_identity_checks\":129,\"completed_before_runtime_reset\":true,\"observation_source\":\"Root continuation preserves the completed tool outcome; the unpublished per-check bodies and verifier source were lost during the runtime replacement.\",\"validator_replayed_after_reset\":false,\"missing_raw_review_records_are_not_reconstructed\":true,\"reviewed_topics\":[\"Four exact reversible source edits; frozen candidate prefix unchanged.\",\"Current physical edge literal list has83 catalog-new rows;67 preexisting physical edges removed from150.\",\"Current witness is row19 and projects its physical proof from the single new_physical_edges_checked theorem.\",\"Two direct imports with19 genuine accepted dependencies; five prospective axiom-audit endpoints.\",\"SafetyRows.safety_rows_sound and Core.Safe/Closed API compatibility.\",\"No forbidden proof placeholders or new axioms.\",\"Retained exact literal comparisons: transition table, final bits, safety rows,20 positive samples,229 negative samples,52 finite implications.\"]},\"current_source_claims\":{\"states\":21,\"positive_samples\":20,\"negative_samples\":229,\"finite_implications\":52,\"new_physical_edges\":83,\"catalog_overlap_removed\":67,\"prior_catalog_edges\":877,\"seed_accepted\":true,\"safety_certificate\":true,\"global_closed\":false,\"new_closure_counterexample\":{\"input\":{\"pairs\":[1,15],\"center\":0},\"output\":{\"pairs\":[3,10],\"center\":2},\"input_state\":3,\"input_slot\":1,\"output_state\":17,\"output_slot\":2,\"old150_index\":60,\"current83_index\":19,\"physics\":\"Projected from new_physical_edges_checked, not evaluated a second time.\"}},\"preserved_derivation\":{\"key\":\"rootConcrete21CorrectionDerivation\",\"blob\":\"8f1998a3776547ad25cbc2a53de79b2e31c023de\",\"sha\":\"405e2fc3c41aba58b09b616f88fee6e5d9ae614f5df83f4200bf54ef8d7e01cc\",\"bytes\":13949},\"preserved_source_manifest\":{\"key\":\"rootConcrete21CorrectedManifest\",\"blob\":\"3f2d17bdad6febb84d7ab332bc0b555f7c4c7e33\",\"sha\":\"3e8db1c3e2ee240bfb93361e1d11346df2adcf9ec9354e4735d1dd747d391432\",\"bytes\":30406},\"accepted_import_projection\":{\"commit\":\"d664992fc8c63f64136542c91cbb346f3a80cf2d\",\"key\":\"rootConcrete21CompileInputProjection\",\"blob\":\"e6a3829a7a6ad93f07c1acab9f21985c8592e68d\",\"sha\":\"ce2fa3f38bca58a4847104927ccf33f0bc830824ccc094416b69968d11db167b\",\"bytes\":55349},\"limits\":{\"source_only\":true,\"not_a_Lean_compile_receipt\":true,\"not_a_global_invariant\":true,\"not_an_upper_bound_of_21_states\":true,\"no_Lean_object_available\":true},\"compiler_calls\":0,\"kernel_calls\":0,\"original_requests\":0,\"decoder_calls\":0,\"old_validators_replayed\":0,\"full_kernel_acceptance\":false,\"execution_authorized\":false,\"P196\":\"UNRESOLVED\",\"metadata_correction\":{\"kind\":\"target_object_layout\",\"reported_by\":\"lean_environment\",\"previous_adoption_commit\":\"0e0cc0c20e4e79d5657dcb613bb1e688d363d639\",\"previous_target_object\":\"anchored_successor_normalization/native/lean/.lake/build/lib/lean/P196/FoldedDFAMonitor/NativeRefinements/Candidate110Concrete21Checkpoint.olean\",\"reason\":\"The accepted first-compile producer uses source.with_suffix('.olean'); the separate .lake build path was an incorrect metadata projection.\",\"source_and_completed_review_unchanged\":true,\"new_subject_or_validator_calls\":0}}")
DIRECT = json.loads("[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\",\"P196.FoldedDFAMonitor.SafetyRows\"]")
ENDPOINTS = json.loads("[\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.safe\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.finite_sample_check\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.new_physical_edges_checked\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.accepts_actual196_seed\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.not_closed\"]")
DONOR_FULL = json.loads("{\"path\":\"reference/accepted_Mixed/Root_FULL.json\",\"bytes\":11228,\"sha256\":\"4bc71270fbdbbea2d87030ded9c87923c032996664158f6c283e0afe18d5cfb5\",\"git_blob\":\"8227f3d704b40fda77874bba1f6966f84ae6d89d\"}")
DONOR_FULL_STATUS = json.loads("\"FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_THREE_ENDPOINT_AXIOMS\"")
DONOR_INVENTORY = json.loads("{\"path\":\"reference/accepted_Mixed/import_inventory.json\",\"bytes\":50694,\"sha256\":\"c1fbb5f871546af400a015b59aec03bf94c38d117a8c518c868748945169447c\",\"git_blob\":\"347ac7e3ac10775c7e3311299e93d2af99e1de08\"}")
DONOR_REQUIREMENTS = json.loads("{\"path\":\"reference/accepted_Mixed/requirements.json\",\"bytes\":120833,\"sha256\":\"aa796e1e44bda17b22134fd26e8c4ad17813fb4bf4cab70db47507d19138b7cc\",\"git_blob\":\"11b5f32c30e68b43979367bd4573999cc7976350\"}")
DONOR_COMPILE = json.loads("{\"path\":\"reference/accepted_Mixed/compile_receipt.json\",\"bytes\":59511,\"sha256\":\"cb5a2098e377d859d01e9358956754980140c6e33857534522127a696778e571\",\"git_blob\":\"d98e2de1b723548aa942aa256ba70da00eb428fd\"}")
DONOR_REPORT = json.loads("{\"path\":\"reference/accepted_Mixed/compiled_only_report.json\",\"bytes\":12706,\"sha256\":\"ae01c1255918ec092d107e03abae30406ef82dc0886e32b6b1df81ee5b86cdb9\",\"git_blob\":\"4a15d60d38e59bb6ceed77e05508f18da0f2ae39\"}")
RUNTIME_DESTINATIONS = json.loads("[{\"bytes\":8880,\"content_key\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\",\"path\":\"/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean\",\"sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"},{\"bytes\":154840392,\"content_key\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\",\"path\":\"/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker\",\"sha256\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"}]")
RESTORATION_EVIDENCE = json.loads("[{\"package_path\":\"accepted_imports.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_imports.json\",\"bytes\":10968,\"sha256\":\"07d950577b457cbfe4fc02960dd923bd545fbda74150d4315c76ea6124f273ff\",\"git_blob\":\"b5d06c154573b930f43b4da5e39717f0c485bc20\"},{\"package_path\":\"compile_source/independent_source_API_review.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/source_api_review.json\",\"bytes\":5613,\"sha256\":\"d63f4ddf923616c99c1a8970b06600aab4a33dd99d26b3ba12fa10785e10b033\",\"git_blob\":\"b9bbe613e867768361543f038d74c77dea8c254f\"},{\"package_path\":\"compile_source/Candidate110Concrete21Checkpoint.lean.txt\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/reviewed_input/Candidate110Concrete21Checkpoint.lean.txt\",\"bytes\":21139,\"sha256\":\"648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0\",\"git_blob\":\"9b8edf9e593e4c2adcce0c947472d915d2380f87\"},{\"package_path\":\"compile_source/harness/import_inventory.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/import_inventory.json\",\"bytes\":15690,\"sha256\":\"8537ab2ba8199af335fb9fa24521ceb311b2a2eef9f1dfcdba72e0452578fd5a\",\"git_blob\":\"39b674152cc11d026ca86e2fa66410c84ea70028\"},{\"package_path\":\"accepted_dependency_projection.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/projection.json\",\"bytes\":55379,\"sha256\":\"aab0e412f4a5524467bf4da936181a0ceb702306db09e83986500b3419902738\",\"git_blob\":\"079e7d5c126762e429c72ba85a787d5b9bcce51e\"},{\"package_path\":\"reference/accepted_Mixed/import_inventory.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_inventory.json\",\"bytes\":50694,\"sha256\":\"c1fbb5f871546af400a015b59aec03bf94c38d117a8c518c868748945169447c\",\"git_blob\":\"347ac7e3ac10775c7e3311299e93d2af99e1de08\"},{\"package_path\":\"reference/accepted_Mixed/requirements.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_requirements.json\",\"bytes\":120833,\"sha256\":\"aa796e1e44bda17b22134fd26e8c4ad17813fb4bf4cab70db47507d19138b7cc\",\"git_blob\":\"11b5f32c30e68b43979367bd4573999cc7976350\"},{\"package_path\":\"reference/accepted_Mixed/Root_FULL.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_Root_FULL.json\",\"bytes\":11228,\"sha256\":\"4bc71270fbdbbea2d87030ded9c87923c032996664158f6c283e0afe18d5cfb5\",\"git_blob\":\"8227f3d704b40fda77874bba1f6966f84ae6d89d\"},{\"package_path\":\"reference/accepted_Mixed/compile_receipt.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_compile_receipt.json\",\"bytes\":59511,\"sha256\":\"cb5a2098e377d859d01e9358956754980140c6e33857534522127a696778e571\",\"git_blob\":\"d98e2de1b723548aa942aa256ba70da00eb428fd\"},{\"package_path\":\"reference/accepted_Mixed/compiled_only_report.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_compiled_report.json\",\"bytes\":12706,\"sha256\":\"ae01c1255918ec092d107e03abae30406ef82dc0886e32b6b1df81ee5b86cdb9\",\"git_blob\":\"4a15d60d38e59bb6ceed77e05508f18da0f2ae39\"},{\"package_path\":\"compile_source/harness/endpoint_plan.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/endpoint_plan.json\",\"bytes\":1848,\"sha256\":\"2d368a2a840f2fbc10026c5c48174d217e1d547b0bb6a9d3feb176b1bfc2c20a\",\"git_blob\":\"11f8ffa5631a52f3835c83d43eedc4a2935df0f3\"}]")
RUNTIME_DIRECTORY = json.loads("\"candidate110_concrete21_checkpoint/first_compile\"")
COUNTS = json.loads("{\"imports\":19,\"closure\":20,\"protected_paths\":51,\"distinct_payloads\":51,\"compile_protections\":52,\"official_protections\":74,\"checkout_payloads\":30,\"checkout_bytes\":803857,\"checkout_maximum\":218799}")

def need(value, message):
    if not value:
        raise RuntimeError(message)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def relative(name):
    path = Path(name)
    need(type(name) is str and path.parts and not path.is_absolute() and
         '..' not in path.parts and '\\' not in name and path.as_posix() == name,
         'Canonical owned source evidence path')
    return path

def read(package, name, pin, size=None):
    path = package / relative(name)
    need(path.is_file() and not path.is_symlink(), 'Regular source evidence')
    need(size is None or path.stat().st_size == size, 'Exact evidence size')
    need(sha(path) == pin, 'Exact source evidence digest')
    return json.loads(path.read_bytes())

def pinned(package, descriptor):
    return read(package, descriptor['path'], descriptor['sha256'], descriptor['bytes'])

def field(record, names):
    for name in names:
        need(type(record) is dict and name in record, 'Required accepted record field')
        record = record[name]
    return record

def require_dependencies(package, plan):
    need(type(package) is Path or isinstance(package, Path), 'Owned package path')
    need(plan['module'] == MODULE and plan['source_sha256'] == SOURCE_PIN['sha256'] and
         plan['source_bytes'] == SOURCE_PIN['bytes'] and plan['source_git_blob'] == SOURCE_PIN['git_blob'] and
         plan['compile_preparation_commit'] == SOURCE_COMMIT and
         plan['source_api_review_pending'] is False and plan['direct_full_acceptance_pending'] is False and
         plan['accepted_dependencies'] == plan['required_dependencies'] == 19 and
         plan['pending_full_dependencies'] == 0 and plan['target_closure'] == 20,
         'Exact reviewed Concrete21 source and accepted nineteen-module closure')
    source_api = pinned(package, SOURCE_API)
    root_api = pinned(package, ROOT_API)
    need(source_api == SOURCE_API_EXPECTED and root_api == SOURCE_API_EXPECTED and
         plan['source_api_review_commit'] == SOURCE_API_COMMIT and
         plan['source_api_review_sha256'] == plan['source_Root_API_adoption_sha256'] ==
         SOURCE_API['sha256'] == ROOT_API['sha256'],
         'Genuine current Root mathematical source/API review, exact alias and typed fields')
    target = package / relative(SOURCE_PATH)
    need(target.is_file() and not target.is_symlink() and target.stat().st_size == SOURCE_PIN['bytes'] and
         sha(target) == SOURCE_PIN['sha256'], 'Exact unchanged mathematical source')
    direct = []
    for line in target.read_text().splitlines():
        if line.startswith('import '):
            direct.extend(x for x in line.split('--', 1)[0].split()[1:] if x.startswith('P196.'))
    need(direct == DIRECT, 'Only Core and SafetyRows are direct target imports')
    need(source_api['status'] == 'ACCEPTED_SOURCE_API_UNCOMPILED' and
         source_api['source_review_status'] == 'PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_SOURCE_API' and
         source_api['module'] == MODULE and source_api['source_commit'] == SOURCE_COMMIT and
         source_api['accepted_imports'] == 19 and source_api['total_closure'] == 20 and
         source_api['endpoints'] == ENDPOINTS and source_api['compiler_calls'] == 0 and
         source_api['full_kernel_acceptance'] is False and source_api['execution_authorized'] is False,
         'Source/API acceptance remains distinct from target compilation')
    need(plan['accepted_donor_FULL_sha256'] == DONOR_FULL['sha256'] and
         plan['accepted_donor_inventory_sha256'] == DONOR_INVENTORY['sha256'] and
         plan['accepted_donor_requirements_sha256'] == DONOR_REQUIREMENTS['sha256'],
         'All named accepted-donor dispatch pins match exact immutable evidence')
    full = pinned(package, DONOR_FULL)
    old_inventory = pinned(package, DONOR_INVENTORY)
    old_requirements = pinned(package, DONOR_REQUIREMENTS)
    old_compile = pinned(package, DONOR_COMPILE)
    old_report = pinned(package, DONOR_REPORT)
    need(full['status'] == DONOR_FULL_STATUS and full['root_full_acceptance'] is True and
         full['full_kernel_acceptance'] is True and full['accepted_imports_unchanged'] is True and
         full['protected_inputs_unchanged'] is True and full['accepted_dependencies'] == 42 and
         full['complete_target_closure'] == 43 and
         full['compile']['receipt_sha256'] == DONOR_COMPILE['sha256'] and
         full['compile']['report_sha256'] == DONOR_REPORT['sha256'],
         'Exact genuine accepted donor FULL and original strict receipt/report identities')
    need(old_compile['status'] == 'COMPILER_SUCCESS' and type(old_compile['returncode']) is int and
         old_compile['returncode'] == 0 and old_compile['protected_inputs_unchanged'] is True and
         old_compile['protected_inputs_before'] == old_compile['protected_inputs_after'] and
         old_report['compile_receipt_sha256'] == DONOR_COMPILE['sha256'] and
         old_report['source_sha256'] == full['source_sha256'] and
         old_report['object_sha256'] == full['object_sha256'],
         'Accepted historical source/object evidence is data only; never recompiled here')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    projection = read(package, 'accepted_dependency_projection.json', plan['dependency_projection_sha256'])
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    old_by_name = {row['module']: row for row in old_inventory['modules']}
    need(inventory['status'] == 'ALL_19_P196_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED' and
         inventory['module'] == MODULE and inventory['direct_p196_imports'] == DIRECT and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == 19 and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 20 and
         len(rows) == len(by_name) == 19 and len(old_by_name) == 42 and
         projection['modules'] == rows and projection['module'] == MODULE and
         projection['accepted_modules'] == 19 and projection['total_closure'] == 20,
         'Exact current nineteen-row inventory and accepted subset projection')
    reached, todo = set(), list(DIRECT)
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        need(name in by_name, 'No missing transitive accepted dependency')
        reached.add(name)
        todo.extend(by_name[name]['direct_p196_imports'])
    need(reached == set(by_name) and MODULE not in reached, 'Minimal actual transitive closure')
    imports, destinations, contents, pins = [], [], {}, {}
    old_destinations = {row['path']: row for row in old_requirements['destinations']}
    for row in rows:
        name = row['module']
        need(old_by_name.get(name) == row, 'Every complete accepted module row remains unchanged')
        pins[name] = {'source': row['source_sha256'], 'object': row['object_sha256']}
        need(old_report['complete_closure'].get(name) == pins[name],
             'Every selected source/object pair belongs to the accepted original closure')
        for role in ('source', 'object'):
            path = str(ROOT / relative(row[role]))
            pin, size = row[role + '_sha256'], row[role + '_bytes']
            need(old_compile['protected_inputs_before'].get(path) == pin and
                 old_compile['protected_inputs_after'].get(path) == pin,
                 'Every selected pair was protected by the original accepted compilation')
            old = old_destinations.get(path)
            need(type(old) is dict and old['sha256'] == old['content_key'] == pin and
                 old['bytes'] == size, 'Exact existing physical import destination')
            locator = old_requirements['contents'][pin]
            need(locator['sha256'] == pin and locator['bytes'] == size and
                 locator['kind'] in ('git_blob', 'artifact_member'),
                 'Existing immutable source or artifact-member object locator')
            if role == 'source':
                need(locator['kind'] == 'git_blob' and locator['blob'] == row['source_git_blob'],
                     'Exact existing source Git identity')
            else:
                need(locator['kind'] == 'artifact_member',
                     'Preserve existing artifact-member object custody; no fabricated Git object')
            imports.append({'path': path, 'sha256': pin, 'bytes': size})
            destinations.append(old)
            need(pin not in contents, 'Distinct physical import payload')
            contents[pin] = locator
    need(len(imports) == 38, 'Exactly thirty-eight physical accepted import paths')
    accepted = read(package, 'accepted_imports.json', plan['accepted_import_receipt_sha256'])
    need(accepted['status'] == 'FROZEN_19_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 19 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 20 and
         accepted['protected_files'] == imports, 'Exact accepted-import compile protection receipt')
    for old in RUNTIME_DESTINATIONS:
        need(old_destinations.get(old['path']) == old and
             old_requirements['contents'][old['content_key']]['kind'] == 'runtime_manifest_field',
             'Exact accepted compiler/checker restoration locator')
        destinations.append(old)
        contents[old['content_key']] = old_requirements['contents'][old['content_key']]
    for row in RESTORATION_EVIDENCE:
        evidence = package / relative(row['package_path'])
        need(evidence.is_file() and not evidence.is_symlink() and
             evidence.stat().st_size == row['bytes'] and sha(evidence) == row['sha256'],
             'Exact current protected source/API/FULL evidence')
        path = str(ROOT / relative(row['destination']))
        pin = row['sha256']
        destinations.append({'path': path, 'sha256': pin, 'bytes': row['bytes'], 'content_key': pin})
        value = {'destination': row['destination'], 'bytes': row['bytes'], 'sha256': pin,
                 'kind': 'git_blob', 'blob': row['git_blob'], 'repository': 'taco-jpg/p196-algorithm',
                 'origin': 'EXACT_CURRENT_CHECKOUT_METADATA'}
        if pin not in contents:
            contents[pin] = value
        else:
            need(contents[pin]['bytes'] == row['bytes'] and contents[pin]['sha256'] == pin,
                 'Consistent protected evidence alias')
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    need(requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['workspace_root'] == str(ROOT) and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 19 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 20 and
         requirements['source_api_review_pending'] is False and
         requirements['destinations'] == destinations and requirements['contents'] == contents and
         requirements['artifacts'] == old_requirements['artifacts'] and
         requirements['runtime'] == old_requirements['runtime'] and
         requirements['new_runtime_destination'] == str(ROOT / RUNTIME_DIRECTORY / 'hosted_runtime') and
         requirements['new_target_object_in_inputs'] is False and
         requirements['compiler_calls'] == requirements['checker_calls'] == 0,
         'All and only selected imports, existing runtime, and explicit current protected evidence')
    need(len(destinations) == len({row['path'] for row in destinations}) ==
         requirements['required_paths'] == plan['protected_paths'] == COUNTS['protected_paths'] and
         len(contents) == requirements['distinct_payloads'] == plan['distinct_payloads'] == COUNTS['distinct_payloads'] and
         requirements['required_bytes'] == sum(row['bytes'] for row in destinations) and
         requirements['unique_bytes'] == sum(row['bytes'] for row in contents.values()),
         'Actual distinct destinations, payload counts and byte totals')
    inputs = read(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    files = [{'path': row['path'], 'sha256': row['sha256'], 'bytes': row['bytes']} for row in destinations]
    need(inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE_PIN['sha256'] and
         inputs['source_bytes'] == SOURCE_PIN['bytes'] and inputs['dependency_count'] == 19 and
         inputs['complete_closure_count'] == 20 and inputs['protected_files'] == files and
         inputs['requirements_sha256'] == plan['requirements_sha256'],
         'Exact future original compile protection map')
    endpoint = read(package, 'compile_source/harness/endpoint_plan.json', plan['endpoint_plan_sha256'])
    need(endpoint['module'] == MODULE and endpoint['endpoint_count'] == len(ENDPOINTS) == 5 and
         [row['qualified_name'] for row in endpoint['endpoints']] == ENDPOINTS == plan['endpoints'] and
         endpoint['source'] == SOURCE_PIN, 'Five exact ordered unmodified target endpoints')
    index = read(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    entries = {row['sha256']: row for row in index['entries']}
    wanted = {row['sha256']: {'bytes': row['bytes'], 'git_blob': row['blob'], 'sha256': row['sha256']}
              for row in contents.values() if row['kind'] == 'git_blob'}
    need(entries == wanted and len(entries) == len(index['entries']) == index['entry_count'] ==
         plan['checkout_payload_count'] == COUNTS['checkout_payloads'] and
         index['git_tree'] == plan['checkout_payload_tree'] and
         index['origin_requirements']['sha256'] == plan['requirements_sha256'] and
         index['total_payload_bytes'] == sum(row['bytes'] for row in entries.values()) ==
         plan['checkout_payload_bytes'] == COUNTS['checkout_bytes'] and
         index['maximum_payload_bytes'] == max(row['bytes'] for row in entries.values()) ==
         plan['checkout_maximum_payload_bytes'] == COUNTS['checkout_maximum'],
         'Exact immutable checkout count, total, maximum and requirements origin')
    need(plan['prospective_compile_protection_entries'] == COUNTS['protected_paths'] + 1 and
         plan['prospective_official_protection_entries'] == COUNTS['protected_paths'] + 23,
         'Whole source/import protection plus exact accepted official-stage additions')
    return {'schema': 'p196-candidate110-concrete21-checkpoint-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_19_IMPORT_CONCRETE21_SOURCE_BINDING',
            'accepted_dependency_modules': 19, 'complete_target_closure': 20,
            'protected_paths': COUNTS['protected_paths'], 'distinct_payloads': COUNTS['distinct_payloads'],
            'accepted_module_pins': pins, 'source_api_review_sha256': SOURCE_API['sha256'],
            'source_Root_API_adoption_sha256': ROOT_API['sha256'],
            'accepted_donor_FULL_sha256': DONOR_FULL['sha256'],
            'dependency_projection_sha256': plan['dependency_projection_sha256'],
            'old_import_compiles': 0, 'old_proof_replays': 0, 'old_validator_invocations': 0,
            'compiler_calls': 0, 'checker_calls': 0, 'restoration_calls': 0, 'native_enablement': False}
