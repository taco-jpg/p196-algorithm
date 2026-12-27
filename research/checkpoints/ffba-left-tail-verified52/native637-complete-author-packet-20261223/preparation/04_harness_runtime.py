from common import *

C = O / 'controls'
plan_sha = pin(read(C / 'target_plan.json'))['sha256']
old_plan_sha = pin(read(B / 'controls/target_plan.json'))['sha256']
old_core_sha = pin(read(B / 'controls/core652.json'))['sha256']
records = {}
before = read(B / 'controls/run_new_targets.py').decode()
names = {
    old_plan_sha: plan_sha, old_core_sha: CORE_SHA,
    'all317_and1_sources_tools_and_verified_prefix_unchanged': 'all319_and40_sources_tools_and_verified_prefix_unchanged',
    'all317_provider_pairs_runtime_zip_and_receipts_unchanged': 'all319_provider_pairs_runtime_zip_and_receipts_unchanged',
    'run1 new modules': 'run40 new modules',
    'Exact1 target and8 audits required': 'Exact40 targets and242 audits required',
    'Selected317 is not the exact1-target accepted closure': 'Selected319 is not the exact40-target accepted closure',
    'Incomplete1-target originals': 'Incomplete40-target originals',
    'PASS_1_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING': 'PASS_40_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING',
    'SELECTED317': 'SELECTED319', 'selected317': 'selected319',
    'native636': 'native637', 'original635': 'original636',
    'Original635': 'Original636', 'ORIGINAL635': 'ORIGINAL636', 'copy635': 'copy636',
    '230679447': str(UNION_BYTES)}
after = simultaneous(before, names)
after = re.sub(r'\b(?:652|317|634)\b', lambda m: {'652': '653', '317': '319', '634': '638'}[m.group()], after)
after = replace_exact(after,
'''    require(len(plan["providers"]) == 1 and plan["providers"][0]["id"] == "original636",
            "Only the fixed original636 byte provider is permitted")''',
'''    require([p["id"] for p in plan["providers"]] == ["original636", "original614"] and
            set(works) == {"original636", "original614"} and
            set(catalog["providers"]) == {"original636", "original614"},
            "Only the two fixed disjoint original636 and original614 providers are permitted")''')
after = replace_exact(after,
'''        require(len(members) == len(expected_rows) == provider["pairs"],
                "Provider member count differs")
        expected_paths = set()''',
'''        require(len(members) == len(expected_rows) == provider["pairs"],
                "Provider member count differs")
        if name == "original614":
            evidence[name] = verify_original614(work, provider, receipt, receipt_digest,
                members, member_digest, expected_rows, authority, origins)
            continue
        require(name == "original636" and provider["pairs"] == 318,
                "Main provider must be the exact original636 selected318")
        expected_paths = set()''')
addition = read(O / 'preparation/additions/verify_original614.py.txt').decode()
after = replace_exact(after, 'def verify_providers(packet, plan, works, catalog, authority):',
    addition.rstrip() + '\n\n\ndef verify_providers(packet, plan, works, catalog, authority):')
after = replace_exact(after,
'''    require(len(targets) == 1 and len({t["module"] for t in targets}) == 1 and
            sum(len(t["expected_audits"]) for t in targets) == 8,''',
'''    require(len(targets) == 40 and len({t["module"] for t in targets}) == 40 and
            sum(len(t["expected_audits"]) for t in targets) == 242,''')
after = replace_exact(after,
'''        "provider_union_pairs": 319, "new_target_count": 1, "expected_audit_count": 8,''',
'''        "provider_union_pairs": 319, "new_target_count": 40, "expected_audit_count": 242,''')
after = replace_exact(after,
'''        require(len(report["completed_targets"]) == report["builder_call_attempts"] == 1 and
                sum(len(r["axioms"]) for r in report["completed_targets"]) == 8,''',
'''        require(len(report["completed_targets"]) == report["builder_call_attempts"] == 40 and
                sum(len(r["axioms"]) for r in report["completed_targets"]) == 242,''')
after = replace_exact(after, '    parser.add_argument("--copy636-work", required=True)',
    '    parser.add_argument("--copy636-work", required=True)\n    parser.add_argument("--copy614-work", required=True)')
after = replace_exact(after, '    provider_works = {"original636": canonical(args.copy636_work)}',
    '    provider_works = {"original636": canonical(args.copy636_work),\n                      "original614": canonical(args.copy614_work)}')
ast.parse(after)
hp = emit('controls/run_new_targets.py', after)
records['run_new_targets.py'] = edits(before, after)

before = read(B / 'controls/restore_runtime36.py').decode()
after = simultaneous(before, {old_plan_sha: plan_sha, 'native636': 'native637',
    'original635': 'original636', 'Original635': 'Original636', 'ORIGINAL635': 'ORIGINAL636',
    'copy635': 'copy636', '17947780056': str(ARTIFACT_ID)})
after = re.sub(r'\b652\b', '653', after)
after = replace_exact(after,
'''        require(plan["accepted_catalog_unchanged"] == 653 and
                len(plan["providers"]) == 1 and plan["providers"][0]["id"] == "original636",
                "Runtime provider scope differs")''',
'''        require(plan["accepted_catalog_unchanged"] == 653 and
                [p["id"] for p in plan["providers"]] == ["original636", "original614"] and
                "runtime_archive" in plan["providers"][0] and
                "runtime_archive" not in plan["providers"][1],
                "Runtime is supplied only by original636 within the exact two-provider plan")''')
ast.parse(after)
rp = emit('controls/restore_runtime36.py', after)
records['restore_runtime36.py'] = edits(before, after)

before = read(B / 'controls/validate_static.py').decode()
after = replace_exact(before,
'''        require(len(plan["providers"]) == 1 and
                len({p["id"] for p in plan["providers"]}) == 1,
                "One distinct pinned provider required")''',
'''        require([p["id"] for p in plan["providers"]] == ["original636", "original614"] and
                len({p["id"] for p in plan["providers"]}) == 2,
                "The exact two distinct pinned providers are required")''')
ast.parse(after)
preflight_path = C / 'validate_static.py'
ck('preflight old copy unchanged before sole adaptation', read(preflight_path).decode() == before)
emit('preparation/history/validate_static_single_provider.py.txt', before)
preflight_path.write_text(after)
ck('preflight current full readback', read(preflight_path).decode() == after)
pp = pin(read(preflight_path))
records['validate_static.py'] = edits(before, after)
put('preparation/executable_delta_partial.json', {'schema': 'p196-native637-complete-executable-forward-inverse/v1',
    'status': 'CURRENT_EXECUTABLES_FIXED_WORKFLOW_PENDING', 'baseline_candidate': ORIGINAL_HEAD,
    'records': records, 'new_helper': {'name': 'verify_original614', 'full_source': addition,
        'purpose': 'Consume the unchanged Cap505 provider exact receipt shape and compare both tuple and copied files to current653.'},
    'preflight_delta': 'Only the exact provider cardinality/id assertion changes. Every real memory/tmpfs/disk/CPU and fresh-root guard is literal.',
    'no_subject_execution': True})
print(json.dumps({'harness': hp, 'runtime': rp, 'preflight': pp,
    'hunks': {k: len(v['changes']) for k, v in records.items()}, 'subject_execution': False}, indent=2))
