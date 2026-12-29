#!/usr/bin/env python3
"""Disabled N1122 recovery gate. Preparation-only; contains no launch path."""
import json
import sys
from pathlib import Path

EXPECTED_SOURCE = 'a84482c676a766243dc33c533b774f435ab010f4'
EXPECTED_AUDIT = '32b55f11be531660043f285fde9f2f8385cfced0'

def inspect(plan):
    errors = []
    if plan.get('schema') != 'support388-N1122-disabled-single-successor-plan-v1':
        errors.append('Wrong proposal schema')
    if plan.get('enabled') is not False or plan.get('launch_allowed') is not False:
        errors.append('This preparation must remain disabled')
    if plan.get('selected') != {'source': EXPECTED_SOURCE, 'audit': EXPECTED_AUDIT}:
        errors.append('Selected source/audit changed')
    if plan.get('proposed_maximum_additional_native_attempts') != 1:
        errors.append('The proposal concerns exactly one additional attempt')
    accounting = plan.get('accounting', {})
    for key in ('old_active_seconds', 'old_cleanup_seconds', 'old_remaining_seconds', 'new_allowance_active_seconds', 'new_allowance_cleanup_seconds', 'new_replay_seconds', 'total_combined_actual_seconds'):
        if accounting.get(key) is not None:
            errors.append('Unexpected resolved accounting or activation field: ' + key)
    if accounting.get('old_allocated_active_seconds') != 300 or accounting.get('old_budget_credit') != 0:
        errors.append('Original allocation or no-recycling policy changed')
    authority = plan.get('authority', {})
    if authority.get('registry_owner') != 365:
        errors.append('Registry owner changed')
    for key in ('registry_disposition_receipt', 'old_execution_containment_receipt', 'explicit_additive_allowance_receipt', 'current_claim', 'holder', 'operator', 'approved_runtime_epoch'):
        if authority.get(key) is not None:
            errors.append('This disabled proposal cannot activate owner fields: ' + key)
    return {'status': 'INVALID_PROPOSAL' if errors else 'DISABLED_PENDING_OWNER_RECONCILIATION', 'errors': errors, 'launch_allowed': False, 'native_invocations': 0, 'next_action_owner': 365, 'required_gates': plan.get('gates', [])}

def main():
    if len(sys.argv) != 2:
        raise SystemExit('usage: DISABLED_CONTROLLER.py DISABLED_PLAN.json (inspection only; no run mode)')
    result = inspect(json.loads(Path(sys.argv[1]).read_text()))
    print(json.dumps(result, indent=2))
    return 2 if result['errors'] else 0

if __name__ == '__main__':
    raise SystemExit(main())
