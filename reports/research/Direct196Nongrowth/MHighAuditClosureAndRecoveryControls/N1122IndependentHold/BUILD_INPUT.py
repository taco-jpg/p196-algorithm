#!/usr/bin/env python3
"""Freeze read-only review inputs; no controller import or process launch."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DONOR = Path('/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115')
SELECTED = {
    'controller': ('CONTROLLER.py', 'a6cff19565e72500464930662f66ba4e60979528'),
    'plan': ('PLAN.json', 'aea1cead239189b4a72edcd69cb10c744faaaa99'),
    'construction_input': ('INPUT.json', 'd082874e24e8f4d65d4b3e84d6c9b7d1d197181b'),
    'disposition': ('history/MANAGER365_DISPOSITION.json', '7350bb6246bfd20229de056b1c0cddb36e97859c'),
    'template': ('ACTIVATION_REQUIRED_TEMPLATE.json', '6aff6d872c6866f963b010f19f9e962ecc4cb1fb'),
    'old_result': ('history/original/RESULT.json', 'd59be21d981a041d4969f59ad9382741e065e8eb'),
    'old_plan': ('history/original/PLAN.json', '3ac7038340e2df82a8816b938ed5ba5de1d59ab4'),
    'source': ('sources/P196/Direct196Nongrowth/NOneOneTwoTwoHighParents.lean', 'a84482c676a766243dc33c533b774f435ab010f4'),
    'audit': ('audit/ImportedAudit.lean', '32b55f11be531660043f285fde9f2f8385cfced0'),
    'author_report': ('AUTHOR_CONTROL_REPORT.json', '1e56ebbb8630fd370d8cd1a37ee588744ff970a0'),
}

def pin(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def main():
    ROOT.mkdir(parents=True, exist_ok=True)
    members = {}
    for label, (rel, expected) in SELECTED.items():
        raw = (DONOR / rel).read_bytes()
        ident = pin(raw)
        assert ident['git_blob'] == expected, (label, ident)
        members[label] = {'original_path': str(DONOR / rel), 'identity': ident, 'body': raw.decode()}
    packet = {
        'schema': 'direct386-N1122-independent-control-input-v1',
        'scope': 'Exact controller/plan/disposition source review; no native, controller, preflight, provider or previous checker execution.',
        'reviewer': 386, 'candidate_author': 388,
        'adjacent_authorship_disclosure': 'Reviewer386 authored the older MLow donor controller. Candidate388 authored this distinct N1122 supervisor; review is of its new exact paths and bindings.',
        'claim': {'taskId': 'p196-root370-386-N1122-isolated-control-review', 'holder': 370, 'fence': 1,
                  'updatedAt': 1798511769935, 'expiresAt': 1798512669935},
        'prospective_execution_claim': {'taskId': 'p196-root370-N1122-high-a844-prospective-recovery1',
            'holder': 370, 'fence': 2, 'updatedAt': 1798511769431, 'expiresAt': 1798512669431,
            'qualification': 'Preparation only; no activation or allocation inferred.'},
        'reused_author_receipt': {'complete': '3ad465ad994ca84cab9bb974873cdaae75f66d0f',
            'binding': 'a5bec33b5ffb4758b5f756f8d00335f3b56e70ac', 'checks': 105,
            'checker_reexecuted': False},
        'members': members,
    }
    raw = (json.dumps(packet, indent=2, ensure_ascii=False) + '\n').encode()
    (ROOT / 'INPUT.json').write_bytes(raw)
    (ROOT / 'INPUT_PIN.json').write_text(json.dumps(pin(raw), indent=2) + '\n')
    print(json.dumps({'input': pin(raw), 'member_count': len(members), 'native': 0}))

if __name__ == '__main__':
    main()
