"""Inert image-only gate boundary; genuine 1/4 evidence is still unavailable.
The original seven accepted gate implementations remain unchanged. This source
cannot enable a native query, even if somebody edits only the pending JSON fields.
A later actual-evidence guard derivative needs independent review before activation.
"""
import hashlib
import json
from pathlib import Path

BINDING_PATH = Path(__file__).resolve().parent / 'direct36_transition_image_binding.unbound.json'
BINDING_SHA256 = '9f7dda5180f8889783c7a145a0d770fe980eeeea3834d7e360035068aaa689d6'
_EXPECTED_STATUS = 'UNBOUND_PENDING_ACTUAL_IMAGE_ONE_MODULE_FOUR_ENDPOINTS'
def _read_binding():
    raw = BINDING_PATH.read_bytes()
    if hashlib.sha256(raw).hexdigest() != BINDING_SHA256:
        raise ValueError('Pinned transition-image source binding differs')
    value = json.loads(raw)
    if (type(value) is not dict or value.get('status') != _EXPECTED_STATUS
            or value.get('actual_Lean_verification') is not None
            or type(value.get('actual_image_evidence')) is not dict
            or any(v is not None for v in value['actual_image_evidence'].values())
            or value.get('accepted_image_runtime_guard') is not None
            or value.get('final_native_execution_review') is not None):
        raise ValueError('An unreviewed actual image binding was substituted')
    return value
BINDING = _read_binding()

def _refuse_unbound(pin):
    if type(pin) is not dict or pin != BINDING or _read_binding() != BINDING:
        raise ValueError('The complete transition-image source binding differs')
    raise ValueError('UNBOUND: genuine TransitionImage 1/4 acceptance and an independently reviewed actual runtime guard are required')

def check_gate(workspace, pin):
    return _refuse_unbound(pin)

def copy_gate_receipts(workspace, run_dir, pin):
    return _refuse_unbound(pin)

def check_run_gate(run_dir, pin):
    return _refuse_unbound(pin)
