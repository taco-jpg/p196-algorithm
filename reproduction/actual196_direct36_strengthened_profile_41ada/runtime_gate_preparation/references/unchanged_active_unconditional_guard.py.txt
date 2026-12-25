"""Inert preparation boundary for four original-P196 necessary clause families.

This file intentionally has no successful verification branch. Existing
Cutoff21 and Rc proofs are recorded separately from the pending OutputSupport,
RouteProjection and simultaneous JointRows proof, and from pending new controls.
No JSON status, imported helper, or environment variable enables construction.
Replacing this file requires actual evidence and an independent source review.
"""

SCHEMA = 'p196-profile-strengthened-gate-preparation-v1'
STATUS = 'UNBOUND_SOURCE_ONLY'
ORDER = 'cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection'


def _refuse(pin):
    if type(pin) is not dict or pin.get('schema') != SCHEMA:
        raise ValueError('Missing source-bound strengthened-profile preparation')
    if pin.get('status') != STATUS or pin.get('runtime_accepted') is not False:
        raise ValueError('This inert guard cannot accept an activation status')
    if pin.get('activation_allowed') is not False:
        raise ValueError('This source-only packet prohibits native activation')
    raise ValueError(
        'UNBOUND: actual Z 1/8, Route 1/4, Joint 1/1 and new control receipts '
        'must be bound with the accepted Cutoff 1/8 and Rc 1/8 evidence; '
        'a separately reviewed concrete guard and complete copy/readback '
        'are required before any constructor execution')


def check_gate(root, pin):
    """Refuse before a native learner is created; do not read or execute evidence."""
    _refuse(pin)


def copy_gate_receipts(root, run_dir, pin):
    """No pending receipt is copied or synthesized."""
    _refuse(pin)


def check_run_gate(run_dir, pin):
    """No result can be accepted under this source-only gate."""
    _refuse(pin)
