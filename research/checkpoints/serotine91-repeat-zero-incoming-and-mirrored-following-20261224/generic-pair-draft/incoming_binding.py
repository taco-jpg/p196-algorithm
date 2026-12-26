"""Blocked draft contract for original Incoming full2 reuse.

The actual Incoming object, original receipt and Root approval have not yet been
supplied. This file intentionally rejects every preparation. It is not a ready
validator and must be replaced, reviewed and pinned after genuine custody exists.
No process launch, network operation, acceptance update or proof replay occurs.
"""
FOUNDATION = "P196.Foundations.LychrelDigitSums"
REPEAT_ZERO = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"
INCOMING = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming"
AUTHORITY = None
REQUIRED = (
    "source", "object", "audit", "module_result", "root_result", "module_control",
    "prepared_control", "dependency_reuse", "compile", "compile_log", "replay",
    "replay_log", "audit_record", "audit_log", "runtime_receipt", "root_acceptance",
)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def require_ready(spec):
    require(AUTHORITY is not None,
            "DRAFT: genuine original Incoming receipt, object and Root approval remain unbound")
    raise ValueError("DRAFT: complete original batch-context validator has not been frozen")

def repeat_zero_view(spec):
    require_ready(spec)
    view = dict(spec)
    view["status"] = "READY_WITH_GENUINE_REPEAT_ZERO_FULL2"
    return view

def validate_incoming(spec, material, expected_row, parse_axioms):
    require_ready(spec)
    raise ValueError("DRAFT: no accepted Incoming object or receipt is asserted")
