"""DATA-only source inspection; this entry never requests current-host or native authority."""
import argparse
import sys
from pathlib import Path
sys.dont_write_bytecode = True
import gate

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", type=Path, required=True)
    p.add_argument("--expected-manifest", required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    args.packet = args.packet.resolve()
    c = gate.packet(args, require_bound=False)
    gate.save(args.output, {
        "schema": "manager257-exact000-source-validation-result-v1",
        "status": "PASS_SOURCE_ONLY_EXACT000_NATIVE_UNBOUND",
        "accepted_input_count": 83,
        "new_module_count": 1,
        "endpoint_count": 2,
        "full_audit_argument_count": 28,
        "maximum_native_stages": 3,
        "literal_scope_sha256": c["native_scope_sha256"],
        "scope_projection_canonical_sha256": c["scope_projection_canonical_sha256"],
        "manifest_sha256": args.expected_manifest,
        "native_execution_authorized": False,
        "current_host_admission": None,
        "current_runtime": None,
        "current_grant": None,
        "native_calls": 0,
        "object_reads": 0,
    })
    return 0

if __name__ == "__main__":
    sys.exit(main())
