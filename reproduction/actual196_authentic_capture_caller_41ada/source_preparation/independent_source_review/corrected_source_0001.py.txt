"""INERT SOURCE: outside gate for the unchanged authentic native-call adapter.

Not imported, Python-parsed, compiled, or executed. No command-line entry point.
No encoder, learner, solver, or adapter import. SOURCE_ONLY and three null Root
installation slots prohibit activation. A later independently reviewed Root
integration must supply the genuine existing runtime and concrete external
process/ownership control implementation; a copied JSON approval is insufficient.

The external controller is a MISSING requirement. It must already hard-bound
the whole existing process before gate entry, exclude native foreign threads,
hold exclusive ownership, and durably consume each invocation claim. Python
timers and visible-thread enumeration are not substitutes. No such controller,
runtime identity, learner, request, capture, or certificate is supplied here.

The only adapter call can cause the original solver effects. No native method
or existing object is replaced. Reservations survive success, failure, kill,
disconnect, incomplete output, and uncertainty; there is no automatic retry.
"""

import builtins
import hashlib
import json
import marshal
import os
import platform
import stat
import sys
import threading
import time
import types


SOURCE_ONLY = True
_ROOT_BOUND_RELEASE = None
_ROOT_BOUND_RELEASE_SHA256 = None
_ROOT_BOUND_CONTROLLER = None

CURRENT_ACTUAL = {
    "runtime_path": None, "runtime_identity": None, "caller_identity": None,
    "caller_approval": None, "existing_learner_identity": None,
    "existing_pool_identity": None, "existing_solver_identity": None,
    "ownership_binding": None, "process_controls": None, "process_caps": None,
    "custody_directory": None, "request": None, "method": None,
    "invocation_id": None, "invocation_receipt": None, "capture": None,
    "pool_snapshot": None, "checker_result": None, "lean_certificate": None,
    "activation": None,
}
ADAPTER_PIN = {
    "bytes": 46716,
    "sha256": "8397552bd3d930cef186f5dde30c5a53f7d5f6ea1a32f6890450dbc31739885c",
    "git_blob": "50639b1eb5c657a73ddbea4febec17d73c944d07",
}
ENCODER_PIN = {
    "bytes": 11588,
    "sha256": "63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df",
    "git_blob": "ac2819b6f6b8b66bfb1914e0a38f9c33a9947a76",
}
ADAPTER_REVIEW_PIN = {
    "bytes": 3428,
    "sha256": "3f1ded08347a8d344a37c100edcec09dae06b3abdd4a3b0337d7206da2b50084",
    "git_blob": "41f349f9a90e477bef2c73953cdf183784585be6",
}
LEARNER_METHODS = (
    "__init__", "v", "d", "s", "e", "clause", "onehot", "and_var", "or_var",
    "add_nonempty", "prefix", "acceptance", "add_positive", "add_negative",
    "add_edge", "automaton", "dataset", "save", "warmup", "even_warmup",
    "load_dataset", "run",
)
OBJECT_NAMES = (
    "learner", "pool", "solver", "cnf", "prefixes", "words", "obj2id", "id2obj",
)
CONTROL_METHODS = ("hold_existing_runtime", "checkpoint", "finish_without_reuse")
PROCESS_CAP_NAMES = (
    "wall_time_ns", "cpu_time_ns", "address_space_bytes", "resident_memory_bytes",
)
REQUIRED_CONTROL_FLAGS = (
    "existing_process_only", "hard_wall_deadline_outside_python",
    "hard_cpu_limit", "hard_address_space_limit", "hard_resident_memory_limit",
    "all_native_code_contained", "descendants_contained", "no_process_creation",
    "no_existing_or_new_foreign_threads", "no_reentrant_callbacks_or_hook_mutation",
    "exclusive_learner_pool_solver_cnf_use", "immutable_import_binding_held",
    "durable_ledger_non_deletion", "single_use_invocation_claim_durable",
    "parent_retains_kill_or_disconnect_outcome", "hard_controls_active_before_gate_entry",
)
HARD_CAPTURE_LIMITS = {
    "max_capture_bytes": 67108864, "max_pool_bytes": 67108864,
    "max_raw_depth": 24, "max_integer_digits": 128, "max_string_bytes": 4096,
    "max_tuple_items": 65536, "max_pool_rows": 1048576,
    "max_word_letters": 256, "max_cnf_clauses": 1048576,
    "max_clause_literals": 65536, "max_events": 1048576,
    "max_cached_words": 1048576, "max_cached_prefixes": 1048576,
    "max_states": 512, "max_calls": 4194304, "max_call_depth": 1024,
    "max_capture_errors": 32,
}
ROOT_FIELDS = {
    "schema", "status", "activation_owner", "runtime", "caller_binding",
    "caller_source", "independent_caller_review_sha256", "installed_sources",
    "import_provenance_sha256", "native_binding", "adapter_code_sha256",
    "approval", "approval_sha256", "capture_limits", "ownership",
    "process_policy", "custody", "controller_binding",
}
RESULT_FIELDS = {
    "capture_bytes", "capture_sha256", "pool_bytes", "pool_sha256",
    "eligible_for_lean_check", "native_return", "native_exception",
}


class CallerGateRefusal(RuntimeError):
    """No authorization is inferred from this diagnostic."""


def _need(condition, reason):
    if not condition:
        raise CallerGateRefusal(reason)


def _sha(raw):
    return hashlib.sha256(raw).hexdigest()


def _sha_field(value):
    _need(type(value) is str and len(value) == 64
          and all(c in "0123456789abcdef" for c in value), "sha256_field")
    return value


def _positive(value, reason):
    _need(type(value) is int and value > 0, reason)
    return value


def _pin(raw):
    return {
        "bytes": len(raw), "sha256": _sha(raw),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw
        ).hexdigest(),
    }


def _plain(value, depth=0):
    """Copy only plain metadata; no object hooks or user serialization."""
    _need(depth <= 32, "metadata_depth")
    if value is None or type(value) in (str, bool, int):
        return value
    if type(value) in (list, tuple):
        return [_plain(item, depth + 1) for item in value]
    _need(type(value) is dict and all(type(k) is str for k in value), "plain_metadata")
    return {key: _plain(item, depth + 1) for key, item in value.items()}


def _decimal(value):
    if value is None or type(value) in (str, bool):
        return value
    if type(value) is int:
        return str(value)
    if type(value) in (list, tuple):
        return [_decimal(item) for item in value]
    return {key: _decimal(item) for key, item in value.items()}


def _canonical(value, maximum):
    _positive(maximum, "metadata_byte_cap_missing")
    chunks, used = [], 0
    encoder = json.JSONEncoder(ensure_ascii=True, allow_nan=False,
                               sort_keys=True, separators=(",", ":"))
    for text in encoder.iterencode(_decimal(_plain(value))):
        part = text.encode("ascii")
        used += len(part)
        _need(used + 1 <= maximum, "metadata_transport_cap")
        chunks.append(part)
    return b"".join(chunks) + b"\n"


def _code_sha(function):
    _need(type(function) is types.FunctionType, "original_python_function_required")
    return _sha(marshal.dumps(function.__code__, marshal.version))


def _read_pinned_source(descriptor, fixed_pin=None):
    _need(type(descriptor) is dict and set(descriptor) == {"path", "pin"},
          "installed_source_descriptor")
    path, expected = descriptor["path"], descriptor["pin"]
    _need(type(path) is str and os.path.isabs(path)
          and os.path.realpath(path) == path, "authentic_absolute_source_origin")
    _need(type(expected) is dict and set(expected) == {"bytes", "sha256", "git_blob"},
          "installed_source_pin")
    _positive(expected["bytes"], "installed_source_bytes")
    _sha_field(expected["sha256"])
    if fixed_pin is not None:
        _need(expected == fixed_pin, "fixed_source_identity")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        _need(stat.S_ISREG(before.st_mode) and before.st_size == expected["bytes"],
              "installed_source_size_or_type")
        chunks, remaining = [], expected["bytes"] + 1
        while remaining:
            part = os.read(fd, min(65536, remaining))
            if not part:
                break
            chunks.append(part)
            remaining -= len(part)
        raw = b"".join(chunks)
        after = os.fstat(fd)
        _need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
               before.st_ctime_ns) ==
              (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns,
               after.st_ctime_ns), "source_changed_during_read")
        _need(_pin(raw) == expected, "installed_source_bytes_changed")
        return raw
    finally:
        os.close(fd)


def _function_inventory(module):
    result = {}
    for name, value in vars(module).items():
        if type(value) is types.FunctionType:
            result[name] = value
        elif type(value) is type and value.__module__ == module.__name__:
            for child, function in vars(value).items():
                if type(function) is types.FunctionType:
                    result[name + "." + child] = function
    return result


def _module_binding(module, origin, expected_codes):
    _need(type(module) is types.ModuleType
          and sys.modules.get(module.__name__) is module and module.__file__ == origin,
          "existing_authentic_module_binding")
    functions = _function_inventory(module)
    _need(type(expected_codes) is dict and set(functions) == set(expected_codes),
          "complete_module_function_inventory")
    for name, function in functions.items():
        _need(function.__globals__ is vars(module)
              and function.__code__.co_filename == origin
              and function.__builtins__ is vars(builtins)
              and function.__closure__ is None
              and _code_sha(function) == _sha_field(expected_codes[name]),
              "authentic_module_function_binding")
    return functions


def _request_node(method, request, limits):
    _need(type(method) is str and method in ("prefix", "acceptance"), "method_scope")
    letters, center = request, None
    if method == "acceptance":
        _need(type(request) is tuple and len(request) == 2, "canonical_request_pair")
        letters, center = request
        _need(center is None or (type(center) is int and 0 <= center < 10), "ordinary_center")
    _need(type(letters) is tuple and len(letters) <= limits["max_word_letters"],
          "immutable_request_letters")
    _need(all(type(letter) is int and 0 <= letter < 19 for letter in letters),
          "request_letter_range")
    node = {"kind": "tuple", "items": [
        {"kind": "integer", "decimal": str(letter)} for letter in letters
    ]}
    if method == "prefix":
        return node
    return {"kind": "tuple", "items": [node,
        {"kind": "none"} if center is None else {"kind": "integer", "decimal": str(center)}
    ]}


def _native_references(learner, module, binding, approval):
    _need(type(module) is types.ModuleType and sys.modules.get(module.__name__) is module,
          "existing_encoder_module")
    cls = vars(module).get("Learner")
    _need(type(cls) is type and type(learner) is cls and cls.__bases__ == (object,),
          "existing_exact_learner_not_replacement")
    _need(cls.__module__ == module.__name__ and module.__file__ == binding["source_origin"],
          "existing_learner_origin")
    functions = {name: value for name, value in vars(cls).items()
                 if type(value) is types.FunctionType}
    _need(set(functions) == set(LEARNER_METHODS), "original_learner_inventory")
    hashes = binding["method_code_sha256"]
    _need(set(hashes) == {"Learner." + name for name in LEARNER_METHODS}
          | {"IDPool.id", "Solver.add_clause"}, "native_code_inventory")
    for name, function in functions.items():
        _need(name not in vars(learner) and function.__globals__ is vars(module)
              and function.__code__.co_filename == binding["source_origin"]
              and function.__builtins__ is vars(builtins)
              and function.__closure__ is None
              and _code_sha(function) == _sha_field(hashes["Learner." + name]),
              "unchanged_original_learner_function")
        bound = getattr(learner, name)
        _need(type(bound) is types.MethodType and bound.__self__ is learner
              and bound.__func__ is function, "unchanged_bound_learner_function")
    canon = vars(module).get("canon")
    _need(_code_sha(canon) == _sha_field(binding["canon_code_sha256"])
          and canon.__globals__ is vars(module)
          and canon.__code__.co_filename == binding["source_origin"], "original_canon")
    attributes = vars(learner)
    pool, solver = attributes["ids"], attributes["solver"]
    _need(type(pool) is vars(module).get("IDPool")
          and type(solver) is vars(module).get("Solver"), "existing_pool_and_solver")
    for owner, name, label in ((pool, "id", "IDPool.id"),
                               (solver, "add_clause", "Solver.add_clause")):
        function = vars(type(owner)).get(name)
        _need(name not in vars(owner) and _code_sha(function) == _sha_field(hashes[label]),
              "original_pool_or_solver_function")
        bound = getattr(owner, name)
        _need(type(bound) is types.MethodType and bound.__self__ is owner
              and bound.__func__ is function, "bound_pool_or_solver_function")
        functions[label] = function
    functions["canon"] = canon
    refs = {"learner": learner, "pool": pool, "solver": solver,
            "cnf": attributes["cnf"], "prefixes": attributes["prefixes"],
            "words": attributes["words"], "obj2id": pool.obj2id, "id2obj": pool.id2obj}
    _need(set(refs) == set(OBJECT_NAMES)
          and {name: str(id(value)) for name, value in refs.items()} == approval["object_identities"],
          "same_existing_objects_in_same_process")
    return functions, refs


def _bind_controller(controller, binding):
    """Check an independently installed controller; never create one."""
    _need(controller is not None and str(id(controller)) == binding["object_identity"],
          "missing_genuine_existing_controller")
    cls = type(controller)
    _need(cls.__module__ == binding["class_module"] and cls.__qualname__ == binding["class_qualname"],
          "controller_class_binding")
    _read_pinned_source(binding["source"])
    methods = {}
    for name in CONTROL_METHODS:
        method = getattr(controller, name)
        _need(type(method) is types.MethodType and method.__self__ is controller
              and _code_sha(method.__func__) == _sha_field(binding["method_code_sha256"][name]),
              "independently_reviewed_control_function")
        methods[name] = method
    return methods


def _retained_authority(metadata, release_sha256, metadata_cap):
    _need(_sha(_canonical(metadata, metadata_cap)) == release_sha256,
          "retained_root_authority_changed")


def _control_receipt(receipt, metadata, release_sha256, phase, lease_id=None):
    """Require concrete evidence from the independently trusted controller."""
    receipt = _plain(receipt)
    _need(receipt["schema"] == "p196-existing-runtime-control-receipt-v1"
          and receipt["phase"] == phase, "concrete_control_receipt_required")
    _need(receipt["runtime"] == metadata["runtime"]
          and receipt["process_policy"] == metadata["process_policy"]
          and receipt["ownership"] == metadata["ownership"]
          and receipt["invocation_id"] == metadata["approval"]["invocation_id"]
          and receipt["root_release_sha256"] == release_sha256,
          "control_receipt_exact_binding")
    _need(all(receipt["enforced"][name] is True for name in REQUIRED_CONTROL_FLAGS),
          "missing_enforced_external_control")
    _need(type(receipt["lease_id"]) is str and receipt["lease_id"], "genuine_lease_missing")
    if lease_id is not None:
        _need(receipt["lease_id"] == lease_id, "exclusive_lease_changed")
    for name in PROCESS_CAP_NAMES:
        effective = _positive(receipt["effective_process_caps"][name], "effective_cap_missing")
        _need(effective <= metadata["process_policy"][name], "effective_cap_exceeds_approval")
    _need(type(receipt["effective_process_caps"]["max_processes"]) is int
          and receipt["effective_process_caps"]["max_processes"] == 1
          and type(receipt["effective_process_caps"]["max_threads"]) is int
          and receipt["effective_process_caps"]["max_threads"] == 1,
          "effective_process_or_thread_cap")
    window_start = _positive(receipt["hard_window_started_monotonic_ns"], "hard_window_missing")
    deadline = _positive(receipt["hard_deadline_monotonic_ns"], "hard_deadline_missing")
    now = time.monotonic_ns()
    _need(window_start <= now < deadline
          and deadline - window_start <= receipt["effective_process_caps"]["wall_time_ns"],
          "hard_deadline_expired_or_exceeds_cap")
    _need(receipt["eligible_control_state"] is True, "control_state_ineligible")
    return receipt


def _open_custody(policy):
    path = policy["existing_ledger_path"]
    _need(type(path) is str and os.path.isabs(path) and os.path.realpath(path) == path,
          "existing_custody_path_missing")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        info = os.fstat(fd)
        actual = {"device": str(info.st_dev), "inode": str(info.st_ino),
                  "owner_uid": str(info.st_uid)}
        _need(stat.S_ISDIR(info.st_mode) and actual == policy["existing_ledger_identity"]
              and info.st_uid == os.geteuid() and info.st_mode & 0o077 == 0,
              "approved_exclusive_custody_directory")
        return fd
    except BaseException:
        os.close(fd)
        raise


class _Custody:
    """Bounded append-only files in one never-reused reservation directory."""

    def __init__(self, parent_fd, invocation_id, policy):
        self.parent_fd, self.policy = parent_fd, policy
        self.used, self.files = 0, 0
        self.fd = None
        self.invocation_id = _sha_field(invocation_id)
        # Atomic mkdir is the local cross-process one-call tombstone. Any
        # existence or ambiguous failure closes this attempt; no unlink path.
        os.mkdir(self.invocation_id, 0o700, dir_fd=parent_fd)
        self.fd = os.open(self.invocation_id,
                          os.O_RDONLY | os.O_CLOEXEC | os.O_DIRECTORY | os.O_NOFOLLOW,
                          dir_fd=parent_fd)

    def put(self, name, raw, per_file_cap):
        _need(type(name) is str and "/" not in name and name not in ("", ".", ".."),
              "fixed_custody_filename")
        _need(type(raw) is bytes and len(raw) <= per_file_cap, "raw_custody_byte_cap")
        _need(self.used + len(raw) <= self.policy["max_total_output_bytes"]
              and self.files + 1 <= self.policy["max_output_files"], "total_custody_cap")
        # Charge before opening. Partial writes never refund capacity or retry.
        self.used += len(raw)
        self.files += 1
        fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW,
                     0o400, dir_fd=self.fd)
        try:
            cursor = 0
            while cursor < len(raw):
                written = os.write(fd, raw[cursor:cursor + 65536])
                _need(written > 0, "custody_short_write")
                cursor += written
            os.fsync(fd)
        finally:
            os.close(fd)
        os.fsync(self.fd)
        return _pin(raw)

    def document(self, name, value):
        maximum = self.policy["max_metadata_bytes"]
        return self.put(name, _canonical(value, maximum), maximum)

    def seal_reservation(self, metadata, pre_controls, release_sha256):
        self.document("reservation.json", {
            "schema": "p196-existing-runtime-one-call-reservation-v1",
            "status": "CONSUMED_BEFORE_ADAPTER_CALL_NO_RETRY",
            "root_release_sha256": release_sha256,
            "invocation_id": self.invocation_id,
            "runtime": metadata["runtime"],
            "approval_sha256": metadata["approval_sha256"],
            "maximum_adapter_calls": 1,
            "actual_checker_result": None, "actual_lean_certificate": None,
        })
        self.document("caller_approval.json", metadata["approval"])
        self.document("live_binding.json", metadata["native_binding"])
        self.document("root_release.json", metadata)
        self.document("pre_controls.json", pre_controls)
        # Tombstone and child records must be durable before the adapter call.
        os.fsync(self.fd)
        os.fsync(self.parent_fd)

    def close(self):
        if self.fd is not None:
            os.close(self.fd)
            self.fd = None


def _root_metadata(caller_frame, root_release, release_sha256, root_controller):
    # No environment variable, CLI flag, default budget, generated identity,
    # or public installer can bypass the current source-only boundary.
    _need(SOURCE_ONLY is False, "source_only_build_no_activation")
    _need(root_release is not None and root_controller is not None
          and release_sha256 is not None, "missing_root_runtime_integration")
    metadata = _plain(root_release)
    _need(type(metadata) is dict and set(metadata) == ROOT_FIELDS, "root_release_fields")
    custody = metadata["custody"]
    for key in ("max_metadata_bytes", "max_total_output_bytes", "max_output_files"):
        _positive(custody[key], "concrete_custody_cap_missing")
    _need(_sha(_canonical(metadata, custody["max_metadata_bytes"])) ==
          _sha_field(release_sha256), "independent_root_release_pin")
    _need(metadata["schema"] == "p196-root-existing-runtime-caller-release-v1"
          and metadata["status"] == "ROOT_APPROVED_ONE_EXISTING_NATIVE_CALL"
          and metadata["activation_owner"] == "Root", "root_authority_required")
    _sha_field(metadata["independent_caller_review_sha256"])
    _sha_field(metadata["import_provenance_sha256"])
    runtime = metadata["runtime"]
    _need(type(runtime["pid"]) is int and runtime["pid"] == os.getpid()
          and type(runtime["owner_thread"]) is int
          and runtime["owner_thread"] == threading.get_ident()
          and runtime["python_implementation"] == platform.python_implementation() == "CPython"
          and runtime["python_version"] == sys.version
          and sys.version_info[:2] in ((3, 11), (3, 12))
          and runtime["executable"] == sys.executable, "exact_existing_runtime_identity")
    _need(type(runtime["process_birth_identity"]) is str and runtime["process_birth_identity"]
          and type(runtime["supervisor_runtime_identity"]) is str
          and runtime["supervisor_runtime_identity"], "stable_external_process_binding_missing")
    caller = metadata["caller_binding"]
    module = sys.modules.get(caller["module_name"])
    _need(type(module) is types.ModuleType and caller_frame.f_globals is vars(module)
          and caller_frame.f_code.co_filename == caller["source"]["path"]
          and caller_frame.f_code.co_qualname == caller["function_qualname"]
          and _sha(marshal.dumps(caller_frame.f_code, marshal.version)) ==
          _sha_field(caller["code_sha256"]), "genuine_existing_callsite_binding")
    limits = metadata["capture_limits"]
    _need(type(limits) is dict and set(limits) == set(HARD_CAPTURE_LIMITS), "capture_limit_fields")
    for name, cap in HARD_CAPTURE_LIMITS.items():
        _need(type(limits[name]) is int and 0 < limits[name] <= cap, "capture_limit_bound")
    _need(limits["max_capture_bytes"] >= 4096 and limits["max_pool_bytes"] >= 1024,
          "adapter_diagnostic_minimum")
    process = metadata["process_policy"]
    for name in PROCESS_CAP_NAMES:
        _positive(process[name], "concrete_process_cap_missing")
    _need(process["scope"] == "entire_existing_process_and_descendants"
          and type(process["max_processes"]) is int and process["max_processes"] == 1
          and type(process["max_threads"]) is int and process["max_threads"] == 1,
          "whole_existing_native_process_scope")
    _sha_field(metadata["ownership"]["existing_learner_provenance_sha256"])
    _need(all(metadata["ownership"][name] is True for name in (
        "no_existing_or_new_foreign_threads", "no_reentrant_callbacks_or_hook_mutation",
        "exclusive_learner_pool_solver_cnf_use", "no_new_learner_or_solver")),
        "exclusive_existing_ownership_not_approved")
    # Five initial metadata records, before/after controls, provisional outcome,
    # finish, completion, failure, and two raw outputs. Include failure headroom.
    _need(custody["max_output_files"] >= 13
          and custody["max_total_output_bytes"] >=
          limits["max_capture_bytes"] + limits["max_pool_bytes"] +
          11 * custody["max_metadata_bytes"], "custody_failure_headroom_missing")
    return metadata


def capture_existing_once(learner, encoder_module, adapter_module, method, request):
    """Prepared future path; the present SOURCE_ONLY build always refuses."""
    _need(SOURCE_ONLY is False, "source_only_build_no_activation")
    # Capture the independently installed slots once. Every later comparison
    # uses this immutable digest and the detached retained metadata tree.
    root_release = _ROOT_BOUND_RELEASE
    release_sha256 = _ROOT_BOUND_RELEASE_SHA256
    root_controller = _ROOT_BOUND_CONTROLLER
    metadata = _root_metadata(sys._getframe(1), root_release, release_sha256, root_controller)
    metadata_cap = metadata["custody"]["max_metadata_bytes"]
    controls = _bind_controller(root_controller, _plain(metadata["controller_binding"]))
    _retained_authority(metadata, release_sha256, metadata_cap)
    # The supervisor is independently preinstalled. Its hold operation consumes
    # a single-use claim and confirms controls active before gate entry. Failed
    # or ambiguous holds stay closed in that supervisor; this gate cannot retry.
    pre = _control_receipt(controls["hold_existing_runtime"](_plain(metadata)),
                           metadata, release_sha256, "HELD")
    _retained_authority(metadata, release_sha256, metadata_cap)
    lease_id = pre["lease_id"]
    parent_fd = None
    custody = None
    native_exception = None
    adapter_call_attempted = False
    finish_attempted = False
    cleanup_exception = None
    try:
        _read_pinned_source(metadata["caller_source"])
        _need(metadata["caller_source"]["path"] == __file__, "installed_caller_source_binding")
        _read_pinned_source(metadata["caller_binding"]["source"])
        sources = metadata["installed_sources"]
        encoder_source = _read_pinned_source(sources["encoder"], ENCODER_PIN)
        _read_pinned_source(sources["adapter"], ADAPTER_PIN)
        # The C149 provenance snapshot must never substitute for this raw file.
        _read_pinned_source(sources["adapter_review"], ADAPTER_REVIEW_PIN)
        adapter_functions = _module_binding(
            adapter_module, sources["adapter"]["path"], metadata["adapter_code_sha256"])
        capture_function = adapter_functions["capture_native_call"]
        approval, binding, limits = metadata["approval"], metadata["native_binding"], metadata["capture_limits"]
        _need(binding["source_origin"] == sources["encoder"]["path"]
              and binding["python_version"] == metadata["runtime"]["python_version"]
              and binding["python_implementation"] == "CPython"
              and binding["import_authenticity_is_external"] is True,
              "reviewed_native_import_binding")
        _need(_sha(_canonical(approval, 16384)) == _sha_field(metadata["approval_sha256"]),
              "exact_external_adapter_approval")
        _need(approval["schema"] == "p196-reviewed-existing-native-capture-caller-v1"
              and approval["status"] == "APPROVED_FOR_ONE_EXISTING_NATIVE_CALL"
              and approval["method"] == method, "reviewed_one_call_scope")
        _need(_sha(_canonical(binding, 32768)) == approval["live_source_binding_sha256"]
              and _sha(_canonical(limits, 8192)) == approval["capture_limits_sha256"]
              == binding["capture_limits_sha256"]
              and approval["review_sha256"] == binding["review_sha256"]
              == metadata["independent_caller_review_sha256"], "same_independent_review_binding")
        _need(all(approval[name] is True for name in (
            "exclusive_existing_learner_pool_cnf_use", "no_existing_or_new_foreign_threads",
            "no_reentrant_callbacks_or_hook_mutation", "authentic_imports_and_profile_events")),
            "adapter_approval_exclusive_obligations")
        _need(_sha(_canonical({"method": method, "request": _request_node(method, request, limits)},
                             32768)) == approval["request_sha256"], "exact_genuine_request")
        functions, refs = _native_references(learner, encoder_module, binding, approval)
        _need(set(sys._current_frames()) == {metadata["runtime"]["owner_thread"]}
              and all(hook is None for hook in
                      (sys.getprofile(), sys.gettrace(), threading.getprofile(), threading.gettrace())),
              "visible_python_owner_or_hook_conflict")
        parent_fd = _open_custody(metadata["custody"])
        custody = _Custody(parent_fd, approval["invocation_id"], metadata["custody"])
        custody.seal_reservation(metadata, pre, release_sha256)
        immediately_before = _control_receipt(
            controls["checkpoint"](lease_id, "BEFORE_CALL"), metadata,
            release_sha256, "BEFORE_CALL", lease_id)
        _retained_authority(metadata, release_sha256, metadata_cap)
        custody.document("before_call_controls.json", immediately_before)
        _need(immediately_before["hard_deadline_monotonic_ns"] == pre["hard_deadline_monotonic_ns"]
              and immediately_before["hard_window_started_monotonic_ns"] ==
              pre["hard_window_started_monotonic_ns"], "deadline_extension_forbidden")
        started = time.monotonic_ns()
        _need(started < pre["hard_deadline_monotonic_ns"], "deadline_before_adapter_call")
        adapter_call_attempted = True
        result = capture_function(learner, encoder_module, method, request,
                                  encoder_source=encoder_source, reviewed_binding=binding,
                                  limits=limits, approval=approval,
                                  approval_sha256=metadata["approval_sha256"])
        # No retry surrounds the sole adapter call. Original methods, objects,
        # caches, pool, solver, and CNF are not replaced or rolled back here.
        if type(result) is dict:
            native_exception = result.get("native_exception")
        _need(type(result) is dict and set(result) == RESULT_FIELDS, "adapter_return_fields")
        _need(native_exception is None or isinstance(native_exception, BaseException),
              "original_exception_object_required")
        capture_pin = custody.put("capture.json", result["capture_bytes"], limits["max_capture_bytes"])
        pool_pin = custody.put("pool.json", result["pool_bytes"], limits["max_pool_bytes"])
        _need(capture_pin["sha256"] == result["capture_sha256"]
              and pool_pin["sha256"] == result["pool_sha256"], "exact_returned_output_hashes")
        after_functions, after_refs = _native_references(learner, encoder_module, binding, approval)
        _need(all(after_functions[name] is value for name, value in functions.items())
              and all(after_refs[name] is value for name, value in refs.items()),
              "original_function_and_object_custody_changed")
        after_adapter = _module_binding(
            adapter_module, sources["adapter"]["path"], metadata["adapter_code_sha256"])
        _need(all(after_adapter[name] is value for name, value in adapter_functions.items()),
              "adapter_function_replaced")
        post = _control_receipt(controls["checkpoint"](lease_id, "AFTER_CALL"),
                                metadata, release_sha256, "AFTER_CALL", lease_id)
        _retained_authority(metadata, release_sha256, metadata_cap)
        _need(post["hard_deadline_monotonic_ns"] == pre["hard_deadline_monotonic_ns"]
              and post["hard_window_started_monotonic_ns"] == pre["hard_window_started_monotonic_ns"]
              and time.monotonic_ns() - started <= metadata["process_policy"]["wall_time_ns"],
              "process_time_bound_or_deadline_changed")
        custody.document("post_controls.json", post)
        _need(type(result["eligible_for_lean_check"]) is bool, "exact_eligibility_boolean")
        eligible = result["eligible_for_lean_check"] and native_exception is None
        outcome = {
            "schema": "p196-existing-runtime-caller-outcome-v1",
            "status": "PROVISIONAL_RETAINED_UNCHECKED" if eligible else "PROVISIONAL_RETAINED_INELIGIBLE",
            "invocation_id": approval["invocation_id"], "adapter_calls": 1,
            "capture": capture_pin, "pool": pool_pin,
            "adapter_claimed_eligible_for_later_check": eligible,
            "caller_custody_complete": False,
            "native_exception_present": native_exception is not None,
            "actual_checker_result": None, "actual_lean_certificate": None,
            "whole_encoder_equivalence": False, "P196": "UNRESOLVED",
        }
        outcome_pin = custody.document("outcome.json", outcome)
        # Close supervisor custody without restoring a permit or granting reuse.
        # A failed finish is ambiguous and is never called again automatically.
        finish_attempted = True
        finish = _control_receipt(controls["finish_without_reuse"](lease_id, _plain(outcome)),
                                  metadata, release_sha256, "FINISHED", lease_id)
        _retained_authority(metadata, release_sha256, metadata_cap)
        _need(finish["hard_deadline_monotonic_ns"] == pre["hard_deadline_monotonic_ns"]
              and finish["hard_window_started_monotonic_ns"] == pre["hard_window_started_monotonic_ns"],
              "final_deadline_extension_forbidden")
        finish_pin = custody.document("finish_receipt.json", finish)
        completion = {
            "schema": "p196-existing-runtime-caller-local-custody-candidate-v1",
            "status": "LOCAL_BYTES_RETAINED_PARENT_RECONCILIATION_REQUIRED",
            "invocation_id": approval["invocation_id"],
            "outcome": outcome_pin, "finish_receipt": finish_pin,
            "capture": capture_pin, "pool": pool_pin,
            "candidate_adapter_eligibility": eligible,
            "eligible_for_later_lean_check": False,
            "caller_return_observed_by_parent": None,
            "parent_terminal_outcome": None,
            "parent_reconciliation_required": True,
            "actual_checker_result": None, "actual_lean_certificate": None,
            "whole_encoder_equivalence": False, "P196": "UNRESOLVED",
        }
        custody.document("completion.json", completion)
    except BaseException as gate_error:
        if custody is not None:
            try:
                custody.document("failure.json", {
                    "schema": "p196-existing-runtime-caller-failure-v1",
                    "status": "CLOSED_INELIGIBLE_NO_RETRY",
                    "adapter_call_attempted": adapter_call_attempted,
                    "native_call_occurrence": "UNKNOWN" if adapter_call_attempted else "NOT_STARTED",
                    "error_type": type(gate_error).__name__,
                    "capture_must_not_be_reconstructed": True,
                    "actual_checker_result": None, "actual_lean_certificate": None,
                })
            except BaseException:
                # Parent-supervisor custody must retain the consumed claim as
                # UNKNOWN; a diagnostic write failure cannot become success.
                pass
        if not finish_attempted:
            finish_attempted = True
            try:
                controls["finish_without_reuse"](lease_id, {
                    "status": "CLOSED_UNKNOWN_OR_FAILED_NO_RETRY",
                    "adapter_call_attempted": adapter_call_attempted,
                })
            except BaseException:
                pass
        if native_exception is not None and isinstance(native_exception, BaseException):
            raise native_exception from gate_error
        raise
    finally:
        if custody is not None:
            try:
                custody.close()
            except BaseException as close_error:
                cleanup_exception = close_error
        if parent_fd is not None:
            try:
                os.close(parent_fd)
            except BaseException as close_error:
                if cleanup_exception is None:
                    cleanup_exception = close_error
    if native_exception is not None:
        if cleanup_exception is not None:
            raise native_exception from cleanup_exception
        raise native_exception
    if cleanup_exception is not None:
        raise cleanup_exception
    return {"native_return": result["native_return"], "custody": completion,
            "eligible_for_later_lean_check": False, "parent_reconciliation_required": True,
            "actual_checker_result": None, "actual_lean_certificate": None}
