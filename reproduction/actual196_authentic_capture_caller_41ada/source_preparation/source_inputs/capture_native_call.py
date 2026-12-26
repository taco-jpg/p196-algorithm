"""Observe one already-existing genuine Learner.prefix or Learner.acceptance call.

This module does not import the encoder, construct a learner, invoke a solver
API, write files, normalize a capture, or run Lean. A future approved caller
must supply its existing learner/module and an independently pinned runtime
binding and exclusive-ownership approval. Source bytes alone do not establish
that a Python import, interpreter, allocator, or solver is authentic.

Instrumentation uses CPython profile returns and completed built-in list.append
events. Native function bodies, the learner, IDPool, CNF list, and caches are
never replaced. The original call can mutate its existing solver through its
original Learner.clause body. No rollback or automatic retry is attempted.
"""
import builtins
import collections
import hashlib
import itertools
import json
import marshal
import platform
import re
import sys
import threading
import types

ENCODER_BYTES = 11588
ENCODER_SHA256 = "63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df"
ENCODER_GIT_BLOB = "ac2819b6f6b8b66bfb1914e0a38f9c33a9947a76"
CHECKER_SOURCE_SHA256 = "2ac1897d7200a2a21c3df329ac954d16124247b04854e12131962beef511adfb"
INTERFACE_SHA256 = "baa03f45cc632d47a58d0e97c05c2b24545e4dd5fa8a307bf34618502b38077f"
LEARNER_METHODS = (
    "__init__", "v", "d", "s", "e", "clause", "onehot", "and_var", "or_var",
    "add_nonempty", "prefix", "acceptance", "add_positive", "add_negative",
    "add_edge", "automaton", "dataset", "save", "warmup", "even_warmup",
    "load_dataset", "run",
)
OBSERVED_METHODS = {"prefix", "acceptance", "v", "d", "s", "e", "clause", "onehot"}
ALLOWED_CHILDREN = {
    "prefix": {"prefix", "s", "d", "onehot", "clause"},
    "acceptance": {"canon", "prefix", "v", "s", "e", "clause"},
    "s": {"v"}, "d": {"v"}, "e": {"v"}, "onehot": {"clause"},
    "v": {"IDPool.id"}, "clause": set(), "canon": set(), "IDPool.id": set(),
}
SUCCESS_CHECKS = {
    "live_source_binding_matches_supplied_review", "container_identity_preserved",
    "single_owner_thread", "original_cnf_prefix_unchanged",
    "actual_cnf_suffix_matches_all_emits", "entry_pool_rows_preserved",
    "getter_returns_match_final_snapshot", "all_calls_completed",
    "all_completed_gets_recorded", "all_completed_appends_recorded",
    "hooks_restored", "no_capture_errors",
}
LIVE_BINDING_FIELDS = {
    "review_sha256", "source_origin", "python_implementation", "python_version",
    "method_code_sha256", "canon_code_sha256", "capture_limits_sha256",
    "import_authenticity_is_external",
}
APPROVAL_FIELDS = {
    "schema", "status", "review_sha256", "live_source_binding_sha256",
    "capture_limits_sha256", "exclusive_existing_learner_pool_cnf_use",
    "no_existing_or_new_foreign_threads", "no_reentrant_callbacks_or_hook_mutation",
    "authentic_imports_and_profile_events", "invocation_id", "method",
    "request_sha256", "object_identities",
}
HARD_LIMITS = {
    "max_capture_bytes": 67108864, "max_pool_bytes": 67108864,
    "max_raw_depth": 24, "max_integer_digits": 128, "max_string_bytes": 4096,
    "max_tuple_items": 65536, "max_pool_rows": 1048576,
    "max_word_letters": 256, "max_cnf_clauses": 1048576,
    "max_clause_literals": 65536, "max_events": 1048576,
    "max_cached_words": 1048576, "max_cached_prefixes": 1048576,
    "max_states": 512, "max_calls": 4194304, "max_call_depth": 1024,
    "max_capture_errors": 32,
}
_CAPTURE_LOCK = threading.Lock()
_CONSUMED_INVOCATIONS = set()


class CaptureConfigurationError(ValueError):
    """The pre-call boundary is invalid; the learner has not been invoked."""


class CaptureTransportError(RuntimeError):
    """No eligible receipt can be returned within the approved transport cap."""


def need(condition, code):
    if not condition:
        raise CaptureConfigurationError(code)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def sha(value):
    need(type(value) is str and re.fullmatch("[0-9a-f]{64}", value) is not None,
         "exact_sha256_required")
    return value


def integer(value, limits, *, natural=False, positive=False):
    need(type(value) is int, "exact_integer_required")
    need(not natural or value >= 0, "natural_required")
    need(not positive or value > 0, "positive_identifier_required")
    need(len(str(abs(value))) <= limits["max_integer_digits"], "integer_digit_limit")
    return value


def decimal_json(value, depth=0):
    need(depth <= 64, "json_depth_limit")
    if value is None or type(value) in (str, bool):
        return value
    if type(value) is int:
        return str(value)
    if type(value) in (list, tuple):
        return [decimal_json(x, depth + 1) for x in value]
    need(type(value) is dict and all(type(k) is str for k in value), "json_value_type")
    return {k: decimal_json(v, depth + 1) for k, v in value.items()}


def canonical_bytes(value, maximum):
    chunks, count = [], 0
    encoder = json.JSONEncoder(ensure_ascii=True, allow_nan=False,
                               sort_keys=True, separators=(",", ":"))
    for text in encoder.iterencode(decimal_json(value)):
        part = text.encode("ascii")
        count += len(part)
        if count + 1 > maximum:
            raise CaptureTransportError("canonical_json_byte_limit")
        chunks.append(part)
    return b"".join(chunks) + b"\n"


def raw_node(value, limits, depth=0):
    need(depth <= limits["max_raw_depth"], "raw_key_depth_limit")
    if value is None:
        return {"kind": "none"}
    if type(value) is int:
        integer(value, limits)
        return {"kind": "integer", "decimal": str(value)}
    if type(value) is str:
        need(len(value.encode("utf-8", "strict")) <= limits["max_string_bytes"],
             "raw_key_string_limit")
        return {"kind": "string", "value": value}
    need(type(value) is tuple and len(value) <= limits["max_tuple_items"],
         "raw_key_tuple_required")
    return {"kind": "tuple",
            "items": [raw_node(x, limits, depth + 1) for x in value]}


def letters(value, limits):
    need(type(value) is tuple and len(value) <= limits["max_word_letters"],
         "immutable_word_required")
    for p in value:
        integer(p, limits, natural=True)
        need(p < 19, "letter_outside_fin19")
    return value


def word(value, limits):
    need(type(value) is tuple and len(value) == 2, "canonical_word_pair_required")
    letters(value[0], limits)
    if value[1] is not None:
        integer(value[1], limits, natural=True)
        need(value[1] < 10, "ordinary_center_outside_decimal")
    return value


def modeled_key(value, states, limits):
    need(type(value) is tuple and value and type(value[0]) is str,
         "modeled_key_tuple_required")
    tag = value[0]
    if tag == "d":
        need(len(value) == 4, "d_key_arity")
        q, p, r = value[1:]
        for x in (q, p, r):
            integer(x, limits, natural=True)
        need(q < states and p < 19 and r < states, "d_key_bounds")
        return {"tag": tag, "source": q, "letter": p, "target": r}
    if tag == "s":
        need(len(value) == 3, "s_key_arity")
        w, q = value[1:]
        letters(w, limits); integer(q, limits, natural=True)
        need(q < states, "s_key_bounds")
        return {"tag": tag, "letters": list(w), "state": q}
    if tag == "e":
        need(len(value) == 3, "e_key_arity")
        q, slot = value[1:]
        integer(q, limits, natural=True); integer(slot, limits, natural=True)
        need(q < states and slot < 11, "e_key_bounds")
        return {"tag": tag, "state": q, "slot": slot}
    need(tag == "accept" and len(value) == 2, "unsupported_getter_key")
    w, center = word(value[1], limits)
    return {"tag": tag, "letters": list(w), "ordinary_center": center}


def clause_values(value, limits):
    need(type(value) is list and len(value) <= limits["max_clause_literals"],
         "exact_clause_list_required")
    result = tuple(integer(x, limits) for x in value)
    need(all(x != 0 for x in result), "zero_cnf_literal")
    return result


def cnf_snapshot(cnf, limits):
    need(type(cnf) is list and len(cnf) <= limits["max_cnf_clauses"], "cnf_limit")
    result, count = [], 0
    for clause in cnf:
        row = clause_values(clause, limits)
        count += len(canonical_bytes(row, limits["max_capture_bytes"]))
        need(count <= limits["max_capture_bytes"], "cnf_snapshot_byte_limit")
        result.append(row)
    return tuple(result), tuple(cnf)


def cache_snapshot(prefixes, words, limits):
    need(type(prefixes) is set and len(prefixes) <= limits["max_cached_prefixes"],
         "prefix_cache_shape")
    need(type(words) is dict and len(words) <= limits["max_cached_words"],
         "word_cache_shape")
    p = tuple(letters(x, limits) for x in prefixes)
    w = tuple((word(k, limits), integer(v, limits, positive=True))
              for k, v in dict.items(words))
    return p, w


def pool_snapshot(pool, limits):
    forward, reverse = pool.obj2id, pool.id2obj
    need(type(forward) in (dict, collections.defaultdict) and type(reverse) is dict,
         "supported_existing_idpool_maps_required")
    need(len(forward) <= limits["max_pool_rows"] and len(reverse) == len(forward),
         "idpool_map_cardinality")
    rows, mapping, used, count = [], {}, set(), 0
    for k, v in dict.items(forward):
        need(type(k) is tuple, "idpool_tuple_key_required")
        node = raw_node(k, limits)
        integer(v, limits, positive=True)
        need(k not in mapping and v not in used, "idpool_key_or_id_duplicate")
        need(dict.get(reverse, v) == k, "idpool_reverse_map_disagreement")
        row = {"raw_key": node, "value": v}
        count += len(canonical_bytes(row, limits["max_pool_bytes"]))
        need(count <= limits["max_pool_bytes"], "pool_snapshot_byte_limit")
        rows.append(row); mapping[k] = v; used.add(v)
    top = integer(pool.top, limits, natural=True)
    need(all(v <= top for v in used), "idpool_top_below_identifier")
    return rows, mapping, top


def code_digest(function):
    need(type(function) is types.FunctionType, "original_python_function_required")
    return digest(marshal.dumps(function.__code__, marshal.version))


def auxiliary_codes(code):
    result = set()
    for item in code.co_consts:
        if type(item) is types.CodeType:
            result.add(item)
            result.update(auxiliary_codes(item))
    return result


def checked_limits(value):
    need(type(value) is dict and set(value) == set(HARD_LIMITS), "capture_limit_fields")
    result = dict(value)
    for name, cap in HARD_LIMITS.items():
        need(type(result[name]) is int and 0 < result[name] <= cap, "capture_limit_bound")
    need(result["max_capture_bytes"] >= 4096 and result["max_pool_bytes"] >= 1024,
         "diagnostic_transport_minimum")
    return result


def authenticate(learner, module, encoder_source, binding, limits,
                 approval, approval_sha256, method, request):
    need(type(encoder_source) is bytes and len(encoder_source) == ENCODER_BYTES and
         digest(encoder_source) == ENCODER_SHA256 and
         hashlib.sha1(b"blob " + str(len(encoder_source)).encode("ascii") + b"\0" +
                      encoder_source).hexdigest() == ENCODER_GIT_BLOB,
         "complete_encoder_source_pin")
    need(type(binding) is dict and set(binding) == LIVE_BINDING_FIELDS,
         "live_binding_fields")
    need(type(approval) is dict and set(approval) == APPROVAL_FIELDS,
         "external_approval_fields")
    need(digest(canonical_bytes(approval, 16384)) == sha(approval_sha256),
         "independent_approval_pin")
    need(approval["schema"] == "p196-reviewed-existing-native-capture-caller-v1" and
         approval["status"] == "APPROVED_FOR_ONE_EXISTING_NATIVE_CALL",
         "approved_caller_boundary")
    for field in ("exclusive_existing_learner_pool_cnf_use",
                  "no_existing_or_new_foreign_threads",
                  "no_reentrant_callbacks_or_hook_mutation",
                  "authentic_imports_and_profile_events"):
        need(approval[field] is True, "external_exclusive_runtime_obligation")
    need(sha(binding["review_sha256"]) == sha(approval["review_sha256"]),
         "external_review_identity")
    sha(approval["invocation_id"])
    need(approval["method"] == method and
         sha(approval["request_sha256"]) == digest(canonical_bytes(
             {"method": method, "request": raw_node(request, limits)}, 32768)),
         "exact_approved_request_binding")
    object_ids = {name: str(id(value)) for name, value in (
        ("learner", learner), ("pool", learner.ids), ("solver", learner.solver),
        ("cnf", learner.cnf), ("prefixes", learner.prefixes), ("words", learner.words),
        ("obj2id", learner.ids.obj2id), ("id2obj", learner.ids.id2obj))}
    need(type(approval["object_identities"]) is dict and
         approval["object_identities"] == object_ids, "approved_existing_object_identities")
    need(digest(canonical_bytes(binding, 32768)) ==
         sha(approval["live_source_binding_sha256"]), "reviewed_live_binding_pin")
    limits_sha = digest(canonical_bytes(limits, 8192))
    need(limits_sha == sha(binding["capture_limits_sha256"]) ==
         sha(approval["capture_limits_sha256"]), "reviewed_capture_limits_pin")
    need(binding["import_authenticity_is_external"] is True,
         "external_import_obligation_must_be_explicit")
    need(platform.python_implementation() == binding["python_implementation"] == "CPython" and
         sys.version == binding["python_version"] and sys.version_info[:2] in ((3, 11), (3, 12)),
         "reviewed_cpython_build_required")
    need(type(module) is types.ModuleType and
         sys.modules.get(module.__name__) is module, "existing_encoder_module_identity")
    cls = module.Learner
    need(type(cls) is type and type(learner) is cls and cls.__bases__ == (object,),
         "exact_existing_learner_class")
    need(cls.__module__ == module.__name__, "learner_module_binding")
    origin = binding["source_origin"]
    need(type(origin) is str and origin and module.__file__ == origin,
         "reviewed_source_origin")
    functions = {name: value for name, value in vars(cls).items()
                 if type(value) is types.FunctionType}
    need(set(functions) == set(LEARNER_METHODS), "whole_learner_method_inventory")
    expected_names = {"Learner." + name for name in LEARNER_METHODS} | {"IDPool.id", "Solver.add_clause"}
    hashes = binding["method_code_sha256"]
    need(type(hashes) is dict and set(hashes) == expected_names,
         "reviewed_method_hash_inventory")
    for name, fn in functions.items():
        need(fn.__globals__ is vars(module) and fn.__code__.co_filename == origin and
             fn.__closure__ is None and fn.__builtins__ is vars(builtins),
             "native_method_global_code_binding")
        need(code_digest(fn) == sha(hashes["Learner." + name]),
             "native_method_code_digest")
        need(name not in vars(learner), "instance_method_override_forbidden")
        bound = getattr(learner, name)
        need(type(bound) is types.MethodType and
             bound.__self__ is learner and bound.__func__ is fn, "native_method_binding")
        if name in OBSERVED_METHODS:
            need(fn.__defaults__ is None and fn.__kwdefaults__ is None,
                 "native_method_default_override")
    canon = module.canon
    need(type(canon) is types.FunctionType and canon.__globals__ is vars(module) and
         canon.__code__.co_filename == origin and canon.__closure__ is None and
         canon.__defaults__ is None and canon.__kwdefaults__ is None and
         code_digest(canon) == sha(binding["canon_code_sha256"]), "native_canon_binding")
    need(all(name not in vars(module) for name in ("tuple", "range")),
         "native_builtin_shadowing")
    need(module.itertools is itertools and sys.modules.get("itertools") is itertools,
         "existing_itertools_binding")
    pool = learner.ids
    need(type(pool) is module.IDPool and "id" not in vars(pool),
         "exact_existing_idpool")
    pool_id = vars(type(pool)).get("id")
    need(type(pool_id) is types.FunctionType and
         pool.id.__self__ is pool and pool.id.__func__ is pool_id and
         pool_id.__code__.co_varnames[:2] == ("self", "obj") and
         code_digest(pool_id) == sha(hashes["IDPool.id"]), "reviewed_original_idpool_id")
    solver = learner.solver
    solver_add = vars(module.Solver).get("add_clause")
    need(type(solver) is module.Solver and "add_clause" not in vars(solver) and
         type(solver_add) is types.FunctionType and
         solver.add_clause.__self__ is solver and solver.add_clause.__func__ is solver_add and
         code_digest(solver_add) == sha(hashes["Solver.add_clause"]),
         "reviewed_existing_solver_add_clause_binding")
    states = integer(learner.k, limits, natural=True)
    need(states <= limits["max_states"], "state_limit")
    need(type(learner.cnf) is list and type(learner.prefixes) is set and
         type(learner.words) is dict, "original_container_types")
    return functions, canon, pool_id, states


class _Observer:
    def __init__(self, learner, module, functions, canon, pool_id, states,
                 method, request, limits):
        self.learner, self.module = learner, module
        self.functions, self.canon, self.pool_id = functions, canon, pool_id
        self.states, self.method, self.request, self.limits = states, method, request, limits
        self.owner = threading.get_ident()
        self.refs = {name: getattr(learner, name)
                     for name in ("ids", "solver", "cnf", "prefixes", "words")}
        self.pool = self.refs["ids"]
        self.forward, self.reverse = self.pool.obj2id, self.pool.id2obj
        self.factory = (self.forward.default_factory
                        if type(self.forward) is collections.defaultdict else None)
        self.code_names = {fn.__code__: name for name, fn in functions.items()}
        need(len(self.code_names) == len(functions), "distinct_native_function_codes")
        self.code_names[canon.__code__] = "canon"
        self.code_names[pool_id.__code__] = "IDPool.id"
        self.auxiliary = set()
        for fn in tuple(functions.values()) + (canon, pool_id):
            self.auxiliary.update(auxiliary_codes(fn.__code__))
        self.active, self.calls, self.events, self.getters, self.emits = {}, [], [], [], []
        self.emit_objects, self.errors = [], []
        self.started = self.completed = self.root_calls = 0
        self.get_returns = self.pool_returns = 0
        self.append_calls = self.append_returns = self.clause_returns = 0
        self.exception_events = self.observed_bytes = 0
        self.owner_ok = self.identities_ok = True
        self.profile_hook, self.trace_hook = self.profile, self.trace

    def fail(self, code):
        if code not in self.errors:
            if len(self.errors) < self.limits["max_capture_errors"]:
                self.errors.append(code)
            elif self.errors:
                self.errors[-1] = "capture_error_list_limit"
        return False

    def identity_ok(self):
        same = all(getattr(self.learner, name) is obj for name, obj in self.refs.items())
        same = same and self.pool.obj2id is self.forward and self.pool.id2obj is self.reverse
        same = same and type(self.learner.k) is int and self.learner.k == self.states
        if type(self.forward) is collections.defaultdict:
            same = same and self.forward.default_factory is self.factory
        if not same:
            self.identities_ok = False
            self.fail("native_container_identity_changed")
        return same

    def owner_check(self):
        if threading.get_ident() != self.owner:
            self.owner_ok = False
            self.fail("foreign_thread_observed")
            # New threading.Thread hooks entered this foreign thread. Detach the
            # temporary observer there; existing thread hooks were required None.
            sys.setprofile(None)
            sys.settrace(None)
            return False
        if set(sys._current_frames()) != {self.owner}:
            self.owner_ok = False
            self.fail("another_python_thread_observed")
        return True

    def classify(self, frame):
        name = self.code_names.get(frame.f_code)
        if name == "IDPool.id":
            return name if frame.f_locals.get("self") is self.pool else None
        if name == "canon":
            return name if frame.f_globals is vars(self.module) else None
        if name is not None:
            return name if frame.f_locals.get("self") is self.learner else None
        if frame.f_code not in self.auxiliary and frame.f_locals.get("self") is self.learner:
            self.fail("unbound_learner_code_observed")
        return None

    def parent_frame(self, frame):
        cursor = frame.f_back
        for _ in range(self.limits["max_call_depth"]):
            if cursor is None:
                return None
            if cursor in self.active:
                return self.active[cursor]
            cursor = cursor.f_back
        self.fail("parent_frame_scan_limit")
        return None

    def reserve(self, value):
        size = len(canonical_bytes(value, self.limits["max_capture_bytes"]))
        self.observed_bytes += size
        if self.observed_bytes > self.limits["max_capture_bytes"]:
            return self.fail("observation_byte_limit")
        return True

    def event(self, value):
        if len(self.events) >= self.limits["max_events"]:
            self.fail("event_limit")
            return None
        if not self.reserve(value):
            return None
        index = len(self.events)
        self.events.append(value)
        return index

    def enter(self, frame, name):
        self.started += 1
        if self.started > self.limits["max_calls"] or len(self.active) >= self.limits["max_call_depth"]:
            self.fail("native_call_record_limit")
            return
        parent = self.parent_frame(frame)
        if parent is None:
            self.root_calls += 1
            if name != self.method or self.root_calls != 1 or frame.f_locals.get("w") is not self.request:
                self.fail("unexpected_root_native_call")
        elif name not in ALLOWED_CHILDREN.get(parent["name"], set()):
            self.fail("unexpected_native_call_nesting")
        if name not in OBSERVED_METHODS | {"canon", "IDPool.id"}:
            self.fail("out_of_scope_native_method")
        row = {"id": self.started, "parent": None if parent is None else parent["row"]["id"],
               "method": name, "entry_event_count": len(self.events),
               "return_event_count": None, "completed": False}
        state = {"name": name, "row": row, "parent": parent, "pool_calls": 0,
                 "pool_return": None, "append_started": 0, "append_done": 0,
                 "pending_append": None, "key": None}
        if name in ("prefix", "acceptance"):
            row["request"] = raw_node(frame.f_locals["w"], self.limits)
        if name == "v":
            key = frame.f_locals["key"]
            modeled_key(key, self.states, self.limits)
            state["key"] = key
        elif name == "IDPool.id":
            if parent is None or parent["name"] != "v" or frame.f_locals["obj"] is not parent["key"]:
                self.fail("allocator_call_outside_original_v")
            else:
                parent["pool_calls"] += 1
        if not self.reserve(row):
            return
        self.calls.append(row)
        self.active[frame] = state

    def leave(self, frame, name, value):
        self.completed += 1
        state = self.active.pop(frame, None)
        if state is None:
            self.fail("unrecorded_native_return")
            return
        row = state["row"]
        row["completed"] = True
        if name == "IDPool.id":
            self.pool_returns += 1
            integer(value, self.limits, positive=True)
            if state["parent"] is not None:
                state["parent"]["pool_return"] = value
        elif name == "v":
            self.get_returns += 1
            integer(value, self.limits, positive=True)
            key = state["key"]
            if state["pool_calls"] != 1 or state["pool_return"] != value:
                self.fail("v_allocator_completion_mismatch")
            if dict.get(self.forward, key) != value:
                self.fail("v_return_current_pool_mismatch")
            model = modeled_key(key, self.states, self.limits)
            index = self.event({"kind": "get", "key": model, "value": value})
            if index is not None:
                self.getters.append((key, value, index))
                row["get_event"] = index
        elif name == "clause":
            self.clause_returns += 1
            if value is not None or state["append_started"] != 1 or state["append_done"] != 1:
                self.fail("clause_without_one_completed_append")
        elif name in ("prefix", "onehot"):
            if value is not None:
                self.fail("unexpected_native_none_return")
        elif name in ("s", "d", "e", "acceptance"):
            integer(value, self.limits, positive=True)
        elif name == "canon":
            word(value, self.limits)
        row["return_event_count"] = len(self.events)

    def append_event(self, frame, event, function):
        if type(function) is not types.BuiltinMethodType or getattr(function, "__self__", None) is not self.refs["cnf"]:
            return
        if getattr(function, "__name__", None) != "append":
            self.fail("unexpected_cnf_list_operation")
            return
        state = self.active.get(frame)
        if state is None or state["name"] != "clause" or frame.f_code is not self.functions["clause"].__code__:
            self.fail("cnf_append_outside_original_clause")
            return
        cnf = self.refs["cnf"]
        if event == "c_call":
            self.append_calls += 1
            state["append_started"] += 1
            if state["pending_append"] is not None:
                self.fail("overlapping_cnf_append")
            c = frame.f_locals["c"]
            values = clause_values(c, self.limits)
            state["pending_append"] = (len(cnf), c, values)
        elif event == "c_return":
            self.append_returns += 1
            pending = state["pending_append"]
            state["pending_append"] = None
            if pending is None:
                self.fail("append_return_without_start")
                return
            before, original_clause, values = pending
            if len(cnf) != before + 1 or cnf[before] is not original_clause:
                self.fail("completed_append_identity_or_position")
                return
            if clause_values(cnf[before], self.limits) != values:
                self.fail("completed_append_value_changed")
                return
            state["append_done"] += 1
            index = self.event({"kind": "emit", "clause": list(values)})
            if index is not None:
                self.emits.append((values, index))
                self.emit_objects.append(original_clause)
                state["row"]["emit_event"] = index
        elif event == "c_exception":
            state["pending_append"] = None
            self.fail("native_append_exception")

    def profile(self, frame, event, value):
        try:
            if not self.owner_check():
                return
            name = self.classify(frame)
            if name is not None:
                self.identity_ok()
                if event == "call":
                    self.enter(frame, name)
                elif event == "return":
                    self.leave(frame, name, value)
            if event in ("c_call", "c_return", "c_exception"):
                self.append_event(frame, event, value)
        except BaseException:
            # Never manufacture a native return or raise into the native call.
            # Any observer failure makes the receipt ineligible.
            self.fail("profile_observer_exception")

    def trace(self, frame, event, value):
        try:
            if not self.owner_check():
                return None
            name = self.classify(frame)
            if name is None or name == "IDPool.id":
                # Library-internal handled exceptions are not native-call failures.
                # A failed id return or an exception escaping into Learner.v is
                # independently rejected by the return/exception observations.
                return None
            frame.f_trace_lines = False
            frame.f_trace_opcodes = False
            if event == "exception":
                self.exception_events += 1
                self.fail("native_frame_exception")
            return self.trace_hook
        except BaseException:
            self.fail("trace_observer_exception")
            return None


def _entry_record(prefixes, words):
    return {"prefixes": [list(w) for w in prefixes],
            "words": [{"letters": list(w[0]), "ordinary_center": w[1], "value": v}
                      for w, v in words]}


def _ineligible_minimum(observer, started, completed, exception_kind, reason):
    return {
        "schema": "p196-native-learner-lookup-capture-v1",
        "status": "CAPTURE_INELIGIBLE_BOUNDED_DIAGNOSTIC",
        "eligible_for_lean_check": False,
        "capture_errors": list(observer.errors) + [reason],
        "checks": {name: False for name in sorted(SUCCESS_CHECKS)},
        "native_call_started": started, "native_call_completed": completed,
        "exception_kind": exception_kind,
        "observed_call_starts": observer.started,
        "observed_call_returns": observer.completed,
        "observed_get_returns": observer.get_returns,
        "observed_append_returns": observer.append_returns,
        "omitted_due_to_transport_limit": True,
        "actual_checker_result": None, "actual_lean_certificate": None,
        "whole_encoder_equivalence": None, "native_enablement": None,
    }


def capture_native_call(learner, encoder_module, method, request, *,
                        encoder_source, reviewed_binding, limits,
                        approval, approval_sha256):
    """Observe exactly one original method on a supplied existing learner.

    All approval pins are external inputs: this function cannot certify its own
    interpreter, import provenance, caller, native libraries, or exclusivity.
    The approved caller must independently retain the input approval and bind
    this adapter's installed bytes before allowing one invocation.

    Return immutable capture/pool byte strings plus the original Python return
    or exception object. A native exception is never an eligible capture; the
    caller must preserve the diagnostic and propagate/handle that same exception
    under its reviewed caller policy. Neither failed nor successful calls retry.
    """
    need(_CAPTURE_LOCK.acquire(blocking=False), "another_capture_is_active")
    try:
        lim = checked_limits(limits)
        need(type(method) is str and method in ("prefix", "acceptance"), "method_scope")
        if method == "prefix":
            letters(request, lim)
            request_letters, request_center = request, None
        else:
            request_letters, request_center = word(request, lim)
        need(type(reviewed_binding) is dict and type(approval) is dict,
             "externally_reviewed_binding_objects")
        binding = dict(reviewed_binding)
        need(type(binding.get("method_code_sha256")) is dict, "method_hash_map")
        binding["method_code_sha256"] = dict(binding["method_code_sha256"])
        approved = dict(approval)
        need(type(approved.get("object_identities")) is dict, "approved_object_id_map")
        approved["object_identities"] = dict(approved["object_identities"])
        functions, canon, pool_id, states = authenticate(
            learner, encoder_module, encoder_source, binding, lim, approved, approval_sha256,
            method, request)
        need(approved["invocation_id"] not in _CONSUMED_INVOCATIONS and
             len(_CONSUMED_INVOCATIONS) < 1024, "invocation_consumed_or_session_limit")
        owner = threading.get_ident()
        need(set(sys._current_frames()) == {owner}, "exclusive_python_thread_required")
        saved = (sys.getprofile(), sys.gettrace(), threading.getprofile(), threading.gettrace())
        need(all(hook is None for hook in saved), "preexisting_observer_hooks_forbidden")
        frame = sys._getframe()
        checked = 0
        while frame is not None:
            need(checked < lim["max_call_depth"], "entry_stack_scan_limit")
            need(frame.f_code not in {fn.__code__ for fn in functions.values()} | {canon.__code__, pool_id.__code__},
                 "capture_must_start_outside_native_call")
            checked += 1
            frame = frame.f_back
        observer = _Observer(learner, encoder_module, functions, canon, pool_id,
                             states, method, request, lim)
        entry_cnf, entry_clause_objects = cnf_snapshot(observer.refs["cnf"], lim)
        entry_prefixes, entry_words = cache_snapshot(
            observer.refs["prefixes"], observer.refs["words"], lim)
        entry_rows, entry_pool, entry_top = pool_snapshot(observer.pool, lim)
        # These are real snapshots; no cache is cleared, fabricated, or replayed.
        native_started = native_completed = False
        native_return = native_exception = None
        hooks_intact = hooks_restored = False
        try:
            threading.setprofile(observer.profile_hook)
            threading.settrace(observer.trace_hook)
            sys.setprofile(observer.profile_hook)
            sys.settrace(observer.trace_hook)
            need(sys.getprofile() is observer.profile_hook and
                 sys.gettrace() is observer.trace_hook and
                 threading.getprofile() is observer.profile_hook and
                 threading.gettrace() is observer.trace_hook,
                 "observer_hook_installation")
            need(set(sys._current_frames()) == {owner}, "exclusive_owner_before_call")
            _CONSUMED_INVOCATIONS.add(approved["invocation_id"])
            native_started = True
            try:
                # The one and only target invocation: original bound function
                # bytes on the original existing learner and immutable request.
                native_return = functions[method](learner, request)
                native_completed = True
            except BaseException as error:
                native_exception = error
                observer.fail("native_call_raised")
        except BaseException:
            observer.fail("capture_hook_boundary_exception")
        finally:
            hooks_intact = (sys.getprofile() is observer.profile_hook and
                            sys.gettrace() is observer.trace_hook and
                            threading.getprofile() is observer.profile_hook and
                            threading.gettrace() is observer.trace_hook)
            if not hooks_intact:
                observer.fail("observer_hook_slot_changed")
            restoration_ok = True
            for setter, old in ((sys.settrace, saved[1]), (sys.setprofile, saved[0]),
                                (threading.settrace, saved[3]), (threading.setprofile, saved[2])):
                try:
                    setter(old)
                except BaseException:
                    restoration_ok = False
                    observer.fail("observer_hook_restore_failed")
            hooks_restored = restoration_ok and (
                sys.getprofile(), sys.gettrace(), threading.getprofile(), threading.gettrace()) == saved
            if not hooks_restored:
                observer.fail("observer_hook_restore_verification")
        exception_kind = None if native_exception is None else {
            "module": type(native_exception).__module__, "name": type(native_exception).__name__}
        final_cnf = final_clause_objects = final_prefixes = final_words = None
        final_rows = final_pool = final_top = None
        source_ok = identity_ok = False
        try:
            after_functions, after_canon, after_pool_id, after_states = authenticate(
                learner, encoder_module, encoder_source, binding, lim, approved, approval_sha256,
                method, request)
            source_ok = (all(after_functions[n] is functions[n] for n in functions) and
                         after_canon is canon and after_pool_id is pool_id and after_states == states)
            identity_ok = observer.identity_ok()
            need(source_ok and identity_ok, "post_call_source_or_object_binding")
            final_cnf, final_clause_objects = cnf_snapshot(observer.refs["cnf"], lim)
            final_prefixes, final_words = cache_snapshot(
                observer.refs["prefixes"], observer.refs["words"], lim)
            final_rows, final_pool, final_top = pool_snapshot(observer.pool, lim)
        except BaseException:
            observer.fail("post_call_snapshot_or_binding_failed")
        if set(sys._current_frames()) != {owner} or threading.get_ident() != owner:
            observer.owner_ok = False
            observer.fail("exclusive_owner_not_preserved")

        old_cnf_ok = (final_cnf is not None and len(final_cnf) >= len(entry_cnf) and
                      final_cnf[:len(entry_cnf)] == entry_cnf and
                      all(final_clause_objects[i] is obj for i, obj in enumerate(entry_clause_objects)))
        actual_suffix_ok = (
            final_cnf is not None and final_cnf[len(entry_cnf):] ==
            tuple(values for values, _ in observer.emits) and
            len(final_clause_objects) == len(entry_clause_objects) + len(observer.emit_objects) and
            all(final_clause_objects[len(entry_clause_objects) + i] is obj
                for i, obj in enumerate(observer.emit_objects)))
        pool_ok = (final_pool is not None and
                   all(final_pool.get(k) == v for k, v in entry_pool.items()) and
                   list(final_pool.items())[:len(entry_pool)] == list(entry_pool.items()) and
                   final_top >= entry_top and
                   set(final_pool) == set(entry_pool) | {k for k, _, _ in observer.getters})
        getters_ok = (final_pool is not None and
                      all(final_pool.get(k) == v for k, v, _ in observer.getters))
        cache_ok = (final_prefixes is not None and set(entry_prefixes) <= set(final_prefixes) and
                    final_words[:len(entry_words)] == entry_words)
        if cache_ok:
            if method == "prefix":
                cache_ok = final_words == entry_words and native_return is None
            else:
                cache_ok = (type(native_return) is int and native_return > 0 and
                            dict(final_words).get(request) == native_return and
                            final_pool is not None and
                            final_pool.get(("accept", request)) == native_return and
                            set(dict(final_words)) == set(dict(entry_words)) | {request})
        if not cache_ok:
            observer.fail("entry_cache_or_original_return_not_preserved")
        calls_ok = (native_started and native_completed and native_exception is None and
                    observer.exception_events == 0 and observer.root_calls == 1 and
                    not observer.active and observer.started == observer.completed == len(observer.calls) and
                    all(row["completed"] for row in observer.calls))
        gets_complete = (
            observer.get_returns == observer.pool_returns == len(observer.getters) ==
            sum(event["kind"] == "get" for event in observer.events) ==
            sum(row["method"] == "v" and row["completed"] for row in observer.calls))
        appends_complete = (
            observer.append_calls == observer.append_returns == observer.clause_returns ==
            len(observer.emits) == sum(event["kind"] == "emit" for event in observer.events) ==
            sum(row["method"] == "clause" and row["completed"] for row in observer.calls))
        for ok, name in ((old_cnf_ok, "old_cnf_prefix_changed"),
                         (actual_suffix_ok, "append_suffix_coverage_failed"),
                         (pool_ok, "entry_or_final_pool_coverage_failed"),
                         (getters_ok, "getter_final_pool_mismatch"),
                         (calls_ok, "native_call_completion_failed"),
                         (gets_complete, "getter_event_coverage_failed"),
                         (appends_complete, "append_event_coverage_failed")):
            if not ok:
                observer.fail(name)
        checks = {
            "live_source_binding_matches_supplied_review": source_ok,
            "container_identity_preserved": identity_ok and observer.identities_ok and cache_ok,
            "single_owner_thread": observer.owner_ok,
            "original_cnf_prefix_unchanged": old_cnf_ok,
            "actual_cnf_suffix_matches_all_emits": actual_suffix_ok,
            "entry_pool_rows_preserved": pool_ok,
            "getter_returns_match_final_snapshot": getters_ok,
            "all_calls_completed": calls_ok,
            "all_completed_gets_recorded": gets_complete,
            "all_completed_appends_recorded": appends_complete,
            "hooks_restored": hooks_intact and hooks_restored,
            "no_capture_errors": not observer.errors,
        }
        eligible = all(checks.values()) and set(checks) == SUCCESS_CHECKS
        projection, seen = [], set()
        if final_pool is not None:
            positions = {k: i for i, k in enumerate(final_pool)}
            for k, v, _ in observer.getters:
                if k not in seen and final_pool.get(k) == v:
                    seen.add(k)
                    projection.append({"key": modeled_key(k, states, lim), "value": v,
                                       "final_pool_row": positions[k]})
        pool_record = {
            "schema": "p196-native-learner-pool-snapshots-v1", "encoder_sha256": ENCODER_SHA256,
            "same_existing_pool_identity_preserved": identity_ok and observer.identities_ok,
            "entry_rows": entry_rows, "final_rows": final_rows,
            "entry_top": entry_top, "final_top": final_top,
            "allocator_correctness_proof": None,
            "external_import_and_exclusive_ownership_review": approved["review_sha256"],
        }
        try:
            pool_raw = canonical_bytes(pool_record, lim["max_pool_bytes"])
        except CaptureTransportError:
            eligible = False
            observer.fail("pool_transport_limit")
            checks["no_capture_errors"] = False
            pool_record = {"schema": "p196-native-learner-pool-snapshots-v1",
                           "encoder_sha256": ENCODER_SHA256,
                           "same_existing_pool_identity_preserved": False,
                           "entry_rows": None, "final_rows": None,
                           "allocator_correctness_proof": None,
                           "status": "INELIGIBLE_POOL_TRANSPORT_LIMIT",
                           "omitted_original_rows": True}
            pool_raw = canonical_bytes(pool_record, lim["max_pool_bytes"])
        request_record = {
            "raw_letters": list(request_letters), "ordinary_center": request_center,
            "typed_reversed_letters": list(reversed(request_letters)),
            "terminal_slot": 0 if request_center is None else request_center + 1,
        }
        record = {
            "schema": "p196-native-learner-lookup-capture-v1",
            "status": "CAPTURE_COMPLETE_UNCHECKED" if eligible else "CAPTURE_INELIGIBLE",
            "eligible_for_lean_check": eligible, "capture_errors": list(observer.errors),
            "checks": checks, "checker_source_sha256": CHECKER_SOURCE_SHA256,
            "certificate_interface_sha256": INTERFACE_SHA256,
            "encoder_source": {"bytes": ENCODER_BYTES, "sha256": ENCODER_SHA256,
                               "git_blob": ENCODER_GIT_BLOB},
            "live_source_binding": binding, "limits": lim,
            "external_caller_approval": approved,
            "external_caller_approval_sha256": approval_sha256,
            "external_import_authenticity_required": True,
            "external_exclusive_ownership_required": True,
            "pool_snapshots": {"bytes": len(pool_raw), "sha256": digest(pool_raw)},
            "invocation": {
                "method": method, "states": states, "request": request_record,
                "entry": _entry_record(entry_prefixes, entry_words),
                "final": None if final_prefixes is None else _entry_record(final_prefixes, final_words),
                "return_value": native_return if type(native_return) in (int, type(None)) else None,
                "exception": exception_kind, "native_call_started": native_started,
                "native_call_completed": native_completed,
                "owner_thread": owner, "nested_calls": observer.calls,
            },
            "entry_cnf": entry_cnf, "final_cnf": final_cnf,
            "events": observer.events, "modeled_pool_projection": projection,
            "completion_counts": {
                "native_call_starts": observer.started, "native_call_returns": observer.completed,
                "v_returns": observer.get_returns, "idpool_id_returns": observer.pool_returns,
                "append_starts": observer.append_calls, "append_returns": observer.append_returns,
                "clause_returns": observer.clause_returns,
                "observed_exception_events": observer.exception_events,
            },
            "actual_checker_result": None, "actual_lean_certificate": None,
            "whole_encoder_equivalence": None, "native_enablement": None,
        }
        try:
            capture_raw = canonical_bytes(record, lim["max_capture_bytes"])
        except CaptureTransportError:
            eligible = False
            record = _ineligible_minimum(observer, native_started, native_completed,
                                         exception_kind, "capture_transport_limit")
            capture_raw = canonical_bytes(record, lim["max_capture_bytes"])
        return {"capture_bytes": capture_raw, "capture_sha256": digest(capture_raw),
                "pool_bytes": pool_raw, "pool_sha256": digest(pool_raw),
                "eligible_for_lean_check": eligible,
                "native_return": native_return, "native_exception": native_exception}
    finally:
        _CAPTURE_LOCK.release()
