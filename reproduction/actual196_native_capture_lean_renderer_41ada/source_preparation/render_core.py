#!/usr/bin/env python3
"""Render a finite native-call certificate; never execute a learner or Lean.

The caller first authenticates and normalizes a complete captured receipt.
Output proves exact-tape and signed-delta equations, not whole-encoder SAT.
"""
import hashlib
import re

CHECKER_MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture"
CHECKER_SOURCE_SHA256 = "2a979c57d94c2463bb9991a340207e2ad6ce2e4b30016b59396ca74a81fdd6a5"
EXPECTED_FIELDS = {"method", "states", "request_letters", "request_center",
                   "cached_prefixes", "cached_words", "events", "pool_rows",
                   "capture_sha256", "capture_bytes"}
LIMIT_FIELDS = {"max_states", "max_events", "max_pool_rows",
                "max_source_bytes", "max_word_letters"}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def nat(value, name):
    need(type(value) is int and value >= 0, name + ": exact natural required")
    return value

def signed(value, name):
    need(type(value) is int and value != 0, name + ": nonzero exact integer required")
    return value

def letters(value, name, maximum, alphabet=False):
    need(type(value) is tuple, name + ": immutable tuple required")
    need(len(value) <= maximum, name + ": length limit")
    for item in value:
        nat(item, name)
        if alphabet:
            need(item < 19, name + ": letter outside Fin 19")
    return value

def center(value, name, bounded=False):
    if value is not None:
        nat(value, name)
        if bounded:
            need(value < 10, name + ": center outside decimal digit range")
    return value

def key(value, states, maximum):
    need(type(value) is tuple and value, "physical key: exact nonempty tuple required")
    tag = value[0]
    need(type(tag) is str, "physical key tag")
    if tag == "d":
        need(len(value) == 4, "d key arity")
        a, q, b = value[1:]
        nat(a, "d source"); nat(q, "d letter"); nat(b, "d target")
        need(a < states and q < 19 and b < states, "d key bounds")
    elif tag == "s":
        need(len(value) == 3, "s key arity")
        letters(value[1], "s letters", maximum, True)
        nat(value[2], "s state")
        need(value[2] < states, "s state bounds")
    elif tag == "e":
        need(len(value) == 3, "e key arity")
        nat(value[1], "e state"); nat(value[2], "e slot")
        need(value[1] < states and value[2] < 11, "e key bounds")
    elif tag == "accept":
        need(len(value) == 2 and type(value[1]) is tuple and len(value[1]) == 2,
             "accept key shape")
        letters(value[1][0], "accept letters", maximum, True)
        center(value[1][1], "accept center", True)
    else:
        raise ValueError("unsupported getter key tag")
    return value

def lean_list(values):
    return "[" + ", ".join(values) + "]"

def nat_list(values):
    return lean_list([str(item) for item in values])

def option_nat(value):
    return "none" if value is None else "(some " + str(value) + ")"

def physical(value):
    tag = value[0]
    if tag == "d":
        return ".d " + " ".join(str(item) for item in value[1:])
    if tag == "s":
        return ".s " + nat_list(value[1]) + " " + str(value[2])
    if tag == "e":
        return ".e " + str(value[1]) + " " + str(value[2])
    return ".accept " + nat_list(value[1][0]) + " " + option_nat(value[1][1])

def render_normalized(model, limits):
    """Emit a source-only certificate from an authenticated normalized record.

    Integers have been decoded from canonical decimal strings. Fixed execution
    limits come from a separately reviewed plan. No source or proof is run.
    """
    need(type(model) is dict and set(model) == EXPECTED_FIELDS, "normalized model fields")
    need(type(limits) is dict and set(limits) == LIMIT_FIELDS, "reviewed limits fields")
    for name, value in limits.items():
        nat(value, name)
    method = model["method"]
    need(type(method) is str and method in ("prefix", "acceptance"), "method")
    states = nat(model["states"], "states")
    need(states <= limits["max_states"], "state limit")
    maximum = limits["max_word_letters"]
    request = letters(model["request_letters"], "request", maximum, True)
    request_center = center(model["request_center"], "request center", True)
    need(method != "prefix" or request_center is None, "prefix has no terminal")
    digest = model["capture_sha256"]
    need(type(digest) is str and re.fullmatch("[0-9a-f]{64}", digest) is not None,
         "authenticated capture SHA256")
    capture_bytes = nat(model["capture_bytes"], "authenticated capture byte count")
    need(capture_bytes > 0, "empty capture")

    prefixes = model["cached_prefixes"]
    words = model["cached_words"]
    need(type(prefixes) is tuple and type(words) is tuple, "immutable cache snapshots")
    for item in prefixes:
        letters(item, "cached prefix", maximum)
    for item in words:
        need(type(item) is tuple and len(item) == 2, "cached word shape")
        letters(item[0], "cached word letters", maximum)
        center(item[1], "cached word center")
    need(len(set(prefixes)) == len(prefixes), "duplicate prefix snapshot member")
    need(len(set(words)) == len(words), "duplicate word snapshot key")

    rows = model["pool_rows"]
    need(type(rows) is tuple and len(rows) <= limits["max_pool_rows"], "pool row limit")
    final_pool, ids = {}, set()
    for row in rows:
        need(type(row) is tuple and len(row) == 2, "pool row shape")
        k = key(row[0], states, maximum)
        value = nat(row[1], "pool ID")
        need(value > 0 and k not in final_pool and value not in ids,
             "pool projection must have positive distinct IDs and distinct keys")
        final_pool[k] = value
        ids.add(value)

    events = model["events"]
    need(type(events) is tuple and len(events) <= limits["max_events"], "event limit")
    getter_keys, lean_events = set(), []
    for event in events:
        need(type(event) is tuple and event, "immutable event")
        if event[0] == "get":
            need(len(event) == 3, "get event shape")
            k = key(event[1], states, maximum)
            value = nat(event[2], "getter ID")
            need(value > 0 and k in final_pool and final_pool[k] == value,
                 "getter must equal authenticated final-pool projection")
            getter_keys.add(k)
            lean_events.append("    .get (" + physical(k) + ") " + str(value))
        elif event[0] == "emit":
            need(len(event) == 2 and type(event[1]) is tuple, "emit event shape")
            values = [signed(item, "literal") for item in event[1]]
            need(all(abs(item) in ids for item in values), "emitted ID outside pool projection")
            lean_events.append("    .emit " + lean_list([str(item) for item in values]))
        else:
            raise ValueError("unsupported event kind")
    need(set(final_pool) == getter_keys, "pool projection must cover exactly captured getter keys")

    stem = "Receipt_" + digest
    namespace = "Agent104.DFASafety.NativeCNF.NativeCapturedCall." + stem
    prefix_text = lean_list([nat_list(item) for item in prefixes])
    word_text = lean_list(["(" + nat_list(item[0]) + ", " + option_nat(item[1]) + ")"
                           for item in words])
    reverse_text = lean_list(["(⟨" + str(item) + ", by decide⟩ : Fin 19)"
                              for item in reversed(request)])
    slot = 0 if request_center is None else request_center + 1
    lines = [
        "import " + CHECKER_MODULE, "",
        "/-!",
        "Finite certificate for a captured native " + method + " call.",
        "Capture SHA256: " + digest,
        "Capture bytes: " + str(capture_bytes),
        "Required checker source SHA256: " + CHECKER_SOURCE_SHA256,
        "Authenticate the runtime receipt and pool projection separately.",
        "This proves exact tape/delta equations, not Python execution, allocator",
        "correctness, old-CNF SAT, full encoder equivalence, or P196.",
        "-/",
        "namespace " + namespace, "",
        "open Agent104.DFASafety.NativeCNF",
        "open PrefixAcceptanceContinuation NativeLookupClauseCapture", "",
        "set_option Elab.async false",
        "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 4000000", "",
        "def states : Nat := " + str(states),
        "def cachedPrefixes : List (List Nat) := " + prefix_text,
        "def cachedWords : List (List Nat × Option Nat) := " + word_text,
        "def requestRev : List (Fin 19) := " + reverse_text,
        "def terminalSlot : Fin 11 := ⟨" + str(slot) + ", by decide⟩", "",
        "def finalPool : PhysicalKey → Nat",
    ]
    for k, value in rows:
        lines.append("  | " + physical(k) + " => " + str(value))
    lines += ["  | _ => 0", "", "def observed : List CapturedEvent := ["]
    lines.append(",\n".join(lean_events))
    lines += ["]", ""]
    if method == "prefix":
        expected = "prefixProgram states cachedPrefixes requestRev"
        delta = "prefixDelta states finalPool cachedPrefixes requestRev"
        application = ("checked_prefix_capture states finalPool cachedPrefixes requestRev "
                       "observed capture_checked")
    else:
        expected = ("acceptanceProgram states cachedPrefixes cachedWords "
                    "requestRev terminalSlot")
        delta = ("acceptanceDelta states finalPool cachedPrefixes cachedWords "
                 "requestRev terminalSlot")
        application = ("checked_acceptance_capture states finalPool cachedPrefixes cachedWords "
                       "requestRev terminalSlot observed capture_checked")
    lines += [
        "theorem capture_checked :",
        "    checkCapture finalPool (" + expected + ") observed = true := by",
        "  decide +kernel", "",
        "theorem exact_signed_delta :",
        "    emittedClauses observed = signedCNF (" + delta + ") :=",
        "  (" + application + ").2", "",
        "end " + namespace, "",
    ]
    source = "\n".join(lines)
    encoded = source.encode("utf-8")
    need(len(encoded) <= limits["max_source_bytes"], "Lean source byte limit")
    return {"source": source, "source_sha256": hashlib.sha256(encoded).hexdigest(),
            "source_bytes": len(encoded), "namespace": namespace,
            "endpoints": [namespace + ".capture_checked", namespace + ".exact_signed_delta"],
            "checker_source_sha256": CHECKER_SOURCE_SHA256,
            "status": "GENERATED_UNCOMPILED_CERTIFICATE_SOURCE_ONLY"}
