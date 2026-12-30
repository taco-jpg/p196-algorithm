def decode_half(bit_rows, model, expected_count=32):
    require(len(bit_rows) == expected_count and all(len(row) == 5 for row in bit_rows),
            "wrong encoded half shape")
    half = []
    for bits in bit_rows:
        value = 0
        for bit, lit in enumerate(bits):
            require(type(lit) is int and 1 <= abs(lit) <= FIXED["variables"],
                    "invalid checkpoint bit literal")
            truth = (model[abs(lit)] == 1) if lit > 0 else (model[abs(lit)] == 2)
            value += int(truth) << bit
        require(0 <= value <= 18, "decoded coefficient outside0..18")
        half.append(value)
    return half

def compact_map_original_semantics(initial, ports, lap_number):
    """Direct integer transcription of compactMap in pinned3ee40d62.
    Only this scalar validation is performed, after SAT and complete CNF validation.
    The fixedPointBatch search function from that source is never called.
    """
    core = list(initial)
    carry_failures = delay_failures = 0
    first_failure = 80
    trace = []
    for t in range(80):
        lo, hi, delay = ports[t]
        before = list(core)
        require(core and all(type(x) is int and 0 <= x <= 18 for x in core),
                "invalid actual compact input")
        digits = []
        carry = lo
        normalization_carries = [carry]
        for coefficient in core:
            value = coefficient + carry
            digits.append(value % 10)
            carry = value // 10
            normalization_carries.append(carry)
        normalized = list(digits)
        carry_ok = carry == hi
        delay_ok = t % 4 != 0 or digits[0] == delay
        if not carry_ok:
            carry_failures += 1
        if not delay_ok:
            delay_failures += 1
        if (not carry_ok or not delay_ok) and first_failure == 80:
            first_failure = t
        if t % 4 == 0:
            digits = digits[1:]
        elif t % 2 == 0:
            digits.append(delay)
        core = [digits[i] + digits[len(digits) - 1 - i] for i in range(len(digits))]
        require(len(core) == [68, 68, 69, 69][t % 4], "original width schedule mismatch")
        trace.append({"lap": lap_number, "step": t, "global_step": 80 * lap_number + t,
                      "port": [lo, hi, delay], "input": before, "normalized": normalized,
                      "normalization_carries": normalization_carries,
                      "final_carry": carry, "carry_ok": carry_ok, "delay_ok": delay_ok,
                      "output": list(core)})
    return {"C": core, "carryFailures": carry_failures, "delayFailures": delay_failures,
            "firstFailure": first_failure,
            "ok": carry_failures == 0 and delay_failures == 0, "trace": trace}

def decode_root_literal(lit, model):
    require(type(lit) is int and 1 <= abs(lit) <= FIXED["variables"],
            "invalid signed root observation literal")
    require(len(model) == FIXED["variables"] + 1 and model[abs(lit)] in (1, 2),
            "root observation has no complete assigned value")
    return int(model[abs(lit)] == (1 if lit > 0 else 2))


def decode_root_bits(bits, model, width):
    require(isinstance(bits, list) and len(bits) == width,
            "wrong signed root bit width")
    return sum(decode_root_literal(lit, model) << bit
               for bit, lit in enumerate(bits))


def validate_original_candidate(preparation, model):
    # One scalar80-step validation, only after complete SAT/CNF validation.
    require(preparation["selected_call"] ==
            {"n": 69, "u": 0, "laps": 1, "selectMassThreeCycle": False},
            "wrong original positive application")
    z = preparation["generated_instance"]
    require(z["hard_final_equality"] is True and
            z["closure_kind"] == "original_fixed_return_after_80_steps" and
            z["selectedFilters"] == [] and
            z["positive_filters"] == ["fixed_r32_root_center_and_ports"] and
            z["checkpoints"] == [0, 80],
            "wrong original return/filter contract")
    require(z["initialHalf"] == z["lapHalves"][0],
            "initial signed half is not the first original checkpoint")
    halves = [decode_half(bits, model, expected_count=35)
              for bits in z["lapHalves"]]
    boundaries = [h + list(reversed(h[:34])) for h in halves]
    require(len(boundaries) == 2 and all(len(c) == 69 for c in boundaries) and
            all(c == list(reversed(c)) for c in boundaries),
            "wrong original odd-width checkpoint rows")
    ports_binding = preparation["original_donor_binding"]
    require(ports_binding["ports_pin"] ==
            {"git_blob": "f11a3e71e70cce35020e5bf55aada6f1f578d31a",
             "bytes": 642,
             "sha256": "e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},
            "wrong exact original donor port binding")
    ports = ports_binding["selected_ports"]
    require(isinstance(ports, list) and len(ports) == 80 and
            all(isinstance(p, list) and len(p) == 3 and
                all(type(v) is int for v in p) and
                p[0] in (0, 1) and p[1] in (0, 1) and 0 <= p[2] <= 9
                for p in ports), "invalid original donor port table")
    mapped = compact_map_original_semantics(boundaries[0], ports, 0)
    require(mapped["ok"] and mapped["carryFailures"] == mapped["delayFailures"] == 0,
            "original80-step compact compatibility failed")
    require(mapped["C"] == boundaries[1] == boundaries[0],
            "original hard C80=C0 failed or encoded checkpoint disagrees")

    center_rows = [[0, 9, 16, 9, 0], [10, 6, 6, 10],
                   [0, 13, 13, 0], [10, 4, 8, 4, 10]]
    root_ports = [[1, 0, 1], [0, 1, 0], [1, 0, 9], [0, 1, 0]]
    rc = z["root_cap_application"]
    require(rc["schema"] == "p196.compact.n69.root-cap-observations.v1" and
            rc["capWidth"] == 32 and rc["centerRows"] == center_rows and
            rc["rootPorts"] == root_ports and
            rc["observedBeforeOriginalStep"] is True and
            rc["observedBeforeOriginalDigitEdit"] is True and
            rc["hardFinalEquality"] is True and rc["allMass"] is True and
            rc["addedVariables"] == 0 and rc["addedNodes"] == 0,
            "wrong frozen root observation contract")
    observations, trace = rc["observations"], mapped["trace"]
    require(len(observations) == len(trace) == 80,
            "incomplete original root observation history")
    checked_rows, raw_units = [], []
    coefficient_calls = carry_calls = delay_calls = 0
    for t, (observation, step) in enumerate(zip(observations, trace)):
        phase, width = t % 4, [69, 68, 68, 69][t % 4]
        left, right = 32, width - 32
        center, port = center_rows[phase], root_ports[phase]
        require(step["lap"] == 0 and step["step"] == step["global_step"] == t and
                step["port"] == ports[t] and len(step["input"]) == width and
                len(step["normalized"]) == width and
                len(step["normalization_carries"]) == width + 1 and
                observation["t"] == t and observation["phase"] == phase and
                observation["sourceWidth"] == width and
                observation["cuts"] == [left, right],
                "original pre-step root indices disagree at" + str(t))
        middle_bits = observation["middle"]
        middle = decode_half(middle_bits, model, expected_count=len(center))
        require(middle == step["input"][left:right] == center,
                "encoded/original/fixed center disagreement at" + str(t))
        carries_bits = observation["normalizationCarries"]
        require(isinstance(carries_bits, list) and len(carries_bits) == width + 1,
                "incomplete encoded normalization carries at" + str(t))
        carries = [decode_root_literal(lit, model) for lit in carries_bits]
        require(carries == step["normalization_carries"],
                "encoded/original full normalization carry disagreement at" + str(t))
        require(observation["carryLiterals"] ==
                [carries_bits[left], carries_bits[right]] and
                [carries[left], carries[right]] == port[:2],
                "actual two root interfaces disagree at" + str(t))
        for word, value in zip(middle_bits, center):
            for bit, lit in enumerate(word):
                raw_units.append(lit if (value >> bit) & 1 else -lit)
                coefficient_calls += 1
        for lit, value in zip(observation["carryLiterals"], port[:2]):
            raw_units.append(lit if value else -lit)
            carry_calls += 1
        delay = observation["delay"]
        if phase in (0, 2):
            index = left if phase == 0 else right
            require(delay["kind"] == "normalized_digit" and delay["index"] == index,
                    "wrong phase-specific pre-edit root delay index at" + str(t))
            delay_value = decode_root_bits(delay["literals"], model, 4)
            require(delay_value == step["normalized"][index] == port[2],
                    "encoded/original/fixed root delay disagreement at" + str(t))
            for bit, lit in enumerate(delay["literals"]):
                raw_units.append(lit if (port[2] >> bit) & 1 else -lit)
                delay_calls += 1
        else:
            require(delay == {"kind": "constant_zero", "index": None,
                              "literals": [], "value": 0} and port[2] == 0,
                    "odd-phase root delay is not exactly constant zero")
            delay_value = 0
        checked_rows.append({"t": t, "phase": phase, "source_width": width,
                             "cuts": [left, right], "middle": middle,
                             "normalization_carries": carries,
                             "root_port": [carries[left], carries[right], delay_value]})
    raw_calls = {"coefficientBits": coefficient_calls, "carryBits": carry_calls,
                 "delayBits": delay_calls, "total": len(raw_units)}
    require(raw_calls == {"coefficientBits": 1800, "carryBits": 160,
                          "delayBits": 160, "total": 2120} and
            rc["rawPinCalls"] == raw_calls and rc["unitLiterals"] == raw_units and
            all(decode_root_literal(lit, model) == 1 for lit in raw_units),
            "complete original signed root unit application disagrees")
    return {"status": "VALIDATED_COMPUTATIONAL_CANDIDATE_NOT_LEAN_PROOF",
            "u": 0, "n": 69, "cap_width": 32, "laps": [mapped],
            "halves": halves, "rows": boundaries,
            "initial_coefficients": boundaries[0],
            "candidate_period": 1, "least_period_claim": False,
            "selected_mass_filters": [],
            "positive_filters": ["fixed_r32_root_center_and_ports"],
            "root_observations": checked_rows, "raw_root_pin_calls": raw_calls,
            "all80_original_flags": True, "all80_root_model_joins": True,
            "complete_actual_normalization_carries_validated": True,
            "complete_pre_edit_root_delay_digits_validated": True,
            "all2120_signed_root_units_validated": True,
            "hard_final_equality_required": True, "selected_exact_closure": True,
            "original_scalar_map_calls_after_complete_SAT": 1,
            "Lean_status": "NOT_EXECUTED", "literal196_entry_claim": False}

