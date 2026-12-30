def validate_activation(activation, script_path):
    require(activation["enabled"] is True and activation["status"] ==
            "ROOT_APPROVED_DIRECT196_B3410_EXACT129_FOUR_GATES", "Activation is disabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"],
            "Wrong existing custody branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push route is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Automatic reruns are not authorized")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]), "No actual commit identity")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", activation["activation_id"]),
            "Invalid unique activation identifier")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["approved_preparation_commit"]),
            "Missing already-existing reviewed preparation commit")
    require(activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"],
            "Current runner is not the approved runner")
    require(activation["target_order"] == [row["module"] for row in TARGETS] and
            activation["maximum_new_targets"] == 1, "Broadened native scope")
    require(activation["physical_custody_sha256"] == PHYSICAL_CUSTODY[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1],
            "Wrong accepted-provider or runtime pins")
    require(activation["limits"] == LIMITS and activation["runner_budget_seconds"] == 750,
            "Resource envelope differs from reviewed proposal")
    require(activation["provider_restoration"] == {
        "mode": "EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY", "accepted_modules": 129,
        "provider_compile_count": 0, "provider_replay_count": 0,
        "new_provider_mathematical_credit": 0}, "Provider rebuilding or replay requested")
    require(activation["required_leaf_actions"] == [
        "compile", "default_replay", "imported_axiom_audit", "full_literal_audit"],
        "Changed exact four-action target scope")
    for key in ("closed_manifest_pin", "current_control_review_pin", "current_source_review_pin"):
        pin = activation[key]
        require(isinstance(pin, list) and len(pin) == 2 and type(pin[0]) is int and
                0 < pin[0] <= 2 * CHUNK and isinstance(pin[1], str) and
                re.fullmatch(r"[0-9a-f]{64}", pin[1]), "Missing complete current review binding")
    task = activation["task"]
    require(isinstance(task, dict) and isinstance(task.get("taskId"), str) and
            bool(task["taskId"].strip()) and isinstance(activation.get("approved_task_id"), str) and
            bool(activation["approved_task_id"].strip()), "Missing actual nonempty task identity")
    require(task["owner"] == "bowen" and task["agentNumber"] == 797 and
            type(task["fence"]) is int and task["fence"] >= 1 and
            task["taskId"] == activation["approved_task_id"] and task["status"] == "active" and
            task["resultEventId"] is None, "Wrong current Root claim")
    require(type(task["expiresAt"]) is int and int(time.time() * 1000) < task["expiresAt"],
            "Current Root lease has expired")
    dedup = activation["deduplication"]
    require(dedup["selected_target_scope_checked"] is True and
            dedup["no_other_selected_target_launch_active"] is True and
            dedup["no_observed_selected_target_acceptance"] is True and
            dedup["original6697_preserved"] is True and
            dedup["original30107_unknown_not_repeated"] is True,
            "Native ownership or interrupted history has not been preserved")
    prior = activation["prior_accounting"]
    require(isinstance(prior, dict) and prior["prior_consumed_seconds"] is None and
            prior["all_research_seconds"] is None and
            prior["original6697_status"] == "FAILED_PRESERVED_EMPTYLOG_TIMEOUT" and
            prior["original30107_status"] == "UNKNOWN_NOT_REPEATED" and
            prior["unknown_historical_remainder"] == "UNQUANTIFIED",
            "Historical unknown cost replaced by an invented exact total")
    known = prior["selected_known_lower_bound_seconds"]
    require(isinstance(known, str) and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", known) and
            Decimal(known).is_finite() and Decimal(known) >= Decimal("1200.193038010"),
            "Missing exact preserved6697 observed lower bound")
    require(isinstance(prior.get("historical_evidence"), list) and prior["historical_evidence"],
            "Missing historical receipt locators")
    require(activation["artifact_transport"] == {
        "repository": REPOSITORY, "artifact_id": 17973092001,
        "permission": "actions:read", "token_forwarded_on_redirect": False,
        "signed_redirect_urls_logged": False}, "Artifact transport control changed")

