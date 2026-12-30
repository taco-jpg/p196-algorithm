def validate_owner_authorization(activation, script_path):
    require("task" not in activation and "approved_task_id" not in activation,
            "Repository authority cannot accept a substituted Serotine task")
    require(os.environ.get("GITHUB_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_ACTOR_ID") == "128518157" and
            os.environ.get("GITHUB_TRIGGERING_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_REPOSITORY_ID") == "1417407400" and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ["GITHUB_SHA"] and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY +
            "/.github/workflows/p196-owner-actual196-five-nine-eight-two-step-predecessor.yml@refs/heads/main" and
            os.environ.get("GITHUB_JOB") == "verify" and
            os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Wrong authenticated publishing account or workflow context")
    owner = activation["owner_authorization"]
    require(isinstance(owner, dict) and owner["kind"] ==
            "AUTHENTICATED_GITHUB_WRITER_SINGLE_SOURCE_ATTEMPT" and
            owner["writer"] == {"login": "sodium-qed", "id": 128518157},
            "Missing explicit repository publishing authority")
    now = int(time.time() * 1000)
    require(type(owner["issued_at_ms"]) is int and type(owner["expires_at_ms"]) is int and
            owner["issued_at_ms"] <= now + 60000 and
            750000 <= owner["expires_at_ms"] - owner["issued_at_ms"] <= 3600000 and
            now + 750000 < owner["expires_at_ms"],
            "Authorization is stale or cannot cover the bounded runner")
    target = TARGETS[0]
    source_key = target["source_pin"][1]
    claim_path = "research/checkpoints/owner-native-verification/claims/" + source_key + ".json"
    act_path = PACKET + "/activations/" + source_key + ".json"
    require(owner["claim_path"] == claim_path and "claim_pin" not in owner,
            "Wrong canonical consumption key or circular binding")
    event_path = Path(os.environ["GITHUB_EVENT_PATH"])
    require(event_path.is_file() and event_path.stat().st_size <= 8 * CHUNK,
            "Missing bounded actual push event")
    event_raw = event_path.read_bytes()
    event = unique_json(event_raw)
    head = os.environ["GITHUB_SHA"]
    prep = activation["approved_preparation_commit"]
    require(event["ref"] == "refs/heads/main" and event["before"] == prep and
            event["after"] == head and event["forced"] is False and
            event["deleted"] is False and event["created"] is False,
            "Actual push does not extend the reviewed preparation")
    require(event["repository"]["full_name"] == REPOSITORY and
            event["repository"]["id"] == 1417407400 and
            event["sender"]["login"] == "sodium-qed" and event["sender"]["id"] == 128518157,
            "Actual push sender or repository mismatch")
    commits = event["commits"]
    require(len(commits) == 1 and commits[0]["id"] == head and
            event["head_commit"]["id"] == head, "Activation push must contain one exact commit")
    requests = []
    authority_deadline = time.monotonic() + 80
    def fetch_authority(url, maximum, absent=False):
        api_read = url.startswith("https://api.github.com/repos/" + REPOSITORY + "/")
        require(api_read or url.startswith("https://raw.githubusercontent.com/" + REPOSITORY + "/"),
                "Authority read escaped the fixed repository origins")
        headers = {"User-Agent": "p196-owner-native-verification",
                   "Accept": "application/vnd.github+json"}
        if api_read:
            token = os.environ.get("P196_AUTHORITY_TOKEN")
            require(isinstance(token, str) and bool(token),
                    "Read-only GitHub authority token is unavailable")
            headers["Authorization"] = "Bearer " + token
            headers["X-GitHub-Api-Version"] = "2022-11-28"
        class NoAuthorityRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, request, response, code, message, response_headers, newurl):
                return None
        opener = urllib.request.build_opener(NoAuthorityRedirect())
        for attempt in range(3):
            remaining = authority_deadline - time.monotonic()
            require(remaining > 0 and int(time.time() * 1000) < owner["expires_at_ms"],
                    "Bounded authority-read deadline exceeded")
            request = urllib.request.Request(url, headers=headers, method="GET")
            try:
                with opener.open(request, timeout=min(20, remaining)) as response:
                    require(response.status == 200 and not response.headers.get("Link"),
                            "Unexpected or paginated authority response")
                    raw = response.read(maximum + 1)
                require(len(raw) <= maximum and time.monotonic() < authority_deadline,
                        "Authority response exceeds byte or time bound")
                requests.append({"url": url, "status": 200, "bytes": len(raw),
                                 "sha256": sha_bytes(raw), "attempt": attempt + 1,
                                 "authenticated_api_read": api_read})
                return raw
            except urllib.error.HTTPError as error:
                code = error.code
                if absent and code == 404:
                    error.close()
                    requests.append({"url": url, "status": 404, "required_absence": True,
                                     "attempt": attempt + 1})
                    return None
                retry_after = error.headers.get("Retry-After")
                remaining_header = error.headers.get("X-RateLimit-Remaining")
                reset_header = error.headers.get("X-RateLimit-Reset")
                rate_message = ""
                if code == 403 and retry_after is None and remaining_header != "0":
                    rate_message = error.read(4097)[:4096].decode("utf-8", errors="replace").lower()
                error.close()
                rate_limited = code == 429 or (code == 403 and
                    (retry_after is not None or remaining_header == "0" or
                     "rate limit" in rate_message or "secondary rate" in rate_message))
                requests.append({"url": url, "status": code, "attempt": attempt + 1,
                                 "authenticated_api_read": api_read,
                                 "rate_limited": rate_limited})
                require(rate_limited and attempt < 2,
                        "Authority HTTP read failed closed: " + str(code))
                delay = 0.0
                directed_wait = False
                if retry_after is not None:
                    value = retry_after.strip()
                    if re.fullmatch(r"[0-9]+", value):
                        delay = float(int(value))
                    else:
                        parsed = email.utils.parsedate_to_datetime(value)
                        require(parsed.tzinfo is not None, "Retry-After date lacks timezone")
                        delay = max(0.0, parsed.timestamp() - time.time())
                    directed_wait = True
                if remaining_header == "0":
                    require(isinstance(reset_header, str) and
                            re.fullmatch(r"[0-9]+", reset_header.strip()),
                            "Primary authority rate limit lacks an exact reset")
                    delay = max(delay, int(reset_header.strip()) - time.time())
                    directed_wait = True
                if not directed_wait:
                    delay = 60.0 * (2 ** attempt)
                delay = max(1.0, delay)
                remaining = authority_deadline - time.monotonic()
                require(delay + 1.0 < remaining and
                        int((time.time() + delay) * 1000) < owner["expires_at_ms"],
                        "Required authority rate-limit wait exceeds the original deadline")
                requests[-1]["wait_seconds"] = delay
                until = time.monotonic() + delay
                while time.monotonic() < until:
                    require(time.monotonic() < authority_deadline and
                            int(time.time() * 1000) < owner["expires_at_ms"],
                            "Authority expired during rate-limit wait")
                    time.sleep(min(1.0, max(0.0, until - time.monotonic())))
        raise VerificationError("Bounded authority retries exhausted")
    api = "https://api.github.com/repos/" + REPOSITORY
    commit_raw = fetch_authority(api + "/commits/" + head + "?per_page=100", CHUNK)
    commit = unique_json(commit_raw)
    require(commit["sha"] == head and len(commit["parents"]) == 1 and
            commit["parents"][0]["sha"] == prep, "Actual commit has the wrong preparation parent")
    files = commit["files"]
    require(len(files) == 2 and {row["filename"] for row in files} == {act_path, claim_path} and
            all(row["status"] == "added" and "previous_filename" not in row for row in files),
            "Commit API must show exactly the two permitted additions")
    raw_base = "https://raw.githubusercontent.com/" + REPOSITORY + "/"
    claim_raw = fetch_authority(raw_base + head + "/" + claim_path, 65536)
    require(fetch_authority(raw_base + prep + "/" + claim_path, 65536, absent=True) is None,
            "The selected source already has a consumed attempt at preparation")
    history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                         "&path=" + claim_path + "&per_page=2", 2 * CHUNK))
    require(isinstance(history, list) and len(history) == 1 and history[0]["sha"] == head,
            "Consumption history contains an earlier attempt or deletion/recreation")
    claim = unique_json(claim_raw)
    activation_raw = (script_path.parent / "ACTIVATION.json").read_bytes()
    require(claim["activation"] == {"bytes": len(activation_raw),
                                    "sha256": sha_bytes(activation_raw),
                                    "git_blob_sha1": git_blob_sha1(activation_raw)},
            "Consumed record does not pin the complete actual ACT")
    contract = {
        "module": target["module"], "source_pin": target["source_pin"],
        "source_git_sha1": target["source_git_sha1"],
        "audit_pin": target["audit_pin"], "audit_git_sha1": target["audit_git_sha1"],
        "source_review_blob": target["source_review_blob"],
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"],
        "maximum_new_targets": activation["maximum_new_targets"],
        "limits": activation["limits"],
        "runner_budget_seconds": activation["runner_budget_seconds"],
        "required_leaf_actions": target.get("required_leaf_stage_order",
                                           ["compile", "default_replay", "full_literal_audit"])
    }
    if "imported_axiom_pin" in target:
        contract["imported_axiom_pin"] = target["imported_axiom_pin"]
        contract["imported_axiom_git_sha1"] = target["imported_axiom_git_sha1"]
    require(claim["schema"] == "p196-github-owner-consumed-source-attempt-v1" and
            claim["status"] == "CONSUMED_FOR_ONE_NATIVE_ATTEMPT" and
            claim["activation_id"] == activation["activation_id"] and
            claim["preparation_commit"] == prep and claim["writer"] == owner["writer"] and
            claim["issued_at_ms"] == owner["issued_at_ms"] and
            claim["expires_at_ms"] == owner["expires_at_ms"] and claim["contract"] == contract,
            "Consumed record does not bind this exact reviewed proof attempt")
    require(claim["serotine_identity_or_fence_claimed"] is False and
            claim["existing_serotine_workflows_modified"] is False and
            claim["bootstrap_failure_refunds_attempt"] is False,
            "Repository authority cannot impersonate Serotine or refund an attempt")
    require(activation["legacy_preflight"]["same_source_active_runs"] == [] and
            activation["legacy_preflight"]["same_source_admission_observed"] is False,
            "Missing explicit legacy-route exclusion")
    exact_write(script_path.parent / "OWNER_AUTHORITY.json",
                (json.dumps({"status": "PASS_ACTUAL_OWNER_PUSH_AND_DURABLE_NEW_CLAIM",
                             "actual_head": head, "preparation": prep,
                             "event_bytes": len(event_raw), "event_sha256": sha_bytes(event_raw),
                             "claim": claim, "claim_bytes": len(claim_raw),
                             "claim_sha256": sha_bytes(claim_raw),
                             "requests": requests, "checked_unix_ns": time.time_ns()},
                            indent=2) + "\n").encode())

