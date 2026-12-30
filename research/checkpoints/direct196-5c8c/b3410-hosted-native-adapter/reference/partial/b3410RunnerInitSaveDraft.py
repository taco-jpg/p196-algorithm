    def __init__(self, root, activation, bootstrap, closure, custody):
        self.root, self.evidence = root, root / "evidence"
        self.work = root / "work"
        self.work.mkdir(exist_ok=False)
        self.start_ns = bootstrap["started_monotonic_ns"]
        require(isinstance(self.start_ns, int) and self.start_ns <= time.monotonic_ns(),
                "Invalid bootstrap monotonic origin")
        self.activation, self.closure, self.custody = activation, closure, custody
        self.expected_providers = validate_closed_manifest(closure, custody)
        self.provider_paths, self.source_paths, self.runtime_records = [], [], []
        self.active_pid = None
        self.allowed_cpus = sorted(os.sched_getaffinity(0))
        require(self.allowed_cpus, "No allowed CPU")
        self.cpu = self.allowed_cpus[0]
        self.report = {
            "schema": "p196-direct196-b3410-native-result-v1", "status": "RUNNING",
            "target_order": [row["module"] for row in TARGETS],
            "modules": [{"module": row["module"], "status": "UNRUN", "accepted": False,
                         "source_query_count": len(row["source_queries"]),
                         "full_audit_query_count": len(row["audit_queries"]),
                         "imported_axiom_query_count": len(row["imported_axiom_queries"]),
                         "full_literal_declarations": row["literal_declarations"]}
                        for row in TARGETS],
            "component_verified_prefix": [], "accepted_modules": [],
            "canonical_pool_admission": False,
            "github": {k: os.environ.get(k) for k in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF_NAME",
                        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")},
            "activation_id": activation["activation_id"], "task": activation["task"],
            "prior_accounting": activation["prior_accounting"],
            "closed_manifest_pin": activation["closed_manifest_pin"],
            "limits": LIMITS, "job_timeout_minutes": 14,
            "runner_budget_seconds": 750, "finalization_reserve_seconds": 30,
            "allowed_cpu_list_before": self.allowed_cpus, "selected_cpu": self.cpu,
            "stages": [], "downloads": [], "restored_accepted_objects": [],
            "provider_mode": "EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY",
            "provider_reconstruction_attempts": 0,
            "provider_verification_is_repeated": False,
            "provider_mathematical_credit": 0,
            "original6697_status": "FAILED_PRESERVED_EMPTYLOG_TIMEOUT",
            "original30107_status": "UNKNOWN_NOT_REPEATED",
            "unknown_historical_remainder": "UNQUANTIFIED",
            "runner_started_unix_ns": time.time_ns()}
        self.save()

    def save(self):
        rows = self.report["stages"]
        self.report["controlled_subprocesses_started"] = sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"] = sum(
            bool(r.get("started")) and r["role"] in ("provider", "leaf") for r in rows)
        self.report["accepted_provider_stage_reruns_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" for r in rows)
        self.report["accepted_source_recompilations_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "compile" for r in rows)
        self.report["accepted_provider_replays_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "default_replay" for r in rows)
        self.report["process_count_scope"] = "Direct controlled subprocesses only; no historical or descendant process count inferred"
        self.report["current_runner_charge_ns"] = time.monotonic_ns() - self.start_ns
        self.report["current_runner_charge_seconds"] = seconds(self.report["current_runner_charge_ns"])
        self.report["charge_scope"] = "From bootstrap monotonic start to this observation; final JSON write and artifact upload excluded"
        prior = self.activation["prior_accounting"]
        self.report["prior_consumed_seconds"] = None
        self.report["all_research_seconds"] = None
        self.report["selected_known_lower_bound_seconds"] = format(
            Decimal(prior["selected_known_lower_bound_seconds"]) +
            Decimal(self.report["current_runner_charge_ns"]) / Decimal(10**9), "f")
        atomic_json(self.evidence / "LEAN_VERIFICATION.json", self.report)

