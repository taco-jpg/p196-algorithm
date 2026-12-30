def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    evidence = root / "evidence"
    run = None
    try:
        activation_raw = (evidence / "control/ACTIVATION.json").read_bytes()
        bootstrap_raw = (evidence / "control/BOOTSTRAP.json").read_bytes()
        activation, bootstrap = unique_json(activation_raw), unique_json(bootstrap_raw)
        validate_activation(activation, Path(__file__).resolve())
        closure_raw = (evidence / "control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_bytes()
        custody_raw = (evidence / "control/SELECTED129_DEPENDENCY_PLAN.json").read_bytes()
        review_raw = (evidence / "control/CURRENT_CONTROL_REVIEW.json").read_bytes()
        bind_raw(closure_raw, tuple(activation["closed_manifest_pin"]), "Closed accepted-object manifest")
        bind_raw(custody_raw, PHYSICAL_CUSTODY, "Pinned literal selected129 accepted dependency plan")
        require(git_blob_sha1(custody_raw) == PHYSICAL_CUSTODY_GIT, "Physical custody Git pin changed")
        bind_raw(review_raw, tuple(activation["current_control_review_pin"]), "Current genuine control review")
        source_review_raw = (evidence / "control/CURRENT_SOURCE_REVIEW.json").read_bytes()
        bind_raw(source_review_raw, tuple(activation["current_source_review_pin"]), "Current exact B3410 source review")
        closure, custody = unique_json(closure_raw), unique_json(custody_raw)
        validate_closed_manifest(closure, custody)
        exact_write(evidence / "control/ACTIVATION_CONSUMED.json",
                    (json.dumps({"activation_id": activation["activation_id"],
                                 "actual_commit": os.environ["GITHUB_SHA"],
                                 "run_id": os.environ["GITHUB_RUN_ID"],
                                 "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                                 "consumed_unix_ns": time.time_ns(),
                                 "activation_sha256": sha_bytes(activation_raw)},
                                indent=2) + "\n").encode())
        run = Run(root, activation, bootstrap, closure, custody)
        def interrupted(signum, _frame):
            if run.active_pid is not None:
                run.stop_group(run.active_pid, signal.SIGKILL)
            raise StoppedBySignal("Parent received signal " + str(signum))
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        run.execute()
    except BaseException as error:
        failure = {"status": "FAILED_ATTEMPT_PREFIX_REQUIRES_FINAL_BINDINGS",
                   "error_type": type(error).__name__, "error": str(error),
                   "traceback": traceback.format_exc(), "observed_unix_ns": time.time_ns()}
        atomic_json(evidence / "FAILURE.json", failure)
        if run is not None:
            run.report["failure"] = failure
            run.save()
        else:
            failure["status"] = "FAILED_PREACTIVATION_NO_NATIVE"
            atomic_json(evidence / "PREACTIVATION_FAILURE.json", failure)
        raise
    finally:
        if run is not None:
            emit_leaf_failure_excerpt(run.report, evidence)
            complete = run.finalize()
            try:
                emit_public_admitted_evidence(
                    evidence, TARGETS,
                    [row["module"] for row in run.closure["rows"]])
            except Exception as export_error:
                if type(export_error).__name__ == "StoppedBySignal":
                    raise
            if not complete and "failure" not in run.report:
                raise VerificationError("Final input binding rejected complete component admission")

if __name__ == "__main__":
    main()
