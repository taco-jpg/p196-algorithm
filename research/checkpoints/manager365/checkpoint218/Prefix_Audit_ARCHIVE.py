from pathlib import Path
import datetime, hashlib, json, os, shutil, sys, time

C = json.loads("{\"B\":\"/workspace/scratch/p196-manager365-native-recovery/genuine-prefix-replay-continuation217\",\"plan\":{\"git_blob\":\"4a716dfa071e1b81773a8a90ccd15dd20b57b34d\",\"bytes\":34215,\"sha256\":\"5a09315188738105ca2294af449c3c0f350ecc863a9d79d1a2a6c08a1c7a6ee2\"},\"runner\":{\"git_blob\":\"40d508e463f8b8720436de16645dce01e751148c\",\"bytes\":21037,\"sha256\":\"79bd07de4841d6ddd379a93c68bb00d6c3878245f5b9e4db03523e3dcb0e223b\"},\"input\":{\"git_blob\":\"fcda4fb4153211150f106afe53660492008f6eb3\",\"bytes\":83251,\"sha256\":\"bddb609041411b1ee80db7ef6353cfaa234a56a29cd5a25e19c60e2e7f631402\"},\"global_ACT\":{\"bytes\":3569,\"sha256\":\"4e6eeea4a15e71d27e611a46cf13c0480d74222aa9fd25b77f2ecb6816145b5d\",\"git_blob\":\"f01de10888d92a5dda0730336fd441628d987133\",\"literal_readback\":true,\"repository\":\"taco-jpg/p196-algorithm\"},\"replay_ACK\":{\"bytes\":3368,\"sha256\":\"37a661eeb713a481395f44fb36b32b0a7f5c0088a12a3bd5ff8f4d90b021fa0e\",\"git_blob\":\"ec8ad57ee8365db6163fcbf0e7fe25160d14dbf1\",\"literal_readback\":true,\"repository\":\"taco-jpg/p196-algorithm\"},\"original_PRELAUNCH\":{\"bytes\":15391,\"sha256\":\"bf476c9c5da213c97c23990d02eb6475e6b6f8220978585da225e78797dd1a4b\",\"git_blob\":\"8386d8a50546f4090a39907b874827650900385e\",\"literal_readback\":true,\"repository\":\"taco-jpg/p196-algorithm\"},\"original_complete\":{\"bytes\":123995,\"sha256\":\"03bff8334896cbd1da686e4fc19f8477790f5ca158d3115307eeeaf9351220ab\",\"git_blob\":\"9f290bc6b4a8402764e8272d6fd9835fdfdda424\",\"literal_readback\":true,\"repository\":\"taco-jpg/p196-algorithm\"},\"terminal_transport\":{\"bytes\":1264,\"sha256\":\"e6a7cb821afbfb180ea3052ea01092c540fabc19dba1096e6a39d60725a02d11\",\"git_blob\":\"a992ab00840bdea434b0883974d24154d45be5d2\",\"literal_readback\":true,\"repository\":\"taco-jpg/p196-algorithm\"},\"original_stage_authorization\":{\"bytes\":2560,\"sha256\":\"f0d6c498d9f3d7bf39116710c566729649decd7973aa5dfa562e398e1a1b732d\",\"git_blob\":\"ecfdc95f5fd785ad96692bb1e6e8371d8e2d74c7\",\"literal_readback\":true,\"repository\":\"taco-jpg/p196-algorithm\"},\"original_stage_publication\":{\"bytes\":229,\"sha256\":\"45c844e1ca5dfae59a2edff062981256c6a59523baf744a13198dac9397ddf8e\",\"git_blob\":\"5354320fdc90dd1f89a03288863c38796072f54b\"},\"disk_evidence\":{\"bytes\":18126,\"sha256\":\"db834cfb080ec675316f9207cc9ea7f8f57bb9ced3b31bbd2a0bb1a199dc53aa\",\"git_blob\":\"c62163790bdac2792ae10d3e68fc8349fb5082fc\"},\"active\":553.2166837920026,\"cleanup\":0.12469721000024947,\"moves\":[{\"from\":\"attempts/03\",\"to\":\"attempt\",\"expected_files\":[{\"name\":\"PRELAUNCH.json\",\"identity\":{\"bytes\":15391,\"sha256\":\"bf476c9c5da213c97c23990d02eb6475e6b6f8220978585da225e78797dd1a4b\",\"git_blob\":\"8386d8a50546f4090a39907b874827650900385e\"}}]},{\"from\":\"stage_custody/stages/03\",\"to\":\"stage_custody\",\"expected_files\":[{\"name\":\"COMPLETE_STAGE.json\",\"identity\":{\"bytes\":123995,\"sha256\":\"03bff8334896cbd1da686e4fc19f8477790f5ca158d3115307eeeaf9351220ab\",\"git_blob\":\"9f290bc6b4a8402764e8272d6fd9835fdfdda424\",\"literal_readback\":true,\"repository\":\"taco-jpg/p196-algorithm\"}}]},{\"from\":\"stage_authorizations/03.json\",\"to\":\"03.original_authority.json\",\"identity\":{\"bytes\":2560,\"sha256\":\"f0d6c498d9f3d7bf39116710c566729649decd7973aa5dfa562e398e1a1b732d\",\"git_blob\":\"ecfdc95f5fd785ad96692bb1e6e8371d8e2d74c7\"}},{\"from\":\"stage_authorizations/03.publication.json\",\"to\":\"03.original_authority.publication.json\",\"identity\":{\"bytes\":229,\"sha256\":\"45c844e1ca5dfae59a2edff062981256c6a59523baf744a13198dac9397ddf8e\",\"git_blob\":\"5354320fdc90dd1f89a03288863c38796072f54b\"}}]}")
B = Path(C["B"])
D = B / "control_recovery"
H = B / "preflight_history" / "audit03_9f290bc6"
KEYS = ("bytes", "sha256", "git_blob")

def ident(p):
    raw = p.read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def same(a, b):
    return all(a[k] == b[k] for k in KEYS)

def read_bound(p, expected):
    assert p.is_file() and not p.is_symlink(), str(p)
    assert same(ident(p), expected), str(p)
    return json.loads(p.read_bytes())

def published(p):
    x = json.loads(p.read_bytes())
    pub = json.loads(p.with_name(p.stem + ".publication.json").read_bytes())
    assert pub["literal_readback"] is True and same(ident(p), pub), str(p)
    return x, ident(p)

def sync_dir(p):
    fd = os.open(p, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def write_new(p, raw):
    assert not p.exists() and not p.is_symlink(), str(p)
    with p.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    sync_dir(p.parent)

def save(p, value):
    write_new(p, (json.dumps(value, indent=2) + "\n").encode())

def validate_tree(p, move):
    assert p.is_dir() and not p.is_symlink(), str(p)
    assert sorted(q.name for q in p.iterdir()) == sorted(x["name"] for x in move["expected_files"]), str(p)
    for x in move["expected_files"]:
        q = p / x["name"]
        assert q.is_file() and not q.is_symlink() and same(ident(q), x["identity"]), str(q)

def main():
    assert sys.argv[1:] == ["--apply"], "Explicit reviewed --apply required"
    assert Path(__file__).resolve().parent == D.resolve()
    R, rid = published(D / "RECOVERY03_AUTHORITY.json")
    A, aid = published(D / "RECOVERY03_NEXT_STAGE_AUTHORITY.json")
    assert R["authorized"] is True and R["kind"] == "EXPLICIT_ACKNOWLEDGED_REPLAY_AUDIT_PREFLIGHT_RECOVERY"
    assert R["issuer_manager"] == 769 and R["executing_worker"] == 392
    assert same(R["archive_script"], ident(Path(__file__)))
    peer, peer_id = published(D / "RECOVERY03_PEER_REVIEW.json")
    assert same(R["independent_no_spawn_review"], peer_id)
    P = read_bound(B / "NATIVE_PLAN.json", C["plan"])
    G = read_bound(B / "ACTIVATION.json", C["global_ACT"])
    read_bound(B / "INPUT.json", C["input"])
    assert same(ident(B / "RUN_NATIVE.py"), C["runner"])
    ack = read_bound(B / "stage_acknowledgements/02.json", C["replay_ACK"])
    pre = read_bound(B / "attempts/03/PRELAUNCH.json", C["original_PRELAUNCH"])
    capsule = read_bound(B / "stage_custody/stages/03/COMPLETE_STAGE.json", C["original_complete"])
    terminal = read_bound(D / "ORIGINAL03_TERMINAL.json", C["terminal_transport"])
    disk = read_bound(D / "DISK_RECOVERY.json", C["disk_evidence"])
    assert P["continuation_mode"] == G["continuation_mode"] == "replay_audit"
    assert [x["id"] for x in P["jobs"]] == ["02", "03"]
    assert [x["kind"] for x in P["jobs"]] == ["official_default_replay", "full_imported_audit"]
    assert P["cwd"] == str(B) and P["source"]["git_blob"] == "52a500bf4b1e545750f20d95b9ac075c88a6fa91"
    assert P["audit"]["git_blob"] == "d4ec11f77c93c0528ffd1e4b1598de070981a7dd"
    assert [x["origin"]["git_blob"] for x in P["support"] if x.get("reused_current_module")] == [
        "cdca642eb7470e6c33c76748d03d78c516839f87", "9feac2aa43c8d585386dc88a48d4ce94c59b379a"]
    assert ack["stage_status"] == "PASS" and ack["stage_id"] == "02" and ack["ordinal"] == 0
    assert ack["cumulative_active_seconds"] == R["prior_active"] == C["active"]
    assert ack["cumulative_cleanup_seconds"] == R["prior_cleanup"] == C["cleanup"]
    assert R["calls"] == {"compile": 0, "default_same_object_replay": 0, "full_imported_audit": 1}
    assert R["bounds"] == A["per_target_bounds"] == P["bounds"]
    assert (P["bounds"]["module_active_seconds"], P["bounds"]["module_cleanup_seconds"], P["bounds"]["replay_seconds"]) == (650, 5, 180)
    for key in ("taskId", "agentNumber", "owner", "fence"):
        assert R["task"][key] == A["task"][key] == G["task"][key]
    assert R["task"]["status"] == A["task"]["status"] == "active"
    assert R["task"]["resultEventId"] is None and A["task"]["resultEventId"] is None
    assert time.time() * 1000 < min(R["task"]["expiresAt"], A["task"]["expiresAt"])
    for name in ("global_ACT", "replay_ACK", "no_spawn_complete", "terminal_transport", "original_PRELAUNCH", "disk_evidence"):
        ck = "original_complete" if name == "no_spawn_complete" else name
        assert same(R[name], C[ck]), name
    assert R["plan_git_blob"] == C["plan"]["git_blob"] and R["runner_git_blob"] == C["runner"]["git_blob"]
    assert same(R["next_stage_authorization"], aid)
    assert A["authorized"] is True and A["execution_protocol"] == "DURABLE_ACKNOWLEDGED_STAGE_V1"
    assert A["stage_id"] == "03" and A["ordinal"] == 1 and A["job"] == P["jobs"][1]
    assert same(A["global_ACT"], C["global_ACT"]) and same(A["recovery_envelope"], G["recovery_envelope"])
    assert A["plan_git_blob"] == C["plan"]["git_blob"] and A["runner_git_blob"] == C["runner"]["git_blob"]
    assert same(A["previous_ack"], C["replay_ACK"])
    assert A["charged_before_active"] == C["active"] and A["charged_before_cleanup"] == C["cleanup"]
    assert pre["job"] == P["jobs"][1] and same(pre["activation"], C["global_ACT"])
    assert pre["spent_before"] == C["active"] and pre["cleanup_before"] == C["cleanup"]
    assert capsule["stage_id"] == "03" and capsule["job"] == P["jobs"][1]
    assert capsule["original_started"] is capsule["original_process_outcome"] is capsule["original_stage_result"] is None
    assert capsule["new_products"] == [] and capsule["original_json_decode_errors"] == {}
    assert same(capsule["stage_authorization"], C["original_stage_authorization"])
    assert same(capsule["record_identities"]["PRELAUNCH.json"], C["original_PRELAUNCH"])
    assert all(v is None for k, v in capsule["record_identities"].items() if k != "PRELAUNCH.json")
    assert terminal["terminal"] is True and terminal["responses"][-1]["exit_code"] == 1
    assert terminal["native_process_started"] is False
    assert terminal["command"]["cmd"] == "python RUN_NATIVE.py run_stage 03" and terminal["command"]["workdir"] == str(B)
    assert "INSUFFICIENT_FREE_SPACE_BEFORE_NATIVE_STAGE" in terminal["responses"][-1]["output"]
    assert all("P196_STAGE_STARTED_V1" not in x.get("output", "") for x in terminal["responses"])
    assert disk["status"] == "COMPLETE" and disk["native_calls"] == 0 and disk["native_pins_unchanged"] is True
    assert disk["original_paths_preserved"] is True and disk["source_proof_or_project_provider_edits"] == 0
    assert R["minimum_free_bytes"] == 134217728 and R["observed_free_bytes"] >= 134217728
    observed_free = shutil.disk_usage(B).free
    assert observed_free >= 134217728, ("INSUFFICIENT_FREE_SPACE_BEFORE_ARCHIVE", observed_free)
    assert sorted(p.name for p in (B / "attempts").iterdir()) == ["02", "03"]
    assert not (B / "NATIVE_RESULT.json").exists() and not (B / "stage_acknowledgements/03.json").exists()
    assert all(not Path(p).exists() for p in P["jobs"][1]["outputs"])
    assert not H.exists() and not H.is_symlink()
    for move in C["moves"]:
        p = B / move["from"]
        if "expected_files" in move:
            validate_tree(p, move)
        else:
            assert p.is_file() and not p.is_symlink() and same(ident(p), move["identity"]), str(p)
    H.parent.mkdir(exist_ok=True)
    H.mkdir()
    save(H / "INTENT.json", {"schema": "p196-prefix217-audit03-metadata-archive-intent",
         "recovery_authority": rid, "next_stage_authorization": aid, "moves": C["moves"],
         "global_ACT": C["global_ACT"], "prior_active": C["active"], "prior_cleanup": C["cleanup"],
         "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "native_calls": 0})
    moved = []
    try:
        for move in C["moves"]:
            src, dst = B / move["from"], H / move["to"]
            os.rename(src, dst)
            sync_dir(src.parent)
            sync_dir(H)
            moved.append(move["from"])
            if "expected_files" in move:
                validate_tree(dst, move)
            else:
                assert same(ident(dst), move["identity"])
        for name in ("RECOVERY03_NEXT_STAGE_AUTHORITY.json", "RECOVERY03_NEXT_STAGE_AUTHORITY.publication.json"):
            dest = B / "stage_authorizations" / ("03.json" if name.endswith("AUTHORITY.json") else "03.publication.json")
            write_new(dest, (D / name).read_bytes())
        assert same(ident(B / "stage_authorizations/03.json"), aid)
        assert sorted(p.name for p in (B / "attempts").iterdir()) == ["02"]
        assert same(ident(B / "stage_acknowledgements/02.json"), C["replay_ACK"])
        assert all(not Path(p).exists() for p in P["jobs"][1]["outputs"])
        receipt = {"schema": "p196-prefix217-audit03-metadata-archive-receipt",
          "status": "ARCHIVED_NO_SPAWN_ORIGINALS", "global_ACT": C["global_ACT"],
          "plan_git_blob": C["plan"]["git_blob"], "original_PRELAUNCH": C["original_PRELAUNCH"],
          "original_complete": C["original_complete"], "original_stage_authorization": C["original_stage_authorization"],
          "disk_evidence": C["disk_evidence"], "recovery_authority": rid, "next_stage_authorization": aid,
          "independent_no_spawn_review": peer_id, "archive_script": ident(Path(__file__)),
          "moved_sources": moved, "moves": C["moves"], "remaining_attempt_ids": ["02"],
          "observed_free_bytes": observed_free, "free_after_bytes": shutil.disk_usage(B).free,
          "active_before": C["active"], "cleanup_before": C["cleanup"], "native_calls": 0,
          "completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
        save(D / "ARCHIVE_RECEIPT.json", receipt)
        print(json.dumps({"status": receipt["status"], "receipt": ident(D / "ARCHIVE_RECEIPT.json"),
                          "moved_sources": moved, "native_calls": 0}), flush=True)
    except BaseException as e:
        save(H / "ERROR.json", {"status": "INCOMPLETE_METADATA_ARCHIVE_NO_NATIVE",
             "moved_sources": moved, "error": repr(e), "native_calls": 0,
             "automatic_retry_authorized": False})
        raise

if __name__ == "__main__":
    main()
