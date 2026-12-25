#!/usr/bin/env python3
"""Download three exact existing archives for saved-value recovery only."""
from pathlib import Path
import argparse, base64, hashlib, json, os, subprocess, time, traceback

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def checked(path, size, expected):
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_size == size and digest(path) == expected

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    assert not __import__("sys").flags.optimize
    pins = Path(args.pins).resolve(strict=True)
    proposal = json.loads(pins.read_text())
    assert digest(pins) == os.environ["E8_DATA_PINS_SHA256"]
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_REF_NAME"] == proposal["branch"]
    checked(Path(__file__).resolve(), proposal["controller"]["bytes"], proposal["controller"]["sha256"])
    inputs = Path(proposal["input_pins"]["path"])
    checked(inputs, proposal["input_pins"]["bytes"], proposal["input_pins"]["sha256"])
    spec = json.loads(inputs.read_text())
    assert [a["key"] for a in spec["archives"]] == ["hosted", "depth4", "depth57"]
    out = Path(args.out).absolute()
    assert not os.path.lexists(out)
    out.mkdir(parents=True)
    record = {"schema": 1, "status": "STARTED", "source_commit": os.environ["GITHUB_SHA"],
              "run": os.environ["GITHUB_RUN_ID"], "attempt": 1,
              "producer_executed": False, "compiler_or_checker_invoked": False,
              "graph_or_SCC_query": False, "archives": {}, "started_unix_seconds": time.time()}
    began = time.monotonic()
    try:
        for item in spec["archives"]:
            key = item["key"]
            entry = {"status": "STARTED", "expected_bytes": item["bytes"],
                     "expected_sha256": item["sha256"], "commands": []}
            record["archives"][key] = entry
            target = out / (key + ".zip")
            if key == "hosted":
                endpoint = "repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(item["artifact_id"]) + "/zip"
                with target.open("xb") as stream, (out / "hosted.stderr.log").open("xb") as err:
                    result = subprocess.run(["gh", "api", endpoint], stdout=stream, stderr=err, timeout=300, check=False)
                entry["commands"].append({"endpoint": endpoint, "exit_code": result.returncode})
                assert result.returncode == 0
            else:
                parts = ([{"git_blob_sha": item["git_blob"], "bytes": item["bytes"],
                           "sha256": item["sha256"]}] if key == "depth4" else item["parts"])
                entry["parts"] = []
                with target.open("xb") as target_stream:
                    for index, part in enumerate(parts):
                        endpoint = "repos/taco-jpg/p196-algorithm/git/blobs/" + part["git_blob_sha"]
                        with (out / (key + "-" + str(index) + ".stderr.log")).open("xb") as err:
                            result = subprocess.run(["gh", "api", endpoint], stdout=subprocess.PIPE,
                                                    stderr=err, timeout=120, check=False)
                        entry["commands"].append({"endpoint": endpoint, "exit_code": result.returncode})
                        assert result.returncode == 0
                        response = json.loads(result.stdout)
                        assert response["sha"] == part["git_blob_sha"]
                        assert response["encoding"] == "base64" and response["size"] == part["bytes"]
                        raw = base64.b64decode("".join(response["content"].split()), validate=True)
                        assert len(raw) == part["bytes"] and hashlib.sha256(raw).hexdigest() == part["sha256"]
                        target_stream.write(raw)
                        entry["parts"].append({"blob": part["git_blob_sha"], "bytes": len(raw), "sha256": part["sha256"]})
            checked(target, item["bytes"], item["sha256"])
            target.chmod(0o444)
            entry.update(status="PASS_EXACT_ARCHIVE_BYTES", bytes=target.stat().st_size,
                         sha256=digest(target), path=target.name)
        checked(inputs, proposal["input_pins"]["bytes"], proposal["input_pins"]["sha256"])
        checked(Path(__file__).resolve(), proposal["controller"]["bytes"], proposal["controller"]["sha256"])
        assert digest(pins) == os.environ["E8_DATA_PINS_SHA256"]
        record["status"] = "PASS_THREE_EXACT_EXISTING_ARCHIVES"
    except BaseException as error:
        record.update(status="FAILED", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        record["elapsed_seconds"] = time.monotonic() - began
        (out / "DOWNLOADS.json").write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps({"status": record["status"], "archives": len(record["archives"])}), flush=True)

if __name__ == "__main__":
    main()
