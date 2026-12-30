import base64
import hashlib
import json
import os
import pathlib
import stat
import zlib

ROOT = pathlib.Path("/workspace/scratch/2fda1e9ac317/cap-pzero-aone001/transport002")
INTENT = ROOT / "intent.json"

def identity(data):
    header = b"blob " + str(len(data)).encode("ascii") + b"\x00"
    return {"blob": hashlib.sha1(header + data).hexdigest(), "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}

def dump(value):
    return (json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")

def exclusive_write(path, data):
    fd = os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o444)
    with os.fdopen(fd, "wb") as handle:
        handle.write(data)
        handle.flush()
        os.fsync(handle.fileno())

def main():
    intent_bytes = INTENT.read_bytes()
    intent = json.loads(intent_bytes)
    if (ROOT / "result.json").exists():
        raise SystemExit("ALREADY_COMPLETE: read the sealed result; never re-encode.")
    if any(ROOT.glob("member-*.started.json")):
        raise SystemExit("PRIOR_START_EXISTS: inspect durable state; never restart encoding.")
    assert len(intent["members"]) == 1
    inputs = []
    for row in intent["members"]:
        obj = pathlib.Path(row["object_path"])
        src = pathlib.Path(row["source_path"])
        for path in (obj, src):
            info = path.lstat()
            assert stat.S_ISREG(info.st_mode) and info.st_nlink == 1
            assert stat.S_IMODE(info.st_mode) & 0o222 == 0
        assert identity(obj.read_bytes()) == row["object"]
        assert identity(src.read_bytes()) == row["source"]
        inputs.append(row)
    start = {"schema": "p196.native-transport.started.v1", "intent": identity(intent_bytes), "members": 1,
             "state": "ENCODING_STARTED", "prior_encodings": 0}
    exclusive_write(ROOT / "started.json", dump(start))
    rows = []
    for index, row in enumerate(inputs):
        marker = {"module": row["module"], "source": row["source"], "object": row["object"],
                  "state": "ENCODING_STARTED", "zlib_calls_before": 0, "base64_calls_before": 0}
        exclusive_write(ROOT / ("member-%02d.started.json" % index), dump(marker))
        data = pathlib.Path(row["object_path"]).read_bytes()
        assert identity(data) == row["object"]
        compressed = zlib.compress(data, 9)
        exclusive_write(ROOT / ("member-%02d.zlib" % index), compressed)
        encoded = base64.b64encode(compressed)
        exclusive_write(ROOT / ("member-%02d.base64.txt" % index), encoded)
        packet = {"schema": "p196.native-olean-transport.v1", "module": row["module"], "role": "object",
                  "source": row["source"], "raw": row["object"], "compression": "zlib", "compression_level": 9,
                  "encoding": "base64", "compressed": identity(compressed), "encoded": identity(encoded),
                  "payload": encoded.decode("ascii")}
        packet_bytes = dump(packet)
        packet_path = ROOT / ("member-%02d.json" % index)
        exclusive_write(packet_path, packet_bytes)
        assert packet_path.read_bytes() == packet_bytes
        assert identity(pathlib.Path(row["object_path"]).read_bytes()) == row["object"]
        assert identity(pathlib.Path(row["source_path"]).read_bytes()) == row["source"]
        assert len(packet_bytes) <= 2097152
        receipt = {"module": row["module"], "source": row["source"], "raw_object": row["object"],
                   "packet": identity(packet_bytes), "packet_path": str(packet_path),
                   "compressed": identity(compressed), "encoded": identity(encoded),
                   "start_marker": identity(dump(marker)), "zlib_calls": 1, "base64_calls": 1,
                   "decompression_calls": 0, "base64_decode_calls": 0,
                   "input_unchanged": True, "status": "ENCODED_ONCE_LOCAL_EXACT"}
        exclusive_write(ROOT / ("member-%02d.result.json" % index), dump(receipt))
        rows.append(receipt)
        print(json.dumps({"member": index, "module": row["module"], "packet": receipt["packet"]}), flush=True)
    result = {"schema": "p196.pzero-aone-next.one-native-object-transport-result.v1",
              "owner": "/root/cap_analysis", "status": "ONE_ENCODED_ONCE_LOCAL_EXACT_PUBLICATION_PENDING",
              "intent": identity(intent_bytes), "driver": identity(pathlib.Path(__file__).read_bytes()),
              "members": rows, "counts": {"members": len(rows), "raw_object_bytes": sum(r["raw_object"]["bytes"] for r in rows),
                  "compressed_bytes": sum(r["compressed"]["bytes"] for r in rows),
                  "encoded_bytes": sum(r["encoded"]["bytes"] for r in rows),
                  "packet_bytes": sum(r["packet"]["bytes"] for r in rows),
                  "zlib_calls": len(rows), "base64_calls": len(rows), "decompression_calls": 0, "base64_decode_calls": 0,
                  "old_object_reads": 0, "source_encodings": 0, "strict_repeats": 0, "replay_repeats": 0},
              "all_originals_unchanged": True, "existing_native_gates_reused": intent["official_gates"]}
    exclusive_write(ROOT / "result.json", dump(result))
    print(json.dumps({"result": identity(dump(result)), "counts": result["counts"]}), flush=True)

if __name__ == "__main__":
    main()
