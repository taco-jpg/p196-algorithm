import hashlib
import json
import pathlib
import stat
import zipfile

ROOT = pathlib.Path(__file__).resolve().parent
SELECTED = [
    (18483190240, 17628780, "9f4ea039dc8ffdb865b5de8cdc50f5f5a851ab837044872737f7f0eb5f9a2fd4"),
    (18482796450, 660910, "f43465377aaa8f32e36f9145a32af74e0fc7b0e7e402b3fa808be5be7ac319dd"),
]


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    archives = []
    for artifact, size, digest in SELECTED:
        path = ROOT / ("p196-fresh54-%d.zip" % artifact)
        identity = pin(path.read_bytes())
        if identity["bytes"] != size or identity["sha256"] != digest:
            raise ValueError("Original archive identity: %d" % artifact)
        members = {}
        with zipfile.ZipFile(path) as archive:
            for member in archive.infolist():
                name = member.filename
                parts = name.split("/")
                if (not name or name.startswith("/") or "\\" in name or "\0" in name
                        or any(p in ("", ".", "..") for p in parts)
                        or name in members or member.is_dir() or member.flag_bits & 1):
                    raise ValueError("Unsafe or duplicate ZIP member: " + repr(name))
                mode = member.external_attr >> 16
                if stat.S_IFMT(mode) not in (0, stat.S_IFREG):
                    raise ValueError("Nonregular member: " + name)
                raw = archive.read(member)
                if len(raw) != member.file_size:
                    raise ValueError("Member length: " + name)
                members[name] = {"identity": pin(raw), "crc32": "%08x" % member.CRC,
                                 "mode": mode, "compressed_bytes": member.compress_size}
        archives.append({"artifact_id": artifact, "file_name": path.name,
                         "original_archive": identity, "member_count": len(members),
                         "expanded_bytes": sum(r["identity"]["bytes"] for r in members.values()),
                         "members": members})
    report = {"schema": "p196-fresh54-original-archive-integrity-v1",
              "status": "PASSED_ARCHIVE_IDENTITY_AND_ALL_MEMBER_CRC",
              "run": 53339131101, "attempt": 1, "archives": archives,
              "native_semantic_acceptance": False, "original_endpoint_reacquired": False}
    raw = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    (ROOT / "INTEGRITY.json").write_bytes(raw)
    print(json.dumps({"report": pin(raw), "archives": [
        {k: v for k, v in row.items() if k != "members"} for row in archives]}, indent=2))


if __name__ == "__main__":
    main()
