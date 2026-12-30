def emit_public_admitted_evidence(evidence, targets, provider_modules):
    """Read-only, optional transport after finalization; no gate or receipt edits."""
    import base64 as b64
    import hashlib as hh
    import json as jj
    import os as oo
    import re as rr
    import select as ss
    import stat as st
    import time as tt
    from urllib.parse import parse_qsl, urlsplit, urlunsplit

    PREFIX = b"P196_PUBLIC_EVIDENCE_V1 "
    MAX_BUNDLE, MAX_RECORD, RAW_CHUNK = 16 * 1024 * 1024, 600000, 32768
    deadline = tt.monotonic() + 10.0
    root_fd = output_fd = old_blocking = bundle_id = None
    secret_pattern = rr.compile(
        rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
        rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
        rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
        rb"(?:password|passwd|client_secret|access_token|private_key)"
        rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
    secret_keys = {"authorization", "proxy-authorization", "password", "passwd",
                   "secret", "token", "cookie", "access_token", "client_secret",
                   "private_key", "credentials"}

    def need(ok):
        if not ok:
            raise ValueError("PUBLIC_EXPORT_REJECTED")

    def remaining():
        seconds_left = deadline - tt.monotonic()
        need(seconds_left > 0)
        return seconds_left

    def pin(raw, mode=None):
        value = {"bytes": len(raw), "sha256": hh.sha256(raw).hexdigest(),
                 "git_blob_sha1": hh.sha1(
                     b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}
        if mode is not None:
            value["permissions"] = mode
        return value

    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result)
            result[key] = value
        return result

    def line(value):
        raw = PREFIX + jj.dumps(value, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii") + b"\n"
        need(len(raw) <= MAX_RECORD)
        return raw

    def open_root():
        path = oo.fspath(evidence)
        need(isinstance(path, str) and path.startswith("/") and len(path) <= 4096)
        parts = path.split("/")
        need(all(part not in (".", "..") for part in parts))
        flags = oo.O_RDONLY | oo.O_DIRECTORY | oo.O_NOFOLLOW | oo.O_CLOEXEC
        fd = oo.open("/", flags)
        try:
            for part in parts:
                if part:
                    nxt = oo.open(part, flags, dir_fd=fd)
                    oo.close(fd)
                    fd = nxt
            return fd
        except BaseException:
            oo.close(fd)
            raise

    def read_fixed(parts):
        need(parts and all(isinstance(p, str) and p not in ("", ".", "..") and
                           "/" not in p and "\0" not in p for p in parts))
        fd = oo.dup(root_fd)
        try:
            for part in parts[:-1]:
                nxt = oo.open(part, oo.O_RDONLY | oo.O_DIRECTORY |
                              oo.O_NOFOLLOW | oo.O_CLOEXEC, dir_fd=fd)
                oo.close(fd)
                fd = nxt
            leaf = oo.open(parts[-1], oo.O_RDONLY | oo.O_NOFOLLOW |
                           oo.O_CLOEXEC | oo.O_NONBLOCK, dir_fd=fd)
            try:
                before = oo.fstat(leaf)
                need(st.S_ISREG(before.st_mode) and 0 <= before.st_size <= MAX_BUNDLE)
                chunks, size = [], 0
                while True:
                    remaining()
                    chunk = oo.read(leaf, min(1024 * 1024, MAX_BUNDLE + 1 - size))
                    if not chunk:
                        break
                    chunks.append(chunk)
                    size += len(chunk)
                    need(size <= MAX_BUNDLE)
                after = oo.fstat(leaf)
                fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_mode")
                need(all(getattr(before, k) == getattr(after, k) for k in fields)
                     and size == before.st_size)
                return b"".join(chunks), st.S_IMODE(before.st_mode)
            finally:
                oo.close(leaf)
        finally:
            oo.close(fd)

    def is_signed(value):
        need(len(value) <= 32768)
        parsed = urlsplit(value)
        if parsed.scheme.lower() not in ("http", "https"):
            return False
        need(parsed.username is None and parsed.password is None)
        keys = [key.casefold() for key, _ in parse_qsl(parsed.query, keep_blank_values=True)]
        keys += [key.casefold() for key, _ in parse_qsl(parsed.fragment, keep_blank_values=True)]
        return any(key in {"sig", "signature", "token", "access_token", "jwt"} or
                   key.startswith(("x-amz-", "x-goog-")) for key in keys)

    def reject_credentials(raw):
        need(secret_pattern.search(raw) is None)
        for match in rr.finditer(rb"https?://[^\s\"'<>\\\x00-\x20]+", raw):
            need(not is_signed(match.group().decode("ascii", errors="strict")))

    def sanitize_receipt(original):
        text = original.decode("utf-8", errors="strict")
        receipt = jj.loads(text, object_pairs_hook=unique)
        replacements, changes = [], []
        for token in rr.finditer(r'"(?:[^"\\]|\\.)*"', text):
            value = jj.loads(token.group())
            if value.startswith(("http://", "https://")) and is_signed(value):
                parsed = urlsplit(value)
                public = urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
                changes.append({
                    "original_url_sha256": hh.sha256(value.encode("utf-8")).hexdigest(),
                    "original_url_bytes": len(value.encode("utf-8")),
                    "public_url": public,
                    "public_url_sha256": hh.sha256(public.encode("utf-8")).hexdigest(),
                    "removed_components": [key for key, present in
                                           (("query", parsed.query), ("fragment", parsed.fragment))
                                           if present],
                    "original_json_character_span": [token.start(), token.end()]})
                replacements.append((token.start(), token.end(), jj.dumps(public, ensure_ascii=True)))
        public_text = text
        for start, end, replacement in reversed(replacements):
            public_text = public_text[:start] + replacement + public_text[end:]
        raw = public_text.encode("utf-8")
        stack = [jj.loads(public_text, object_pairs_hook=unique)]
        while stack:
            value = stack.pop()
            if isinstance(value, dict):
                for key, item in value.items():
                    if key.casefold() in secret_keys:
                        need(item in (None, False, "", "[REDACTED]"))
                    stack.append(item)
            elif isinstance(value, list):
                stack.extend(value)
            elif isinstance(value, str):
                reject_credentials(value.encode("utf-8"))
        reject_credentials(raw)
        return receipt, raw, changes

    def check_pin(raw, mode, expected):
        actual = pin(raw, mode)
        need(all(actual[key] == expected[key] for key in ("bytes", "sha256", "permissions")))
        return actual

    def write_all(raw):
        view = memoryview(raw)
        while view:
            _, ready, _ = ss.select([], [output_fd], [], remaining())
            need(bool(ready))
            try:
                count = oo.write(output_fd, view)
            except BlockingIOError:
                continue
            need(count > 0)
            view = view[count:]

    try:
        need(isinstance(targets, list) and 1 <= len(targets) <= 8)
        names = [spec["module"] for spec in targets]
        need(len(set(names)) == len(names) and all(
            isinstance(name, str) and len(name) <= 200 and
            rr.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name)
            for name in names))
        need(not (set(names) & set(provider_modules)))
        root_fd = open_root()
        original, receipt_mode = read_fixed(("LEAN_VERIFICATION.json",))
        receipt, public, redactions = sanitize_receipt(original)
        need(receipt["target_order"] == names and
             receipt["final_input_integrity_errors"] == [] and
             receipt["runtime_inputs_unchanged"] is True and
             type(receipt["terminal_observed_unix_ns"]) is int and
             receipt["terminal_observed_unix_ns"] > 0 and
             receipt["provider_reconstruction_attempts"] == 0 and
             receipt["accepted_provider_stage_reruns_started"] == 0 and
             receipt["accepted_provider_replays_started"] == 0 and
             receipt["accepted_source_recompilations_started"] == 0 and
             receipt["provider_verification_is_repeated"] is False)
        admitted = receipt["accepted_modules"]
        need(isinstance(admitted, list) and
             admitted == receipt["component_verified_prefix"] and
             admitted == names[:len(admitted)])
        if not admitted:
            return
        components = receipt["modules"]
        need([row["module"] for row in components] == names)
        files = [{"path": "public/LEAN_VERIFICATION.redacted.json",
                  "role": "complete_public_receipt", "module": None,
                  "data": public, "identity": pin(public, receipt_mode)}]
        total_raw = len(public)
        for index, spec in enumerate(targets):
            module = spec["module"]
            if module not in admitted:
                continue
            component = components[index]
            need(component["accepted"] is True and
                 component["status"] == "PASS_COMPILE_DEFAULT_REPLAY_IMPORTED_AXIOMS_FULL_LITERAL_AUDIT" and
                 component["source_query_count"] == len(spec["source_queries"]) and
                 component["full_audit_query_count"] == len(spec["audit_queries"]) and
                 component["imported_axiom_query_count"] == len(spec["imported_axiom_queries"]) and
                 component["source_query_outputs"] == len(spec["source_queries"]) and
                 component["audit_query_outputs"] == len(spec["audit_queries"]) and
                 component["imported_axiom_query_outputs"] == len(spec["imported_axiom_queries"]) and
                 component["full_literal_declarations"] == spec["literal_declarations"])
            base = str(index + 1).zfill(2) + "_" + module
            for suffix, kind, query_status in (
                ("compile", "compile", "PASS_ALL_ORDERED_QUERIES"),
                ("default_same_object_replay", "default_replay", "NOT_EVALUATED"),
                ("imported_axiom_audit", "imported_axiom_audit", "PASS_ALL_ORDERED_QUERIES"),
                ("full_literal_audit", "full_literal_audit", "PASS_ALL_ORDERED_QUERIES")
            ):
                label = base + "_" + suffix
                stages = [row for row in receipt["stages"] if row["label"] == label]
                need(len(stages) == 1)
                stage = stages[0]
                need(stage["role"] == "leaf" and stage["kind"] == kind and
                     stage["status"] == "PASS" and type(stage["returncode"]) is int and
                     stage["returncode"] == 0 and stage["query_status"] == query_status and
                     stage["timed_out"] is False and stage["measured_cpu_overrun"] is False and
                     stage["measured_wall_overrun"] is False and
                     stage["output_limit_exceeded"] is False and
                     stage["protected_unchanged"] is True)
                path = "logs/" + label + ".log"
                need(stage["log"]["path"] == path)
                raw, mode = read_fixed(("logs", label + ".log"))
                got = check_pin(raw, mode, stage["log"])
                reject_credentials(raw)
                files.append({"path": path, "role": kind + "_log", "module": module,
                              "data": raw, "identity": got})
                total_raw += len(raw)
                need(total_raw <= MAX_BUNDLE)
            parts = module.split(".")
            path = "objects/" + "/".join(parts) + ".olean"
            objects = [row for row in receipt["generated_objects_preserved"]
                       if row["module"] == module]
            need(len(objects) == 1 and objects[0]["component_accepted"] is True and
                 objects[0]["path"] == path)
            raw, mode = read_fixed(tuple(["objects"] + parts[:-1] + [parts[-1] + ".olean"]))
            got = check_pin(raw, mode, objects[0])
            check_pin(raw, mode, component["compiled_object"])
            reject_credentials(raw)
            files.append({"path": path, "role": "admitted_leaf_object", "module": module,
                          "data": raw, "identity": got})
            total_raw += len(raw)
            need(total_raw <= MAX_BUNDLE)
        inventory = []
        for index, item in enumerate(files):
            count = max(1, (len(item["data"]) + RAW_CHUNK - 1) // RAW_CHUNK)
            inventory.append({"file_index": index, "path": item["path"],
                              "role": item["role"], "module": item["module"],
                              "chunk_count": count, **item["identity"]})
        manifest = {
            "schema": "p196-public-admitted-evidence-v1",
            "admitted_modules": admitted, "target_order": names,
            "original_receipt": pin(original, receipt_mode),
            "public_receipt": pin(public, receipt_mode),
            "receipt_redactions": redactions, "files": inventory,
            "file_count": len(files), "total_raw_bytes": total_raw,
            "total_chunks": sum(row["chunk_count"] for row in inventory),
            "maximum_wire_bundle_bytes": MAX_BUNDLE,
            "maximum_record_bytes": MAX_RECORD, "raw_chunk_bytes": RAW_CHUNK,
            "charge_scope": "Optional post-finalization transport; original receipt and charge scope unchanged.",
            "provider_file_exports": 0}
        manifest_raw = jj.dumps(manifest, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii")
        bundle_id = hh.sha256(manifest_raw).hexdigest()
        lines = [line({"event": "BEGIN", "bundle_id": bundle_id, "manifest": manifest})]
        for index, item in enumerate(files):
            raw = item["data"]
            for chunk_index in range(inventory[index]["chunk_count"]):
                chunk = raw[chunk_index * RAW_CHUNK:(chunk_index + 1) * RAW_CHUNK]
                lines.append(line({
                    "event": "CHUNK", "bundle_id": bundle_id, "file_index": index,
                    "chunk_index": chunk_index, "chunk_count": inventory[index]["chunk_count"],
                    "file_bytes": len(raw), "file_sha256": item["identity"]["sha256"],
                    "file_git_blob_sha1": item["identity"]["git_blob_sha1"],
                    "raw_bytes": len(chunk), "raw_sha256": hh.sha256(chunk).hexdigest(),
                    "base64": b64.b64encode(chunk).decode("ascii")}))
        wire_before_end = sum(map(len, lines))
        stream_hash = hh.sha256()
        for record in lines:
            stream_hash.update(record)
        lines.append(line({
            "event": "END", "bundle_id": bundle_id, "manifest_sha256": bundle_id,
            "files": len(files), "chunks": manifest["total_chunks"],
            "wire_bytes_before_end": wire_before_end,
            "stream_sha256_before_end": stream_hash.hexdigest()}))
        need(sum(map(len, lines)) <= MAX_BUNDLE)
        remaining()
        output_fd = oo.dup(1)
        old_blocking = oo.get_blocking(output_fd)
        oo.set_blocking(output_fd, False)
        for record in lines:
            write_all(record)
    except Exception as error:
        # Preserve the runner's existing external cancellation signal semantics.
        if type(error).__name__ == "StoppedBySignal":
            raise
        # No exception text, private URL, receipt fragment or source bytes are printed.
        try:
            if output_fd is None:
                output_fd = oo.dup(1)
                old_blocking = oo.get_blocking(output_fd)
                oo.set_blocking(output_fd, False)
            write_all(line({"event": "FAILED", "bundle_id": bundle_id,
                            "reason": "OPTIONAL_EXPORT_NOT_COMPLETED"}))
        except Exception as fallback_error:
            if type(fallback_error).__name__ == "StoppedBySignal":
                raise
    finally:
        if output_fd is not None:
            try:
                try:
                    if old_blocking is not None:
                        oo.set_blocking(output_fd, old_blocking)
                finally:
                    oo.close(output_fd)
            except OSError:
                pass
        if root_fd is not None:
            try:
                oo.close(root_fd)
            except OSError:
                pass

