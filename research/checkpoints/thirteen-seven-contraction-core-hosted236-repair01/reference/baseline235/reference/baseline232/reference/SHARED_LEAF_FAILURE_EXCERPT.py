def emit_leaf_failure_excerpt(report, evidence):
    """Best-effort Actions visibility only; original full logs remain mandatory."""
    try:
        statuses = {"FAILED_ACTUAL_STAGE", "FAILED_QUERY_VALIDATION",
                    "FAILED_SUBPROCESS_EXCEPTION"}
        for row in report.get("stages", []):
            label, status = row.get("label"), row.get("status")
            if row.get("role") != "leaf" or status not in statuses:
                continue
            if not isinstance(label, str) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,200}", label):
                continue
            code = row.get("returncode")
            if not isinstance(code, int) or isinstance(code, bool):
                code = None
            ns = row.get("stage_elapsed_ns")
            if not isinstance(ns, int) or isinstance(ns, bool) or ns < 0:
                ns = None
            charge = row.get("stage_elapsed_seconds")
            if not isinstance(charge, str) or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", charge):
                charge = None
            log = evidence / "logs" / (label + ".log")
            try:
                with log.open("rb") as stream:
                    raw = stream.read(16 * 1024)
                text = raw.decode("utf-8", errors="replace")
            except OSError:
                raw, text = b"", "[LEAF_LOG_UNAVAILABLE]"
            safe_lines = []
            for line in text.splitlines():
                if re.search(r"(?i)(authorization|bearer|BEGIN .*PRIVATE KEY|"
                             r"(?:password|passwd|credentials?|secret|token|cookie|"
                             r"access[_ -]?key|private[_ -]?key)\s*[:=]|"
                             r"gh[pousr]_[A-Za-z0-9]|github_pat_|AKIA[0-9A-Z]{16})", line):
                    safe_lines.append("[REDACTED_SENSITIVE_LINE]")
                else:
                    safe_lines.append(re.sub(r"(?i)[a-z][a-z0-9+.-]*://\S+",
                                             "[REDACTED_URL]", line))
            safe_text = "\n".join(safe_lines)
            total = row.get("log", {}).get("bytes")
            if not isinstance(total, int) or isinstance(total, bool) or total < 0:
                total = None
            summary = {"status": status, "label": label, "returncode": code,
                       "charge_scope": "closed_leaf_stage",
                       "stage_elapsed_ns": ns, "stage_elapsed_seconds": charge,
                       "source_log_bytes_read": len(raw), "source_log_bytes_total": total}
            def rendered(count):
                item = {**summary, "log_excerpt": safe_text[:count],
                        "excerpt_truncated": count < len(safe_text) or
                        (total is not None and total > len(raw))}
                return "P196_LEAF_FAILURE " + json.dumps(
                    item, ensure_ascii=True, sort_keys=True).replace("::", "\\u003a\\u003a")
            low, high = 0, len(safe_text)
            while low < high:
                middle = (low + high + 1) // 2
                if len(rendered(middle).encode("ascii")) + 1 <= 16 * 1024:
                    low = middle
                else:
                    high = middle - 1
            message = rendered(low)
            if len(message.encode("ascii")) + 1 <= 16 * 1024:
                print(message, flush=True)
            return
    except Exception:
        # Visibility cannot change gate results, cleanup, original logs or admission.
        return

