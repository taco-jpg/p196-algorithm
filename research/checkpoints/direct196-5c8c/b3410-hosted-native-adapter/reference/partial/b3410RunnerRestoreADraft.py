    def physical_carrier(self, pin):
        key = pin["git_blob"]
        if not hasattr(self, "carrier_cache"):
            self.carrier_cache = {}
        if key not in self.carrier_cache:
            exact = {p["pin"]["git_blob"]: p["pin"] for p in self.closure["physical_git_inputs"]}
            require(key in exact and core_pin(exact[key]) == core_pin(pin),
                    "Unselected physical carrier")
            destination = self.work / "carriers" / (key + ".bin")
            raw = self.fetch_source(os.environ["GITHUB_SHA"],
                    PACKET + "/carriers/git/" + key + ".bin", destination,
                    (pin["bytes"], pin["sha256"]))
            bind_identity(raw, pin, "unchanged physical Git carrier")
            self.carrier_cache[key] = raw
        return self.carrier_cache[key]

    def original_actions_archive(self):
        if hasattr(self, "original_archive_path"):
            return self.original_archive_path
        spec = self.closure["archives"]["original334_actions"]
        self.check_lease()
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9, "No archive setup time remains")
        token = os.environ.get("B3410_ACTIONS_TOKEN")
        require(isinstance(token, str) and bool(token), "Normal Actions-read token unavailable")
        destination = self.work / "original334-actions.zip"
        row = {"kind": "EXACT_ORIGINAL334_ACTIONS_ARCHIVE",
               "url": spec["archive_get_url"], "artifact_id": spec["artifact_id"],
               "destination": str(destination), "status": "INCOMPLETE",
               "started_unix_ns": time.time_ns(), "redirect_url_recorded": False,
               "authorization_forwarded": False}
        self.report["downloads"].append(row)
        begin = time.monotonic_ns()
        self.save()
        class NoRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, request, response, code, message, headers, newurl):
                return None
        opener = urllib.request.build_opener(NoRedirect())
        response = None
        try:
            request = urllib.request.Request(spec["archive_get_url"], headers={
                "User-Agent": "P196-exact-original-artifact-reader",
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "Authorization": "Bearer " + token})
            timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))
            try:
                response = opener.open(request, timeout=timeout)
            except urllib.error.HTTPError as error:
                if error.code not in (301, 302, 303, 307, 308):
                    row["http_status"] = error.code
                    error.close()
                    raise VerificationError("Original artifact API refused the exact read") from None
                location = error.headers.get("Location")
                error.close()
                require(isinstance(location, str), "Missing original artifact redirect")
                parsed = urllib.parse.urlsplit(location)
                require(parsed.scheme == "https" and parsed.username is None and parsed.password is None and
                        parsed.port in (None, 443) and isinstance(parsed.hostname, str) and
                        parsed.hostname.endswith(".blob.core.windows.net"),
                        "Unexpected original artifact storage origin")
                storage_request = urllib.request.Request(location, headers={
                    "User-Agent": "P196-exact-original-artifact-reader"})
                response = opener.open(storage_request, timeout=timeout)
                row["redirect_followed_without_credentials"] = True
            require(response is not None and response.status == 200, "Original artifact did not return bytes")
            count, digest = 0, hashlib.sha256()
            with response, destination.open("xb") as out:
                while True:
                    self.check_lease()
                    require(self.remaining() > FINAL_RESERVE_NS, "Original archive cumulative deadline")
                    chunk = response.read(CHUNK)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= spec["bytes"] <= LIMITS["tooling_file_bytes"],
                            "Original archive exceeds exact declared size")
                    digest.update(chunk)
                    out.write(chunk)
                out.flush()
                os.fsync(out.fileno())
            require(count == spec["bytes"] and digest.hexdigest() == spec["sha256"],
                    "Original archive byte identity differs")
            row.update({"status": "COMPLETE", "bytes": count, "sha256": digest.hexdigest()})
            self.original_archive_path = destination
            return destination
        except BaseException as error:
            row["status"] = "FAILED_EXACT_ARTIFACT_TRANSPORT"
            row["failure_type"] = type(error).__name__
            raise VerificationError("Exact original artifact transport failed: " + type(error).__name__) from None
        finally:
            row["ended_unix_ns"] = time.time_ns()
            row["elapsed_ns"] = time.monotonic_ns() - begin
            self.save()

    def zip_member(self, archive, name, pin):
        safe_member(name)
        with zipfile.ZipFile(archive, "r") as handle:
            matches = [entry for entry in handle.infolist() if entry.filename == name]
            require(len(matches) == 1, "Missing or duplicate exact ZIP member")
            entry = matches[0]
            require(not entry.is_dir() and not (entry.flag_bits & 1) and
                    not stat.S_ISLNK(entry.external_attr >> 16) and
                    entry.file_size == pin["bytes"] <= LIMITS["output_file_bytes"],
                    "Unsafe or incorrectly sized selected ZIP member")
            with handle.open(entry, "r") as inp:
                raw = inp.read(pin["bytes"] + 1)
        return bind_identity(raw, pin, "exact selected ZIP member")

    def accepted_zip(self, key):
        if not hasattr(self, "accepted_zip_cache"):
            self.accepted_zip_cache = {}
        if key not in self.accepted_zip_cache:
            spec = self.closure["archives"][key]
            parts = [self.physical_carrier(part["pin"]) for part in spec["parts"]]
            encoded = re.sub(rb"[ \t\r\n\f\v]", b"", b"".join(parts))
            raw = base64.b64decode(encoded, validate=True)
            bind_identity(raw, spec["archive"], "retained accepted ZIP")
            self.accepted_zip_cache[key] = raw
        return io.BytesIO(self.accepted_zip_cache[key])

