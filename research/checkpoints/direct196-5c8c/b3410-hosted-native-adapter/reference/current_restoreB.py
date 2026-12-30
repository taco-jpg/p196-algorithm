    def decode_historical(self, row):
        route = row["object_transport"]
        parts = [self.physical_carrier(pin) for pin in route["physical"]]
        codec = route["codec"]
        observed = row["observed_member_receipt"].get("object", {})
        if codec in ("base64-gzip", "concat-base64-gzip"):
            encoded = re.sub(rb"[ \t\r\n\f\v]", b"", b"".join(parts))
        elif codec == "json-zlib-base64-file":
            require(len(parts) == 1, "Historical JSON file carrier count changed")
            document = unique_json(parts[0])
            require(document["schema"] == "p196.hosted-registry-recovery.complete-prefix-capture.v1",
                    "Original JSON file-carrier schema differs")
            entry = document["files"][route["member"]]
            require(entry["encoding"] == "zlib+base64" and entry["bytes"] == row["raw_object"]["bytes"] and
                    entry["sha256"] == row["raw_object"]["sha256"], "Original JSON raw identity differs")
            value = entry["data"]
            require(isinstance(value, str), "Original JSON file data is not text")
            encoded = value.encode("ascii", errors="strict")
        elif codec == "json-zlib-base64-payload":
            require(len(parts) == 1, "Historical JSON payload carrier count changed")
            document = unique_json(parts[0])
            for key, expected_value in (("module", row["module"]), ("role", "object"),
                                        ("compression", "zlib"), ("encoding", "base64")):
                require(key not in document or document[key] == expected_value,
                        "Declared original JSON transport header differs")
            if row["module"] == "P196.Actual196TwoFourteenPZeroAOneObstruction":
                require(document["schema"] == "p196.native-olean-transport.v1",
                        "Known original transport schema differs")
            for key, expected_pin in (("source", row["raw_source"]), ("raw", row["raw_object"]),
                                      ("encoded", route.get("encoded") or observed.get("observed_encoded")),
                                      ("compressed", route.get("compressed") or observed.get("observed_compressed"))):
                if key not in document:
                    continue
                require(isinstance(expected_pin, dict), "Missing selected pin for embedded metadata")
                expected_fields = document[key]
                require(expected_fields["bytes"] == expected_pin["bytes"] and
                        expected_fields["sha256"] == expected_pin["sha256"], "Original embedded pin differs")
                embedded_git = expected_fields.get("git_blob", expected_fields.get("git_blob_sha1"))
                require(embedded_git is None or embedded_git == expected_pin["git_blob"],
                        "Original embedded Git identity differs")
            value = document["payload"]
            require(isinstance(value, str), "Original JSON payload is not text")
            encoded = value.encode("ascii", errors="strict")
        else:
            raise VerificationError("Unselected historical codec")
        require(isinstance(encoded, bytes) and len(encoded) <= 16 * CHUNK,
                "Invalid bounded encoded historical object")
        encoded_pin = route.get("encoded") or observed.get("observed_encoded")
        if encoded_pin is not None:
            bind_identity(encoded, encoded_pin, "retained encoded object")
        if route.get("encoded_sha256") is not None:
            require(sha_bytes(encoded) == route["encoded_sha256"], "Original encoded hash differs")
        compressed = base64.b64decode(encoded, validate=True)
        compressed_pin = route.get("compressed") or observed.get("observed_compressed")
        if compressed_pin is not None:
            bind_identity(compressed, compressed_pin, "retained compressed object")
        expected = row["raw_object"]["bytes"]
        decoder = zlib.decompressobj(31 if codec in ("base64-gzip", "concat-base64-gzip") else 15)
        raw = decoder.decompress(compressed, expected + 1)
        require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
                "Incomplete or extended original compressed stream")
        return bind_identity(raw, row["raw_object"], "original decoded accepted object")

    def restore_one(self, row, kind):
        route, pin = row[kind + "_transport"], row["raw_" + kind]
        mode = route["kind"]
        if mode == "git_utf8_blob":
            raw = self.physical_carrier(route["physical"])
        elif mode == "ordinary_git_file":
            destination = self.work / "m203" / (pin["git_blob"] + ".bin")
            raw = self.fetch_source(route["ref"], route["path"], destination,
                                    (pin["bytes"], pin["sha256"]))
            # Raw GitHub returns file bytes; the API encoding annotation
            # in the historical route is not a second Base64 layer.
        elif mode == "actions_artifact_member":
            raw = self.zip_member(self.original_actions_archive(), route["member"], pin)
        elif mode == "accepted_zip_member":
            raw = self.zip_member(self.accepted_zip(route["archive"]), route["member"], pin)
        elif mode == "historical_encoded_object" and kind == "object":
            raw = self.decode_historical(row)
        else:
            raise VerificationError("Unselected source/object restoration mode")
        return bind_identity(raw, pin, "accepted " + row["module"] + " " + kind)

    def restore_providers(self, objects):
        provider_sources = self.work / "accepted_sources"
        for module in self.closure["topological_order"]:
            row = self.expected_providers[module]
            raw_source = self.restore_one(row, "source")
            raw_object = self.restore_one(row, "object")
            source = provider_sources / module_path(module, ".lean")
            target = objects / module_path(module, ".olean")
            exact_write(source, raw_source, 0o444)
            exact_write(target, raw_object, 0o444)
            self.provider_paths.extend([source, target])
            record = {"module": module, "source_path": str(source), "object_path": str(target),
                      **fingerprint(target), "source_identity": fingerprint(source),
                      "source_git_blob": row["raw_source"]["git_blob"],
                      "object_git_blob": row["raw_object"]["git_blob"],
                      "selected_record": row["selected_record"],
                      "original_authority": row["original_authority"],
                      "source_transport_kind": row["source_transport"]["kind"],
                      "object_transport_kind": row["object_transport"]["kind"],
                      "restored_bytes_verified": True, "provider_executed": False}
            self.report["restored_accepted_objects"].append(record)
            self.save()
        require(len(self.report["restored_accepted_objects"]) == 129,
                "Not all exact129 source/object pairs were restored")
        require(sum(row["source_identity"]["bytes"] for row in self.report["restored_accepted_objects"]) == 1546751 and
                sum(row["bytes"] for row in self.report["restored_accepted_objects"]) == 102177776,
                "Complete accepted byte totals changed")

