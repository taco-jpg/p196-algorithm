def emit_cloud_files(folder):
    import zlib
    for path in sorted(folder.rglob("*")):
        if not path.is_file(): continue
        name=str(path.relative_to(OUT))
        if name in EMITTED_CLOUD_FILES: continue
        raw=path.read_bytes()
        if name in PRIOR_CARRIER_ALLOWLIST:
            pin=PRIOR_CARRIER_ALLOWLIST[name]
            check(raw,pin,"Exact artifact-retained prior carrier "+name)
            require(name not in EMITTED_CLOUD_FILES,"Prior binary never emitted as cloud payload")
            if name not in OMITTED_PRIOR_CLOUD_FILES:
                print("P196_CLOUD_OMITTED_PRIOR "+json.dumps({
                    "path":name,"pin":pin,"artifact_bytes_retained":True,
                    "catalogue":PRIOR_CARRIER_CATALOG_PIN,
                    "reason":"EXACT_PRIOR_PROVIDER_DUPLICATE"},sort_keys=True),flush=True)
            OMITTED_PRIOR_CLOUD_FILES[name]=pin
            continue
        require(not (name.startswith("prior_object_carriers/") and
                (name.endswith(".olean") or name.endswith(".olean.zlib"))),
                "Prior binary must have an exact omission allowlist entry")
        compressed=zlib.compress(raw,9)
        encoded=base64.b64encode(compressed).decode("ascii")
        parts=[encoded[i:i+12000] for i in range(0,len(encoded),12000)]
        print("P196_CLOUD_FILE "+json.dumps({"path":name,"bytes":len(raw),
            "sha256":sha(raw),"git_blob":blobsha(raw),"zlib_bytes":len(compressed),
            "zlib_sha256":sha(compressed),"parts":len(parts)},sort_keys=True),flush=True)
        for index,data in enumerate(parts):
            print("P196_CLOUD_CHUNK "+json.dumps({"path":name,"index":index,"data":data},
                sort_keys=True),flush=True)
        EMITTED_CLOUD_FILES.add(name)

OPENER=urllib.request.build_opener(SafeRedirect())

