# Native65 additive transport; every historical runtime function remains literal.
NATIVE65_ORIGINAL64_ARCHIVE_PIN={"git_blob":"53fa2d0edde72dfe2a560acc9276f9cff02aa09f","bytes":31382091,"sha256":"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"}
NATIVE65_ORIGINAL64_MEMBER_MANIFEST_PIN={"git_blob":"c801422552f3ce74d14dded68eb2157c6b2f6551","bytes":887118,"sha256":"f183fd06c48eecbdd97ea6fc9ebd34a5be7a10757c0ce3b14d5c529c12d5eb70"}
NATIVE65_ORIGINAL64_PROVIDER_ROWS_PIN={"git_blob":"93d780d9453151438b5104f10dba8e6f6e09913c","bytes":15905,"sha256":"506d0b80d0740d403d195d9000ae5157a15fc047fa781e8ff8c378365822eb78"}
NATIVE65_ORIGINAL64_PROVIDER_COUNT=11
NATIVE65_ORIGINAL64_ZIP_STATE={}

def original64_zip_state65():
    from pathlib import PurePosixPath
    import stat
    if NATIVE65_ORIGINAL64_ZIP_STATE:
        return NATIVE65_ORIGINAL64_ZIP_STATE
    rows=json.loads(get_blob(NATIVE65_ORIGINAL64_PROVIDER_ROWS_PIN))
    manifest=json.loads(get_blob(NATIVE65_ORIGINAL64_MEMBER_MANIFEST_PIN))
    require(isinstance(rows,list) and len(rows)==NATIVE65_ORIGINAL64_PROVIDER_COUNT,
            "Exact eleven newly accepted Original64 providers")
    expected={row["module"]:row for row in rows}
    require(len(expected)==len(rows),"Unique accepted Original64 provider modules")
    require(manifest["archive"]==NATIVE65_ORIGINAL64_ARCHIVE_PIN and
            manifest["original_run"]==52899638109 and
            manifest["original_job"]==163771010839 and
            manifest["original_head"]=="de643e2ee28598ec1c566d301696a7cda7c55a25",
            "Exact original64 all-member manifest")
    records={item["name"]:item for item in manifest["members"]}
    require(len(records)==len(manifest["members"]),"Unique manifest member paths")
    selected={}
    for row in rows:
        p=row["provider"]
        require(p["kind"]=="original_zip_archive_member" and
                p["archive"]==NATIVE65_ORIGINAL64_ARCHIVE_PIN and
                p["original_run"]==52899638109 and p["original_job"]==163771010839,
                "Exact original64 ZIP transport row")
        member=p["member"]
        require(member in records and member not in selected,"Unique original64 object member")
        item=records[member]
        require(not item["is_directory"] and
                {key:item[key] for key in ("git_blob","bytes","sha256")}==row["object"],
                "Manifest original object identity")
        require(p.get("receipt") and p.get("receipt_mode")=="native" and
                p.get("adoptable_object_required") is True,
                "Existing native receipt validation remains required")
        selected[member]=row["module"]
    raw=check(get_blob(NATIVE65_ORIGINAL64_ARCHIVE_PIN),
              NATIVE65_ORIGINAL64_ARCHIVE_PIN,"Preserved Original64 ZIP")
    path=OUT.parent/("native65-original64-objects-"+os.environ["GITHUB_RUN_ID"]+".zip")
    with path.open("xb") as target:
        target.write(raw);target.flush();os.fsync(target.fileno())
    path.chmod(0o444)
    with zipfile.ZipFile(path) as zf:
        infos=zf.infolist()
        require(0<len(infos)<=20000 and
                sum(item.file_size for item in infos)<=536870912,
                "Original64 archive bounds")
        names=set()
        for item in infos:
            name=item.filename
            relative=PurePosixPath(name)
            canonical=str(relative)+("/" if item.is_dir() else "")
            require(name and "\\" not in name and not relative.is_absolute() and
                    ".." not in relative.parts and "." not in relative.parts and
                    canonical==name and name not in names,
                    "Canonical unique original64 member path")
            require(not(item.flag_bits&1) and
                    not stat.S_ISLNK(item.external_attr>>16),
                    "Plain original64 archive members")
            names.add(name)
        require(names==set(records),"All-member ZIP/manifest path identity")
        for member,module in selected.items():
            item=zf.getinfo(member);record=records[member]
            require(not item.is_dir() and item.file_size==record["bytes"] and
                    item.CRC==record["zip_crc32"],"Exact selected ZIP central record")
    save(OUT/"NATIVE65_ORIGINAL64_ZIP_TRANSPORT.json",
         {"archive":NATIVE65_ORIGINAL64_ARCHIVE_PIN,
          "member_manifest":NATIVE65_ORIGINAL64_MEMBER_MANIFEST_PIN,
          "accepted_provider_rows":NATIVE65_ORIGINAL64_PROVIDER_ROWS_PIN,
          "objects":[{"module":row["module"],"source":row["source"],
                      "object":row["object"],"member":row["provider"]["member"],
                      "receipt":row["provider"]["receipt"]} for row in rows],
          "local_archive_mode":"0444","remote_git_writes":0,
          "provider_compiler_invocations":0,"provider_kernel_replays":0})
    NATIVE65_ORIGINAL64_ZIP_STATE.update(
        {"path":path,"rows":expected,"members":{name:records[name] for name in selected}})
    return NATIVE65_ORIGINAL64_ZIP_STATE

def original64_zip_object65(row):
    state=original64_zip_state65()
    require(row["module"] in state["rows"] and row==state["rows"][row["module"]],
            "Whole canonical accepted provider row remains exact")
    member=row["provider"]["member"]
    record=state["members"][member]
    with zipfile.ZipFile(state["path"]) as zf:
        item=zf.getinfo(member)
        require(not item.is_dir() and item.file_size==row["object"]["bytes"] and
                item.CRC==record["zip_crc32"],"Pinned original object member")
        with zf.open(item) as stream:
            data=stream.read(row["object"]["bytes"]+1)
    return check(data,row["object"],"Original64 ZIP member "+row["module"])

def restore65(m):
    dest = OUT.parent / ("actual-provider-imports-" + os.environ["GITHUB_RUN_ID"])
    dest.mkdir(exist_ok=False)
    old = legacy_objects(m)
    names = {r["module"] for r in m["providers"]}
    require(len(names) == len(m["providers"]) == m["provider_count"],
            "Exact pinned provider count")
    rows = []
    for row in m["providers"]:
        require(imports_of(get_blob(row["source"])) == row["imports"],
                "Accepted source import graph")
        require(all(n in OFFICIAL_SDK_MODULES or n in names for n in row["imports"]),
                "Complete accepted import cone")
        require(row["destination"] == row["module"].replace(".", "/") + ".olean",
                "Canonical module destination")
        p = row["provider"]
        kind = p["kind"]
        if kind == "original_partial_archive_member":
            data = old[row["module"]]
        elif kind == "retained_gzip_carriers":
            data = gzip_object(row)
        elif kind == "retained_zlib_base64_chunks":
            data = zlib_object(row)
        elif kind == "direct_authenticated_git_blob":
            data = check(get_blob(p["object_blob"]), row["object"], row["module"])
        elif kind == "original_zip_archive_member":
            data = original64_zip_object65(row)
        else:
            raise RuntimeError("Unknown exact object transport")
        if p.get("receipt"):
            receipt_raw = get_blob(p["receipt"])
            accepted_receipt_record(row, json.loads(receipt_raw))
            (OUT / (row["module"].replace(".", "__") + ".original.json")).write_bytes(receipt_raw)
        else:
            require(kind == "original_partial_archive_member",
                    "Non-legacy original receipt required")
            require(p["original143"]["source_sha256"] == row["source"]["sha256"] and
                    p["original143"][".olean"]["sha256"] == row["object"]["sha256"] and
                    p["original143"][".olean"]["bytes"] == row["object"]["bytes"],
                    "Legacy accepted source/object binding")
        path = dest / row["destination"]
        require(path.resolve().is_relative_to(dest.resolve()), "Destination escape")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(0o444)
        rows.append({"module": row["module"], "source": row["source"],
                     "object": row["object"], "mode": "0444", "provider": kind})
    save(OUT / "RESTORE_RECEIPT.json",
         {"status": "EXACT_ACCEPTED_COPIES", "objects": rows,
          "accepted_compiler_invocations": 0, "accepted_kernel_replays": 0})
    return dest


