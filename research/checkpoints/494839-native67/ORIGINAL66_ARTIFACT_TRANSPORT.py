# Native67 additive original-artifact transport. Historical functions stay literal.
NATIVE67_ORIGINAL66_ARCHIVE_PIN={"git_blob":"cf85bf255a5ea1bc8e65040b5eba0ccf07719805","bytes":7852892,"sha256":"19ee4d88a0f4c5bc6f0ca27490ebbf3f69b5911fe429d045044b27b54390c5ff"}
NATIVE67_ORIGINAL66_MEMBER_MANIFEST_PIN={"git_blob":"f24055cd61f2c43da7c5e48188497a093c8f5971","bytes":719450,"sha256":"e588bc648d1a1f7642e45f5fd92ad26247eaef9b3357ed7425ee2bb4e84ad72c"}
NATIVE67_ORIGINAL66_PROVIDER_ROWS_PIN={"git_blob":"304a7916a79432d713bb0e5201c7e50f263dbf7a","bytes":17512,"sha256":"2d636a968303bdcad459fd5ce4d972381cc7d27ed357f96415ca9ce0830e5c34"}
NATIVE67_ORIGINAL66_ARTIFACT_METADATA_PIN={"git_blob":"dc4e9af2529f251479f360619030d99a4faa8460","bytes":744,"sha256":"0996eaf330d82123d13cbf9e988f4c5a3bf20335b45625e38dc164d284955f1d"}
NATIVE67_ORIGINAL66_RUN_METADATA_PIN={"git_blob":"b5216a0cfbfcbb0b373c14d701c11d1a5a4c016f","bytes":12522,"sha256":"7a9aecdfbc66ffcdcb9d4f73bbe12eca247239c92f4fdd19aff591aec1c23ff4"}
NATIVE67_ORIGINAL66_ADOPTION_PIN={"git_blob":"cf2cd7c9d1bffc4c896dc1715ee157dcc52589d0","bytes":23483,"sha256":"ac88cd2513ec1a624b33ff393fe3c476ec0ebd410a83ad59b39ef6e2422284bd"}
NATIVE67_ORIGINAL66_PROVIDER_COUNT=9
NATIVE67_ORIGINAL66_ZIP_STATE={}
NATIVE67_ORIGINAL66_DOWNLOAD_CAPTURE={"artifact_api_requests":0,"signed_download_requests":0}

def original66_archive_download67():
    """One bounded exact artifact GET; no original-job log request or automatic retry."""
    class NoRedirect67(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,req,fp,code,msg,headers,newurl):
            return None
    capture=NATIVE67_ORIGINAL66_DOWNLOAD_CAPTURE
    require(capture["artifact_api_requests"]==0,"Original66 artifact request already attempted")
    capture["artifact_api_requests"]+=1
    require(bool(TOKEN),"Original66 read-only artifact token is present")
    size=NATIVE67_ORIGINAL66_ARCHIVE_PIN["bytes"]
    request=urllib.request.Request(API+"/actions/artifacts/18308803861/zip",
        headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json"})
    opener=urllib.request.build_opener(NoRedirect67)
    try:
        with opener.open(request,timeout=120) as response:
            data=response.read(size+1)
    except urllib.error.HTTPError as exc:
        require(exc.code in (301,302,303,307,308),"Original66 artifact download did not return a redirect")
        url=exc.headers.get("Location","")
        parsed=urllib.parse.urlsplit(url)
        require(parsed.scheme=="https" and bool(parsed.hostname) and
                parsed.username is None and parsed.password is None,
                "Original66 signed artifact redirect")
        capture["signed_download_requests"]+=1
        # This separate request has no GitHub Authorization header and follows no further redirect.
        with opener.open(urllib.request.Request(url),timeout=180) as response:
            data=response.read(size+1)
    return check(data,NATIVE67_ORIGINAL66_ARCHIVE_PIN,"Exact Original66 artifact ZIP")

def original66_zip_state67():
    from pathlib import PurePosixPath
    import stat
    if NATIVE67_ORIGINAL66_ZIP_STATE:
        return NATIVE67_ORIGINAL66_ZIP_STATE
    rows=json.loads(get_blob(NATIVE67_ORIGINAL66_PROVIDER_ROWS_PIN))
    manifest=json.loads(get_blob(NATIVE67_ORIGINAL66_MEMBER_MANIFEST_PIN))
    artifact=json.loads(get_blob(NATIVE67_ORIGINAL66_ARTIFACT_METADATA_PIN))
    run=json.loads(get_blob(NATIVE67_ORIGINAL66_RUN_METADATA_PIN))
    adoption=json.loads(get_blob(NATIVE67_ORIGINAL66_ADOPTION_PIN))
    require(isinstance(rows,list) and len(rows)==NATIVE67_ORIGINAL66_PROVIDER_COUNT,
            "Exact nine newly accepted Original66 providers")
    expected={row["module"]:row for row in rows}
    require(len(expected)==len(rows),"Unique accepted Original66 provider modules")
    require(manifest["schema"]=="P196_NATIVE66_READ_ONLY_RECOVERY_ALL_MEMBERS_V1" and
            manifest["archive"]==NATIVE67_ORIGINAL66_ARCHIVE_PIN and
            manifest["original_run"]==52913307629 and manifest["original_job"]==163815700704 and
            manifest["original_head"]=="f5f192e5493a4e0039751fa65706f2d4915f6272" and
            manifest["artifact_id"]==18308803861 and
            manifest["original_metadata"]["ORIGINAL_ARTIFACT.json"]==NATIVE67_ORIGINAL66_ARTIFACT_METADATA_PIN and
            manifest["original_metadata"]["ORIGINAL_RUN.json"]==NATIVE67_ORIGINAL66_RUN_METADATA_PIN and
            manifest["archive_carrier"]["git_blob_published"] is False,
            "Exact Original66 all-member manifest and artifact-only custody")
    require(artifact["id"]==18308803861 and
            artifact["size_in_bytes"]==NATIVE67_ORIGINAL66_ARCHIVE_PIN["bytes"] and
            artifact["digest"]=="sha256:"+NATIVE67_ORIGINAL66_ARCHIVE_PIN["sha256"] and
            artifact["expired"] is False and
            artifact["url"]==API+"/actions/artifacts/18308803861" and
            artifact["archive_download_url"]==API+"/actions/artifacts/18308803861/zip" and
            artifact["workflow_run"]["id"]==52913307629 and
            artifact["workflow_run"]["head_sha"]=="f5f192e5493a4e0039751fa65706f2d4915f6272" and
            run["id"]==52913307629 and run["run_number"]==66 and run["run_attempt"]==1 and
            run["status"]=="completed" and run["conclusion"]=="failure" and
            run["head_sha"]=="f5f192e5493a4e0039751fa65706f2d4915f6272",
            "Pinned original artifact and terminal run metadata")
    require(adoption["schema"]=="P196_ROOT_ORIGINAL66_CANONICAL_ADOPTION_V1" and
            adoption["status"]=="CLOSED_NATIVE_VERIFIED_ORIGINAL_RESULTS_ADOPTED" and
            adoption["original"]=={"run":52913307629,"job":163815700704,
                "head":"f5f192e5493a4e0039751fa65706f2d4915f6272","artifact_id":18308803861,
                "archive":NATIVE67_ORIGINAL66_ARCHIVE_PIN} and
            adoption["counts"]["pass"]==9 and
            adoption["new_registry_rows"]==NATIVE67_ORIGINAL66_PROVIDER_ROWS_PIN and
            adoption["artifact_transport"]["kind"]=="original_artifact_zip_member" and
            adoption["artifact_transport"]["computed_git_identity_is_published_blob"] is False,
            "Root accepted the same nine original objects with authentic archive transport")
    accepted={row["module"]:row for row in adoption["accepted_results"]}
    require(len(accepted)==len(rows),"Exact adopted provider set")
    records={item["name"]:item for item in manifest["members"]}
    require(len(records)==len(manifest["members"])==1175 and
            sum(item["bytes"] for item in manifest["members"])==25274237,
            "Exact original all-member count and raw byte total")
    selected={}
    for row in rows:
        p=row["provider"];module=row["module"]
        require(p["kind"]=="original_artifact_zip_member" and
                p["archive"]==NATIVE67_ORIGINAL66_ARCHIVE_PIN and
                p["artifact_id"]==18308803861 and
                p["artifact_metadata"]==NATIVE67_ORIGINAL66_ARTIFACT_METADATA_PIN and
                p["member_manifest"]==NATIVE67_ORIGINAL66_MEMBER_MANIFEST_PIN and
                p["archive_git_blob_published"] is False and
                p["original_run"]==52913307629 and p["original_job"]==163815700704 and
                p["original_head"]=="f5f192e5493a4e0039751fa65706f2d4915f6272",
                "Exact Original66 artifact transport row")
        member=p["member"]
        require(member in records and member not in selected and module in accepted,
                "Unique adopted Original66 object member")
        item=records[member];adopted=accepted[module]
        require(not item["is_directory"] and
                {key:item[key] for key in ("git_blob","bytes","sha256")}==row["object"] and
                adopted["source"]==row["source"] and adopted["object"]==row["object"] and
                adopted["member"]==member and adopted["native_receipt"]==p["receipt"],
                "Whole manifest/adoption original source and object identity")
        require(p["receipt_mode"]=="native" and p["adoptable_object_required"] is True,
                "Existing native receipt validation remains required")
        accepted_receipt_record(row,json.loads(get_blob(p["receipt"])))
        selected[member]=module
    raw=original66_archive_download67()
    path=OUT.parent/("native67-original66-objects-"+os.environ["GITHUB_RUN_ID"]+".zip")
    with path.open("xb") as target:
        target.write(raw);target.flush();os.fsync(target.fileno())
    path.chmod(0o444)
    with zipfile.ZipFile(path) as zf:
        infos=zf.infolist()
        require(len(infos)==1175 and sum(item.file_size for item in infos)==25274237,
                "Exact Original66 archive central-directory bounds")
        names=set()
        for item in infos:
            name=item.filename;relative=PurePosixPath(name)
            canonical=str(relative)+("/" if item.is_dir() else "")
            require(name and "\\" not in name and not relative.is_absolute() and
                    ".." not in relative.parts and "." not in relative.parts and
                    canonical==name and name not in names and name in records,
                    "Canonical unique Original66 member path")
            require(not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16),
                    "Plain Original66 archive members")
            record=records[name]
            require(item.is_dir()==record["is_directory"] and item.file_size==record["bytes"] and
                    item.CRC==record["zip_crc32"] and item.compress_size==record["compressed_bytes"] and
                    item.compress_type==record["compression"] and item.flag_bits==record["flags"] and
                    item.external_attr==record["external_attr"] and item.header_offset==record["header_offset"] and
                    list(item.date_time)==record["date_time"],"Exact original member central record")
            names.add(name)
        require(names==set(records),"Complete original ZIP/manifest path identity")
    save(OUT/"NATIVE67_ORIGINAL66_ARTIFACT_TRANSPORT.json",
         {"archive":NATIVE67_ORIGINAL66_ARCHIVE_PIN,"artifact_id":18308803861,
          "archive_git_blob_published":False,
          "member_manifest":NATIVE67_ORIGINAL66_MEMBER_MANIFEST_PIN,
          "accepted_provider_rows":NATIVE67_ORIGINAL66_PROVIDER_ROWS_PIN,
          "root_adoption":NATIVE67_ORIGINAL66_ADOPTION_PIN,
          "download":dict(NATIVE67_ORIGINAL66_DOWNLOAD_CAPTURE),
          "objects":[{"module":row["module"],"source":row["source"],
                      "object":row["object"],"member":row["provider"]["member"],
                      "receipt":row["provider"]["receipt"]} for row in rows],
          "local_archive_mode":"0444","remote_git_writes":0,
          "provider_compiler_invocations":0,"provider_kernel_replays":0,
          "original_job_log_requests":0,"automatic_retry_performed":False})
    NATIVE67_ORIGINAL66_ZIP_STATE.update(
        {"path":path,"rows":expected,"members":{name:records[name] for name in selected}})
    return NATIVE67_ORIGINAL66_ZIP_STATE

def original66_zip_object67(row):
    state=original66_zip_state67()
    require(row["module"] in state["rows"] and row==state["rows"][row["module"]],
            "Whole canonical accepted Original66 provider row remains exact")
    member=row["provider"]["member"];record=state["members"][member]
    with zipfile.ZipFile(state["path"]) as zf:
        item=zf.getinfo(member)
        require(not item.is_dir() and item.file_size==row["object"]["bytes"] and
                item.CRC==record["zip_crc32"],"Pinned Original66 object member")
        with zf.open(item) as stream:
            data=stream.read(row["object"]["bytes"]+1)
    return check(data,row["object"],"Original66 ZIP member "+row["module"])

def restore67(m):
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
        elif kind == "original_artifact_zip_member":
            data = original66_zip_object67(row)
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
