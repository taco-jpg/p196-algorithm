def legacy_objects(m):
    a=m["legacy_checkout_archive"]
    require(a["encoding"]=="concatenate_exact_raw_git_blob_bytes_in_index_order",
            "Exact local archive encoding")
    parts=a["parts"]
    require(len(parts)==26 and [x["index"] for x in parts]==list(range(26)),
            "Exact ordered archive parts")
    require(sum(x["bytes"] for x in parts)==a["zip"]["bytes"],
            "Archive parts total")
    mapping=json.loads(get_blob(a["equality_map"]))
    cache=json.loads(get_blob(a["cache_manifest"]))
    legacy=[r for r in m["providers"]
            if r["provider"]["kind"]=="original_partial_archive_member"]
    wanted={r["provider"]["member"]:r for r in legacy}
    mapped={r["module"]:r for r in mapping["members"]}
    require(len(legacy)==len(wanted)==len(mapped)==len(mapping["members"])==
            a["required_member_count"]==62,"Exact legacy member set")
    require(set(mapped)=={r["module"] for r in legacy},"Mapped legacy modules")
    require(sum(r["object"]["bytes"] for r in legacy)==a["required_member_bytes"]==
            mapping["current_raw_object_bytes"],"Exact legacy byte total")
    for row in legacy:
        item=mapped[row["module"]]
        member=row["provider"]["member"]
        require(item["source"]==row["source"] and item["object"]==row["object"] and
                item["current_provider"]==row["provider"] and
                item["current_destination"]==row["destination"] and
                item["checkout_archive_member"]==member,
                "Unchanged accepted legacy identity")
        archived=cache["files"][member]
        require(archived==item["checkout_member"] and
                archived["archive_type"]=="regular" and
                archived["bytes"]==row["object"]["bytes"] and
                archived["sha256"]==row["object"]["sha256"],
                "Exact old archive member equality")
    outer=OUT.parent/("native311-legacy-checkout-"+os.environ["GITHUB_RUN_ID"]+".zip")
    with outer.open("xb") as dst:
        for pin in parts:
            dst.write(get_blob(pin))
    check(outer.read_bytes(),a["zip"],"Joined local legacy ZIP")
    inner=outer.with_suffix(".tar.zst")
    with zipfile.ZipFile(outer) as zf:
        names=[x for x in zf.infolist() if Path(x.filename).name==a["inner_name"]]
        require(len(names)==1 and not names[0].is_dir() and
                names[0].file_size==a["inner"]["bytes"],"Unique bounded inner archive")
        with zf.open(names[0]) as src,inner.open("xb") as dst:
            shutil.copyfileobj(src,dst)
    check(inner.read_bytes(),a["inner"],"Local legacy inner archive")
    objects={};p=subprocess.Popen(["zstd","-d","-q","-c",str(inner)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=p.stdout,mode="r|") as tf:
            for member in tf:
                if member.name not in wanted: continue
                row=wanted[member.name]
                require(member.isfile() and member.size==row["object"]["bytes"],"Original member")
                require(row["module"] not in objects,"Duplicate member")
                with tf.extractfile(member) as f: data=f.read(row["object"]["bytes"]+1)
                objects[row["module"]]=check(data,row["object"],row["module"])
    finally: p.stdout.close()
    require(p.wait()==0 and len(objects)==len(wanted),"Missing original object")
    return objects
