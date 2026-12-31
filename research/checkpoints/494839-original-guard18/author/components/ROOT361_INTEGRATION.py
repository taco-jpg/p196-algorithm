def restore_root361_qualified_providers(m,imports,prior_ready):
    component=m["root361_copy"]
    require(len(prior_ready)==62 and
            sum(row["object"]["bytes"] for row in prior_ready.values())==46252208,
            "Exact native pool before isolated Root361 restoration")
    helper_raw=get_blob(component["helper"])
    helper_path=OUT/"ROOT361_COPY_HELPER.py"
    with helper_path.open("xb") as stream:
        stream.write(helper_raw)
    namespace={"__name__":"p196_root361_copy_only","__file__":str(helper_path)}
    exec(compile(helper_raw.decode("utf-8"),str(helper_path),"exec"),namespace)
    entry=namespace[component["entry_function"]]
    copy_root=OUT.parent/("original-guard18-root361-copy-"+os.environ["GITHUB_RUN_ID"])
    try:
        updated,rows=entry(component["descriptor"],imports,prior_ready,copy_root,
                           get_blob,api_json,download,TOKEN)
    finally:
        original_evidence=copy_root/"evidence"
        if original_evidence.is_dir():
            retained=OUT/"root361_copy_evidence"
            shutil.copytree(original_evidence,retained)
            emit_cloud_files(retained)
    require(len(rows)==21 and len(updated)==83 and
            sum(row["object"]["bytes"] for row in rows)==8934672 and
            sum(row["object"]["bytes"] for row in updated.values())==55186880 and
            all(updated[name]==row for name,row in prior_ready.items()) and
            all(updated[row["module"]]["new_full_public_type_audits"]==0 for row in rows),
            "Exact21 copied original objects with no widened public-type scope")
    for name,row in prior_ready.items():
        check((imports/(name.replace(".","/")+".olean")).read_bytes(),row["object"],
              "Original native object unchanged after external copy "+name)
    return updated,rows
