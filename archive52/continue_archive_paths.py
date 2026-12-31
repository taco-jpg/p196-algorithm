#!/usr/bin/env python3
"""Read-only typed A2544/M256258/R7 ledger export. Runtime DATA and publication authority are external."""
from __future__ import annotations
import argparse, copy, hashlib, json, os, signal, stat, sys, types
from pathlib import Path

SCHEMA="p196.archive-path-ledger-continuation.v1"
PREDECESSOR_SCHEMA="p196.normalized-ledger-suffix.v1"
LANGUAGE="docs/audit/documentation_language_exceptions.json"
MANIFEST="docs/history/physical_migration.json"
PRESERVED="accepted_post14d_integration"
OLD_METADATA_KEY="accepted_exact_metadata_owner_composition"
FILE_CAP=201326592
TOTAL_CAP=805306368
PUBLICATION_BLOB_CAP=100663296
PROVENANCE_CONTEXT_CAP=131072
INPUT_MANIFEST_BOUND=100663296
ROW_CAP=131072
INVENTORY_CAP=100000
LIMITS={"address_space_bytes":4294967296,"cpu_seconds":600,"wall_seconds":900,"file_bytes":201326592,"total_output_bytes":805306368,"output_files":9,"git_seconds":45,"git_tree_bytes":33554432}
INPUTS={"input.manifest.json","continued.manifest.json","continuation.patches.json","row-accounting.json",
        "tree-proof.json","source-pairs.jsonl","candidate-plan.json","continuation-report.json","terminal.json"}
OUTPUTS=set(INPUTS)
LIBRARIES={"append_accepted_ledger.py":{"bytes":43045,"sha256":"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321","git_blob":"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949"},"integrate_post14d.py":{"bytes":39434,"sha256":"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590","git_blob":"361213ef7e94d79133d5d69d871386477c1135b8"},"repair_physical_ledger.py":{"bytes":41370,"sha256":"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc","git_blob":"0418c21fcee6b6d5909ae4c807c8e2c9819ea919"},"physical_migration.py":{"bytes":18001,"sha256":"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece","git_blob":"a4087535605e2566318d0efec5c68f14705d8e4e"},"compose_metadata_owners.py":{"bytes":50953,"sha256":"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4","git_blob":"a8321bd112a7336c59ccef10ee405f2daf864141"},"restore_metadata_custody.py":{"bytes":14042,"sha256":"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393","git_blob":"bb10cdf3d0faea563ec49a5043917fa13a1c4d28"},"batch_ledger.py":{"bytes":132932,"sha256":"ae70b17ab070a0e6310ce8199d07b5470b3abff5351fc019d9cdd176000e3b89","git_blob":"802b8e72376a138350c21e15dd0ef2e3c14c72f1"},"append_metadata_input.py":{"bytes":117348,"sha256":"2b80e061eed98ba61e7f0bf59d69fe4acf6d1a75363b7ead2ad30efff4d057a1","git_blob":"9cd091ce4a4c47e8302160b9466841fa2d31d48d"},"continue_normalized_suffix.py":{"bytes":99536,"sha256":"edb6d307565b72c4c35989dbcad7210161733ae70603731351a3ac283635d551","git_blob":"980f60dfc828b86d79cc6ee918bfe5642a187e50"}}
SELECTION_PIN={"bytes":20480,"sha256":"e0e91a7bec8c96ea7ff23ac7ccd96eb2670e12bdbd6ae986e5babec547cc29f5","git_blob":"7805db739f5cc0606f36ec0b4fee3808b12cc314"}
STATE={"stage":"initial","out":None,"outputs":{}}
N=None

def need(value,label):
    if not value:
        raise ValueError(label)

def encoded(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")

def compact_encoded(value):
    return (json.dumps(value,ensure_ascii=False,separators=(",",":"),allow_nan=False)+"\n").encode("utf-8")

def equal(left,right):
    return json.dumps(left,ensure_ascii=False,sort_keys=True,allow_nan=False,separators=(",",":"))==json.dumps(right,ensure_ascii=False,sort_keys=True,allow_nan=False,separators=(",",":"))

def read_file(path, cap=FILE_CAP):
    path = Path(path)
    need(not path.is_symlink(), "SYMLINK_INPUT")
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
             and 0 <= before.st_size <= cap, "REGULAR_INPUT_BOUND")
        blocks, size = [], 0
        while True:
            block = os.read(fd, min(1048576, cap + 1 - size))
            if not block:
                break
            blocks.append(block)
            size += len(block)
            need(size <= cap, "READ_BOUND")
        after = os.fstat(fd)
        need(size == before.st_size and
             (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns) ==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns), "INPUT_CHANGED")
        return b"".join(blocks)
    finally:
        os.close(fd)

def load_libraries(root):
    global N
    result={}
    for number,(name,pin) in enumerate(LIBRARIES.items()):
        path=root/name;raw=read_file(path,pin["bytes"]+1)
        need(len(raw)==pin["bytes"] and hashlib.sha256(raw).hexdigest()==pin["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()==pin["git_blob"],
             "WHOLE_LITERAL_LIBRARY:"+name)
        module=types.ModuleType("_p196_archive_path_literal_"+str(number))
        module.__file__=str(path);sys.modules[module.__name__]=module
        exec(compile(raw,str(path),"exec"),module.__dict__);result[name]=module
    N=result["continue_normalized_suffix.py"]
    need(N.SCHEMA==PREDECESSOR_SCHEMA and N.PUBLICATION_BLOB_CAP==PUBLICATION_BLOB_CAP
         and N.LIMITS==LIMITS and N.LIBRARIES=={k:v for k,v in LIBRARIES.items()
                                              if k!="continue_normalized_suffix.py"},
         "UNCHANGED_NORMALIZED_AND_LITERAL_LIBRARIES")
    return tuple(result[name] for name in ("append_accepted_ledger.py","integrate_post14d.py",
        "repair_physical_ledger.py","physical_migration.py","compose_metadata_owners.py",
        "batch_ledger.py","append_metadata_input.py","restore_metadata_custody.py"))


def selected(A,I,raw):
    A.authenticate(raw,SELECTION_PIN,"whole fixed A2544 M258 R7 selection")
    s=I.parsed(raw)
    need(encoded(s)==raw and s.get("schema")==SCHEMA+".selection"
         and s.get("status")=="INERT_FIXED_A2544_M256258_R7","EXACT_TYPED_SELECTION")
    need(equal(s["limits"],LIMITS) and s["publication_blob_bytes"]==PUBLICATION_BLOB_CAP
         and s["input_manifest_bound"]==INPUT_MANIFEST_BOUND
         and s["provenance_context_bytes"]==PROVENANCE_CONTEXT_CAP
         and s["inventory_rows"]==INVENTORY_CAP and s["maximum_tree_rows"]==ROW_CAP,
         "ALL_RESOURCE_BOUNDS_UNCHANGED")
    need(all(s.get(k) is None for k in ("current_successful_input","Root_DATA","execution_authority",
         "current_ownership","actual_candidate","current_runtime","native_acceptance","canonical_gate_result"))
         and all(s["producer"].get(k) is None for k in ("Root_SOURCE","Root_DATA","execution_contract")),
         "NO_INVENTED_PRODUCTION_OWNER_OR_DATA")
    need(s["normalization"]=={"schema":"p196.json-byte-whitespace-inverse.v1",
         "new_compact_A_rows":1365612,"maximum_new_compact_headers":131072,
         "prior_threshold_without_R7_credit":99166612,"actual_complete_fit_required":True,
         "prior_actual_input_measurement":None,"conditional_fit_is_not_current_capacity":True},
         "EXACT_MEASURED_FUTURE_CAPACITY_CONTRACT")
    need(s["base_files"]==85681 and s["target_files"]==88225
         and s["producer"]["source_target"]==s["source_base"],"FIXED_PHYSICAL_CHAIN")
    return s

def selected_raw(A,root,item,cap=FILE_CAP):
    need(isinstance(item,dict) and set(item)=={"file","identity"},"EXACT_SELECTED_INPUT")
    A.safe_path(item["file"]);A.pin(item["identity"])
    raw=A.read_file(root/item["file"],min(cap,item["identity"]["bytes"]+1))
    A.authenticate(raw,item["identity"],item["file"])
    return raw

def positive_job(A,job):
    need(isinstance(job,dict) and set(job)=={"run_id","run_attempt","job_id","activation_commit"}
         and all(type(job[k]) is int and job[k]>0 for k in ("run_id","run_attempt","job_id"))
         and A.digest(job["activation_commit"],40),"EXACT_POSITIVE_SAME_JOB")
    return job

def raw_commit(A,raw,source,parents):
    need(isinstance(raw,bytes) and len(raw)<=1048576
         and hashlib.sha1(b"commit "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()==source["commit"],
         "RAW_SELECTED_COMMIT_IDENTITY")
    lines=raw.split(b"\n\n",1)[0].decode("utf-8",errors="strict").splitlines()
    need([line[5:] for line in lines if line.startswith("tree ")]==[source["tree"]]
         and [line[7:] for line in lines if line.startswith("parent ")]==parents,
         "EXACT_SELECTED_TREE_AND_ORDERED_PARENTS")
    return True

def owned_case(A,I,name,raw,fixed):
    result=I.parsed(raw);count=fixed["count"]
    known={"normalized":PREDECESSOR_SCHEMA+".owned-fixtures",
           "literal_A":"p196.ledger-append.owned-fixtures.v1",
           "delivery":"p196.remaining-ledger-batch.input-pack.v1.owned-fixtures"}
    if name in known:
        need(result.get("schema")==known[name],"LITERAL_OWNED_CASE_FORMAT")
        count_key,names_key,skip_key="cases","fixture_names","skipped"
        if name=="delivery":
            need(result.get("successful") is True and result.get("production_DATA") is None
                 and type(result.get("network_requests")) is int and result["network_requests"]==0,
                 "COMPLETE_DELIVERY_CASE_SUCCESS")
        else:
            need(result.get("status")=="PASS" and result.get("synthetic_DATA_is_not_genuine_admission") is True
                 and type(result.get("original_requests")) is int and result["original_requests"]==0,
                 "COMPLETE_LITERAL_CASE_SUCCESS")
    else:
        need(name=="wrapper"
             and result.get("schema")=="p196.ledger-append.runtime.v1.owned-cases"
             and result.get("suite")==name and result.get("complete") is True
             and result.get("successful") is True,"BOUNDED_CURRENT_RUNTIME_CASE_FORMAT")
        count_key,names_key,skip_key="count","methods","skips"
    need(type(result.get(count_key)) is int and result[count_key]==count
         and all(type(result.get(k)) is int and result[k]==0 for k in ("failures","errors",skip_key,"native_commands")),
         "ALL_REQUIRED_CASES_WITH_NO_FAILURES")
    if name in known:
        need(type(result.get("ran")) is int and result["ran"]==count,"ALL_CASES_ACTUALLY_RUN")
    names=result.get(names_key)
    need(isinstance(names,list) and len(names)==len(set(names))==count
         and all(isinstance(x,str) for x in names)
         and sorted(x.rsplit(".",1)[-1] for x in names)==sorted(fixed["methods"]),
         "COMPLETE_LITERAL_CASE_NAMES")
    return {"count":count,"source":fixed["source"],"report":A.identity(raw)}

def append_profile(A,s,table):
    stage=table["stages"][0];entry=s["A"]
    return {"schema":"p196.ledger-append.profile.v1",
        "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},
        "limits":copy.deepcopy(A.LIMITS),"maximum_tree_rows":A.ROW_CAP,
        "input_kind":"ledger-append","input_producer":None,
        "predecessor_table":s["producer"]["addition_table"],
        "table":entry["table"]["identity"],"table_schema":table["schema"],
        "continuation_key":"accepted_intake_append_"+entry["table"]["identity"]["git_blob"],
        "allowed_roots":["docs","research","calculation","reports","results"],
        "source_base":table["source_base"],"source_target":table["source_target"],
        "stages":table["stages"],"counts":table["counts"],
        "stage_proofs":[{"stage":stage["name"],"adoption_file":entry["Root_adoption"]["file"],
                         "adoption":entry["Root_adoption"]["identity"],"source":entry["source"],"actual":entry["actual"]}],
        "source_contract":s["source_contract"]["identity"],
        "current_successful_input":None,"Root_DATA_admission":None,"execution_authority":None,
        "native_acceptance":None,"canonical_gate_result":None}

def expand_indexed_history(A,I,B,table,manifest_raw,history_raw):
    m=I.parsed(manifest_raw);h=I.parsed(history_raw)
    columns=["original_path","git_blob","bytes","sha256","occurrences",
        "logical_subject_path","canonical_path","preservation","alias_source_original_path",
        "status_policy","subject_namespace","historical_event_selectors","archive_record_correspondence"]
    inverse_columns=["original_path","mode","type","git_blob","bytes","occurrences_version_snapshot_kind"]
    need(m.get("schema")=="p196.fixed6ee19-complete-path-manifest.v1"
         and m.get("mode")=="100644" and m.get("type")=="blob" and m.get("columns")==columns,
         "EXACT_ORIGINAL_MATRIX_SCHEMA")
    need(h.get("schema")=="p196.fixed6ee19-row-indexed-historical-provenance.v1"
         and h.get("matrix_columns")==columns and h.get("manifest")==A.identity(manifest_raw)
         and h.get("coverage_columns")==["matrix_row","runtime_selectors"]
         and h.get("inverse_columns")==inverse_columns,"EXACT_INDEXED_HISTORY_SCHEMA")
    need(table.get("origin_manifest")==A.identity(manifest_raw)
         and table["historical_version_provenance"]["identity"]==A.identity(history_raw),
         "WHOLE_MATRIX_AND_HISTORY_TABLE_JOINS")
    rows=m.get("rows");need(isinstance(rows,list),"COMPLETE_MATRIX_ROWS")
    total=table["counts"]["original_path_versions"];prior_count=table["counts"]["preserved_predecessor_versions"]
    need(type(total) is int and type(prior_count) is int and len(rows)==total
         and h.get("all_versions_count")==total and h.get("all_before_image_count")==prior_count,
         "COMPLETE_MATRIX_COUNTS")
    need(m.get("counts",{}).get("versions")==total
         and m["counts"].get("predecessors")==prior_count,"ORIGINAL_MATRIX_COUNT_JOIN")
    snapshots={v:A.source_tuple(m["original_"+v])["commit"] for v in ("before","after")}
    expanded=[];seen=set()
    for index,raw in enumerate(rows):
        need(isinstance(raw,list) and len(raw)==len(columns),"COMPLETE_TYPED_MATRIX_ROW")
        path,blob,size,sha,occurrences=raw[:5]
        need(A.safe_path(path)==path and A.digest(blob,40) and type(size) is int
             and 0<=size<=A.FILE_CAP and (sha is None or A.digest(sha,64)),
             "EXACT_MATRIX_IDENTITY")
        need(isinstance(occurrences,list) and occurrences,"COMPLETE_MATRIX_OCCURRENCES")
        expanded_occurrences=[]
        for entry in occurrences:
            need(isinstance(entry,list) and len(entry)==2 and entry[0] in snapshots
                 and entry[1] in {"A","M","D"},"EXACT_MATRIX_OCCURRENCE")
            expanded_occurrences.append({"version":entry[0],"snapshot":snapshots[entry[0]],"kind":entry[1]})
        need(len({(x["version"],x["kind"]) for x in expanded_occurrences})==len(expanded_occurrences),
             "UNIQUE_MATRIX_OCCURRENCES")
        need(A.safe_path(raw[5])==raw[5] and A.safe_path(raw[6])==raw[6]
             and raw[7] in {"physical_new_content","existing_exact_alias","within_intake_exact_alias"}
             and raw[9] in m["policies"],"MATRIX_SUBJECT_STATUS_PRESERVED")
        ident={"git_blob":blob,"bytes":size}
        if sha is not None:ident["sha256"]=sha
        row={"original_path":path,"original_mode":m["mode"],"original_type":m["type"],
             "original_identity":ident,
             "source_snapshot":snapshots["after" if any(x["version"]=="after" for x in expanded_occurrences) else "before"],
             "occurrences":expanded_occurrences}
        for cell,value in zip(columns[5:],raw[5:]):row[cell]=copy.deepcopy(value)
        key=B.original_key(row);need(key not in seen,"UNIQUE_COMPLETE_MATRIX_VERSION");seen.add(key)
        reconstructed=[row["original_path"],ident["git_blob"],ident["bytes"],ident.get("sha256"),
            [[x["version"],x["kind"]] for x in row["occurrences"]]]+[copy.deepcopy(row[k]) for k in columns[5:]]
        need(equal(reconstructed,raw),"ALL_THIRTEEN_MATRIX_CELLS_INVERT_EXACTLY")
        expanded.append(row)
    for kind in ("physical_new_content","existing_exact_alias","within_intake_exact_alias"):
        need(m["counts"].get(kind)==sum(r["preservation"]==kind for r in expanded),
             "COMPLETE_MATRIX_CLASSIFICATION:"+kind)
    selections={}
    for field,kind,output in (
        ("selected_opaque_row_indices","opaque_content_aliases","selected_opaque_alias_versions"),
        ("selected_within_row_indices","within_attachment_aliases","selected_within_alias_versions"),
        ("selected_retained_row_indices","retained_predecessor_aliases","selected_retained_existing_versions")):
        indices=h.get(field)
        need(isinstance(indices,list) and all(type(i) is int and 0<=i<total for i in indices)
             and len(indices)==len(set(indices)),"EXACT_SELECTED_MATRIX_INDICES:"+field)
        actual=[(expanded[i]["original_path"],expanded[i]["canonical_path"],expanded[i]["original_mode"],
                 expanded[i]["original_identity"]["git_blob"],expanded[i]["original_identity"]["bytes"]) for i in indices]
        expected=[(r["original_path"],r["canonical_path"],r["mode"],r["identity"]["git_blob"],
                   r["identity"]["bytes"]) for r in table.get(kind,[])]
        need(len(actual)==len(expected) and len(set(actual))==len(actual) and set(actual)==set(expected),
             "LOSSLESS_CURRENT_RUNTIME_ALIAS_PROJECTION:"+kind)
        selections[output]=[{"original_path":expanded[i]["original_path"],
                             "git_blob":expanded[i]["original_identity"]["git_blob"]} for i in indices]
    coverage=h.get("complete_obligation_coverage");inverse=h.get("complete_original_version_inverse")
    need(isinstance(coverage,list) and isinstance(inverse,list)
         and len(coverage)==len(inverse)==total,"EXACT_INDEXED_COVERAGE_AND_INVERSE_DOMAINS")
    covered=[];inverse_view=[];selectors_by_index={}
    for index,row in enumerate(expanded):
        entry=coverage[index]
        need(isinstance(entry,list) and len(entry)==2 and type(entry[0]) is int
             and entry[0]==index and isinstance(entry[1],list),"EVERY_ORDERED_COVERAGE_INDEX")
        selectors=[]
        for pair in entry[1]:
            need(isinstance(pair,list) and len(pair)==2 and pair[0] in
                 {"new_files","opaque_content_aliases","within_attachment_aliases","retained_predecessor_aliases"},
                 "EXACT_INDEXED_RUNTIME_SELECTOR")
            selectors.append({"kind":pair[0],("path" if pair[0]=="new_files" else "original_path"):pair[1]})
        need([[x["kind"],x.get("path",x.get("original_path"))] for x in selectors]==entry[1],
             "EXACT_SELECTOR_ENCODING_INVERSE")
        B.equal_selectors(selectors,B.historical_selectors(table,row));selectors_by_index[index]=selectors
        covered.append({"original_path":row["original_path"],"mode":row["original_mode"],
            "identity":copy.deepcopy(row["original_identity"]),"source_snapshot":row["source_snapshot"],
            "occurrences":copy.deepcopy(row["occurrences"]),"canonical_path":row["canonical_path"],
            "preservation":row["preservation"],"runtime_selectors":selectors})
        expected=[row["original_path"],row["original_mode"],row["original_type"],
            row["original_identity"]["git_blob"],row["original_identity"]["bytes"],
            [[x["version"],x["snapshot"],x["kind"]] for x in row["occurrences"]]]
        need(equal(inverse[index],expected),"ALL_ORIGINAL_PATH_MODE_SIZE_SNAPSHOT_INVERSES")
        inverse_view.append({"path":row["original_path"],"tuple":expected[1:5],
                             "occurrences":copy.deepcopy(row["occurrences"])})
    old=h.get("complete_before_versions")
    before_indices=[i for i,r in enumerate(expanded) if any(x["version"]=="before" for x in r["occurrences"])]
    need(isinstance(old,list) and len(old)==len(before_indices)==prior_count,"ALL_COMPLETE_BEFORE_ROWS")
    prior=[];before_views=[]
    for index,entry in zip(before_indices,old):
        row=expanded[index]
        need(isinstance(entry,dict) and set(entry)=={"matrix_row","complete_matrix_row","before_occurrences"}
             and type(entry["matrix_row"]) is int and entry["matrix_row"]==index
             and equal(entry["complete_matrix_row"],rows[index])
             and entry["before_occurrences"]==[x for x in rows[index][4] if x[0]=="before"],
             "EVERY_COMPLETE_BEFORE_ROW_AND_OCCURRENCE")
        before_occurrences=[x for x in row["occurrences"] if x["version"]=="before"]
        annotated=copy.deepcopy(row);annotated["retained_predecessor_occurrences"]=copy.deepcopy(before_occurrences)
        prior.append(annotated)
        before_views.append({"complete_manifest_row":copy.deepcopy(row),
            "before_occurrences":copy.deepcopy(before_occurrences),"runtime_selectors":selectors_by_index[index]})
    omitted=[];omitted_seen=set()
    for entry in h.get("omitted_runtime_aliases",[]):
        need(isinstance(entry,dict) and set(entry)=={"matrix_row","selected_same_kind_matrix_row","kind","reason"}
             and entry["kind"]=="opaque_content_aliases" and isinstance(entry["reason"],str)
             and entry["reason"],"WHOLE_ORIGINAL_OMITTED_ALIAS_RECORD")
        index=entry["matrix_row"];later=entry["selected_same_kind_matrix_row"]
        need(type(index) is int and type(later) is int and 0<=index<total and 0<=later<total
             and index!=later and index not in omitted_seen,"EXACT_OMITTED_AND_SELECTED_INDICES")
        omitted_seen.add(index)
        omitted.append({"complete_manifest_row":copy.deepcopy(expanded[index]),
            "selected_later_manifest_row":copy.deepcopy(expanded[later]),
            "original_compact_record":copy.deepcopy(entry)})
    view={"schema":SCHEMA+".expanded-matrix-view","compact_identity":A.identity(manifest_raw),
          "compact_metadata":{k:copy.deepcopy(v) for k,v in m.items() if k!="rows"},
          "rows":expanded,"retained_predecessor_versions":prior}
    side={"schema":SCHEMA+".expanded-history-view","compact_identity":A.identity(history_raw),
          "all_versions_count":total,"all_before_image_count":prior_count,
          "all_before_images":[copy.deepcopy(expanded[i]) for i in before_indices],
          "omitted_runtime_aliases":omitted,"complete_obligation_coverage":covered,
          "complete_before_versions":before_views,"complete_original_version_inverse":inverse_view,**selections}
    proof={"schema":SCHEMA+".lossless-indexed-history-expansion",
        "compact_manifest":A.identity(manifest_raw),"compact_history":A.identity(history_raw),
        "expanded_manifest":A.identity(compact_encoded(view)),"expanded_history":A.identity(compact_encoded(side)),
        "matrix_rows":total,"columns":columns,"before_rows":prior_count,
        "omitted_aliases":len(omitted),"all_cells_indices_occurrences_status_literal":True,
        "complete_original_version_inverse":True,"original_compact_bodies":{
            "manifest_utf8":manifest_raw.decode("utf-8"),"history_utf8":history_raw.decode("utf-8")},
        "legacy_dictionary_acceptance_inferred":False,"native_acceptance":None}
    return view,side,proof

def restore_indexed_history(A,I,view,side,proof):
    need(proof.get("schema")==SCHEMA+".lossless-indexed-history-expansion"
         and proof.get("all_cells_indices_occurrences_status_literal") is True
         and proof.get("complete_original_version_inverse") is True
         and proof.get("legacy_dictionary_acceptance_inferred") is False
         and proof.get("native_acceptance") is None,"COMPLETE_MATRIX_INVERSE_PROOF")
    A.authenticate(compact_encoded(view),proof["expanded_manifest"],"whole expanded matrix")
    A.authenticate(compact_encoded(side),proof["expanded_history"],"whole expanded sidecar")
    mraw=proof["original_compact_bodies"]["manifest_utf8"].encode("utf-8")
    hraw=proof["original_compact_bodies"]["history_utf8"].encode("utf-8")
    A.authenticate(mraw,proof["compact_manifest"],"whole original matrix inverse")
    A.authenticate(hraw,proof["compact_history"],"whole original history inverse")
    m=I.parsed(mraw);h=I.parsed(hraw);columns=m["columns"]
    need(view["compact_identity"]==proof["compact_manifest"]
         and side["compact_identity"]==proof["compact_history"]
         and equal(view["compact_metadata"],{k:v for k,v in m.items() if k!="rows"}),
         "ALL_ORIGINAL_MATRIX_METADATA_INVERSE")
    rows=[]
    for row in view["rows"]:
        ident=row["original_identity"]
        rows.append([row["original_path"],ident["git_blob"],ident["bytes"],ident.get("sha256"),
            [[x["version"],x["kind"]] for x in row["occurrences"]]]+[copy.deepcopy(row[k]) for k in columns[5:]])
    need(equal(rows,m["rows"]) and len(rows)==proof["matrix_rows"]==h["all_versions_count"]
         and h["all_before_image_count"]==proof["before_rows"],"COMPLETE_ORIGINAL_MATRIX_BYTE_INVERSE")
    need(len(side["complete_obligation_coverage"])==len(rows)
         and len(side["complete_original_version_inverse"])==len(rows),"COMPLETE_EXPANDED_INVERSE_DOMAINS")
    for index,(row,inv) in enumerate(zip(view["rows"],side["complete_original_version_inverse"])):
        encoded_inverse=[inv["path"],*inv["tuple"],
            [[x["version"],x["snapshot"],x["kind"]] for x in inv["occurrences"]]]
        need(equal(encoded_inverse,h["complete_original_version_inverse"][index]),"ALL_INDEXED_INVERSE_CELLS")
        coverage=side["complete_obligation_coverage"][index]
        selectors=[[x["kind"],x.get("path",x.get("original_path"))] for x in coverage["runtime_selectors"]]
        need(equal([index,selectors],h["complete_obligation_coverage"][index]),"ALL_INDEXED_COVERAGE_CELLS")
    return mraw,hraw

def language_inverse(A,I,E,L,C,table,before,after,selected):
    operation=C.table_operation(table)
    need(operation["path"]==LANGUAGE,"TAIL_LANGUAGE_PATH_ONLY")
    A.authenticate(before,selected["before"],"selected language before")
    A.authenticate(after,selected["after"],"selected language after")
    need(operation["before_identity"]==selected["before"]
         and operation["after_identity"]==selected["after"],"EXACT_SELECTED_LANGUAGE_BODIES")
    counts=selected["counts"]
    need((counts["before"],counts["added"],counts["after"]) in
         {(256,2,258)},"FINITE_PHYSICAL_LANGUAGE_STEP")
    old,new=I.parsed(before),I.parsed(after)
    need(len(old["exceptions"])==counts["before"] and len(new["exceptions"])==counts["after"]
         and len(selected["exact_exception_additions"])==counts["added"]
         and counts["before"]+counts["added"]==counts["after"],"EXACT_LANGUAGE_COUNTS")
    need(new["exceptions"]==old["exceptions"]+selected["exact_exception_additions"]
         and table["exact_exception_additions"]==selected["exact_exception_additions"],
         "EXACT_SELECTED_LANGUAGE_ROWS")
    need(table["exception_counts"]["before"]==counts["before"]
         and table["exception_counts"]["after"]==counts["after"]
         and table["exception_counts"].get("added",counts["added"])==counts["added"],
         "ORIGINAL_COUNT_SHAPE_PRESERVED")
    need({k:v for k,v in old.items() if k!="exceptions"}==
         {k:v for k,v in new.items() if k!="exceptions"},"ALL_OTHER_LANGUAGE_EVIDENCE_LITERAL")
    patch=selected["patch"];h=table["whole_byte_inverse"]
    need(patch["old"]=="" and patch["offset"]==h["utf8_offset"]
         and patch["new"]==h["insert_utf8"],"EXACT_ORIGINAL_INSERTION")
    A.authenticate(patch["new"].encode("utf-8"),h["insert_identity"],"whole language insertion")
    need(E.forward(before,[patch])==after and L.restore_edits(after,[patch])==before,
         "WHOLE_LANGUAGE_FORWARD_INVERSE")
    return copy.deepcopy(patch)

def modify_language(A,I,E,L,C,repo,current,baseline,before_tree,after_tree,table,bodies,selected,owner):
    before,after=bodies;op=C.table_operation(table)
    physical=C.exact_one_modified(A,I,before_tree,after_tree,op)
    patch=language_inverse(A,I,E,L,C,table,before,after,selected)
    need(len(before_tree)==table["counts"]["base_files"]
         and len(after_tree)==table["counts"]["target_files"],"EXACT_LANGUAGE_PHYSICAL_COUNTS")
    text,doc,locations,arrays,_=E.parse_manifest(current)
    E.logical_current_check(L.PhysicalMigration(repo,doc),A.logical_tree(baseline),A.logical_tree(before_tree))
    need(owner["owner_category"]=="new_files" and owner["current_subject"]==op["before_identity"],
         "ONLY_ESTABLISHED_NEW_OWNER_CONTINUES")
    replacements,additions,rows=C.owner_replacements(A,I,E,L,repo,doc,text,locations,baseline,
                                                    LANGUAGE,before,after,owner)
    need(not any(additions.values()) and not replacements["moves"] and not replacements["edits"]
         and len(replacements["new_files"])==len(rows)==1,"ONE_EXISTING_OWNER_ROW_ONLY")
    spans=E.array_splices(text,"new_files",locations["new_files"],arrays["new_files"],
                         replacements["new_files"],set(),[])
    patches=E.byte_patches(current,text,spans)
    newer=E.forward(current,patches)
    need(len(patches)==1 and len(newer)<=FILE_CAP and L.restore_edits(newer,patches)==current,
         "ONE_WHOLE_OWNER_ROW_INVERSE")
    newdoc=I.parsed(newer)
    need(set(newdoc)==set(doc),"NO_LANGUAGE_STAGE_TOP_LEVEL_ADDITION")
    for key,value in doc.items():
        expected=([replacements["new_files"].get(i,row) for i,row in enumerate(value)]
                  if key=="new_files" else value)
        need(newdoc[key]==expected,"LITERAL_OTHER_LEDGER_DATA:"+key)
    E.logical_current_check(L.PhysicalMigration(repo,newdoc),A.logical_tree(baseline),A.logical_tree(after_tree))
    account={"stage":selected["name"],"path":LANGUAGE,"owner_rows":rows,
             "source_base":table["source_base"],"source_target":table["source_target"],
             "physical_delta":physical,"new_registration_performed":False}
    text,doc,locations,_,_=E.parse_manifest(newer)
    next_owner=C.chained_language_owner(A,L,repo,doc,text,locations,owner,account,after)
    pair={"path":LANGUAGE,"before":A.identity(before),"after":A.identity(after),
          "complete_before_utf8":before.decode("utf-8"),"complete_after_utf8":after.decode("utf-8"),
          "forward":[patch],"whole_inverse":True}
    stage={"stage":selected["name"],"kind":"M","before":A.identity(current),"after":A.identity(newer),
           "coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True}
    return newer,stage,account,pair,next_owner

def root_input(A,I,s,selection_pin,self_pin,binding_raw,data_raw,source_adoption_raw,execution_contract_raw):
    binding=I.parsed(binding_raw);data=I.parsed(data_raw);source=I.parsed(source_adoption_raw)
    contract=I.parsed(execution_contract_raw);producer=s["producer"]
    need(binding.get("schema")=="p196.ledger-append.input-binding.v1"
         and binding.get("status")=="ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT"
         and binding.get("input_kind")=="normalized-ledger-suffix"
         and binding.get("profile")==selection_pin and binding.get("suffix_program")==self_pin
         and binding.get("source_base")==s["source_base"] and binding.get("source_target")==s["source_target"]
         and binding.get("execution_authority") is None,"GENUINE_TYPED_SUFFIX_INPUT")
    A.authenticate(data_raw,binding["Root_DATA_adoption"],"genuine batch Root DATA")
    A.authenticate(source_adoption_raw,binding["producer_SOURCE_adoption"],"genuine batch Root SOURCE")
    A.authenticate(execution_contract_raw,binding["producer_execution_contract"],"exact batch execution contract")
    need(source.get("author")=="/root" and source.get("status")=="ACCEPTED_SOURCE_ONLY"
         and source.get("producer_SOURCE")==contract["source"]
         and source.get("source_program")==producer["program"]
         and source.get("mechanism_SOURCE")==producer["mechanism_SOURCE"]
         and source.get("test_repair_SOURCE")==producer["test_repair_SOURCE"]
         and source.get("selection")==producer["selection"]
         and source.get("execution_contract")==A.identity(execution_contract_raw)
         and source.get("native_acceptance") is None and source.get("execution_authority") is None,
         "EXACT_FUTURE_BATCH_SOURCE_ADOPTION")
    need(contract.get("schema")==PREDECESSOR_SCHEMA+".execution-contract"
         and contract.get("source")==contract["source"] and contract.get("helper")==producer["program"]
         and contract.get("selection")==producer["selection"]
         and contract.get("source_target")==producer["source_target"]
         and contract.get("mechanism_SOURCE")==producer["mechanism_SOURCE"]
         and contract.get("test_repair_SOURCE")==producer["test_repair_SOURCE"]
         and contract.get("output_files")==sorted(INPUTS)
         and contract.get("execution_authority") is None,"EXACT_FUTURE_BATCH_EXECUTION_CONTRACT")
    need(equal(contract.get("guard"),producer["guard"]),"LITERAL_LATER_UPLOAD_GUARD_SOURCE")
    for key in ("source","wrapper_SOURCE","wrapper_Root_SOURCE","specification"):
        A.pin(contract[key])
    need(isinstance(contract.get("bundle_files"),dict)
         and contract["bundle_files"].get("continue_normalized_suffix.py")==producer["program"]
         and contract["bundle_files"].get("normalized-selection.json")==producer["selection"],"EXACT_BATCH_RUNTIME_BUNDLE")
    for name,pin in contract["bundle_files"].items():A.safe_path(name);A.pin(pin)
    suites=contract.get("case_suites")
    need(isinstance(suites,dict) and {"normalized","literal_A"}<=set(suites)
         and set(suites)<={"normalized","literal_A","delivery","wrapper"},"EXACT_BATCH_CASE_SUITE_DOMAIN")
    for name,row in suites.items():
        need(isinstance(row,dict) and type(row.get("count")) is int and 1<=row["count"]<=256
             and isinstance(row.get("methods"),list) and len(row["methods"])==len(set(row["methods"]))==row["count"]
             and all(isinstance(x,str) and x.startswith("test") for x in row["methods"]),"FINITE_NAMED_SUITE")
        if name in producer["exact_case_suites"]:
            fixed=producer["exact_case_suites"][name]
            need(row["count"]==len(fixed["methods"])
                 and row["source"]==fixed["source"] and row["methods"]==fixed["methods"],
                 "LITERAL_PREDECESSOR_SUITE_SOURCE_AND_NAMES")
        A.pin(row["source"])
        if name in producer["exact_case_suites"]:
            filename={"normalized":"test_normalized_suffix.py","literal_A":"test_append_accepted_ledger.py",
                      "delivery":"test_materialize_batch_inputs.py"}[name]
            need(contract["bundle_files"].get(filename)==row["source"],"EXACT_CASE_SOURCE_IN_RUNTIME_BUNDLE")
    need(data.get("schema")=="p196.Root-ledger-input-DATA.v1"
         and data.get("status")=="ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and data.get("author")=="/root" and data.get("input_kind")=="normalized-ledger-suffix"
         and data.get("source_program")==producer["program"] and data.get("producer_SOURCE")==contract["source"]
         and data.get("producer_SOURCE_adoption")==A.identity(source_adoption_raw)
         and data.get("producer_execution_contract")==A.identity(execution_contract_raw)
         and data.get("source_base")==producer["source_base"] and data.get("source_target")==s["source_base"]
         and type(data.get("actual_source_process_exit")) is int and data["actual_source_process_exit"]==0
         and data.get("actual_source_process_complete") is True
         and data.get("native_acceptance") is None and data.get("execution_authority") is None,
         "COMPLETE_SUCCESSFUL_TYPED_BATCH_DATA")
    files=binding.get("source_input_files")
    need(isinstance(files,dict) and set(files)==INPUTS and equal(data.get("source_input_files"),files)
         and binding.get("current_successful_input")==data.get("current_successful_input")==
             files["continued.manifest.json"],"NINE_BATCH_OUTPUTS_NEVER_RELABELLED")
    for pin in files.values():A.pin(pin)
    need(files["continued.manifest.json"]["bytes"]<=INPUT_MANIFEST_BOUND,"PREDECESSOR_MEASURED_MANIFEST_BOUND")
    bridge=data.get("normalized_input_custody")
    need(isinstance(bridge,dict) and bridge.get("schema")==SCHEMA+".normalized-input"
         and bridge.get("consumed_source")==contract["source"]
         and bridge.get("selection")==producer["selection"] and bridge.get("helper")==producer["program"]
         and bridge.get("owned_cases_complete") is True
         and equal(bridge.get("required_actual_cases"),{k:v["count"] for k,v in suites.items()})
         and bridge.get("original_owner_category")=="undeclared"
         and bridge.get("original_owner_established") is False
         and bridge.get("new_registration_performed") is False
         and bridge.get("original_four_M_reexecuted") is False
         and bridge.get("native_acceptance") is None,"NO_INVENTED_OWNER_OR_NATIVE_CREDIT")
    positive_job(A,bridge["same_job"])
    guard=bridge.get("guard_observation")
    need(isinstance(guard,dict) and equal(guard.get("same_job"),bridge["same_job"])
         and guard.get("source")==producer["guard"]["source"]
         and type(guard.get("count")) is int and guard["count"]==12
         and type(guard.get("passed")) is int and guard["passed"]==12
         and guard.get("successful") is True and guard.get("methods")==producer["guard"]["methods"]
         and all(type(guard.get(k)) is int and guard[k]==0 for k in ("failures","errors","skips")),
         "GENUINE_LATER_TWELVE_GUARD_CASES")
    A.pin(guard["evidence"])
    observations=bridge.get("source_observations")
    domain={"execution.json","Root-controls.json","candidate.json","candidate-commit.raw",
            "normalized-phase.json","normalized-stdout.txt","normalized-stderr.txt"}
    for suite in suites:
        domain.update({suite+"-cases.json",suite+"-cases-phase.json",suite+"-cases-stdout.txt",suite+"-cases-stderr.txt"})
    need(isinstance(observations,dict) and set(observations)==domain,"COMPLETE_PREDECESSOR_OBSERVATIONS")
    for pin in observations.values():A.pin(pin)
    need(sum(p["bytes"] for p in list(files.values())+list(observations.values()))<=TOTAL_CAP,
         "WHOLE_INPUT_TOTAL_CAP")
    need(bridge.get("previous_DATA")==data.get("previous_DATA"),"EXACT_BATCH_PREVIOUS_DATA")
    custody=bridge["git_custody"]
    need(type(custody.get("catalog_files")) is int and 1<=custody["catalog_files"]<=4095
         and type(custody.get("catalog_parts")) is int and 1<=custody["catalog_parts"]<=4095,
         "TYPED_FINITE_CATALOG_COUNTS")
    for key in ("candidate","custody"):A.source_tuple(custody[key])
    A.pin(custody["catalog"])
    expected={**files,**{"observations/"+name:pin for name,pin in observations.items()}}
    need(set(custody["selected_files"])==set(expected),"EXACT_SELECTED_CUSTODY_DOMAIN")
    paths=[]
    for name,value in custody["selected_files"].items():
        need(set(value)=={"catalog_path","identity"} and value["identity"]==expected[name],"SELECTED_CUSTODY_IDENTITY")
        paths.append(A.safe_path(value["catalog_path"]))
    need(len(paths)==len(set(paths)) and data.get("actual_candidate")==custody["candidate"]
         and data.get("actual_custody")==custody["custody"],"GENUINE_ACTUAL_CUSTODY_TUPLES")
    A.pin(data["previous_DATA"])
    return binding,data,contract,bridge,custody,expected

def observations(A,I,M,s,contract,bridge,custody,records):
    need(set(records)==set(bridge["source_observations"]),"COMPLETE_BATCH_OBSERVATIONS")
    for name,raw in records.items():
        A.authenticate(raw,bridge["source_observations"][name],"whole batch observation/"+name)
    execution=I.parsed(records["execution.json"]);controls=I.parsed(records["Root-controls.json"])
    candidate=I.parsed(records["candidate.json"]);job=bridge["same_job"]
    need(execution.get("schema")=="p196.ledger-append.runtime.v1.execution"
         and equal(execution.get("controller_event",{}).get("run_id"),job["run_id"])
         and equal(execution["controller_event"].get("attempt"),job["run_attempt"])
         and execution["controller_event"].get("controller")==job["activation_commit"]
         and execution.get("controls")==A.identity(records["Root-controls.json"])
         and execution.get("specification")==contract["specification"]
         and execution.get("fixed_source_target")==s["source_base"]
         and execution.get("candidate")==candidate==custody["candidate"]
         and all(type(execution.get(k)) is int and execution[k]==0 for k in
                 ("native_commands","original_artifact_requests","original_log_requests"))
         and execution.get("full_generation") is None and execution.get("final_context_acceptance") is None,
         "EXACT_PREDECESSOR_BATCH_EXECUTION")
    need(controls.get("controller_source")==contract["wrapper_SOURCE"]
         and controls.get("root_source_review")==contract["wrapper_Root_SOURCE"]
         and controls.get("specification")==contract["specification"]
         and equal(controls.get("bundle_files"),contract["bundle_files"])
         and controls.get("input_DATA_adoption")==bridge["previous_DATA"],"EXACT_BATCH_RUNTIME_CONTROLS")
    raw_commit(A,records["candidate-commit.raw"],candidate,[s["source_base"]["commit"]])
    cases={}
    for name,fixed in contract["case_suites"].items():
        case=owned_case(A,I,name,records[name+"-cases.json"],fixed)
        phase=M.metadata_phase(I,records[name+"-cases-phase.json"],records[name+"-cases-stdout.txt"],
                               records[name+"-cases-stderr.txt"],"-cases-"+name)
        need(execution["phases"].count(phase["complete_record"])==1,"SAME_JOB_CASE_PHASE:"+name)
        for suffix,ext in (("phase","result.json"),("stdout","stdout"),("stderr","stderr")):
            key="observations/"+name+"-cases-"+suffix+(".json" if suffix=="phase" else ".txt")
            need(custody["selected_files"][key]["catalog_path"]==
                 "phases/"+phase["complete_record"]["label"]+"."+ext,"EXACT_CASE_STREAM_LOCATION")
        case["phase"]=phase["identity"];cases[name]=case
    phase=M.metadata_phase(I,records["normalized-phase.json"],records["normalized-stdout.txt"],
                           records["normalized-stderr.txt"],"-normalized-ledger-suffix")
    need(execution["phases"].count(phase["complete_record"])==1
         and equal(bridge["source_phase"],phase),"SAME_JOB_BATCH_SOURCE_PHASE")
    for suffix,ext in (("phase","result.json"),("stdout","stdout"),("stderr","stderr")):
        key="observations/normalized-"+suffix+(".json" if suffix=="phase" else ".txt")
        need(custody["selected_files"][key]["catalog_path"]==
             "phases/"+phase["complete_record"]["label"]+"."+ext,"EXACT_SOURCE_STREAM_LOCATION")
    files={name:custody["selected_files"][name]["identity"] for name in INPUTS}
    exported=execution.get("normalized_export")
    need(isinstance(exported,dict) and exported.get("actual_normalized_complete") is True
         and equal(exported.get("complete_original_outputs"),files)
         and exported.get("terminal")==files["terminal.json"]
         and exported.get("report")==files["continuation-report.json"]
         and equal(exported.get("source_process"),phase["complete_record"]),"EXACT_NINE_OUTPUT_BATCH_EXPORT")
    gates=execution.get("canonical_gates")
    need(equal(gates,bridge["canonical_gates"]) and isinstance(gates,dict)
         and set(gates)=={"physical-migration","preservation"},"EXACT_TWO_CURRENT_GATES")
    for gate in gates.values():
        need(type(gate.get("exit_code")) is int and gate["exit_code"]==0
             and gate.get("status")=="PASS" and gate.get("scope")==candidate,"CURRENT_GATE_PASS")
    need(execution.get("status")=="EXACT_MAP_AND_CURRENT_TWO_GATES_PASS","SUCCESSFUL_BATCH_INTEGRATION")
    return {"same_job":job,"source":contract["source"],"helper":s["producer"]["program"],
            "cases":cases,"later_guard_cases":bridge["guard_observation"],"canonical_gates":gates,"native_acceptance_transferred":False}

def catalog_members(A,I,M,raw,custody,expected,contract,data):
    return N.catalog_members(A,I,M,raw,custody,expected,contract,data)

def restore_input(A,I,M,R,repo,out,s,selection_pin,self_pin,binding_raw,data_raw,source_raw,contract_raw):
    binding,data,contract,bridge,custody,expected=root_input(A,I,s,selection_pin,self_pin,
        binding_raw,data_raw,source_raw,contract_raw)
    repo=Path(repo).resolve(strict=True);out=Path(out).absolute();parent=out.parent.resolve(strict=True)
    need(repo.is_dir() and parent.is_dir() and not out.exists() and not out.is_symlink()
         and not parent.is_relative_to(repo),"FRESH_EXTERNAL_RESTORATION")
    out=parent/out.name;out.mkdir(mode=0o700);export=out/"export";export.mkdir(mode=0o700)
    evidence=out/"evidence";evidence.mkdir(mode=0o700)
    commit_raw=R.git_read(repo,["cat-file","commit",custody["custody"]["commit"]],1048576)
    raw_commit(A,commit_raw,custody["custody"],[custody["candidate"]["commit"]])
    R.write_new(evidence/"custody-commit.raw",commit_raw,1048576)
    tree_raw=R.git_read(repo,["ls-tree","-r","-l","-z","--full-tree",custody["custody"]["tree"]],33554432)
    actual=R.typed_tree(M,I,tree_raw,custody["custody"]["tree"])
    R.write_new(evidence/"custody-tree.raw",tree_raw,33554432)
    need(actual.get("catalog.json")=={"mode":"100644","git_blob":custody["catalog"]["git_blob"],
                                     "bytes":custody["catalog"]["bytes"]},"ACTUAL_CATALOG_LEAF")
    catalog_raw=R.git_read(repo,["cat-file","blob",custody["catalog"]["git_blob"]],custody["catalog"]["bytes"])
    catalog,declared,members=catalog_members(A,I,M,catalog_raw,custody,expected,contract,data)
    need(actual==declared,"COMPLETE_ACTUAL_CUSTODY_TREE")
    R.write_new(export/"transport-catalog.json",catalog_raw,16777216)
    proofs={};records={};total=0
    for name,row in sorted(members.items()):
        total+=row["identity"]["bytes"];need(total<=TOTAL_CAP,"RESTORED_TOTAL_CAP")
        proofs[name]=R.inflate_member(A,repo,row,export/name,R.git_read)
        if name.startswith("observations/"):
            raw=R.read_regular(export/name,16777216)
            A.authenticate(raw,expected[name],"whole restored original observation")
            records[name[len("observations/"):]]=raw
    observed=observations(A,I,M,s,contract,bridge,custody,records)
    need(equal(catalog["canonical_gates"],observed["canonical_gates"]),"CATALOG_ACTUAL_GATES")
    receipt={"schema":SCHEMA+".input-restoration","status":"RESTORED_EXACT_NINE_OUTPUT_NORMALIZED",
        "reader":self_pin,"literal_gzip_reader":LIBRARIES["restore_metadata_custody.py"],
        "selection":selection_pin,"binding":A.identity(binding_raw),"Root_DATA":A.identity(data_raw),
        "source_adoption":A.identity(source_raw),"execution_contract":A.identity(contract_raw),
        "candidate":custody["candidate"],"custody":custody["custody"],"catalog":custody["catalog"],
        "typed_tree":custody["custody"]["tree"],"selected_gzip_members":proofs,"runtime_observation":observed,
        "original_requests":0,"repository_mutated":False,"git_objects_created":False,"refs_changed":False,
        "native_commands":0}
    R.write_new(export/"transport.json",encoded(receipt),16777216)
    need({p.name for p in export.iterdir()}==INPUTS|{"observations","transport.json","transport-catalog.json"}
         and {p.name for p in (export/"observations").iterdir()}==set(records),"EXACT_RESTORED_DOMAIN")
    return receipt

def admit_input(A,I,E,L,C,B,M,R,repo,folder,s,selection_pin,self_pin,binding_raw,data_raw,source_raw,
                contract_raw,baseline,source_tree,prior_selection,prior_metadata):
    binding,data,contract,bridge,custody,expected=root_input(A,I,s,selection_pin,self_pin,
        binding_raw,data_raw,source_raw,contract_raw)
    need(folder.is_dir() and not folder.is_symlink()
         and {p.name for p in folder.iterdir()}==INPUTS|{"observations","transport.json","transport-catalog.json"},
         "COMPLETE_RESTORED_INPUT_DIRECTORY")
    receipt_raw=A.read_file(folder/"transport.json",16777216);receipt=I.parsed(receipt_raw)
    need(receipt.get("schema")==SCHEMA+".input-restoration"
         and receipt.get("status")=="RESTORED_EXACT_NINE_OUTPUT_NORMALIZED"
         and receipt.get("reader")==self_pin and receipt.get("literal_gzip_reader")==LIBRARIES["restore_metadata_custody.py"]
         and receipt.get("selection")==selection_pin and receipt.get("binding")==A.identity(binding_raw)
         and receipt.get("Root_DATA")==A.identity(data_raw) and receipt.get("source_adoption")==A.identity(source_raw)
         and receipt.get("execution_contract")==A.identity(contract_raw)
         and receipt.get("candidate")==custody["candidate"] and receipt.get("custody")==custody["custody"]
         and receipt.get("catalog")==custody["catalog"] and receipt.get("typed_tree")==custody["custody"]["tree"]
         and all(receipt.get(k) is False for k in ("repository_mutated","git_objects_created","refs_changed"))
         and all(type(receipt.get(k)) is int and receipt[k]==0 for k in ("original_requests","native_commands")),
         "EXACT_CURRENT_TYPED_RESTORATION_RECEIPT")
    catalog_raw=A.read_file(folder/"transport-catalog.json",16777216)
    catalog,declared,members=catalog_members(A,I,M,catalog_raw,custody,expected,contract,data)
    proofs={name:{"catalog_path":row["path"],"identity":row["identity"],
        "compressed_identity":row["compressed_identity"],"parts":row["parts"],
        "whole_gzip_inverse":True,"gzip_CRC_verified":True} for name,row in members.items()}
    need(equal(receipt.get("selected_gzip_members"),proofs),"ALL_WHOLE_GZIP_RECEIPTS")
    need((folder/"observations").is_dir() and not (folder/"observations").is_symlink()
         and {p.name for p in (folder/"observations").iterdir()}==set(bridge["source_observations"]),
         "COMPLETE_ORIGINAL_OBSERVATION_DIRECTORY")
    records={name:A.read_file(folder/"observations"/name,16777216) for name in bridge["source_observations"]}
    observed=observations(A,I,M,s,contract,bridge,custody,records)
    need(equal(receipt.get("runtime_observation"),observed)
         and equal(catalog.get("canonical_gates"),observed["canonical_gates"]),"RESTORED_RUNTIME_JOIN")
    actual_raw=R.git_read(repo,["ls-tree","-r","-l","-z","--full-tree",custody["custody"]["tree"]],33554432)
    need(R.typed_tree(M,I,actual_raw,custody["custody"]["tree"])==declared,"FRESH_COMPLETE_CUSTODY_TYPED_TREE")
    raw_commit(A,R.git_read(repo,["cat-file","commit",custody["custody"]["commit"]],1048576),
               custody["custody"],[custody["candidate"]["commit"]])
    actual_candidate_raw=R.git_read(repo,["cat-file","commit",custody["candidate"]["commit"]],1048576)
    need(actual_candidate_raw==records["candidate-commit.raw"],"FRESH_WHOLE_INPUT_CANDIDATE")
    raws={name:A.read_file(folder/name,FILE_CAP) for name in INPUTS}
    need(I.parsed(raws["continuation-report.json"])["input_custody"]["Root_DATA_adoption"]==data["previous_DATA"],
         "ACTUAL_BATCH_INPUT_DATA_CHAIN")
    initial,owner,verified=verify_outputs(A,I,E,L,C,B,repo,s,raws,binding["source_input_files"],
                                        baseline,source_tree,custody["candidate"],prior_selection,prior_metadata)
    context={"schema":SCHEMA+".verified-normalized-input","input_kind":"normalized-ledger-suffix",
        "Root_DATA_adoption":A.identity(data_raw),"binding":A.identity(binding_raw),
        "producer_SOURCE_adoption":A.identity(source_raw),"execution_contract":A.identity(contract_raw),
        "producer_SOURCE":contract["source"],"producer_helper":s["producer"]["program"],
        "producer_selection":s["producer"]["selection"],"current_input":A.identity(initial),
        "source_input_files":binding["source_input_files"],"input_candidate":custody["candidate"],
        "input_custody":custody["custody"],"transport":A.identity(receipt_raw),
        "whole_export_verification":verified,"runtime_observation":observed,
        "original_owner_category":"undeclared","original_owner_established":False,
        "new_registration_performed":False,"original_four_M_reexecuted":False,"native_acceptance":None}
    B.bounded_provenance_context(context)
    return initial,context,owner

def verify_outputs(A,I,E,L,C,B,repo,s,raws,files,baseline,source_tree,candidate,prior_selection,prior_metadata):
    need(set(raws)==set(files)==INPUTS,"COMPLETE_NINE_ORIGINAL_OUTPUT_DOMAIN")
    for name,body in raws.items():A.authenticate(body,files[name],"whole original batch/"+name)
    before=raws["input.manifest.json"];initial=raws["continued.manifest.json"]
    need(len(before)<=N.INPUT_MANIFEST_BOUND and len(initial)<=INPUT_MANIFEST_BOUND,"BOTH_PREDECESSOR_MANIFEST_BOUNDS")
    terminal=I.parsed(raws["terminal.json"]);report=I.parsed(raws["continuation-report.json"])
    patches=I.parsed(raws["continuation.patches.json"]);accounting=I.parsed(raws["row-accounting.json"])
    tree=I.parsed(raws["tree-proof.json"]);plan=I.parsed(raws["candidate-plan.json"])
    producer=s["producer"]
    need(terminal.get("schema")==PREDECESSOR_SCHEMA+".terminal" and terminal.get("status")=="SUCCESS"
         and terminal.get("genuine_input_authenticated") is True
         and equal(terminal.get("outputs"),{k:v for k,v in files.items() if k!="terminal.json"})
         and all(terminal.get(k) is False for k in ("repository_mutated","git_objects_created","refs_changed"))
         and type(terminal.get("native_commands")) is int and terminal["native_commands"]==0,
         "COMPLETE_SUCCESSFUL_BATCH_TERMINAL")
    need(report.get("schema")==PREDECESSOR_SCHEMA+".report"
         and report.get("status")=="NORMALIZED_SUFFIX_EXPORT_ONLY"
         and report.get("helper")==producer["program"] and report.get("selection")==producer["selection"]
         and report.get("source_base")==producer["source_base"] and report.get("source_target")==s["source_base"]
         and report.get("before")==files["input.manifest.json"] and report.get("after")==files["continued.manifest.json"]
         and report.get("candidate_plan")==files["candidate-plan.json"]
         and report.get("A_table")==producer["addition_table"]
         and report.get("M_table")==producer["language_table"] and report.get("A_additions")==3296
         and report.get("physical_language_transitions")==1
         and report.get("source_pairs")==1 and report.get("manifest_stages")==4
         and report.get("whole_manifest_inverse") is True
         and report.get("whole_old_bytes_preserved") is False
         and report.get("only_declared_owner_replacements_and_insertions") is False
         and report.get("only_declared_owner_replacements_insertions_and_whitespace") is True
         and report.get("all_original_JSON_tokens_preserved") is True
         and report.get("format_inverse_whole") is True
         and report.get("lexical_owner_witnesses_regenerated") is True
         and report.get("historical_approval_records")==227
         and report.get("unchanged_preservation_receipt")==A.RECEIPT_PIN
         and report.get("original_metadata_history_literal") is True
         and report.get("new_registration_performed") is False
         and report.get("original_four_M_reexecuted") is False,"EXACT_ACCEPTED_BATCH_REPORT")
    need(equal(report.get("output_identities_before_report"),
               {k:v for k,v in files.items() if k not in {"terminal.json","continuation-report.json"}})
         and all(report.get(k) is False for k in ("repository_mutated","git_objects_created","refs_changed"))
         and type(report.get("native_commands")) is int and report["native_commands"]==0
         and all(report.get(k) is None for k in ("actual_candidate","current_Python_tests",
             "physical_migration_validate","audit_preservation","canonical_generation","native_acceptance")),
         "SOURCE_ONLY_EXPORT_NOT_FALSE_RUNTIME_ACCEPTANCE")
    need(patches.get("schema")==PREDECESSOR_SCHEMA+".ordered-correspondence"
         and patches.get("before")==files["input.manifest.json"] and patches.get("after")==files["continued.manifest.json"]
         and patches.get("selection")==producer["selection"] and patches.get("whole_inverse") is True
         and patches.get("exact_stage_order")==producer["manifest_stages"]
         and [x["kind"] for x in patches.get("stages",[])]==producer["manifest_stages"],"EXACT_PRIOR_THREE_STAGE_DOMAIN")
    N.normalized_staged_inverse(A,I,E,L,B,before,initial,patches["stages"])
    need(accounting.get("schema")==PREDECESSOR_SCHEMA+".row-accounting"
         and accounting.get("registration_performed") is False
         and accounting.get("original_four_M_reexecuted") is False
         and accounting.get("historical_approvals")==227 and len(accounting.get("stages",[]))==2
         and equal(accounting.get("final_established_owner"),report.get("final_established_owner")),
         "COMPLETE_ESTABLISHED_OWNER_ACCOUNTING")
    stages=accounting["stages"]
    need([x["stage"] for x in stages]==["A3296","M248-256"]
         and stages[0].get("kind")=="A","PRIOR_ACCOUNTING_ORDER")
    added=stages[0]["accounting"]
    need(added.get("schema")=="p196.ledger-append.row-accounting.v1"
         and added.get("table")==producer["addition_table"]
         and len(added.get("added_rows",[]))==3296 and added.get("unmodified_previous_rows") is True
         and added.get("whole_old_bytes_retained") is True,"COMPLETE_PRIOR_DECLARED_A_ROWS")
    old_text,old,_,_,_=E.parse_manifest(before)
    text,doc,locations,_,_=E.parse_manifest(initial)
    key="accepted_normalized_suffix_"+producer["selection"]["git_blob"]
    append_key="accepted_intake_append_"+producer["addition_table"]["git_blob"]
    need(report.get("continuation_key")==key and set(doc)==set(old)|{key,append_key}
         and isinstance(old.get(PRESERVED),dict) and isinstance(old.get(OLD_METADATA_KEY),dict),
         "LITERAL_PREDECESSOR_HISTORY_DOMAIN")
    owner=copy.deepcopy(accounting["final_established_owner"])
    need(owner.get("owner_category")=="new_files" and owner.get("owner_established") is True
         and owner.get("original_path")==LANGUAGE and owner.get("current_subject")==s["M"]["before"]
         and owner.get("source")==s["source_base"] and owner.get("input_ledger")==A.identity(initial)
         and owner.get("original_owner_category")=="undeclared" and owner.get("original_owner_established") is False
         and owner.get("new_registration_performed") is False,"GENUINE_EXISTING_248_OWNER")
    need(LANGUAGE not in baseline and not owner["owners"]["moves"] and not owner["owners"]["edits"]
         and len(owner["owners"]["new_files"])==1,"ONE_EXISTING_NEW_FILES_OWNER")
    pointer=owner["owners"]["new_files"][0]["pointer"]
    need(pointer[0]=="new_files" and type(pointer[1]) is int and 0<=pointer[1]<len(old["new_files"]),
         "ORIGINAL_OWNER_INDEX_RETAINED")
    expected=copy.deepcopy(old["new_files"]);expected[pointer[1]]=owner["owners"]["new_files"][0]["row"]
    need(equal(doc["new_files"],expected+added["added_rows"]),"ONLY_PRIOR_EXACT_OWNER_AND_A_ROWS")
    for name,value in old.items():
        if name!="new_files":need(equal(doc[name],value),"PRIOR_TOP_LEVEL_LITERAL:"+name)
    migration=L.PhysicalMigration(repo,doc)
    need(migration.original_path(LANGUAGE)==LANGUAGE,"EXACT_ORIGINAL_OWNER_PATH")
    rows=C.selected_rows(doc,locations,text,migration,LANGUAGE)
    need(not rows["moves"] and not rows["edits"] and len(rows["new_files"])==1,"UNIQUE_CURRENT_OWNER_DOMAIN")
    row=rows["new_files"][0];known=owner["owners"]["new_files"][0]
    need(row["pointer"]==known["pointer"] and equal(row["row"],known["row"])
         and A.identity(row["raw"])==known["raw_row_identity"],"COMPLETE_CURRENT_OWNER_RAW_BYTES")
    before_body=s["M"]["before"]
    need(row["row"].get("path")==LANGUAGE and row["row"].get("mode")=="100644"
         and row["row"].get("blob")==before_body["git_blob"]
         and type(row["row"].get("bytes")) is int and row["row"]["bytes"]==before_body["bytes"]
         and row["row"].get("sha256")==before_body["sha256"],"EXACT_CURRENT_248_WHOLE_BODY")
    last=stages[-1]
    need(last.get("source_target")==s["source_base"] and len(last.get("owner_rows",[]))==1
         and last["owner_rows"][0].get("collection")=="new_files"
         and last["owner_rows"][0].get("index")==pointer[1]
         and equal(last["owner_rows"][0].get("after"),known["row"]),"FINAL_ACCOUNTING_AFTERIMAGE_JOIN")
    pairs=[I.parsed(line) for line in raws["source-pairs.jsonl"].splitlines()]
    need(len(pairs)==1,"ONE_WHOLE_ORIGINAL_SUFFIX_SOURCE_PAIR")
    pair=pairs[0]
    bodies={}
    for field in ("before","after"):
        bodies[field]=pair["complete_"+field+"_utf8"].encode("utf-8")
        A.authenticate(bodies[field],pair[field],"whole prior language "+field)
    need(prior_selection["schema"]==PREDECESSOR_SCHEMA+".selection"
         and prior_selection["source_base"]==producer["source_base"]
         and prior_selection["source_target"]==s["source_base"]
         and prior_selection["A"]["table"]["identity"]==producer["addition_table"]
         and prior_selection["M"]["table"]["identity"]==producer["language_table"],
         "WHOLE_SELECTED_PREDECESSOR_SELECTION_SCOPE")
    expected_patch=N.language_inverse(A,I,E,L,C,prior_metadata,bodies["before"],bodies["after"],prior_selection["M"])
    expected_pair={"path":LANGUAGE,"before":A.identity(bodies["before"]),"after":A.identity(bodies["after"]),
        "complete_before_utf8":bodies["before"].decode("utf-8"),
        "complete_after_utf8":bodies["after"].decode("utf-8"),
        "forward":[expected_patch],"whole_inverse":True,"plan":prior_selection["M"]["plan"]["identity"],
        "actual_owner":{"base":prior_selection["after_additions"],"target":s["source_base"]},
        "new_registration_performed":False}
    need(equal(pair,expected_pair) and pair["after"]==s["M"]["before"],
         "COMPLETE_PREDECESSOR_SOURCE_BODY_AND_INVERSE_LITERAL")
    need(tree.get("schema")==PREDECESSOR_SCHEMA+".complete-tree-proof"
         and tree.get("baseline")=={"commit":A.BASELINE,"tree":A.BASELINE_TREE}
         and tree.get("source_base")==producer["source_base"] and tree.get("source_target")==s["source_base"]
         and tree.get("target_files")==s["base_files"] and tree.get("all_before_after_leaf_domains_checked") is True
         and tree.get("all_roots_rehashed") is True and len(tree.get("A_stages",[]))==1
         and len(tree.get("complete_historical_versions",[]))==1 and tree.get("native_acceptance") is None,
         "PRIOR_COMPLETE_PHYSICAL_PROOF")
    historical=tree["complete_historical_versions"][0]
    need(historical.get("versions")==11495 and historical.get("predecessors")==38
         and historical.get("all_exact_target_memberships") is True
         and historical.get("complete_sidecar_read") is True
         and historical.get("historical_status_and_occurrences_retained") is True,
         "WHOLE_PRIOR_SUFFIX_HISTORY_DOMAIN")
    expansion=tree.get("lossless_history_expansion")
    need(isinstance(expansion,dict) and expansion.get("schema")==PREDECESSOR_SCHEMA+".lossless-indexed-history-expansion"
         and expansion.get("compact_manifest")==prior_selection["A"]["manifest"]["identity"]
         and expansion.get("compact_history")==prior_selection["A"]["historical_versions"]["identity"]
         and expansion.get("matrix_rows")==11495 and expansion.get("before_rows")==38
         and expansion.get("omitted_aliases")==3 and expansion.get("all_cells_indices_occurrences_status_literal") is True
         and expansion.get("complete_original_version_inverse") is True
         and expansion.get("legacy_dictionary_acceptance_inferred") is False
         and expansion.get("native_acceptance") is None,"WHOLE_PRIOR_ACCEPTED_HISTORY_SCOPE")
    for label,field in (("manifest_utf8","compact_manifest"),("history_utf8","compact_history")):
        A.authenticate(expansion["original_compact_bodies"][label].encode("utf-8"),expansion[field],
                       "literal accepted predecessor historical bytes/"+label)
    before_format=N.whitespace_restore(A,I,initial,patches["stages"][-1]["inverse"])
    prior_owner=copy.deepcopy(owner)
    bt,bd,bl,_,_=E.parse_manifest(before_format)
    rows_before=C.selected_rows(bd,bl,bt,L.PhysicalMigration(repo,bd),LANGUAGE)
    need(not rows_before["moves"] and not rows_before["edits"]
         and len(rows_before["new_files"])==1,"PRE_FORMAT_OWNER_DOMAIN")
    prior_owner["owners"]["new_files"][0]["raw_row_identity"]=A.identity(rows_before["new_files"][0]["raw"])
    rebuilt,lexical=N.lexical_owner(A,I,E,L,C,repo,before_format,initial,prior_owner,s["M"]["before"],s["source_base"])
    need(equal(rebuilt,owner) and equal(lexical,accounting.get("lexical_owner_regeneration")),
         "COMPLETE_ACTUAL_PREDECESSOR_LEXICAL_WITNESS")
    measured=report.get("measured_capacity")
    need(isinstance(measured,dict) and measured.get("actual_manifest_bytes")==len(initial)
         and measured.get("publication_blob_bytes")==PUBLICATION_BLOB_CAP
         and measured.get("remaining_blob_bytes")==PUBLICATION_BLOB_CAP-len(initial)
         and measured.get("publication_authorized") is False,"ACTUAL_PREDECESSOR_PUBLICATION_CAP")
    E.logical_current_check(migration,A.logical_tree(baseline),A.logical_tree(source_tree))
    expected_tree=dict(source_tree)
    expected_tree[MANIFEST]={"mode":"100644","git_blob":A.identity(initial)["git_blob"],"bytes":len(initial)}
    need(I.hierarchy_hash(expected_tree)==candidate["tree"] and plan.get("tree")==candidate["tree"]
         and plan.get("schema")=="p196.ledger-append.candidate-plan.v1"
         and plan.get("base_commit")==s["source_base"]["commit"] and plan.get("base_tree")==s["source_base"]["tree"]
         and plan.get("ordered_parents")==[s["source_base"]["commit"]]
         and plan.get("operation",{}).get("path")==MANIFEST
         and plan["operation"].get("action")=="M" and plan["operation"].get("after")==A.identity(initial)
         and plan.get("actual_commit") is None and plan.get("actual_tree_created") is False,
         "WHOLE_ACTUAL_PREDECESSOR_CANDIDATE_JOIN")
    return initial,owner,{"report":files["continuation-report.json"],"terminal":files["terminal.json"],
        "patches":files["continuation.patches.json"],"whole_four_stage_inverse":True,
        "one_complete_source_pair_and_inverse":True,"lossless_format_and_lexical_owner_verified":True,"old_top_level_and_227_literal":True,
        "original_owner_category":"undeclared","original_owner_established":False,
        "new_registration_performed":False,"original_four_M_reexecuted":False}

def typed_tuple(pin,mode="100644"):
    return {"mode":mode,"git_blob":pin["git_blob"],"bytes":pin["bytes"]}


def operation_tuple(value):
    if value is None:return None
    need(set(value)=={"mode","type","sha","size"} and value["type"]=="blob"
         and value["mode"] in {"100644","100755"} and type(value["size"]) is int,
         "EXACT_PHYSICAL_OPERATION_TUPLE")
    return {"mode":value["mode"],"git_blob":value["sha"],"bytes":value["size"]}


def r7_scope(A,I,table,addition):
    need(table.get("schema")=="p196.declared-exact-path-shortening-transition.v1"
         and table.get("sealed_predecessor_tables_unchanged") is True
         and table.get("ref_updates")==0 and table.get("current_runtime_owner") is False,
         "SEPARATE_TYPED_R7_TABLE")
    counts=table["counts"]
    need(equal({k:counts[k] for k in ("renamed","added","modified","deleted","net_file_delta",
              "base_files","target_files","complete_original_versions","retained_before_versions",
              "metadata_replacement_spans")},
         {"renamed":7,"added":7,"modified":2,"deleted":7,"net_file_delta":0,
          "base_files":88225,"target_files":88225,"complete_original_versions":3453,
          "retained_before_versions":7,"metadata_replacement_spans":28}),"EXACT_R7_TYPED_COUNTS")
    renamed=table["renamed_files"];modified=table["modified_files"]
    need(len(renamed)==7 and len(modified)==2 and len(table["operations"])==16,"EXACT_R7_DOMAINS")
    index={r["path"]:r for r in addition["new_files"]}
    need(len(index)==len(addition["new_files"]),"UNIQUE_FROZEN_A_OWNERS")
    before_rows=[];after_rows=[];seen_old=set();seen_new=set()
    for row in renamed:
        old=A.safe_path(row["before_path"]);new=A.safe_path(row["after_path"])
        need(old!=new and old not in seen_old and new not in seen_new and new not in index,
             "R7_RENAME_UNIQUE_FRESH_DESTINATION")
        seen_old.add(old);seen_new.add(new)
        need(row["mode"]=="100644" and row["type"]=="blob"
             and row["status"]=="INERT_ORIGINAL_WORKFLOW"
             and row["source_bytes_changed"] is False and row["whole_body_preserved"] is True
             and len(old.split("/"))==row["before_depth"]==15
             and len(new.split("/"))==row["after_depth"]==11,
             "R7_INERT_WHOLE_WORKFLOW_STATUS")
        expected=index.get(old);prior=row["expected_A_origin_row"]
        need(equal(expected,prior) and prior["original_path"]==row["original_path"]
             and prior["original_commit"]==row["original_snapshot"]
             and (prior["mode"],prior["blob"],prior["bytes"])==
                 (row["mode"],row["identity"]["git_blob"],row["identity"]["bytes"]),
             "R7_AUTHENTICATED_A_BEFORE_ROW")
        changed=copy.deepcopy(prior);changed["path"]=new
        need(equal(changed,row["expected_A_origin_row_after_path_only"]),"R7_ONLY_PATH_FIELD_CHANGES")
        before_rows.append(prior);after_rows.append(changed)
    allowed_reference_paths={
        "docs/audit/migrations/first-hit197-terminal66/ORIGINAL_PATHS.json",
        "docs/audit/migrations/first-hit197-terminal66/WORKFLOW_HISTORY.json"}
    need({r["path"] for r in modified}==allowed_reference_paths,"ONLY_TWO_AUTHORED_REFERENCE_OWNERS")
    for row in modified:
        path=A.safe_path(row["path"]);prior=row["expected_A_origin_row"]
        need(path not in seen_old and path not in seen_new and row["status"]=="M"
             and equal(index.get(path),prior),"R7_TWO_EXISTING_A_SUPPORT_OWNERS")
        need(operation_tuple(row["before"])==typed_tuple(row["whole_before"])
             and operation_tuple(row["after"])==typed_tuple(row["whole_after"])
             and (prior["mode"],prior["blob"],prior["bytes"])==
                 ("100644",row["whole_before"]["git_blob"],row["whole_before"]["bytes"]),
             "R7_COMPLETE_REFERENCE_BEFORE_AFTER")
        changed=copy.deepcopy(prior)
        changed.update(blob=row["whole_after"]["git_blob"],bytes=row["whole_after"]["bytes"])
        if "sha256" in changed:changed["sha256"]=row["whole_after"]["sha256"]
        need(equal(changed,row["expected_A_origin_row_after_identity_only"]),
             "R7_ONLY_REFERENCE_IDENTITY_FIELDS_CHANGE")
        before_rows.append(prior);after_rows.append(changed);seen_old.add(path);seen_new.add(path)
    need(len(before_rows)==len(after_rows)==9 and len(seen_old)==len(seen_new)==9,
         "EXACT_NINE_REAL_A_OWNERS")
    projection=table["literal_A_table_row_projection"]
    for name,rows in (("before",before_rows),("after",after_rows)):
        raw=b"".join(json.dumps(x,ensure_ascii=False,separators=(",",":"),allow_nan=False).encode("utf-8")+b"\n"
                     for x in rows)
        A.authenticate(raw,projection[name],"whole nine-row fixed A projection/"+name)
    need(projection["utf8_delta"]==-301,"R7_PROJECTION_NOT_FULL_CAPACITY")
    return list(zip(before_rows,after_rows))


def r7_tree(A,I,table,before,after,read_blob):
    need(len(before)==len(after)==88225
         and I.hierarchy_hash(before)==table["source_base"]["tree"]
         and I.hierarchy_hash(after)==table["source_target"]["tree"],"R7_COMPLETE_ROOTS")
    changes={p:("A" if p not in before else "D" if p not in after else "M")
             for p in set(before)|set(after) if before.get(p)!=after.get(p)}
    expected={};forward=dict(before)
    for op in table["operations"]:
        path=A.safe_path(op["path"]);need(path not in expected,"UNIQUE_R7_OPERATION")
        status=op["status"];prior=operation_tuple(op["before"]);next_=operation_tuple(op["after"])
        need(changes.get(path)==status and before.get(path)==prior and after.get(path)==next_,
             "R7_ACTUAL_OPERATION_JOIN")
        need((status=="A" and prior is None and next_ is not None)
             or (status=="D" and prior is not None and next_ is None)
             or (status=="M" and prior is not None and next_ is not None),"R7_OPERATION_KIND")
        expected[path]=status
        if next_ is None:del forward[path]
        else:forward[path]=next_
    need(changes==expected and forward==after,"R7_COMPLETE_FORWARD_AND_UNCHANGED_BOUNDARIES")
    inverse=dict(after)
    for op in reversed(table["operations"]):
        if op["before"] is None:del inverse[op["path"]]
        else:inverse[op["path"]]=operation_tuple(op["before"])
    need(inverse==before,"R7_WHOLE_TREE_INVERSE")
    for row in table["renamed_files"]:
        expected_tuple=typed_tuple(row["identity"])
        need(before.get(row["before_path"])==after.get(row["after_path"])==expected_tuple
             and row["before_path"] not in after and row["after_path"] not in before,
             "R7_NO_OLD_PATH_OR_BODY_LOSS")
        A.authenticate(read_blob(row["identity"]["git_blob"],row["identity"]["bytes"]),
                       row["identity"],"whole unchanged inert workflow")
    return {"schema":SCHEMA+".R7-physical-proof","before":table["source_base"],"after":table["source_target"],
        "added":7,"deleted":7,"modified":2,"all_leaf_domains":True,"whole_tree_inverse":True,
        "unchanged_leaf_tuples":len(before)-9,"whole_seven_workflows_hashed":True,"native_acceptance":None}


def utf16_character_index(text,units):
    need(type(units) is int and units>=0,"INTEGER_UTF16_COORDINATE")
    offset=0
    for index,char in enumerate(text):
        if offset==units:return index
        offset+=2 if ord(char)>65535 else 1
        need(offset<=units,"NO_SURROGATE_MIDPOINT")
    need(offset==units,"UTF16_COORDINATE_IN_DOMAIN")
    return len(text)


def reference_pair(A,I,E,L,table,row,before,after):
    A.authenticate(before,row["whole_before"],"whole R7 reference before")
    A.authenticate(after,row["whole_after"],"whole R7 reference after")
    text=before.decode("utf-8");newtext=after.decode("utf-8");inverse=row["whole_byte_inverse"]
    need(inverse.get("complete") is True and len(inverse.get("spans",[]))==14
         and inverse["utf8_delta"]==-602 and len(after)-len(before)==-602,
         "COMPLETE_FOURTEEN_REFERENCE_SPANS")
    splices=[];counts={i:0 for i in range(7)};previous=-1;after_previous=-1
    for span in inverse["spans"]:
        number=span["rename"];need(type(number) is int and number in counts,"R7_SPAN_SELECTOR")
        renamed=table["renamed_files"][number]
        need(span["before"]==renamed["before_path"] and span["after"]==renamed["after_path"],
             "EXACT_SELECTED_PATH_SUBSTITUTION")
        start=utf16_character_index(text,span["utf16_start"])
        end=utf16_character_index(text,span["utf16_end"])
        new_start=utf16_character_index(newtext,span["after_utf16_start"])
        new_end=utf16_character_index(newtext,span["after_utf16_end"])
        need(start>=previous and end>start and new_start>=after_previous and new_end>new_start
             and text[start:end]==span["before"] and newtext[new_start:new_end]==span["after"],
             "EXACT_UTF16_TO_UTF8_REFERENCE_WITNESSES")
        previous=end;after_previous=new_end;counts[number]+=1
        splices.append((start,end,span["after"],"R7/reference/"+str(number)))
    need(all(n==2 for n in counts.values()),"TWO_SPANS_PER_EXACT_WORKFLOW")
    patches=E.byte_patches(before,text,splices)
    need(len(patches)==14 and E.forward(before,patches)==after
         and L.restore_edits(after,patches)==before,"WHOLE_REFERENCE_BYTE_FORWARD_INVERSE")
    I.parsed(before);I.parsed(after)
    return {"path":row["path"],"kind":"authored-reference","before":A.identity(before),"after":A.identity(after),
        "complete_before_utf8":text,"complete_after_utf8":newtext,"forward":patches,
        "original_utf16_spans":inverse["spans"],"coordinate_unit":"UTF-8 bytes",
        "whole_inverse":True,"new_registration_performed":False}


def r7_history(A,I,B,addition,table,manifest,history,original_mraw,original_hraw,current_mraw,
               projection_raw,base,target,read_blob):
    overlay=table["historical_locator_overlay"]
    for raw,pin,label in ((original_mraw,overlay["original_manifest"],"original matrix"),
                          (original_hraw,overlay["immutable_original_sidecar"],"immutable history"),
                          (current_mraw,overlay["current_manifest"],"current matrix"),
                          (projection_raw,overlay["computed_projection_identity"],"complete current projection")):
        A.authenticate(raw,pin,"R7/"+label)
    need(overlay["complete_obligation_count"]==3453
         and all(overlay.get(k) is True for k in ("all_original_version_inverse_tuples_literal",
            "all_600_existing_aliases_literal","all_329_within_aliases_literal",
            "all_7_retained_predecessors_literal","whole_projection_inverse")),
         "ALL_R7_HISTORICAL_BOUNDARIES")
    original=I.parsed(original_mraw);current=I.parsed(current_mraw);h=I.parsed(original_hraw)
    need(equal({k:v for k,v in original.items() if k!="rows"},
               {k:v for k,v in current.items() if k!="rows"})
         and len(original["rows"])==len(current["rows"])==3453,"R7_MATRIX_METADATA_LITERAL")
    changes=overlay["selector_changes"]
    need([x["matrix_row"] for x in changes]==[6,7,10,11,12,13,15]
         and len(changes)==7,"SEVEN_EXACT_HISTORICAL_LOCATOR_INDICES")
    by_index={x["matrix_row"]:x for x in changes};covered=copy.deepcopy(h["complete_obligation_coverage"])
    view=copy.deepcopy(manifest);side=copy.deepcopy(history);projected=copy.deepcopy(addition)
    replacements={before["path"]:after for before,after in r7_scope(A,I,table,addition)}
    projected["new_files"]=[copy.deepcopy(replacements.get(row["path"],row)) for row in addition["new_files"]]
    for index,(old,new) in enumerate(zip(original["rows"],current["rows"])):
        if index not in by_index:
            need(equal(old,new),"ALL_UNSELECTED_HISTORICAL_CELLS_LITERAL")
            continue
        change=by_index[index];rename=next((r for r in table["renamed_files"]
                                          if r["original_path"]==change["original_path"]),None)
        need(rename is not None and change["coverage_array_index"]==index
             and old[0]==rename["original_path"] and old[1]==rename["identity"]["git_blob"]
             and old[5]==old[6]==rename["before_path"] and old[7]=="physical_new_content"
             and not any(x[0]=="before" for x in old[4]),"R7_EXACT_ORIGINAL_HISTORY_ROW")
        expected=copy.deepcopy(old);expected[5]=expected[6]=rename["after_path"]
        need(equal(expected,new) and change["original_git_blob"]==old[1]
             and change["original_snapshot"]==rename["original_snapshot"],
             "ONLY_TWO_CANONICAL_LOCATOR_CELLS_CHANGE")
        need(equal(change["original_selector"],covered[index])
             and change["current_canonical_selector"]==[index,[["new_files",rename["after_path"]]]],
             "EXACT_OLD_AND_CURRENT_HISTORY_SELECTORS")
        covered[index]=copy.deepcopy(change["current_canonical_selector"])
        view["rows"][index]["logical_subject_path"]=rename["after_path"]
        view["rows"][index]["canonical_path"]=rename["after_path"]
        side["complete_obligation_coverage"][index]["canonical_path"]=rename["after_path"]
        side["complete_obligation_coverage"][index]["runtime_selectors"]=[
            {"kind":"new_files","path":rename["after_path"]}]
    need(equal(covered,I.parsed(projection_raw)),"ALL3453_CURRENT_SELECTOR_ROWS")
    need(equal(side["complete_original_version_inverse"],history["complete_original_version_inverse"])
         and equal(side["complete_before_versions"],history["complete_before_versions"])
         and equal(view["retained_predecessor_versions"],manifest["retained_predecessor_versions"])
         and len(side["omitted_runtime_aliases"])==0,"ALL_BEFORE_IMAGES_AND_ORIGIN_INVERSES_LITERAL")
    for name in ("opaque_content_aliases","within_attachment_aliases","retained_predecessor_aliases"):
        need(equal(projected.get(name),addition.get(name)),"R7_ALIAS_ARRAY_LITERAL:"+name)
    result=B.historical_rows(A,I,projected,view,side,base,target,read_blob)
    restored=copy.deepcopy(covered)
    for change in changes:restored[change["matrix_row"]]=copy.deepcopy(change["original_selector"])
    need(equal(restored,h["complete_obligation_coverage"]),"WHOLE_CURRENT_SELECTOR_INVERSE")
    return {"schema":SCHEMA+".historical-locator-overlay","original_manifest":A.identity(original_mraw),
        "immutable_original_history":A.identity(original_hraw),"current_manifest":A.identity(current_mraw),
        "complete_current_projection":A.identity(projection_raw),"selector_changes":changes,
        "complete_current_membership":result,"whole_selector_inverse":True,
        "all3453_origin_and_status_rows_preserved":True,"all7_before_images_literal":True,
        "all_original_compact_history_bytes_preserved":True,"new_A_acceptance_claimed":False,
        "typed_projection_only_never_passed_to_A_append":True,"native_acceptance":None}


def r7_owner_rows(A,I,E,L,C,repo,current,baseline,before_tree,after_tree,addition,table):
    selected_pairs=r7_scope(A,I,table,addition)
    text,doc,locations,arrays,_=E.parse_manifest(current);migration=L.PhysicalMigration(repo,doc)
    E.logical_current_check(migration,A.logical_tree(baseline),A.logical_tree(before_tree))
    replacements={};accounts=[];baseline_destinations={migration.resolve(p) for p in baseline}
    for prior,after in selected_pairs:
        path=prior["path"];destination=after["path"]
        need(path not in baseline and path not in baseline_destinations
             and destination not in baseline and destination not in baseline_destinations
             and path not in migration.edits and destination not in migration.edits,
             "R7_ONLY_ALREADY_APPENDED_NEW_FILE_OWNERS")
        rows=C.selected_rows(doc,locations,text,migration,path)
        need(not rows["moves"] and not rows["edits"] and len(rows["new_files"])==1,
             "R7_UNIQUE_CURRENT_NEW_FILE_OWNER")
        owner=rows["new_files"][0];index=owner["pointer"][1]
        need(index not in replacements and equal(owner["row"],prior),"R7_EXACT_CURRENT_A_ROW_VALUE")
        if destination!=path:
            occupied=C.selected_rows(doc,locations,text,migration,destination)
            need(not any(occupied.values()),"R7_DESTINATION_OWNER_COLLISION")
        need(before_tree.get(path)=={"mode":prior["mode"],"git_blob":prior["blob"],"bytes":prior["bytes"]}
             and after_tree.get(destination)=={"mode":after["mode"],"git_blob":after["blob"],"bytes":after["bytes"]},
             "R7_OWNER_AND_PHYSICAL_LEAF_JOIN")
        replacements[index]=after
        start,end=locations["new_files"][index]
        begin=len(text[:start].encode("utf-8"));finish=begin+len(owner["raw"])
        need(current[begin:finish]==owner["raw"],"R7_BEFORE_LEXICAL_BYTES")
        accounts.append({"collection":"new_files","index":index,"pointer":owner["pointer"],
            "before":prior,"after":after,"before_raw_identity":A.identity(owner["raw"]),
            "before_utf8_start":begin,"before_utf8_end":finish,
            "complete_before_utf8":owner["raw"].decode("utf-8"),"operation":"replace",
            "registered_in_selected_A":True,"new_registration_performed":False})
    spans=E.array_splices(text,"new_files",locations["new_files"],arrays["new_files"],replacements,set(),[])
    patches=E.byte_patches(current,text,spans);final=E.forward(current,patches)
    need(len(patches)==9 and L.restore_edits(final,patches)==current,"NINE_WHOLE_R7_OWNER_ROW_INVERSES")
    nt,nd,nl,_,_=E.parse_manifest(final)
    need(set(nd)==set(doc),"NO_R7_TOP_LEVEL_OR_OWNER_ADDITIONS")
    for key,value in doc.items():
        expected=([replacements.get(i,row) for i,row in enumerate(value)] if key=="new_files" else value)
        need(equal(nd[key],expected),"ALL_OTHER_LEDGER_ROWS_AND_METADATA_LITERAL:"+key)
    E.logical_current_check(L.PhysicalMigration(repo,nd),A.logical_tree(baseline),A.logical_tree(after_tree))
    for account in accounts:
        start,end=nl["new_files"][account["index"]];raw=nt[start:end].encode("utf-8")
        begin=len(nt[:start].encode("utf-8"))
        need(equal(nd["new_files"][account["index"]],account["after"])
             and final[begin:begin+len(raw)]==raw,"R7_AFTER_LEXICAL_BYTES")
        account.update(after_raw_identity=A.identity(raw),after_utf8_start=begin,
                       after_utf8_end=begin+len(raw),complete_after_utf8=raw.decode("utf-8"))
    stage={"stage":"R7-path-and-reference-owners","kind":"R","before":A.identity(current),
           "after":A.identity(final),"coordinate_unit":"original UTF-8 bytes","forward":patches,
           "whole_inverse":True}
    accounting={"stage":"R7","kind":"R","source_base":table["source_base"],"source_target":table["source_target"],
        "owner_rows":accounts,"prior_rows_literal_except_nine":True,"baseline_owner_edits":0,
        "new_registration_performed":False,"language_owner_changed":False}
    return final,stage,accounting


def r7_lexical(A,I,E,L,C,repo,final,account):
    text,doc,locations,_,_=E.parse_manifest(final);migration=L.PhysicalMigration(repo,doc);witnesses=[]
    for item in account["owner_rows"]:
        rows=C.selected_rows(doc,locations,text,migration,item["after"]["path"])
        need(not rows["moves"] and not rows["edits"] and len(rows["new_files"])==1,"FINAL_R7_OWNER_DOMAIN")
        row=rows["new_files"][0]
        need(row["pointer"]==item["pointer"] and equal(row["row"],item["after"]),"FINAL_R7_POINTER_VALUE")
        start,end=locations["new_files"][item["index"]];begin=len(text[:start].encode("utf-8"))
        need(final[begin:begin+len(row["raw"])]==row["raw"],"FINAL_R7_WHOLE_UTF8_COORDINATE")
        witnesses.append({"pointer":row["pointer"],"row":row["row"],"manifest":A.identity(final),
            "utf8_start":begin,"utf8_end":begin+len(row["raw"]),"complete_utf8":row["raw"].decode("utf-8"),
            "raw_row_identity":A.identity(row["raw"]),"new_registration_performed":False})
    need(len(witnesses)==9,"ALL_NINE_FINAL_LEXICAL_WITNESSES")
    return witnesses


def protected_boundaries(A,I,trees):
    first=trees[0];protected={p:v for p,v in first.items()
                             if not (p.startswith("docs/") or p.startswith("research/"))}
    for tree in trees[1:]:
        need({p:v for p,v in tree.items()
              if not (p.startswith("docs/") or p.startswith("research/"))}==protected,
             "ALL_ACTIVE_LEAN_REGISTRY_NATIVE_TOOLS_WORKFLOWS_LITERAL")
    return {"protected_leaf_count":len(protected),"protected_hierarchy":I.hierarchy_hash(protected),
        "complete_non_docs_research_tuple_domain":True,"new_native_acceptance":None,
        "global_compilation_kernel_registry_and_reference_gates":"REMAIN_REQUIRED"}
def physical_inputs(A,I,C,B,root,s):
    entry=s["A"];raw=selected_raw(A,root,entry["table"],33554432);table=I.parsed(raw)
    need(table["source_base"]==s["source_base"] and table["source_target"]==s["after_additions"]
         and len(table["stages"])==1 and table["counts"]["added"]==2544
         and table["counts"]["base_files"]==85681 and table["counts"]["target_files"]==88225,
         "EXACT_SINGLE_A2544_SCOPE")
    profile=append_profile(A,s,table);A.selected_table(I,profile,raw)
    adoption=I.parsed(selected_raw(A,root,entry["Root_adoption"],4194304))
    need(adoption.get("schema")=="p196.root-physical-intake-adoption.v1"
         and adoption.get("status")=="ACCEPTED_PHYSICAL_PRESERVATION_INTAKE"
         and adoption.get("owner_agent_id")==879 and adoption.get("root_review_actor")=="/root"
         and A.source_tuple(adoption["candidate"])==table["source_target"]
         and adoption["ordered_parents"]==table["physical_proof"]["ordered_parents"]
         and adoption["source"]==entry["source"] and adoption["actual"]==entry["actual"]
         and adoption["declared_ledger"]==entry["table"]["identity"]
         and adoption["current_ownership"] is None and adoption["current_native"] is False,
         "GENUINE_A2544_PHYSICAL_ONLY_ADOPTION")
    adoptions=A.physical_adoptions(I,root,profile)
    mraw=selected_raw(A,root,entry["manifest"],33554432)
    hraw=selected_raw(A,root,entry["historical_versions"],16777216)
    manifest,history,expansion=expand_indexed_history(A,I,B,table,mraw,hraw)
    need(restore_indexed_history(A,I,manifest,history,expansion)==(mraw,hraw)
         and expansion["matrix_rows"]==3453 and expansion["before_rows"]==7
         and expansion["omitted_aliases"]==0,"EXACT_3453_VERSION_SEVEN_PREDECESSOR_INVERSE")
    contract=I.parsed(selected_raw(A,root,s["source_contract"],1048576))
    need(equal(contract["current_bounds"],A.LIMITS),"LITERAL_A_LIMITS_AND_SOURCE_CONTRACT")
    entry=s["M"];metadata=I.parsed(selected_raw(A,root,entry["table"],4194304))
    proof=I.parsed(selected_raw(A,root,entry["Root_adoption"],4194304))
    operation=C.table_operation(metadata)
    need(metadata["source_base"]==s["after_additions"] and metadata["source_target"]==s["after_metadata"]
         and metadata["ordered_parents"]==[s["after_additions"]["commit"]]
         and metadata["counts"]["base_files"]==metadata["counts"]["target_files"]==88225,
         "EXACT_SINGLE_M256258_SCOPE")
    need(proof.get("schema")=="p196.root-physical-metadata-adoption.v1"
         and proof.get("status")=="ACCEPTED_PHYSICAL_METADATA_TRANSITION"
         and proof.get("root_review_actor")=="/root" and proof.get("owner_agent_id")==879
         and A.source_tuple(proof["candidate"])==s["after_metadata"]
         and proof["ordered_parents"]==metadata["ordered_parents"] and proof["source"]==entry["source"]
         and proof["declared_table"]==entry["table"]["identity"]
         and proof["whole_before"]==entry["before"] and proof["whole_after"]==entry["after"]
         and proof["genuine_current_A_adoption"]==s["A"]["Root_adoption"]["identity"]
         and proof["prior_metadata_adoption"]==entry["prior_adoption"]
         and proof["verification"]["full_file_inverse"] is True
         and proof["verification"]["full_tree_inverse"] is True
         and proof["current_ownership"] is None and proof["current_native"] is False,
         "GENUINE_M258_ADOPTION_DISTINCT_FROM_RUNTIME_OWNER")
    need(metadata["current_A_join"]=={"target":s["after_additions"],
          "table":s["A"]["table"]["identity"],"Root_adoption":None}
         and metadata["current_Root_adoption"] is None,"AUTHOR_PENDING_SLOTS_RETAINED_LITERAL")
    need(metadata["required_prior_metadata_table"]==entry["prior_table"]
         and metadata["required_prior_metadata_adoption"]==entry["prior_adoption"]
         and metadata["required_originals"]==entry["originals"]
         and metadata["required_companions"]==entry["companions"],"EXACT_PRIOR_LANGUAGE_AND_READING_JOINS")
    plan=selected_raw(A,root,entry["plan"],4194304)
    need(metadata["owner_input_plan"]["identity"]==entry["plan"]["identity"]
         and metadata["owner_input_plan"]["complete_utf8"].encode("utf-8")==plan,
         "WHOLE_ORIGINAL_M258_OWNER_PLAN")
    original=metadata["original_metadata_plan"]
    A.authenticate(original["complete_utf8"].encode("utf-8"),original["identity"],"whole original M258 inert plan")
    need(operation["before_identity"]==entry["before"] and operation["after_identity"]==entry["after"],
         "EXACT_CURRENT_M258_BODY_PAIR")
    entry=s["R"];rename=I.parsed(selected_raw(A,root,entry["table"],4194304))
    proof=I.parsed(selected_raw(A,root,entry["Root_adoption"],4194304))
    need(proof.get("schema")=="p196.seven-path-shortening.root-adoption.v1"
         and proof.get("status")=="ACCEPTED_PHYSICAL_PATH_AND_REFERENCE_TRANSITION"
         and proof["candidate"]==s["source_target"] and proof["parent"]==s["after_metadata"]
         and proof["source"]==entry["source"] and proof["table"]==entry["table"]["identity"]
         and proof["genuine_prior_A_adoption"]==s["A"]["Root_adoption"]["identity"]
         and proof["genuine_parent_M_adoption"]==s["M"]["Root_adoption"]["identity"]
         and proof["current_private_session"] is None and proof["current_owner_fences"] is None
         and proof["current_Lean_or_native_acceptance"] is False,"GENUINE_SEPARATE_R7_PHYSICAL_ADOPTION")
    need(rename["source_base"]==s["after_metadata"] and rename["source_target"]==s["source_target"]
         and rename["ordered_parents"]==[s["after_metadata"]["commit"]]
         and rename["required_A_table"]==s["A"]["table"]["identity"]
         and rename["genuine_A_adoption"]==s["A"]["Root_adoption"]["identity"]
         and rename["required_parent_M_table"]==s["M"]["table"]["identity"]
         and rename["genuine_parent_M_adoption"]==s["M"]["Root_adoption"]["identity"],
         "EXACT_FROZEN_A_M_R7_CHAIN")
    r7_scope(A,I,rename,table)
    projection=selected_raw(A,root,entry["history_projection"],16777216)
    references={}
    for number,prefix in enumerate(("reference","workflows")):
        before=selected_raw(A,root,entry["before_"+prefix],33554432)
        after=selected_raw(A,root,entry["after_"+prefix],33554432)
        references[rename["modified_files"][number]["path"]]=(before,after)
    return table,profile,adoptions,manifest,history,metadata,rename,expansion,mraw,hraw,projection,references


def staged_inverse(A,I,E,L,B,initial,final,stages):
    need(isinstance(stages,list) and len(stages)==5
         and [x.get("kind") for x in stages]==["A","M","R","provenance","format"],
         "EXACT_FIVE_TYPED_STAGE_DOMAIN")
    last=stages[-1]
    need(set(last)=={"stage","kind","before","after","coordinate_unit","inverse","whole_inverse"}
         and last["stage"]=="byte-whitespace-format" and last["whole_inverse"] is True
         and last["coordinate_unit"]=="compact UTF-8 byte offsets"
         and last["after"]==A.identity(final) and last["inverse"]["after"]==last["after"]
         and last["inverse"]["before"]==last["before"],"EXACT_TYPED_FORMAT_STAGE")
    restored=N.whitespace_restore(A,I,final,last["inverse"])
    need(A.identity(restored)==last["before"],"WHOLE_PRE_FORMAT_IDENTITY")
    B.staged_inverse(A,E,L,initial,restored,stages[:-1])
    return True


def continuation(s,selection_pin,initial_pin,context,stages):
    return {"schema":SCHEMA+".continuation","status":"TYPED_OWNER_EXPORT_CURRENT_GATES_PENDING",
        "initial_input":initial_pin,"selection":selection_pin,"source_base":s["source_base"],
        "source_target":s["source_target"],"input_custody":context,
        "A_table":s["A"]["table"]["identity"],"A_Root_adoption":s["A"]["Root_adoption"]["identity"],
        "M_table":s["M"]["table"]["identity"],"M_Root_adoption":s["M"]["Root_adoption"]["identity"],
        "R7_table":s["R"]["table"]["identity"],"R7_Root_adoption":s["R"]["Root_adoption"]["identity"],
        "ordered_manifest_stages":[{k:x[k] for k in ("stage","kind","before","after")} for x in stages],
        "whole_predecessor_export":"input.manifest.json","inverse_export":"continuation.patches.json",
        "original_history_sidecar":s["A"]["historical_versions"]["identity"],
        "current_history_projection":s["R"]["history_projection"]["identity"],
        "history_original_bytes_retained":True,"A_only_primitive_not_widened":True,
        "established_language_owner_continues":True,"nine_R7_owners_derived_from_current_A_rows":True,
        "new_registration_performed":False,"original_four_M_reexecuted":False,
        "original_owner_category":"undeclared","original_owner_established":False,
        "all_prior_227_approvals_literal":True,"required_final_gates":s["required_final_gates"],
        "native_acceptance":None,"canonical_gate_result":None}


def compose_suffix(A,I,E,L,C,B,repo,initial,baseline,trees,s,selection_pin,table,profile,adoptions,
                   metadata,rename,context,owner,read_blob):
    need(len(initial)<=PUBLICATION_BLOB_CAP,"ACTUAL_INPUT_96_MIB_BOUND")
    B.bounded_provenance_context(context)
    old=I.parsed(initial)
    need(old.get("schema_version")==1 and old.get("base_commit")==A.BASELINE
         and isinstance(old.get(PRESERVED),dict) and isinstance(old.get(OLD_METADATA_KEY),dict),
         "COMPLETE_EXISTING_LEDGER_HISTORY")
    key="accepted_archive_path_suffix_"+selection_pin["git_blob"]
    need(key not in old and profile["continuation_key"] not in old,"TYPED_SUFFIX_NOT_REPEATED")
    compact_rows=sum(len(b","+json.dumps(x,ensure_ascii=False,separators=(",",":"),allow_nan=False).encode("utf-8"))
                     for x in table["new_files"])
    need(compact_rows==s["normalization"]["new_compact_A_rows"],"EXACT_MEASURED2544_ROW_GROWTH")
    primitive_input={"schema":SCHEMA+".verified-A-input","input_kind":"normalized-ledger-suffix",
        "Root_DATA":context["Root_DATA_adoption"],"initial":A.identity(initial),"binding":context["binding"],
        "selection":selection_pin,"source_target":s["source_base"],
        "whole_input_export_and_inverse_verified":True,"new_Root_DATA_claimed":False,"native_acceptance":None}
    current,patches,added=A.append_document(I,E,L,repo,initial,baseline,
        trees[s["source_base"]["commit"]],trees[s["after_additions"]["commit"]],
        profile,table,primitive_input,adoptions)
    stages=[{"stage":"A2544","kind":"A","before":A.identity(initial),"after":A.identity(current),
        "coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True}]
    accounts=[{"stage":"A2544","kind":"A","accounting":added}]
    owner=copy.deepcopy(owner);owner["source"]=s["after_additions"];owner["input_ledger"]=A.identity(current)
    before=read_blob(s["M"]["before"]["git_blob"],s["M"]["before"]["bytes"])
    after=read_blob(s["M"]["after"]["git_blob"],s["M"]["after"]["bytes"])
    current,stage,account,pair,owner=modify_language(A,I,E,L,C,repo,current,baseline,
        trees[s["after_additions"]["commit"]],trees[s["after_metadata"]["commit"]],
        metadata,(before,after),s["M"],owner)
    stages.append(stage);accounts.append(account)
    reading=B.companion_membership(A,s["M"],trees[s["after_additions"]["commit"]],
                                  trees[s["after_metadata"]["commit"]],read_blob)
    pair.update({"plan":s["M"]["plan"]["identity"],"actual_owner":{"base":s["after_additions"],
        "target":s["after_metadata"]},"new_registration_performed":False})
    current,rstage,raccount=r7_owner_rows(A,I,E,L,C,repo,current,baseline,
        trees[s["after_metadata"]["commit"]],trees[s["source_target"]["commit"]],table,rename)
    stages.append(rstage);accounts.append(raccount)
    owner["source"]=s["source_target"];owner["input_ledger"]=A.identity(current)
    text,_,_,_,close=E.parse_manifest(current)
    provenance=continuation(s,selection_pin,A.identity(initial),context,stages)
    insertion=",\n  "+json.dumps(key)+": "+json.dumps(provenance,ensure_ascii=False,indent=2,
                      allow_nan=False).replace("\n","\n  ")+"\n"
    patches=E.byte_patches(current,text,[(close,close,insertion,"top-level/"+key)])
    before_format=E.forward(current,patches)
    need(len(patches)==1 and patches[0]["old"]=="" and L.restore_edits(before_format,patches)==current,
         "ONE_EXPLICIT_TYPED_PROVENANCE_INSERTION")
    stages.append({"stage":"typed-suffix-provenance","kind":"provenance","before":A.identity(current),
        "after":A.identity(before_format),"coordinate_unit":"original UTF-8 bytes","forward":patches,
        "whole_inverse":True})
    B.staged_inverse(A,E,L,initial,before_format,stages)
    headers=N.compact_new_provenance_bytes(I.parsed(before_format),[profile["continuation_key"],key])
    need(headers<=PROVENANCE_CONTEXT_CAP,"ALL_NEW_HEADER_BYTES_BOUNDED")
    final,format_inverse=N.whitespace_normalize(A,I,before_format)
    stages.append({"stage":"byte-whitespace-format","kind":"format","before":A.identity(before_format),
        "after":A.identity(final),"coordinate_unit":"compact UTF-8 byte offsets",
        "inverse":format_inverse,"whole_inverse":True})
    staged_inverse(A,I,E,L,B,initial,final,stages)
    doc=I.parsed(final)
    need(set(doc)==set(old)|{key,profile["continuation_key"]},"EXACT_TYPED_TOP_LEVEL_DOMAIN")
    for name,value in old.items():
        if name!="new_files":need(equal(doc[name],value),"LITERAL_ALL_PRIOR_METADATA:"+name)
    expected=copy.deepcopy(old["new_files"])+copy.deepcopy(table["new_files"])
    language_row=owner["owners"]["new_files"][0];pointer=language_row["pointer"]
    need(pointer[0]=="new_files" and type(pointer[1]) is int and 0<=pointer[1]<len(old["new_files"]),
         "EXISTING_LANGUAGE_OWNER_INDEX_LITERAL")
    expected[pointer[1]]=language_row["row"]
    for row in raccount["owner_rows"]:
        need(row["index"]>=len(old["new_files"]) and equal(expected[row["index"]],row["before"]),
             "R7_OWNERS_DERIVED_FROM_THIS_EXACT_A_BLOCK")
        expected[row["index"]]=row["after"]
    need(equal(doc["new_files"],expected),"ONLY_A2544_ONE_LANGUAGE_AND_NINE_R7_ROWS")
    E.logical_current_check(L.PhysicalMigration(repo,doc),A.logical_tree(baseline),
                            A.logical_tree(trees[s["source_target"]["commit"]]))
    owner,lexical=N.lexical_owner(A,I,E,L,C,repo,before_format,final,owner,s["M"]["after"],s["source_target"])
    final_r7=r7_lexical(A,I,E,L,C,repo,final,raccount)
    delta=lambda rows:sum(len(compact_encoded(x["after"]))-len(compact_encoded(x["before"])) for x in rows)
    mdelta=delta(account["owner_rows"]);rdelta=delta(raccount["owner_rows"])
    need(mdelta==0 and rdelta==-301,"EXACT_COMPACT_OWNER_DELTA")
    saved=N.whitespace_count(initial)
    need(len(final)==len(initial)-saved+compact_rows+headers+mdelta+rdelta,
         "WHOLE_CURRENT_MEASURED_CAPACITY_DERIVATION")
    fit=B.publication_fit(final)
    fit["actual_growth"]={"input_bytes":len(initial),"input_whitespace_removed":saved,
        "compact_A_inserted_bytes":compact_rows,"compact_new_header_bytes":headers,
        "M_owner_delta":mdelta,"R7_owner_delta":rdelta,"pre_format_bytes":len(before_format),
        "whole_inverse":True,"capacity_assumed_from_prior_report":False,
        "threshold_without_R7_credit":s["normalization"]["prior_threshold_without_R7_credit"],
        "publication_authorized":False}
    return final,stages,accounts,pair,reading,owner,fit,key,lexical,final_r7
def emit(A,out,name,raw):
    need(name in OUTPUTS|{"failure.json"} and name not in STATE["outputs"],"EXACT_UNIQUE_OUTPUT")
    need(len(raw)<=FILE_CAP and len(STATE["outputs"])<9
         and sum(p["bytes"] for p in STATE["outputs"].values())+len(raw)<=TOTAL_CAP,"OUTPUT_BOUNDS")
    path=out/name;need(not path.exists() and not path.is_symlink(),"FRESH_OUTPUT")
    with path.open("xb") as stream:
        need(stream.write(raw)==len(raw),"COMPLETE_WRITE");stream.flush();os.fsync(stream.fileno())
    pin=A.identity(raw);A.authenticate(A.read_file(path),pin,"whole output/"+name)
    STATE["outputs"][name]=pin
    return pin

def run(args):
    sys.dont_write_bytecode=True
    root=Path(args.inputs).resolve(strict=True);A,I,E,L,C,B,M,R=load_libraries(root)
    I.install_limits()
    need(equal(A.LIMITS,LIMITS) and A.FILE_CAP==FILE_CAP and A.TOTAL_CAP==TOTAL_CAP
         and A.ROW_CAP==ROW_CAP,"LITERAL_RESOURCE_CONTRACT")
    self_pin=A.identity(A.read_file(Path(__file__)))
    selection_raw=A.read_file(args.selection,4194304);s=selected(A,I,selection_raw);selection_pin=A.identity(selection_raw)
    binding_raw=A.read_file(args.binding,4194304)
    need(A.digest(args.binding_sha256,64) and A.identity(binding_raw)["sha256"]==args.binding_sha256,
         "ROOT_SELECTED_INPUT_WHOLE_SHA")
    data_raw=A.read_file(args.input_adoption,4194304);source_raw=A.read_file(args.producer_adoption,4194304)
    contract_raw=A.read_file(args.execution_contract,4194304)
    repo=Path(args.repo).resolve(strict=True);out=Path(args.out).absolute()
    if args.mode=="restore":
        result=restore_input(A,I,M,R,repo,out,s,selection_pin,self_pin,binding_raw,data_raw,source_raw,contract_raw)
        print(json.dumps({"status":result["status"],"receipt":A.identity(encoded(result)),"native_acceptance":None},sort_keys=True))
        return 0
    need(args.data is not None,"RESTORED_COMPLETE_NORMALIZED_INPUT_REQUIRED")
    parent=out.parent.resolve(strict=True)
    need(repo.is_dir() and parent.is_dir() and not out.exists() and not out.is_symlink()
         and not parent.is_relative_to(repo),"FRESH_EXTERNAL_TYPED_OUTPUT")
    out=parent/out.name;out.mkdir(mode=0o700);STATE["out"]=str(out)
    (table,profile,adoptions,manifest,history,metadata,rename,expansion,
     mraw,hraw,projection,references)=physical_inputs(A,I,C,B,root,s)
    prior_raw=selected_raw(A,root,{"file":"predecessor/selection.json","identity":s["producer"]["selection"]},4194304)
    prior_selection=I.parsed(prior_raw)
    prior_metadata=I.parsed(selected_raw(A,root,{"file":"predecessor/M-table.json",
        "identity":s["producer"]["language_table"]},4194304))
    need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==s["source_target"]["commit"]
         and not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]),"CLEAN_EXACT_TARGET")
    baseline=A.size_tree(I,E,repo,{"commit":A.BASELINE,"tree":A.BASELINE_TREE})
    trees={source["commit"]:A.size_tree(I,E,repo,source)
           for source in (s["source_base"],s["after_additions"],s["after_metadata"],s["source_target"])}
    need(len(trees[s["source_base"]["commit"]])==85681
         and all(len(trees[s[key]["commit"]])==88225 for key in ("after_additions","after_metadata","source_target"))
         and len(trees[s["source_target"]["commit"]])<=INVENTORY_CAP,"EXACT_COMPLETE_TREE_COUNTS")
    protected=protected_boundaries(A,I,list(trees.values()))
    STATE["stage"]="authenticate-nine-output-normalized-predecessor"
    initial,context,owner=admit_input(A,I,E,L,C,B,M,R,repo,Path(args.data).resolve(strict=True),
        s,selection_pin,self_pin,binding_raw,data_raw,source_raw,contract_raw,baseline,
        trees[s["source_base"]["commit"]],prior_selection,prior_metadata)
    cache={};cached=0
    def read_blob(blob,length):
        nonlocal cached
        need(A.digest(blob,40) and type(length) is int and 0<=length<=FILE_CAP,"BOUNDED_TYPED_GIT_READ")
        if (blob,length) in cache:return cache[(blob,length)]
        raw=E.git_read(repo,["cat-file","blob",blob],length)
        need(len(raw)==length and A.identity(raw)["git_blob"]==blob,"WHOLE_ORIGINAL_GIT_OBJECT")
        if length<=67108864 and cached+length<=67108864:cache[(blob,length)]=raw;cached+=length
        return raw
    for selected_tree,parents in ((s["after_additions"],table["physical_proof"]["ordered_parents"]),
                                  (s["after_metadata"],metadata["ordered_parents"]),
                                  (s["source_target"],rename["ordered_parents"])):
        B.raw_commit(A,E.git_read(repo,["cat-file","commit",selected_tree["commit"]],1048576),selected_tree,parents)
    target,A_proofs,aliases=A.verify_stages(I,E,repo,profile,table,trees[s["source_base"]["commit"]],read_blob)
    need(target==trees[s["after_additions"]["commit"]],"LITERAL_A2544_COMPLETE_STAGE")
    historical=B.historical_rows(A,I,table,manifest,history,trees[s["source_base"]["commit"]],
                                 trees[s["after_additions"]["commit"]],read_blob)
    rproof=r7_tree(A,I,rename,trees[s["after_metadata"]["commit"]],trees[s["source_target"]["commit"]],read_blob)
    reference_pairs=[]
    for row in rename["modified_files"]:
        before,after=references[row["path"]]
        need(read_blob(row["whole_before"]["git_blob"],row["whole_before"]["bytes"])==before
             and read_blob(row["whole_after"]["git_blob"],row["whole_after"]["bytes"])==after,
             "ACTUAL_GIT_REFERENCE_WHOLE_BODIES")
        reference_pairs.append(reference_pair(A,I,E,L,rename,row,before,after))
    current_mraw=references["docs/audit/migrations/first-hit197-terminal66/ORIGINAL_PATHS.json"][1]
    history_overlay=r7_history(A,I,B,table,rename,manifest,history,mraw,hraw,current_mraw,projection,
                              trees[s["source_base"]["commit"]],trees[s["source_target"]["commit"]],read_blob)
    for path,pin in ((A.PRESERVATION,A.RECEIPT_PIN),("tools/physical_migration.py",LIBRARIES["physical_migration.py"]),
                     ("tools/audit_preservation.py",A.AUDIT_PIN)):
        expected=typed_tuple(pin)
        need(all(tree.get(path)==expected for tree in trees.values()),"ACTIVE_SUPPORT_LITERAL:"+path)
        A.authenticate(A.read_file(E.repository_file(repo,path)),pin,path)
    receipt=I.parsed(A.read_file(E.repository_file(repo,A.PRESERVATION)))
    need(len(receipt["changes"])==227,"ALL227_PRESERVATION_RECORDS_LITERAL")
    STATE["stage"]="exact-A2544-M258-R7-format-composition"
    final,patches,accounts,pair,readings,final_owner,fit,key,lexical,rlexical=compose_suffix(
        A,I,E,L,C,B,repo,initial,baseline,trees,s,selection_pin,table,profile,adoptions,
        metadata,rename,context,owner,read_blob)
    emit(A,out,"input.manifest.json",initial);final_pin=emit(A,out,"continued.manifest.json",final)
    emit(A,out,"continuation.patches.json",compact_encoded({"schema":SCHEMA+".ordered-correspondence",
        "before":A.identity(initial),"after":final_pin,"coordinate_unit":"stage-local original UTF-8 bytes",
        "stages":patches,"whole_inverse":True,"exact_stage_order":["A","M","R","provenance","format"],
        "selection":selection_pin}))
    emit(A,out,"row-accounting.json",encoded({"schema":SCHEMA+".row-accounting","stages":accounts,
        "final_established_owner":final_owner,"lexical_owner_regeneration":lexical,
        "R7_final_lexical_witnesses":rlexical,"registration_performed":False,
        "original_four_M_reexecuted":False,"baseline_reference_owner_edits":0,"historical_approvals":227}))
    emit(A,out,"tree-proof.json",encoded({"schema":SCHEMA+".complete-tree-proof",
        "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},"source_base":s["source_base"],
        "source_target":s["source_target"],"A_stages":A_proofs,"legacy_aliases":aliases,
        "complete_historical_versions":[historical],"language_reading_membership":readings,
        "lossless_history_expansion":expansion,"R7_whole_tree":rproof,"R7_history_overlay":history_overlay,
        "complete_current_history_projection_utf8":projection.decode("utf-8"),
        "protected_native_boundaries":protected,"all_before_after_leaf_domains_checked":True,
        "all_roots_rehashed":True,"target_files":88225,"native_acceptance":None}))
    all_pairs=[pair]+reference_pairs
    emit(A,out,"source-pairs.jsonl",b"".join(compact_encoded(x) for x in all_pairs))
    plan=A.candidate_plan(I,E,repo,s["source_target"],trees[s["source_target"]["commit"]],final_pin)
    plan_pin=emit(A,out,"candidate-plan.json",encoded(plan))
    A.authenticate(A.read_file(E.repository_file(repo,A.PRESERVATION)),A.RECEIPT_PIN,"final whole227 receipt")
    need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"])
         and E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==s["source_target"]["commit"],
         "CHECKOUT_UNCHANGED")
    report={"schema":SCHEMA+".report","status":"TYPED_ARCHIVE_PATH_EXPORT_ONLY","helper":self_pin,"selection":selection_pin,
        "source_base":s["source_base"],"source_target":s["source_target"],"input_custody":context,
        "before":A.identity(initial),"after":final_pin,"candidate_plan":plan_pin,
        "A_table":s["A"]["table"]["identity"],"M_table":s["M"]["table"]["identity"],"R7_table":s["R"]["table"]["identity"],
        "A_additions":2544,"physical_language_transitions":1,"renamed_paths":7,"reference_owner_changes":2,
        "source_pairs":3,"manifest_stages":5,"whole_manifest_inverse":True,
        "whole_old_bytes_preserved":False,"all_prior_ledger_values_literal_except_declared_owners":True,
        "only_declared_owner_replacements_insertions_and_whitespace":True,"format_inverse_whole":True,
        "lexical_owner_witnesses_regenerated":True,"R7_original_A_table_and_history_preserved":True,
        "historical_approval_records":227,"unchanged_preservation_receipt":A.RECEIPT_PIN,
        "original_metadata_history_literal":True,"new_registration_performed":False,"original_four_M_reexecuted":False,
        "final_established_owner":final_owner,"continuation_key":key,"measured_capacity":fit,
        "required_final_gates":s["required_final_gates"],"P196":"UNRESOLVED",
        "output_identities_before_report":dict(STATE["outputs"]),"repository_mutated":False,"git_objects_created":False,
        "refs_changed":False,"native_commands":0,"actual_candidate":None,"current_Python_tests":None,
        "physical_migration_validate":None,"audit_preservation":None,"canonical_generation":None,"native_acceptance":None}
    emit(A,out,"continuation-report.json",encoded(report));STATE["stage"]="complete"
    emit(A,out,"terminal.json",encoded({"schema":SCHEMA+".terminal","status":"SUCCESS",
        "outputs":dict(STATE["outputs"]),"genuine_input_authenticated":True,
        "execution_scope":"read-only typed A2544, M256258, R7 and whole-invertible byte-whitespace format",
        "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0}))
    need({p.name for p in out.iterdir()}==OUTPUTS,"EXACT_NINE_TYPED_OUTPUTS")
    print(json.dumps({"status":report["status"],"manifest_after":final_pin,
                     "candidate_tree":plan["tree"],"native_acceptance":None},sort_keys=True))
    return 0
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--mode",choices=("restore","compose"),required=True)
    for name in ("inputs","repo","selection","binding","binding-sha256","input-adoption",
                 "producer-adoption","execution-contract","out"):
        parser.add_argument("--"+name,required=True)
    parser.add_argument("--data")
    args=parser.parse_args()
    def expired(signum,frame):
        raise TimeoutError("FIXED900_SECOND_WALL_LIMIT")
    signal.signal(signal.SIGALRM,expired);signal.alarm(LIMITS["wall_seconds"])
    try:
        return run(args)
    except Exception as exc:
        failure={"schema":SCHEMA+".failure","status":"FAILED","stage":STATE["stage"],
                 "exception_type":type(exc).__name__,"message":str(exc)[:2000],
                 "outputs":STATE["outputs"],"native_acceptance":None}
        print(json.dumps(failure,sort_keys=True),file=sys.stderr)
        return 1
    finally:
        signal.alarm(0)



if __name__=="__main__":
    raise SystemExit(main())
