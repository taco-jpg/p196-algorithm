#!/usr/bin/env python3
"""Exact read-only A3296 / M248-to256 continuation with a complete byte-format inverse.

No registration, old four-M composition, network fetch, Git write, ref update,
native proof, or publication occurs here. Root INPUT/DATA and the actual upstream
execution contract remain absent in the source template. Every selected original
is authenticated as a whole before composition; the literal bounded gzip reader
is selected for ordinary-Git restoration.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import json
import os
import signal
import stat
import sys
import types

SCHEMA="p196.normalized-ledger-suffix.v1"
PREDECESSOR_SCHEMA="p196.exact-ledger-suffix.v1"
LANGUAGE="docs/audit/documentation_language_exceptions.json"
MANIFEST="docs/history/physical_migration.json"
PRESERVED="accepted_post14d_integration"
OLD_METADATA_KEY="accepted_exact_metadata_owner_composition"
FILE_CAP=201326592
TOTAL_CAP=805306368
PUBLICATION_BLOB_CAP=100663296
PROVENANCE_CONTEXT_CAP=131072
INPUT_MANIFEST_BOUND=98707651
ROW_CAP=131072
INVENTORY_CAP=100000
LIMITS={"address_space_bytes":4294967296,"cpu_seconds":600,"wall_seconds":900,
        "file_bytes":201326592,"total_output_bytes":805306368,"output_files":9,
        "git_seconds":45,"git_tree_bytes":33554432}
INPUTS={"input.manifest.json","continued.manifest.json","continuation.patches.json",
        "row-accounting.json","tree-proof.json","source-pairs.jsonl",
        "candidate-plan.json","continuation-report.json","terminal.json"}
OUTPUTS={"input.manifest.json","continued.manifest.json","continuation.patches.json",
         "row-accounting.json","tree-proof.json","source-pairs.jsonl",
         "candidate-plan.json","continuation-report.json","terminal.json"}
SELECTION_PIN={"bytes":28770,"sha256":"d8ad82f98815a5a58b59b3d9beb0c99c5a0e92a57f4895253f718dfa5095ba7c","git_blob":"76dd0a4d915ecfec028d75ca94cb14e83d4511d8"}
LIBRARIES=json.loads("{\"append_accepted_ledger.py\":{\"bytes\":43045,\"sha256\":\"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321\",\"git_blob\":\"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949\"},\"integrate_post14d.py\":{\"bytes\":39434,\"sha256\":\"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590\",\"git_blob\":\"361213ef7e94d79133d5d69d871386477c1135b8\"},\"repair_physical_ledger.py\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"},\"physical_migration.py\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"},\"compose_metadata_owners.py\":{\"bytes\":50953,\"sha256\":\"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4\",\"git_blob\":\"a8321bd112a7336c59ccef10ee405f2daf864141\"},\"restore_metadata_custody.py\":{\"bytes\":14042,\"sha256\":\"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393\",\"git_blob\":\"bb10cdf3d0faea563ec49a5043917fa13a1c4d28\"},\"batch_ledger.py\":{\"bytes\":132932,\"sha256\":\"ae70b17ab070a0e6310ce8199d07b5470b3abff5351fc019d9cdd176000e3b89\",\"git_blob\":\"802b8e72376a138350c21e15dd0ef2e3c14c72f1\"},\"append_metadata_input.py\":{\"bytes\":117348,\"sha256\":\"2b80e061eed98ba61e7f0bf59d69fe4acf6d1a75363b7ead2ad30efff4d057a1\",\"git_blob\":\"9cd091ce4a4c47e8302160b9466841fa2d31d48d\"}}")
STATE={"stage":"start","outputs":{}}

def need(value,label):
    if not value:
        raise ValueError(label)

def encoded(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")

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
    result={}
    for number,(name,pin) in enumerate(LIBRARIES.items()):
        path=root/name
        need(path.is_file() and not path.is_symlink(),"REGULAR_LITERAL_LIBRARY")
        raw=read_file(path,pin["bytes"]+1)
        need(len(raw)==pin["bytes"] and hashlib.sha256(raw).hexdigest()==pin["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()==pin["git_blob"],
             "WHOLE_LITERAL_LIBRARY:"+name)
        module=types.ModuleType("_p196_suffix_literal_"+str(number))
        module.__file__=str(path);sys.modules[module.__name__]=module
        exec(compile(raw,str(path),"exec"),module.__dict__);result[name]=module
    return tuple(result[name] for name in ("append_accepted_ledger.py","integrate_post14d.py",
        "repair_physical_ledger.py","physical_migration.py","compose_metadata_owners.py",
        "batch_ledger.py","append_metadata_input.py","restore_metadata_custody.py"))

def selected_raw(A,root,item,cap=FILE_CAP):
    need(isinstance(item,dict) and set(item)=={"file","identity"},"EXACT_SELECTED_INPUT")
    A.safe_path(item["file"]);A.pin(item["identity"])
    raw=A.read_file(root/item["file"],min(cap,item["identity"]["bytes"]+1))
    A.authenticate(raw,item["identity"],item["file"])
    return raw

def selected(A,I,raw):
    A.authenticate(raw,SELECTION_PIN,"whole fixed suffix selection")
    s=I.parsed(raw)
    need(encoded(s)==raw and s.get("schema")==SCHEMA+".selection"
         and s.get("status")=="INERT_FIXED_NORMALIZED_A3296_M248256","EXACT_INERT_SELECTION")
    need(equal(s["limits"],LIMITS) and s["publication_blob_bytes"]==PUBLICATION_BLOB_CAP
         and s["input_manifest_bound"]==INPUT_MANIFEST_BOUND
         and s["provenance_context_bytes"]==PROVENANCE_CONTEXT_CAP
         and s["inventory_rows"]==INVENTORY_CAP and s["maximum_tree_rows"]==ROW_CAP,"UNCHANGED_LIMITS")
    need(all(s.get(k) is None for k in ("current_successful_input","Root_DATA","execution_authority",
         "actual_candidate","current_runtime","native_acceptance","canonical_gate_result")),"NO_SOURCE_AUTHORITY")
    need(s["producer"]["Root_SOURCE"] is None and s["producer"]["Root_DATA"] is None
         and s["producer"]["execution_contract"] is None,"NO_GUESSED_PREDECESSOR_ACCEPTANCE")
    need(s["normalization"]=={"schema":"p196.json-byte-whitespace-inverse.v1",
         "minimum_predecessor_whitespace_saving":303930,"new_compact_A_rows":2087241,
         "maximum_new_compact_headers":131072,"conditional_final_bound":100622034},
         "EXACT_UNCHANGED_FORMAT_CAPACITY_CONTRACT")
    return s

def positive_job(A,job):
    need(isinstance(job,dict) and set(job)=={"run_id","run_attempt","job_id","activation_commit"}
         and all(type(job[k]) is int and job[k]>0 for k in ("run_id","run_attempt","job_id"))
         and A.digest(job["activation_commit"],40),"EXACT_POSITIVE_SAME_JOB")
    return job


def compact_encoded(value):
    return (json.dumps(value,ensure_ascii=False,separators=(",",":"),allow_nan=False)+"\n").encode("utf-8")

def whitespace_runs(raw):
    i=0;length=len(raw)
    while i<length:
        if raw[i]==34:
            seek=i+1
            while True:
                quote=raw.find(b'"',seek);need(quote>=0,"COMPLETE_JSON_STRING_DOMAIN")
                back=quote-1
                while back>i and raw[back]==92:back-=1
                if (quote-back-1)%2==0:
                    i=quote+1
                    break
                seek=quote+1
        elif raw[i] in (32,9,10,13):
            end=i+1
            while end<length and raw[end] in (32,9,10,13):end+=1
            yield i,end
            i=end
        else:
            i+=1

def whitespace_count(raw):
    return sum(end-start for start,end in whitespace_runs(raw))

def whitespace_normalize(A,I,raw):
    need(type(raw) is bytes and len(raw)<=FILE_CAP,"FORMAT_INPUT_FILE_CAP")
    original=I.parsed(raw)
    dictionary=[];codes={};gaps=[];chunks=[];last=0;removed=0
    for start,end in whitespace_runs(raw):
        chunks.append(raw[last:start]);text=raw[start:end].decode("ascii")
        code=codes.get(text)
        if code is None:
            code=len(dictionary);codes[text]=code;dictionary.append(text)
        gaps.append([start-removed,code]);need(len(gaps)<=4000000,"FORMAT_GAP_COUNT_CAP")
        removed+=end-start;last=end
    chunks.append(raw[last:]);after=b"".join(chunks)
    need(len(after)==len(raw)-removed and len(after)<=PUBLICATION_BLOB_CAP,"MEASURED_NORMALIZED_PUBLICATION_CAP")
    need(equal(original,I.parsed(after)),"ALL_JSON_VALUES_AND_ORDERED_ARRAYS_LITERAL")
    inverse={"schema":"p196.json-byte-whitespace-inverse.v1",
        "operation":"REMOVE_ONLY_ASCII_JSON_WHITESPACE_OUTSIDE_STRINGS",
        "coordinate_unit":"compact UTF-8 byte offsets","before":A.identity(raw),"after":A.identity(after),
        "dictionary":dictionary,"gaps":gaps}
    need(len(compact_encoded(inverse))<=FILE_CAP,"FORMAT_INVERSE_FILE_CAP")
    return after,inverse

def whitespace_restore(A,I,after,inverse):
    need(isinstance(inverse,dict) and set(inverse)==
         {"schema","operation","coordinate_unit","before","after","dictionary","gaps"}
         and inverse["schema"]=="p196.json-byte-whitespace-inverse.v1"
         and inverse["operation"]=="REMOVE_ONLY_ASCII_JSON_WHITESPACE_OUTSIDE_STRINGS"
         and inverse["coordinate_unit"]=="compact UTF-8 byte offsets","EXACT_FORMAT_INVERSE_SCHEMA")
    A.authenticate(after,inverse["after"],"whole normalized manifest");A.pin(inverse["before"])
    need(len(after)<=PUBLICATION_BLOB_CAP and inverse["before"]["bytes"]<=FILE_CAP
         and len(compact_encoded(inverse))<=FILE_CAP,"FORMAT_WHOLE_BOUNDS")
    dictionary=inverse["dictionary"];gaps=inverse["gaps"]
    need(isinstance(dictionary,list) and all(isinstance(s,str) and s
         and all(ch in " \t\r\n" for ch in s) for s in dictionary)
         and len(set(dictionary))==len(dictionary),"EXACT_WHITESPACE_DICTIONARY")
    need(isinstance(gaps,list) and len(gaps)<=4000000,"FINITE_FORMAT_GAP_DOMAIN")
    chunks=[];last=0;last_gap=-1;seen=set();next_code=0;size=len(after)
    for row in gaps:
        need(isinstance(row,list) and len(row)==2 and all(type(v) is int for v in row),"TYPED_FORMAT_GAP")
        offset,code=row
        need(0<=offset<=len(after) and offset>last_gap and 0<=code<len(dictionary),"ORDERED_FORMAT_GAPS")
        need(offset==len(after) or after[offset]&0xc0!=0x80,"FORMAT_UTF8_BOUNDARY")
        if code not in seen:
            need(code==next_code,"CANONICAL_FIRST_USE_DICTIONARY");next_code+=1;seen.add(code)
        body=dictionary[code].encode("ascii")
        size+=len(body);need(size<=FILE_CAP and size<=inverse["before"]["bytes"],"FORMAT_BEFORE_BOUND")
        chunks.extend((after[last:offset],body));last=offset;last_gap=offset
    need(len(seen)==len(dictionary),"NO_UNUSED_FORMAT_DICTIONARY")
    chunks.append(after[last:]);before=b"".join(chunks)
    A.authenticate(before,inverse["before"],"whole pre-format manifest")
    rebuilt,proof=whitespace_normalize(A,I,before)
    need(rebuilt==after and equal(proof,inverse),"COMPLETE_FORMAT_TOKEN_AND_BYTE_INVERSE")
    return before

def compact_new_provenance_bytes(document,keys):
    need(isinstance(keys,list) and keys and len(set(keys))==len(keys)
         and all(isinstance(k,str) and k in document for k in keys),"NEW_HEADER_KEY_DOMAIN")
    body=b"".join(b","+json.dumps(k,ensure_ascii=False,allow_nan=False).encode("utf-8")+b":"+
         json.dumps(document[k],ensure_ascii=False,separators=(",",":"),allow_nan=False).encode("utf-8")
         for k in keys)
    need(len(body)<=PROVENANCE_CONTEXT_CAP,"WHOLE_NEW_COMPACT_HEADERS_BOUNDED_128_KIB")
    return len(body)

def lexical_owner(A,I,E,L,C,repo,before_format,manifest,prior,subject,source):
    witnesses=[];current=None
    for label,body in (("before_format",before_format),("after_format",manifest)):
        text,doc,locations,_,_=E.parse_manifest(body)
        migration=L.PhysicalMigration(repo,doc)
        need(migration.original_path(LANGUAGE)==LANGUAGE,"CURRENT_LEXICAL_OWNER_ORIGINAL_PATH")
        rows=C.selected_rows(doc,locations,text,migration,LANGUAGE)
        need(not rows["moves"] and not rows["edits"] and len(rows["new_files"])==1,"ONE_CURRENT_LEXICAL_OWNER")
        current=rows["new_files"][0];old=prior["owners"]["new_files"][0]
        need(current["pointer"]==old["pointer"] and equal(current["row"],old["row"])
             and current["row"].get("path")==LANGUAGE and current["row"].get("mode")=="100644"
             and current["row"].get("blob")==subject["git_blob"]
             and type(current["row"].get("bytes")) is int and current["row"]["bytes"]==subject["bytes"]
             and current["row"].get("sha256")==subject["sha256"],"OWNER_VALUE_AND_POINTER_UNCHANGED_BY_FORMAT")
        if label=="before_format":
            need(A.identity(current["raw"])==old["raw_row_identity"],"EXACT_PRIOR_OWNER_RAW_ROW")
        start,end=locations["new_files"][current["pointer"][1]]
        begin=len(text[:start].encode("utf-8"));finish=begin+len(current["raw"])
        need(body[begin:finish]==current["raw"],"OWNER_EXACT_UTF8_COORDINATES")
        witnesses.append({"stage":label,"manifest":A.identity(body),"pointer":current["pointer"],
            "utf8_start":begin,"utf8_end":finish,"complete_utf8":current["raw"].decode("utf-8"),
            "raw_row_identity":A.identity(current["raw"])})
    owner=copy.deepcopy(prior)
    owner["source"]=source;owner["input_ledger"]=A.identity(manifest);owner["current_subject"]=subject
    owner["owners"]={"moves":[],"edits":[],"new_files":[{
        "pointer":current["pointer"],"row":current["row"],"raw_row_identity":A.identity(current["raw"])}]}
    need(owner.get("owner_established") is True and owner.get("owner_category")=="new_files"
         and owner.get("original_owner_category")=="undeclared"
         and owner.get("original_owner_established") is False
         and owner.get("new_registration_performed") is False,"DERIVED_OWNER_NEVER_REREGISTERED")
    proof={"schema":SCHEMA+".owner-lexical-regeneration","coordinate_unit":"UTF-8 bytes",
        "pointer":current["pointer"],"row_value":current["row"],"witnesses":witnesses,
        "owner_values_literal":True,"new_registration_performed":False,"original_owner_established":False}
    return owner,proof

def expand_indexed_history(A,I,B,table,manifest_raw,history_raw):
    m=I.parsed(manifest_raw);h=I.parsed(history_raw)
    columns=["original_path","git_blob","bytes","sha256_or_null","occurrences",
        "logical_subject_path","canonical_path","preservation","alias_source_original_path",
        "status_policy","subject_namespace","historical_event_selectors","archive_record_correspondence"]
    inverse_columns=["original_path","mode","type","git_blob","bytes","occurrences_version_snapshot_kind"]
    need(m.get("schema")=="p196.fixed56e947-exact-path-matrix.v1"
         and m.get("mode")=="100644" and m.get("type")=="blob" and m.get("columns")==columns,
         "EXACT_ORIGINAL_MATRIX_SCHEMA")
    need(h.get("schema")=="p196.fixed56e947-row-indexed-historical-provenance.v1"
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

def prior_language_inverse(A,I,E,L,C,table,before,after,selected):
    operation=C.table_operation(table)
    need(operation["path"]==LANGUAGE,"TAIL_LANGUAGE_PATH_ONLY")
    A.authenticate(before,selected["before"],"selected language before")
    A.authenticate(after,selected["after"],"selected language after")
    need(operation["before_identity"]==selected["before"]
         and operation["after_identity"]==selected["after"],"EXACT_SELECTED_LANGUAGE_BODIES")
    counts=selected["counts"]
    need((counts["before"],counts["added"],counts["after"]) in
         {(240,8,248)},"FINITE_PHYSICAL_LANGUAGE_STEP")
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

def normalized_staged_inverse(A,I,E,L,B,initial,final,stages):
    need(isinstance(stages,list) and len(stages)==4
         and [x.get("kind") for x in stages]==["A","M","provenance","format"],
         "EXACT_FOUR_NORMALIZED_STAGE_DOMAIN")
    stage=stages[-1]
    need(set(stage)=={"stage","kind","before","after","coordinate_unit","inverse","whole_inverse"}
         and stage["stage"]=="byte-whitespace-format" and stage["whole_inverse"] is True
         and stage["coordinate_unit"]=="compact UTF-8 byte offsets"
         and stage["after"]==A.identity(final)
         and stage["inverse"]["after"]==stage["after"] and stage["inverse"]["before"]==stage["before"],
         "EXACT_WHOLE_FORMAT_STAGE_JOIN")
    original=whitespace_restore(A,I,final,stage["inverse"])
    need(A.identity(original)==stage["before"],"WHOLE_PRE_FORMAT_IMAGE")
    B.staged_inverse(A,E,L,initial,original,stages[:-1])
    return True

def root_input(A,I,s,selection_pin,self_pin,binding_raw,data_raw,source_adoption_raw,execution_contract_raw):
    binding=I.parsed(binding_raw);data=I.parsed(data_raw);source=I.parsed(source_adoption_raw)
    contract=I.parsed(execution_contract_raw);producer=s["producer"]
    need(binding.get("schema")=="p196.ledger-append.input-binding.v1"
         and binding.get("status")=="ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT"
         and binding.get("input_kind")=="exact-ledger-suffix"
         and binding.get("profile")==selection_pin and binding.get("suffix_program")==self_pin
         and binding.get("source_base")==s["source_base"] and binding.get("source_target")==s["source_target"]
         and binding.get("execution_authority") is None,"GENUINE_TYPED_SUFFIX_INPUT")
    A.authenticate(data_raw,binding["Root_DATA_adoption"],"genuine batch Root DATA")
    A.authenticate(source_adoption_raw,binding["producer_SOURCE_adoption"],"genuine batch Root SOURCE")
    A.authenticate(execution_contract_raw,binding["producer_execution_contract"],"exact batch execution contract")
    need(source.get("author")=="/root" and source.get("status")=="ACCEPTED_SOURCE_ONLY"
         and source.get("producer_SOURCE")==producer["SOURCE"]
         and source.get("source_program")==producer["program"]
         and source.get("selection")==producer["selection"]
         and source.get("execution_contract")==A.identity(execution_contract_raw)
         and source.get("native_acceptance") is None and source.get("execution_authority") is None,
         "EXACT_FUTURE_BATCH_SOURCE_ADOPTION")
    need(contract.get("schema")==PREDECESSOR_SCHEMA+".execution-contract"
         and contract.get("source")==producer["SOURCE"] and contract.get("helper")==producer["program"]
         and contract.get("selection")==producer["selection"]
         and contract.get("source_target")==producer["source_target"]
         and contract.get("output_files")==sorted(INPUTS)
         and contract.get("execution_authority") is None,"EXACT_FUTURE_BATCH_EXECUTION_CONTRACT")
    need(equal(contract.get("guard"),producer["guard"]),"LITERAL_LATER_UPLOAD_GUARD_SOURCE")
    for key in ("wrapper_SOURCE","wrapper_Root_SOURCE","specification"):
        A.pin(contract[key])
    need(isinstance(contract.get("bundle_files"),dict)
         and contract["bundle_files"].get("continue_fixed_suffix.py")==producer["program"]
         and contract["bundle_files"].get("suffix-selection.json")==producer["selection"],"EXACT_BATCH_RUNTIME_BUNDLE")
    for name,pin in contract["bundle_files"].items():A.safe_path(name);A.pin(pin)
    suites=contract.get("case_suites")
    need(isinstance(suites,dict) and {"suffix","literal_A"}<=set(suites)
         and set(suites)<={"suffix","literal_A","delivery","wrapper"},"EXACT_BATCH_CASE_SUITE_DOMAIN")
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
            filename={"suffix":"test_fixed_suffix.py","literal_A":"test_append_accepted_ledger.py",
                      "delivery":"test_materialize_batch_inputs.py"}[name]
            need(contract["bundle_files"].get(filename)==row["source"],"EXACT_CASE_SOURCE_IN_RUNTIME_BUNDLE")
    need(data.get("schema")=="p196.Root-ledger-input-DATA.v1"
         and data.get("status")=="ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and data.get("author")=="/root" and data.get("input_kind")=="exact-ledger-suffix"
         and data.get("source_program")==producer["program"] and data.get("producer_SOURCE")==producer["SOURCE"]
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
    bridge=data.get("suffix_input_custody")
    need(isinstance(bridge,dict) and bridge.get("schema")==SCHEMA+".suffix-input"
         and bridge.get("consumed_source")==producer["SOURCE"]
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
            "suffix-phase.json","suffix-stdout.txt","suffix-stderr.txt"}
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


def catalog_members(A,I,M,raw,custody,expected,contract,data):
    A.authenticate(raw,custody["catalog"],"whole predecessor batch catalog")
    catalog=I.parsed(raw)
    need(catalog.get("schema")=="p196.ledger-append.runtime.v1.Git-custody"
         and catalog.get("candidate")==custody["candidate"]
         and catalog.get("source")==contract["wrapper_SOURCE"]
         and catalog.get("Root_DATA")==data["previous_DATA"]
         and catalog.get("native_acceptance") is None and catalog.get("full_generation") is None,
         "EXACT_BATCH_CATALOG_SOURCE_SCOPE")
    rows=catalog.get("files")
    need(isinstance(rows,list) and 0<len(rows)<=M.METADATA_TRANSPORT_LIMITS["catalog_files"]
         and len(rows)==custody["catalog_files"],"COMPLETE_CATALOG_FILE_COUNT")
    paths=set();parts=set();total=compressed_total=0
    typed={"catalog.json":{"mode":"100644","git_blob":custody["catalog"]["git_blob"],
                          "bytes":custody["catalog"]["bytes"]}}
    selected={};wanted={r["catalog_path"]:name for name,r in custody["selected_files"].items()}
    for row in rows:
        path=A.safe_path(row["path"])
        need(path not in paths,"DUPLICATE_CATALOG_FILE");paths.add(path)
        need(row["compression"]=="gzip" and row["whole_inverse_verified"] is True,
             "CATALOG_TYPED_GZIP")
        # Catalog bodies may exceed helper FILE_CAP; only selected bodies use that lower cap.
        for key in ("identity","compressed_identity"):
            value=row[key]
            need(isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
                 and type(value["bytes"]) is int and 0<=value["bytes"]<=536870912
                 and A.digest(value["sha256"],64) and A.digest(value["git_blob"],40),
                 "CATALOG_WHOLE_IDENTITY")
        total+=row["identity"]["bytes"];compressed_total+=row["compressed_identity"]["bytes"]
        need(total<=3221225472 and compressed_total<=2147483648,"COMPLETE_CATALOG_TOTALS")
        offset=0
        need(isinstance(row["parts"],list) and row["parts"],"GZIP_PART_DOMAIN")
        for part in row["parts"]:
            name=A.safe_path(part["path"]);value=A.pin(part["identity"])
            need(name not in parts and name!="catalog.json" and name.startswith("files/")
                 and part["offset"]==offset and 0<value["bytes"]<=8388608,
                 "EXACT_GZIP_PART_PATH_OFFSET_AND_BOUND")
            parts.add(name);offset+=value["bytes"]
            need(len(parts)<=4095,"CATALOG_PART_COUNT_CAP")
            typed[name]={"mode":"100644","git_blob":value["git_blob"],"bytes":value["bytes"]}
        need(offset==row["compressed_identity"]["bytes"],"COMPLETE_GZIP_PART_COVERAGE")
        if path in wanted:
            name=wanted[path]
            need(row["identity"]==expected[name] and row["identity"]["bytes"]<=FILE_CAP,
                 "SELECTED_WHOLE_OUTPUT_IDENTITY")
            selected[name]=row
    need(len(parts)==custody["catalog_parts"] and set(selected)==set(expected),
         "EXACT_CATALOG_SELECTED_AND_PART_DOMAINS")
    need(sum(r["compressed_identity"]["bytes"] for r in selected.values())<=TOTAL_CAP,
         "SELECTED_COMPRESSED_TOTAL")
    need(I.hierarchy_hash(typed)==custody["custody"]["tree"],"COMPLETE_DECLARED_CUSTODY_ROOT")
    return catalog,typed,selected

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
    known={"suffix":PREDECESSOR_SCHEMA+".owned-fixtures",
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
    phase=M.metadata_phase(I,records["suffix-phase.json"],records["suffix-stdout.txt"],
                           records["suffix-stderr.txt"],"-exact-ledger-suffix")
    need(execution["phases"].count(phase["complete_record"])==1
         and equal(bridge["source_phase"],phase),"SAME_JOB_BATCH_SOURCE_PHASE")
    for suffix,ext in (("phase","result.json"),("stdout","stdout"),("stderr","stderr")):
        key="observations/suffix-"+suffix+(".json" if suffix=="phase" else ".txt")
        need(custody["selected_files"][key]["catalog_path"]==
             "phases/"+phase["complete_record"]["label"]+"."+ext,"EXACT_SOURCE_STREAM_LOCATION")
    files={name:custody["selected_files"][name]["identity"] for name in INPUTS}
    exported=execution.get("suffix_export")
    need(isinstance(exported,dict) and exported.get("actual_suffix_complete") is True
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
    return {"same_job":job,"source":s["producer"]["SOURCE"],"helper":s["producer"]["program"],
            "cases":cases,"later_guard_cases":bridge["guard_observation"],"canonical_gates":gates,"native_acceptance_transferred":False}


def verify_outputs(A,I,E,L,C,B,repo,s,raws,files,baseline,source_tree,candidate,prior_selection,prior_metadata):
    need(set(raws)==set(files)==INPUTS,"COMPLETE_NINE_ORIGINAL_OUTPUT_DOMAIN")
    for name,body in raws.items():A.authenticate(body,files[name],"whole original batch/"+name)
    before=raws["input.manifest.json"];initial=raws["continued.manifest.json"]
    need(len(before)<=97429233 and len(initial)<=INPUT_MANIFEST_BOUND,"BOTH_PREDECESSOR_MANIFEST_BOUNDS")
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
         and report.get("status")=="EXACT_SUFFIX_EXPORT_ONLY"
         and report.get("helper")==producer["program"] and report.get("selection")==producer["selection"]
         and report.get("source_base")==producer["source_base"] and report.get("source_target")==s["source_base"]
         and report.get("before")==files["input.manifest.json"] and report.get("after")==files["continued.manifest.json"]
         and report.get("candidate_plan")==files["candidate-plan.json"]
         and report.get("A_table")==producer["addition_table"]
         and report.get("M_table")==producer["language_table"] and report.get("A_additions")==840
         and report.get("physical_language_transitions")==1
         and report.get("source_pairs")==1 and report.get("manifest_stages")==3
         and report.get("whole_manifest_inverse") is True
         and report.get("whole_old_bytes_preserved") is False
         and report.get("only_declared_owner_replacements_and_insertions") is True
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
    B.staged_inverse(A,E,L,before,initial,patches["stages"])
    need(accounting.get("schema")==PREDECESSOR_SCHEMA+".row-accounting"
         and accounting.get("registration_performed") is False
         and accounting.get("original_four_M_reexecuted") is False
         and accounting.get("historical_approvals")==227 and len(accounting.get("stages",[]))==2
         and equal(accounting.get("final_established_owner"),report.get("final_established_owner")),
         "COMPLETE_ESTABLISHED_OWNER_ACCOUNTING")
    stages=accounting["stages"]
    need([x["stage"] for x in stages]==["A840","M240-248"]
         and stages[0].get("kind")=="A","PRIOR_ACCOUNTING_ORDER")
    added=stages[0]["accounting"]
    need(added.get("schema")=="p196.ledger-append.row-accounting.v1"
         and added.get("table")==producer["addition_table"]
         and len(added.get("added_rows",[]))==840 and added.get("unmodified_previous_rows") is True
         and added.get("whole_old_bytes_retained") is True,"COMPLETE_PRIOR_DECLARED_A_ROWS")
    old_text,old,_,_,_=E.parse_manifest(before)
    text,doc,locations,_,_=E.parse_manifest(initial)
    key="accepted_exact_suffix_"+producer["selection"]["git_blob"]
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
    expected_patch=prior_language_inverse(A,I,E,L,C,prior_metadata,bodies["before"],bodies["after"],prior_selection["M"])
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
    need(historical.get("versions")==4450 and historical.get("predecessors")==7
         and historical.get("all_exact_target_memberships") is True
         and historical.get("complete_sidecar_read") is True
         and historical.get("historical_status_and_occurrences_retained") is True,
         "WHOLE_PRIOR_SUFFIX_HISTORY_DOMAIN")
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
        "patches":files["continuation.patches.json"],"whole_three_stage_inverse":True,
        "one_complete_source_pair_and_inverse":True,"old_top_level_and_227_literal":True,
        "original_owner_category":"undeclared","original_owner_established":False,
        "new_registration_performed":False,"original_four_M_reexecuted":False}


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
    receipt={"schema":SCHEMA+".input-restoration","status":"RESTORED_EXACT_NINE_OUTPUT_SUFFIX",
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
         and receipt.get("status")=="RESTORED_EXACT_NINE_OUTPUT_SUFFIX"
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
    context={"schema":SCHEMA+".verified-suffix-input","input_kind":"exact-ledger-suffix",
        "Root_DATA_adoption":A.identity(data_raw),"binding":A.identity(binding_raw),
        "producer_SOURCE_adoption":A.identity(source_raw),"execution_contract":A.identity(contract_raw),
        "producer_SOURCE":s["producer"]["SOURCE"],"producer_helper":s["producer"]["program"],
        "producer_selection":s["producer"]["selection"],"current_input":A.identity(initial),
        "source_input_files":binding["source_input_files"],"input_candidate":custody["candidate"],
        "input_custody":custody["custody"],"transport":A.identity(receipt_raw),
        "whole_export_verification":verified,"runtime_observation":observed,
        "original_owner_category":"undeclared","original_owner_established":False,
        "new_registration_performed":False,"original_four_M_reexecuted":False,"native_acceptance":None}
    B.bounded_provenance_context(context)
    return initial,context,owner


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

def physical_inputs(A,I,C,B,root,s):
    entry=s["A"];raw=selected_raw(A,root,entry["table"],32*1024*1024);table=I.parsed(raw)
    need(table["source_base"]==s["source_base"] and table["source_target"]==s["after_additions"]
         and len(table["stages"])==1 and table["counts"]["added"]==3296
         and table["counts"]["base_files"]==82385 and table["counts"]["target_files"]==85681,
         "EXACT_SINGLE_A3296_SCOPE")
    profile=append_profile(A,s,table)
    # This is the literal A-only primitive's internal profile tag. Its old input
    # parser is never called: the outer source is admitted as a nine-file batch.
    A.selected_table(I,profile,raw)
    adoption=I.parsed(selected_raw(A,root,entry["Root_adoption"],4194304))
    need(adoption.get("schema")=="p196.root-physical-intake-adoption.v1"
         and adoption.get("status")=="ACCEPTED_PHYSICAL_PRESERVATION_INTAKE"
         and adoption.get("owner_agent_id")==879
         and A.source_tuple(adoption["candidate"])==table["source_target"]
         and adoption["source"]==entry["source"] and adoption["actual"]==entry["actual"],
         "GENUINE_A3296_PHYSICAL_ADOPTION")
    ledger=adoption["declared_ledger"]
    need(ledger.get("table",ledger.get("identity",ledger))==entry["table"]["identity"],"GENUINE_A3296_TABLE_JOIN")
    adoptions=A.physical_adoptions(I,root,profile)
    manifest_raw=selected_raw(A,root,entry["manifest"],33554432)
    history_raw=selected_raw(A,root,entry["historical_versions"],16777216)
    manifest,history,expansion=expand_indexed_history(A,I,B,table,manifest_raw,history_raw)
    restored_manifest,restored_history=restore_indexed_history(A,I,manifest,history,expansion)
    need(restored_manifest==manifest_raw and restored_history==history_raw,"WHOLE_HISTORICAL_BYTE_INVERSE")
    need(entry["manifest"]["identity"]==table["origin_manifest"]
         and entry["historical_versions"]["identity"]==table["historical_version_provenance"]["identity"],
         "COMPLETE_HISTORY_IDENTITIES")
    contract=I.parsed(selected_raw(A,root,s["source_contract"],1048576))
    need(equal(contract["current_bounds"],A.LIMITS),"LITERAL_A_CONTRACT")
    entry=s["M"];metadata=I.parsed(selected_raw(A,root,entry["table"],4194304))
    proof=I.parsed(selected_raw(A,root,entry["Root_adoption"],4194304))
    operation=C.table_operation(metadata)
    need(metadata["source_base"]==s["after_additions"] and metadata["source_target"]==s["source_target"]
         and metadata["ordered_parents"]==[s["after_additions"]["commit"]]
         and metadata["counts"]["base_files"]==metadata["counts"]["target_files"]==85681,
         "EXACT_SINGLE_M248256_SCOPE")
    need(proof.get("schema")=="p196.root-physical-metadata-adoption.v1"
         and proof.get("status")=="ACCEPTED_PHYSICAL_METADATA_TRANSITION"
         and proof.get("owner_agent_id")==879 and A.source_tuple(proof["candidate"])==s["source_target"]
         and proof["base"]==s["after_additions"] and proof["ordered_parents"]==metadata["ordered_parents"]
         and proof["source"]==entry["source"] and proof["actual"]==entry["actual"]
         and proof["exact_transition_table"]==entry["table"]["identity"]
         and proof["A_intake_adoption"]==s["A"]["Root_adoption"]["identity"]
         and proof["prior_metadata_adoption"]==entry["prior_adoption"]
         and proof["whole_forward_inverse_verified"] is True,"GENUINE_M248256_PHYSICAL_ADOPTION")
    need(metadata["current_A_join"]=={"target":s["after_additions"],"table":s["A"]["table"]["identity"],
                                     "Root_adoption":s["A"]["Root_adoption"]["identity"]},"LITERAL_GENUINE_CURRENT_A_JOIN")
    need(metadata["required_prior_metadata_table"]==entry["prior_table"]
         and metadata["required_prior_metadata_adoption"]==entry["prior_adoption"]
         and metadata["required_originals"]==entry["originals"]
         and metadata["required_companions"]==entry["companions"],"EXACT_PRIOR_OWNER_AND_READING_JOIN")
    plan_raw=selected_raw(A,root,entry["plan"],4194304)
    need(metadata["owner_input_plan"]["identity"]==entry["plan"]["identity"]
         and metadata["owner_input_plan"]["complete_utf8"].encode("utf-8")==plan_raw,
         "COMPLETE_OWNER_INPUT_PLAN_LITERAL")
    original=metadata["original_metadata_plan"]
    A.authenticate(original["complete_utf8"].encode("utf-8"),original["identity"],"whole original M plan")
    need(operation["before_identity"]==entry["before"] and operation["after_identity"]==entry["after"],
         "EXACT248256_WHOLE_SOURCE_BODIES")
    return table,profile,adoptions,manifest,history,metadata,expansion

def language_inverse(A,I,E,L,C,table,before,after,selected):
    operation=C.table_operation(table)
    need(operation["path"]==LANGUAGE,"TAIL_LANGUAGE_PATH_ONLY")
    A.authenticate(before,selected["before"],"selected language before")
    A.authenticate(after,selected["after"],"selected language after")
    need(operation["before_identity"]==selected["before"]
         and operation["after_identity"]==selected["after"],"EXACT_SELECTED_LANGUAGE_BODIES")
    counts=selected["counts"]
    need((counts["before"],counts["added"],counts["after"]) in
         {(248,8,256)},"FINITE_PHYSICAL_LANGUAGE_STEP")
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



def continuation(A,s,selection_pin,initial_pin,context,stages):
    return {"schema":SCHEMA+".continuation","status":"NORMALIZED_SUFFIX_EXPORT_CURRENT_GATES_PENDING",
        "initial_input":initial_pin,"selection":selection_pin,
        "source_base":s["source_base"],"source_target":s["source_target"],
        "input_custody":context,"A_table":s["A"]["table"]["identity"],
        "A_Root_adoption":s["A"]["Root_adoption"]["identity"],
        "M_table":s["M"]["table"]["identity"],"M_Root_adoption":s["M"]["Root_adoption"]["identity"],
        "predecessor_SOURCE":s["producer"]["SOURCE"],"predecessor_helper":s["producer"]["program"],
        "ordered_manifest_stages":[{k:r[k] for k in ("stage","kind","before","after")} for r in stages],
        "format_operation":"REMOVE_ONLY_ASCII_JSON_WHITESPACE_OUTSIDE_STRINGS",
        "format_inverse_export":"continuation.patches.json",
        "whole_predecessor_export":"input.manifest.json",
        "normalization_contract":s["normalization"],
        "one_established_owner_continues":True,"new_registration_performed":False,
        "original_four_M_reexecuted":False,"original_owner_category":"undeclared",
        "original_owner_established":False,"all_prior_227_approvals_literal":True,
        "native_acceptance":None,"canonical_gate_result":None}

def compose_suffix(A,I,E,L,C,B,repo,initial,baseline,trees,s,selection_pin,table,profile,
                   adoptions,metadata,context,owner,read_blob):
    need(len(initial)<=INPUT_MANIFEST_BOUND,"EXACT_PREDECESSOR_SIZE_BOUND")
    B.bounded_provenance_context(context)
    saved=whitespace_count(initial)
    need(saved>=s["normalization"]["minimum_predecessor_whitespace_saving"],
         "MEASURED_PREDECESSOR_SAVING_FLOOR")
    compact_rows=sum(len(b","+json.dumps(row,ensure_ascii=False,separators=(",",":"),allow_nan=False).encode("utf-8"))
                     for row in table["new_files"])
    need(compact_rows==s["normalization"]["new_compact_A_rows"],"EXACT_NEW_ROW_COMPACT_BYTES")
    _,old,_,_,_=E.parse_manifest(initial)
    need(old.get("schema_version")==1 and old.get("base_commit")==A.BASELINE
         and isinstance(old.get(PRESERVED),dict) and isinstance(old.get(OLD_METADATA_KEY),dict),
         "WHOLE_EXISTING_LEDGER_HISTORY")
    key="accepted_normalized_suffix_"+selection_pin["git_blob"]
    need(key not in old and profile["continuation_key"] not in old,"SUFFIX_NOT_ALREADY_APPLIED")
    primitive_input={"schema":SCHEMA+".verified-A-input","input_kind":"exact-ledger-suffix",
        "Root_DATA":context["Root_DATA_adoption"],"initial":A.identity(initial),
        "binding":context["binding"],"selection":selection_pin,"source_target":s["source_base"],
        "whole_input_export_and_inverse_verified":True,"new_Root_DATA_claimed":False,"native_acceptance":None}
    current,patches,added=A.append_document(I,E,L,repo,initial,baseline,
        trees[s["source_base"]["commit"]],trees[s["after_additions"]["commit"]],
        profile,table,primitive_input,adoptions)
    stages=[{"stage":"A3296","kind":"A","before":A.identity(initial),"after":A.identity(current),
        "coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True}]
    accounts=[{"stage":"A3296","kind":"A","accounting":added}]
    owner=copy.deepcopy(owner);owner["source"]=s["after_additions"];owner["input_ledger"]=A.identity(current)
    before=read_blob(s["M"]["before"]["git_blob"],s["M"]["before"]["bytes"])
    after=read_blob(s["M"]["after"]["git_blob"],s["M"]["after"]["bytes"])
    previous=current
    current,stage,account,pair,owner=modify_language(A,I,E,L,C,repo,current,baseline,
        trees[s["after_additions"]["commit"]],trees[s["source_target"]["commit"]],
        metadata,(before,after),s["M"],owner)
    need(len(current)==len(previous),"ZERO_GROWTH_ESTABLISHED_OWNER_REPLACEMENT")
    owner_patch=stage["forward"][0]
    need(whitespace_count(owner_patch["old"].encode("utf-8"))==
         whitespace_count(owner_patch["new"].encode("utf-8")),"OWNER_FORMAT_SAVING_UNCHANGED")
    stages.append(stage);accounts.append(account)
    reading=B.companion_membership(A,s["M"],trees[s["after_additions"]["commit"]],
                                  trees[s["source_target"]["commit"]],read_blob)
    owner["source"]=s["source_target"];owner["input_ledger"]=A.identity(current)
    pair.update({"plan":s["M"]["plan"]["identity"],"actual_owner":{"base":s["after_additions"],
        "target":s["source_target"]},"new_registration_performed":False})
    text,_,_,_,close=E.parse_manifest(current)
    provenance=continuation(A,s,selection_pin,A.identity(initial),context,stages)
    insertion=",\n  "+json.dumps(key)+": "+json.dumps(provenance,ensure_ascii=False,indent=2,
                      allow_nan=False).replace("\n","\n  ")+"\n"
    patches=E.byte_patches(current,text,[(close,close,insertion,"top-level/"+key)])
    final=E.forward(current,patches)
    need(len(patches)==1 and patches[0]["old"]=="" and L.restore_edits(final,patches)==current,
         "ONE_SUFFIX_PROVENANCE_INSERTION")
    stages.append({"stage":"suffix-provenance","kind":"provenance","before":A.identity(current),
        "after":A.identity(final),"coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True})
    B.staged_inverse(A,E,L,initial,final,stages)
    before_format=final
    doc=I.parsed(before_format)
    headers=compact_new_provenance_bytes(doc,[profile["continuation_key"],key])
    final,format_inverse=whitespace_normalize(A,I,before_format)
    need(len(final)==len(initial)-saved+compact_rows+headers
         and len(final)<=s["normalization"]["conditional_final_bound"]<=PUBLICATION_BLOB_CAP,
         "MEASURED_EXACT_FINAL_CAPACITY_DERIVATION")
    stages.append({"stage":"byte-whitespace-format","kind":"format",
        "before":A.identity(before_format),"after":A.identity(final),
        "coordinate_unit":"compact UTF-8 byte offsets","inverse":format_inverse,"whole_inverse":True})
    normalized_staged_inverse(A,I,E,L,B,initial,final,stages)
    doc=I.parsed(final)
    need(set(doc)==set(old)|{key,profile["continuation_key"]},"EXACT_SUFFIX_TOP_LEVEL_DOMAIN")
    for name,value in old.items():
        if name!="new_files":need(equal(doc[name],value),"ALL_PRIOR_METADATA_AND_APPROVALS_LITERAL:"+name)
    expected=copy.deepcopy(old["new_files"]);known=owner["owners"]["new_files"][0]
    pointer=known["pointer"]
    need(pointer[0]=="new_files" and type(pointer[1]) is int and 0<=pointer[1]<len(expected),
         "EXISTING_OWNER_INDEX")
    expected[pointer[1]]=known["row"]
    need(equal(doc["new_files"],expected+table["new_files"]),"ONLY_DECLARED3296_AND_ONE_OWNER_ROW")
    E.logical_current_check(L.PhysicalMigration(repo,doc),A.logical_tree(baseline),
                            A.logical_tree(trees[s["source_target"]["commit"]]))
    owner,lexical=lexical_owner(A,I,E,L,C,repo,before_format,final,owner,s["M"]["after"],s["source_target"])
    fit=B.publication_fit(final)
    fit["format_capacity"]={"input_bytes":len(initial),"predecessor_whitespace_removed":saved,
        "compact_A_inserted_bytes":compact_rows,"compact_new_header_bytes":headers,
        "pre_format_bytes":len(before_format),"format_inverse_bytes":len(compact_encoded(format_inverse)),
        "conditional_upper_bound":s["normalization"]["conditional_final_bound"],
        "all_new_headers_bounded":True,"whole_inverse":True,"publication_authorized":False}
    return final,stages,accounts,pair,reading,owner,fit,key,lexical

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
    need(args.data is not None,"RESTORED_COMPLETE_BATCH_REQUIRED")
    parent=out.parent.resolve(strict=True)
    need(repo.is_dir() and parent.is_dir() and not out.exists() and not out.is_symlink()
         and not parent.is_relative_to(repo),"FRESH_EXTERNAL_SUFFIX_OUTPUT")
    out=parent/out.name;out.mkdir(mode=0o700);STATE["out"]=str(out)
    table,profile,adoptions,manifest,history,metadata,expansion=physical_inputs(A,I,C,B,root,s)
    prior_raw=selected_raw(A,root,{"file":"predecessor/selection.json","identity":s["producer"]["selection"]},4194304)
    prior_selection=I.parsed(prior_raw)
    prior_metadata=I.parsed(selected_raw(A,root,{"file":"predecessor/M-table.json",
        "identity":s["producer"]["language_table"]},4194304))
    need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==s["source_target"]["commit"]
         and not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]),"CLEAN_EXACT_TARGET")
    baseline=A.size_tree(I,E,repo,{"commit":A.BASELINE,"tree":A.BASELINE_TREE})
    trees={source["commit"]:A.size_tree(I,E,repo,source)
           for source in (s["source_base"],s["after_additions"],s["source_target"])}
    need(len(trees[s["source_base"]["commit"]])==82385
         and len(trees[s["after_additions"]["commit"]])==len(trees[s["source_target"]["commit"]])==85681
         and len(trees[s["source_target"]["commit"]])<=INVENTORY_CAP,"EXACT_TREE_FILE_COUNTS")
    STATE["stage"]="authenticate-nine-output-suffix"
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
                                  (s["source_target"],metadata["ordered_parents"])):
        B.raw_commit(A,E.git_read(repo,["cat-file","commit",selected_tree["commit"]],1048576),selected_tree,parents)
    target,A_proofs,aliases=A.verify_stages(I,E,repo,profile,table,trees[s["source_base"]["commit"]],read_blob)
    need(target==trees[s["after_additions"]["commit"]],"COMPLETE_A3296_STAGE_TREE")
    historical=B.historical_rows(A,I,table,manifest,history,trees[s["source_base"]["commit"]],
                                 trees[s["after_additions"]["commit"]],read_blob)
    for path,pin in ((A.PRESERVATION,A.RECEIPT_PIN),("tools/physical_migration.py",LIBRARIES["physical_migration.py"]),
                     ("tools/audit_preservation.py",A.AUDIT_PIN)):
        typed={"mode":"100644","git_blob":pin["git_blob"],"bytes":pin["bytes"]}
        need(all(tree.get(path)==typed for tree in trees.values()),"ACTIVE_SUPPORT_LITERAL:"+path)
        A.authenticate(A.read_file(E.repository_file(repo,path)),pin,path)
    receipt=I.parsed(A.read_file(E.repository_file(repo,A.PRESERVATION)))
    need(len(receipt["changes"])==227,"LITERAL227")
    STATE["stage"]="exact-A3296-M248256-format-composition"
    final,patches,accounts,pair,readings,final_owner,fit,key,lexical=compose_suffix(A,I,E,L,C,B,repo,initial,
        baseline,trees,s,selection_pin,table,profile,adoptions,metadata,context,owner,read_blob)
    emit(A,out,"input.manifest.json",initial);final_pin=emit(A,out,"continued.manifest.json",final)
    emit(A,out,"continuation.patches.json",compact_encoded({"schema":SCHEMA+".ordered-correspondence",
        "before":A.identity(initial),"after":final_pin,"coordinate_unit":"stage-local original UTF-8 bytes",
        "stages":patches,"whole_inverse":True,"exact_stage_order":["A","M","provenance","format"],"selection":selection_pin}))
    emit(A,out,"row-accounting.json",encoded({"schema":SCHEMA+".row-accounting","stages":accounts,
        "final_established_owner":final_owner,"lexical_owner_regeneration":lexical,"registration_performed":False,"original_four_M_reexecuted":False,
        "historical_approvals":227}))
    emit(A,out,"tree-proof.json",encoded({"schema":SCHEMA+".complete-tree-proof",
        "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},"source_base":s["source_base"],
        "source_target":s["source_target"],"A_stages":A_proofs,"legacy_aliases":aliases,
        "complete_historical_versions":[historical],"language_reading_membership":readings,
        "lossless_history_expansion":expansion,
        "all_before_after_leaf_domains_checked":True,"all_roots_rehashed":True,
        "target_files":85681,"native_acceptance":None}))
    emit(A,out,"source-pairs.jsonl",json.dumps(pair,ensure_ascii=False,separators=(",",":"),allow_nan=False).encode("utf-8")+b"\n")
    plan=A.candidate_plan(I,E,repo,s["source_target"],trees[s["source_target"]["commit"]],final_pin)
    plan_pin=emit(A,out,"candidate-plan.json",encoded(plan))
    A.authenticate(A.read_file(E.repository_file(repo,A.PRESERVATION)),A.RECEIPT_PIN,"final whole227 receipt")
    need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"])
         and E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==s["source_target"]["commit"],
         "CHECKOUT_UNCHANGED")
    report={"schema":SCHEMA+".report","status":"NORMALIZED_SUFFIX_EXPORT_ONLY","helper":self_pin,"selection":selection_pin,
        "source_base":s["source_base"],"source_target":s["source_target"],"input_custody":context,
        "before":A.identity(initial),"after":final_pin,"candidate_plan":plan_pin,
        "A_table":s["A"]["table"]["identity"],"M_table":s["M"]["table"]["identity"],"A_additions":3296,
        "physical_language_transitions":1,"source_pairs":1,"manifest_stages":4,"whole_manifest_inverse":True,
        "whole_old_bytes_preserved":False,"only_declared_owner_replacements_and_insertions":False,
        "only_declared_owner_replacements_insertions_and_whitespace":True,
        "all_original_JSON_tokens_preserved":True,"format_inverse_whole":True,
        "lexical_owner_witnesses_regenerated":True,
        "historical_approval_records":227,"unchanged_preservation_receipt":A.RECEIPT_PIN,
        "original_metadata_history_literal":True,"new_registration_performed":False,"original_four_M_reexecuted":False,
        "final_established_owner":final_owner,"continuation_key":key,"measured_capacity":fit,
        "output_identities_before_report":dict(STATE["outputs"]),"repository_mutated":False,"git_objects_created":False,
        "refs_changed":False,"native_commands":0,"actual_candidate":None,"current_Python_tests":None,
        "physical_migration_validate":None,"audit_preservation":None,"canonical_generation":None,"native_acceptance":None}
    emit(A,out,"continuation-report.json",encoded(report))
    STATE["stage"]="complete"
    emit(A,out,"terminal.json",encoded({"schema":SCHEMA+".terminal","status":"SUCCESS",
        "outputs":dict(STATE["outputs"]),"genuine_input_authenticated":True,
        "execution_scope":"read-only exact A3296 and M248256 with reversible byte-whitespace format","repository_mutated":False,
        "git_objects_created":False,"refs_changed":False,"native_commands":0}))
    need({p.name for p in out.iterdir()}==OUTPUTS,"EXACT_NINE_SUFFIX_OUTPUTS")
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
