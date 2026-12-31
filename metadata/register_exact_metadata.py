#!/usr/bin/env python3
"""Exact one-path registration. The actual undeclared observation stays literal.
No fetch, Git writes, checkout mutation, publication, or native commands.
"""
import copy
import json

CONTRACT = json.loads(r'''{
  "schema": "p196.Root-exact-undeclared-metadata-registration.v1",
  "status": "ACCEPTED_EXACT_ONE_PATH_METADATA_REGISTRATION",
  "subject": "docs/audit/documentation_language_exceptions.json",
  "original_owner_category": "undeclared",
  "original_owner_established": false,
  "original_owners": {
    "moves": [],
    "edits": [],
    "new_files": []
  },
  "owner_report": {
    "bytes": 6572,
    "sha256": "5f05602bcebe18578fd221dacf55c0e3801450552e4aa982997f1bd833f9c86e",
    "git_blob": "9b80801360c8f47e749d42aa03d5478ccf4d417f"
  },
  "query_receipt": {
    "bytes": 114345,
    "sha256": "9d043bb00e34b0a7b85c4caa758ac72f5ce5d22f463c0d2f027e4805fe4142ff",
    "git_blob": "1520c38163cc40e9cfa0a0c947a4ad9461816898"
  },
  "query_helper": {
    "bytes": 20507,
    "sha256": "8dad3e701f32d0e661baf120aba7ab97093938f6c01d97441767cecd75b9af78",
    "git_blob": "3bfed4a4433744b0d3c1932b5896feab02e07e3d"
  },
  "path_membership_packet": {
    "bytes": 91770,
    "sha256": "7fa3bc9b49fca6772815b16a4b810d2b2b80b74590dc4092381e2bdeb26013c1",
    "git_blob": "cea20c6b1602ea40ab50fa02ff0431efe6cc1581"
  },
  "input_ledger": {
    "bytes": 83442843,
    "sha256": "b96787c1f3977f193afb3ea77900497e58a519b445aee24bb09a58762427fd36",
    "git_blob": "0cfd54f7fedabf4a2523cf001217f17bcd602a20"
  },
  "current_subject": {
    "bytes": 117096,
    "sha256": "02d8e16916bbe5fc761dd7e0a81c1be67bd8436ba3c1a262a969c6049e6dddcc",
    "git_blob": "d52e7ac7e72ec2556f977a9b32e7c9e819d1a163"
  },
  "original_DATA": {
    "bytes": 8329,
    "sha256": "aae18198702014563c4ccae686384f5229dc45118b54cbecf61a3ce9de5be352",
    "git_blob": "5842688cdf279514f3e40929baadfb396b16adce"
  },
  "baseline": {
    "commit": "517b895d18591aaa1fb7730d1e016de89cc23153",
    "tree": "b193c5ab4e7b8ac1a74d177cb43a082746c9b80c"
  },
  "source": {
    "commit": "09c8a77d746ae3e26f4dce9f037e76930324c4af",
    "tree": "64de60d1218e6994aba295a499e03fdf796904b0"
  },
  "exact_new_file_row": {
    "path": "docs/audit/documentation_language_exceptions.json",
    "blob": "d52e7ac7e72ec2556f977a9b32e7c9e819d1a163",
    "mode": "100644",
    "bytes": 117096,
    "sha256": "02d8e16916bbe5fc761dd7e0a81c1be67bd8436ba3c1a262a969c6049e6dddcc",
    "reason": "Declare the exact pre-existing post-baseline documentation-language audit metadata after a separately reviewed one-path owner registration. The original undeclared observation and complete ledger inverse remain preserved."
  },
  "exact_new_file_row_identity": {
    "bytes": 476,
    "sha256": "df40f2fcb61963e28b3fa5ed0964fc5a85492622691f909ca1d95fc82850928b",
    "git_blob": "77aa115dfbbcf244a5fe1aab762d0b0e3089ef42"
  },
  "physical_file_delta": {
    "added": 0,
    "modified": 0,
    "deleted": 0
  },
  "current_native": null,
  "current_gate_result": null
}''')
TERMINAL_PIN = json.loads(r'''{
  "bytes": 666,
  "sha256": "c541eca685a5da51f78f2af357336b3f1529510bcaa9f8d56822c83183b12340",
  "git_blob": "202a99c224e9c509c7a0604999c2d1cd4b154880"
}''')
SUBJECT = CONTRACT["subject"]
ROW = CONTRACT["exact_new_file_row"]
PRESERVED = "accepted_post14d_integration"
FILE_CAP = 201326592
EMPTY_OWNERS = {"moves":[],"edits":[],"new_files":[]}

def need(value,label):
    if not value:
        raise ValueError(label)

def complete_record(A,I,selection,key,expected):
    record=selection["registration_evidence"][key]
    need(record.get("identity")==expected and isinstance(record.get("complete_utf8"),str),
         "REGISTRATION_COMPLETE_RECORD:"+key)
    raw=record["complete_utf8"].encode("utf-8")
    A.authenticate(raw,expected,"whole registration "+key)
    return raw,I.parsed(raw)

def admitted_registration(A,I,P,selection,report_raw,admission_raw):
    """Admit one prospective registration, never relabel the actual observation."""
    need(selection["original_DATA"]==CONTRACT["original_DATA"]
         and selection["owner_inspector"]==CONTRACT["query_helper"]
         and selection["owner_report"]==CONTRACT["owner_report"],
         "EXACT_REGISTRATION_SELECTION_SCOPE")
    A.authenticate(report_raw,CONTRACT["owner_report"],"original undeclared observation")
    A.authenticate(admission_raw,selection["owner_admission"],"genuine one-path registration admission")
    report,admission=I.parsed(report_raw),I.parsed(admission_raw)
    for key,value in CONTRACT.items():
        need(key in admission and admission[key]==value,"EXACT_REGISTRATION_ADMISSION:"+key)
    need(admission["original_owner_established"] is False
         and admission["current_native"] is None and admission["current_gate_result"] is None
         and admission.get("registration_constructor")==selection["registration_constructor"],
         "DISTINCT_REGISTRATION_NOT_OWNER_OBSERVATION")
    need(report.get("schema")=="p196.exact-metadata-owner-inspection.v1"
         and report.get("status")=="READ_ONLY_OWNER_OBSERVATION"
         and report.get("subject")==SUBJECT and report.get("original_path")==SUBJECT
         and report.get("owner_category")=="undeclared" and report.get("owner_established") is False
         and report.get("owners")==EMPTY_OWNERS and report.get("baseline_leaf") is None
         and report.get("baseline_payload") is None and report.get("owner_admission") is None
         and report.get("metadata_composition") is None and report.get("native_acceptance") is None,
         "LITERAL_UNDECLARED_OBSERVATION")
    for key,expected in (("input_ledger",CONTRACT["input_ledger"]),
                         ("current_subject",CONTRACT["current_subject"]),
                         ("source",CONTRACT["source"]),("baseline",CONTRACT["baseline"]),
                         ("Root_DATA_adoption",CONTRACT["original_DATA"]),
                         ("literal_append_helper",selection["append_helper"]),
                         ("current_helper",CONTRACT["query_helper"])):
        need(report.get(key)==expected,"ORIGINAL_REGISTRATION_REPORT_JOIN:"+key)
    proof_raw,proof=complete_record(A,I,selection,"path_membership_packet",CONTRACT["path_membership_packet"])
    receipt_raw,receipt=complete_record(A,I,selection,"query_receipt",CONTRACT["query_receipt"])
    terminal_raw,terminal=complete_record(A,I,selection,"query_terminal",TERMINAL_PIN)
    need(set(proof)=={"schema","subject","ledger","Root_DATA_adoption","current","baseline"}
         and proof["schema"]=="p196.metadata-owner.path-witnesses.v1"
         and proof["subject"]==SUBJECT and proof["ledger"]==CONTRACT["input_ledger"]
         and proof["Root_DATA_adoption"]==CONTRACT["original_DATA"],"EXACT_REGISTRATION_PATH_PACKET")
    expected={"mode":"100644","git_blob":CONTRACT["current_subject"]["git_blob"],
              "bytes":CONTRACT["current_subject"]["bytes"]}
    current,current_evidence=P.path_membership(proof["current"],CONTRACT["source"],SUBJECT,expected)
    baseline,baseline_evidence=P.path_membership(proof["baseline"],CONTRACT["baseline"],SUBJECT)
    need(current=={SUBJECT:expected} and baseline=={} and current_evidence["present"] is True
         and baseline_evidence["present"] is False,"EXACT_CURRENT_PRESENCE_AND_BASELINE_ABSENCE")
    witness={"schema":"p196.metadata-owner.path-witnesses.v1","packet":A.identity(proof_raw),
             "current":current_evidence,"baseline":baseline_evidence,
             "global_inventory_or_native_acceptance":None}
    need(report["path_membership_witnesses"]==witness,"RECOMPUTED_ORIGINAL_SIX_TREE_WITNESS")
    need(receipt.get("schema")=="p196.metadata-owner-inspection.driver-receipt.v1"
         and receipt.get("status")=="SUCCESS" and receipt.get("ledger")==CONTRACT["input_ledger"]
         and receipt.get("current_helper")==CONTRACT["query_helper"]
         and type(receipt.get("source_helper_exit")) is int and receipt["source_helper_exit"]==0
         and type(receipt.get("owned_Python_case_count")) is int and receipt["owned_Python_case_count"]==20
         and receipt.get("owner_category")=="undeclared" and receipt.get("owner_established") is False
         and receipt.get("owner_admission") is None and receipt.get("native_acceptance") is None
         and receipt.get("remote_tree_commit_ref_writes")==0,"EXACT_ACTUAL_QUERY_RECEIPT")
    need(receipt.get("outputs")=={"owner-report.json":CONTRACT["owner_report"],"terminal.json":TERMINAL_PIN}
         and receipt["path_witnesses"]["packet"]==CONTRACT["path_membership_packet"]
         and receipt["path_witnesses"]["complete_packet_utf8"]==proof_raw.decode("utf-8")
         and receipt["path_witnesses"]["membership_evidence"]==witness,
         "COMPLETE_QUERY_OUTPUT_AND_PATH_JOINS")
    need(terminal.get("schema")=="p196.exact-metadata-owner-inspection.terminal.v1"
         and terminal.get("status")=="SUCCESS" and terminal.get("report")==CONTRACT["owner_report"]
         and terminal.get("input_ledger")==CONTRACT["input_ledger"]
         and terminal.get("owner_category")=="undeclared" and terminal.get("owner_established") is False
         and terminal.get("repository_mutated") is False and terminal.get("git_objects_created") is False
         and terminal.get("refs_changed") is False and terminal.get("owner_admission") is None
         and terminal.get("native_acceptance") is None,"ORIGINAL_UNDECLARED_TERMINAL_LITERAL")
    return {"report":report,"report_raw":report_raw,"admission":A.identity(admission_raw),
            "witness":witness,"current_path":current,"baseline_path":baseline,
            "query_receipt":A.identity(receipt_raw),"query_terminal":A.identity(terminal_raw),
            "original_owner_category":"undeclared","original_owner_established":False}

def unowned_document(E,L,repo,raw,baseline):
    text,document,locations,arrays,close=E.parse_manifest(raw)
    need(document.get("schema_version")==1 and document.get("base_commit")==CONTRACT["baseline"]["commit"]
         and isinstance(document.get(PRESERVED),dict),"REGISTRATION_EXACT_LEDGER_SCHEMA")
    migration=L.PhysicalMigration(repo,document)
    need(migration.original_path(SUBJECT)==SUBJECT and SUBJECT not in baseline
         and SUBJECT not in {migration.resolve(path) for path in baseline},
         "REGISTRATION_BASELINE_OWNER_COLLISION")
    for collection in ("moves","edits","new_files"):
        for row in document[collection]:
            target=row.get("new_path") if collection=="moves" else row.get("path")
            if collection=="edits":
                target=migration.resolve(target)
            need(target!=SUBJECT,"REGISTRATION_EXISTING_OWNER:"+collection)
    need(SUBJECT not in migration.moves and SUBJECT not in migration._old_for_new
         and SUBJECT not in migration.edits and SUBJECT not in migration.new_files,
         "REGISTRATION_OWNER_INDEX_COLLISION")
    return text,document,locations,arrays,close

def insert_row(A,I,E,L,P,repo,raw,baseline,current,before,row):
    """Build the exact new owner only after collision checks and one reversible insertion."""
    need(row==ROW and A.identity(I.encoded(row))==CONTRACT["exact_new_file_row_identity"],
         "ONE_LITERAL_REGISTRATION_ROW")
    A.authenticate(before,CONTRACT["current_subject"],"whole existing metadata body")
    expected={"mode":"100644","git_blob":ROW["blob"],"bytes":ROW["bytes"]}
    need(current.get(SUBJECT)==expected,"REGISTRATION_CURRENT_PHYSICAL_TUPLE")
    text,document,locations,arrays,close=unowned_document(E,L,repo,raw,baseline)
    E.logical_current_check(L.PhysicalMigration(repo,document),A.logical_tree(baseline),A.logical_tree(current))
    spans=E.array_splices(text,"new_files",locations["new_files"],arrays["new_files"],{},set(),[row])
    need(len(spans)==1,"ONE_REGISTRATION_ARRAY_INSERTION")
    start,end,body,role=spans[0]
    need(not text[start:end].strip() and body.endswith("\n  "),"REGISTRATION_ONLY_WHITESPACE_TAIL")
    patches=E.byte_patches(raw,text,[(start,start,body[:-3],role)])
    need(len(patches)==1 and patches[0]["old"]=="","REGISTRATION_PRESERVES_EVERY_PRIOR_BYTE")
    after=E.forward(raw,patches)
    need(len(after)<=FILE_CAP and L.restore_edits(after,patches)==raw,"WHOLE_REGISTRATION_INSERTION_INVERSE")
    newer=I.parsed(after)
    need(set(newer)==set(document),"NO_REGISTRATION_TOP_LEVEL_ADDITION")
    for key,value in document.items():
        need(newer[key]==(value+[row] if key=="new_files" else value),"ALL_PRIOR_REGISTRATION_ROWS_LITERAL:"+key)
    need(newer[PRESERVED]==document[PRESERVED],"LITERAL_REGISTRATION_POST14D_CONTEXT")
    E.logical_current_check(L.PhysicalMigration(repo,newer),A.logical_tree(baseline),A.logical_tree(current))
    derived=P.owner_record(A,I,E,L,repo,after,before,baseline,current)
    need(derived["owner_category"]=="new_files" and derived["owner_established"] is True
         and derived["original_path"]==SUBJECT and derived["current_subject"]==CONTRACT["current_subject"]
         and not derived["owners"]["moves"] and not derived["owners"]["edits"]
         and len(derived["owners"]["new_files"])==1
         and derived["owners"]["new_files"][0]["row"]==row
         and derived["owners"]["new_files"][0]["pointer"]==["new_files",len(document["new_files"])],
         "EXACT_DERIVED_INSERTED_OWNER")
    derived["schema"]="p196.exact-metadata-registration-derived-owner.v1"
    derived["status"]="DERIVED_FROM_EXACT_REGISTRATION_INSERTION"
    derived["original_owner_category"]="undeclared"
    derived["original_owner_established"]=False
    derived["source"]=None
    derived["source_binding_qualification"]="The enclosing registration binds the current A-only source tuple."
    derived["owner_admission"]=None
    derived["qualification"]="New owner derived only from the admitted insertion; the original query remains undeclared."
    stage={"stage":"exact-one-path-registration","before":A.identity(raw),"after":A.identity(after),
           "coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True}
    account={"stage":"exact-one-path-registration","path":SUBJECT,
             "owner_rows":[{"collection":"new_files","index":len(document["new_files"]),
                            "before":None,"after":copy.deepcopy(row),"operation":"append"}],
             "original_owner_category":"undeclared","original_owner_established":False,
             "derived_owner_category":"new_files","physical_delta":{"added":0,"modified":0,"deleted":0},
             "physical_file_count":len(current),"whole_old_ledger_bytes_retained":True}
    return after,stage,account,derived

def register(A,I,E,L,P,repo,original,appended,baseline,current,before,selection,evidence):
    """Authenticate the old whole ledger and preserve its observation before registration."""
    A.authenticate(original,CONTRACT["input_ledger"],"original DATA584 complete ledger")
    A.authenticate(before,CONTRACT["current_subject"],"whole selected language preimage")
    unowned_document(E,L,repo,original,baseline)
    observed=P.owner_record(A,I,E,L,repo,original,before,evidence["baseline_path"],evidence["current_path"])
    observed["path_membership_witnesses"]=evidence["witness"]
    observed["Root_DATA_adoption"]=CONTRACT["original_DATA"]
    observed["literal_append_helper"]=selection["append_helper"]
    observed["current_helper"]=CONTRACT["query_helper"]
    need(P.encode(observed)==evidence["report_raw"] and observed==evidence["report"],
         "EXACT_WHOLE_UNDECLARED_QUERY_REPRODUCED")
    result,patch,account,owner=insert_row(A,I,E,L,P,repo,appended,baseline,current,before,ROW)
    owner["source"]=copy.deepcopy(selection["append_source_target"])
    account.update(original_input_ledger=CONTRACT["input_ledger"],original_owner_report=CONTRACT["owner_report"],
                   Root_registration_admission=evidence["admission"],query_receipt=evidence["query_receipt"],
                   query_terminal=evidence["query_terminal"],path_membership_packet=CONTRACT["path_membership_packet"])
    return result,patch,account,owner
