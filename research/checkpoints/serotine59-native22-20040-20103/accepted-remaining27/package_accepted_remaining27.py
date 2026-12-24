#!/usr/bin/env python3
"""Deterministic preservation of accepted Remaining27. No native or acceptance rerun."""
from pathlib import Path,PurePosixPath
import gzip,hashlib,json,os,stat,tarfile,zipfile
ROOT=Path("/workspace/scratch/e7d374d77b0e")
BASE=ROOT/"publication59/accepted-remaining27"
SRC=ROOT/"work59/accepted_remaining27_recovery"
DELIVERY=ROOT/"work59/remaining27_accepted_delivery"
PAYLOAD=BASE/"payload"
ARCHIVE_NAME="P196_Serotine59_Remaining27_Accepted_51667405162.tar.gz"
RAW_NAME="native22-remaining27-0d0d3cb2-51667405162-1.zip"
RAW_PIN="17e814d045d397c4a03685d95d11373e9c728574fc7121740f84966ff07369fe"
EXCLUDED="gate/checker_reuse/lean4checker"
CHECKER="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
MOD="P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103Remaining27"
REL=MOD.replace(".","/")
SOURCE="0d0d3cb2b4481cdcaf23006698b4b3b39d3bea4a9e886a53c65d63221a6544a0"
OBJECT="2299fe7e0691bea6ce65f53739ddff2b50124911007afa396c330b7e61496bac"
RECEIPT="6f8f51bc4ab89e42c9acb19c0bebe0e5cb3cd35c7dfe04fe45320c55023fff58"
REVIEW="5b5471aeec191b56e152cf3a39b779cf7ba0ca15538f765bb52d9b6bfcc04d17"
RESULT="92bdaed77cecc94a90d5561680a0130a8cffe949e2e909c85a71cd101ad4873d"
INTAKE="519ac66a063a7c127f2bbf8b1a25e0bc630fecb6758399d9f550e91d49455be8"
WORKFLOW="e1b5cd01a03ef3aa77bd9a8dd9a4301c6b2b2ae83f3df7c07cc0ed6f76752e43"
CONTROL_REVIEW="f1d92c428189062d4ff99590065388e82924194515fdaa3382183ad499f210f0"
HEAD="f2848c7d0719c81952eae02b1a32759dd4c0a9b5"
BASE.mkdir(parents=True,exist_ok=True);PAYLOAD.mkdir(exist_ok=True)
origins={}
def need(v,message):
 if not v:raise ValueError(message)
def sha(path):
 with Path(path).open("rb") as stream:return hashlib.file_digest(stream,"sha256").hexdigest()
def read(path):return json.loads(Path(path).read_bytes())
def encode(value):return (json.dumps(value,indent=2,ensure_ascii=False)+"\n").encode()
def safe(name):
 p=PurePosixPath(name)
 need(bool(p.parts) and not p.is_absolute() and ".." not in p.parts and "\\" not in name and p.as_posix()==name,"Unsafe package member")
 return p
def write(name,raw,origin=None):
 p=PAYLOAD/safe(name);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():need(not p.is_symlink() and p.read_bytes()==raw,"Existing staged bytes differ:"+name)
 else:
  with p.open("xb") as stream:stream.write(raw);stream.flush();os.fsync(stream.fileno())
  p.chmod(0o644)
 origins[name]=origin
def copy(name,path,pin=None):
 path=Path(path);raw=path.read_bytes()
 if pin:need(hashlib.sha256(raw).hexdigest()==pin,"Preservation input changed:"+str(path))
 write(name,raw,str(path))
def dump(name,value):write(name,encode(value))
need((SRC/RAW_NAME).stat().st_size==51606538 and sha(SRC/RAW_NAME)==RAW_PIN,"Raw accepted ZIP identity")
inventory=read(SRC/"artifact_sha256_manifest.json");by={x["path"]:x for x in inventory}
need(len(by)==len(inventory)==59,"Original59 member inventory")
with zipfile.ZipFile(SRC/RAW_NAME) as archive:
 members=archive.infolist()
 need(len(members)==len(set(archive.namelist()))==59 and set(archive.namelist())==set(by),"Exact original member set")
 for member in sorted(members,key=lambda x:x.filename):
  safe(member.filename);need(not member.is_dir() and stat.S_IFMT(member.external_attr>>16) in (0,stat.S_IFREG),"Original regular member")
  row=by[member.filename]
  if member.filename==EXCLUDED:
   with archive.open(member) as stream:h=hashlib.file_digest(stream,"sha256").hexdigest()
   need(h==row["sha256"]==CHECKER and member.file_size==row["bytes"]==154840392,"External checker exact bytes")
   continue
  raw=archive.read(member)
  need(len(raw)==row["bytes"] and hashlib.sha256(raw).hexdigest()==row["sha256"],"Original preserved member hash")
  write("artifact/"+member.filename,raw,{"archive_sha256":RAW_PIN,"member":member.filename})
need(sum(p.is_file() for p in (PAYLOAD/"artifact").rglob("*"))==58,"All58 original nonchecker members")
need(sha(PAYLOAD/"artifact/gate/receipt.json")==RECEIPT,"Actual receipt byte preservation")
need(sha(PAYLOAD/"artifact/gate/lean_env"/(REL+".lean"))==SOURCE and sha(PAYLOAD/"artifact/gate/lean_env"/(REL+".olean"))==OBJECT,"Exact accepted mathematical source/object")
packet=DELIVERY/"remaining27_accepted_ci.tar.gz"
need(packet.stat().st_size==324692 and sha(packet)==INTAKE,"Exact executed intake archive")
with tarfile.open(packet,"r:gz") as archive:
 members=archive.getmembers();need(len(members)==len({x.name for x in members})==25,"Exact25 executed intake members")
 contents=archive.extractfile("CONTENTS.json").read()
 need(hashlib.sha256(contents).hexdigest()=="4e238ee36c46d1ac945b7dad54c97f1cb79eec27ef1ab1e0d8442e41a03c5f87","Frozen intake inventory")
 rows={x["path"]:x for x in json.loads(contents)["files"]}
 need({x.name for x in members}==set(rows)|{"CONTENTS.json"},"Executed intake exact file set")
 for member in sorted(members,key=lambda x:x.name):
  safe(member.name);need(member.isfile(),"Regular intake member")
  raw=archive.extractfile(member).read()
  if member.name in rows:need(len(raw)==rows[member.name]["bytes"] and hashlib.sha256(raw).hexdigest()==rows[member.name]["sha256"],"Pinned executed intake member")
  write("intake/"+member.name,raw,{"archive_sha256":INTAKE,"member":member.name})
copy("execution/remaining27_accepted_ci.tar.gz",packet,INTAKE)
copy("execution/remaining27_standalone.yml",SRC/"executed_workflow.yml",WORKFLOW)
fetch=read(SRC/"executed_workflow_fetch.json")["structuredContent"]
need(fetch["content"].encode()==(SRC/"executed_workflow.yml").read_bytes(),"Exact workflow retrieval body")
need(fetch["url"]=="https://github.com/taco-jpg/p196-algorithm/blob/"+HEAD+"/.github/workflows/research-serotine59-native22-remaining27.yml","Workflow retrieval immutable source commit")
copy("execution/executed_workflow_fetch.json",SRC/"executed_workflow_fetch.json")
copy("execution/actual_commands.json",SRC/"actual_commands.json")
copy("execution/expected_execution.json",SRC/"expected_execution.json")
for name,pin in [
 ("actual_remaining27_independent_review.json",REVIEW),("accepted_remaining27_result.json",RESULT),
 ("verified_statement_types.json",None),("validate_actual_remaining27.py","cfe4748c0fd67a8a6615a47e346739a637dc43375a9f3ce59ee1163406fb58e1"),
 ("validator_preparation.json","bcf17bfdb6a72a4d58383d44c47757a12737dac381c294d0bb610b464c7eb98a")]:
 copy("review/"+name,SRC/name,pin)
copy("review/remaining27_accepted_gate_independent_review.json",ROOT/"work59/reviews/remaining27_accepted_gate_independent_review.json",CONTROL_REVIEW)
copy("review/review_remaining27_accepted_gate.py",ROOT/"work59/reviews/review_remaining27_accepted_gate.py")
for name in ["artifact_sha256_manifest.json","github_api_responses.json","github_job_159711135861.log","github_metadata.json","storage_method.json"]:
 copy("transport/"+name,SRC/name)
copy("preservation/package_accepted_remaining27.py",Path(__file__))
review=read(SRC/"actual_remaining27_independent_review.json");receipt=read(SRC/"artifact/gate/receipt.json")
need(sha(PAYLOAD/"review/verified_statement_types.json")==review["verified_statement_types_sha256"] and sha(PAYLOAD/"review/validate_actual_remaining27.py")==review["review_script_sha256"],"Accepted review supporting source bytes")
metadata=read(SRC/"github_metadata.json");artifact=metadata["artifacts"][0]

dump("EXTERNAL_STANDARD_TOOL.json",{
 "schema":"p196-r59-external-standard-checker-v1","only_excluded_member":EXCLUDED,"bytes":154840392,"sha256":CHECKER,
 "repository":"taco-jpg/p196-algorithm","run_id":51667405162,"job_id":159711135861,"artifact_id":17800929677,
 "artifact_name":artifact["name"],"artifact_api_url":artifact["url"],"archive_api_url":artifact["archive_download_url"],
 "raw_zip_bytes":51606538,"raw_zip_sha256":RAW_PIN,"recorded_expiry":artifact["expires_at"],"persistent_full_raw_zip":str(SRC/RAW_NAME),
 "original_parent_artifact_id":17796199487,"original_parent_member":"checker-build/lean4checker",
 "official_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","official_tree_oid":"2153faeae5e2e0fd2a8bc04bde47f0c81174dc20",
 "included_build_receipt":"artifact/gate/checker_reuse/original_build_receipt.json","included_build_log":"artifact/gate/checker_reuse/build.log",
 "included_relocation_receipt":"artifact/gate/checker_reuse/relocation_receipt.json","included_official_source_root":"artifact/gate/checker_reuse/official-source",
 "included_official_source_files":21,"storage":"Exact executable stream-hashed inside retained raw ZIP; no separate binary allocation."})
dump("IMPORT_RESTORATION_CONTEXT.json",{
 "schema":"p196-r59-remaining27-import-context-v1","accepted_project_modules":3,"project_dependency_files":6,
 "dependencies":receipt["dependencies"],"actual_prerequisites":receipt["actual_prerequisites"],
 "shared_rupcomposition":receipt["shared_rupcomposition_reconciled"],"standard_library_reconciled_modules":337,
 "standard_library_closure":"intake/provenance/grouped_toolchain_closure.json",
 "donor19963":"intake/provenance/donor19963_actual.json","actual_grouped_binding":"intake/Grouped_ACCEPTED.json",
 "actual_grouped_independent_result":"intake/provenance/grouped_retry_actual_result.json",
 "actual_old_evidence_root":"artifact/gate/prerequisite",
 "reviewed_support_intake":{"repository":"taco-jpg/p196-algorithm","commit":HEAD,
 "path":"research/checkpoints/serotine59-native22-20040-20103/portable_local37_ci.tar.gz","bytes":1060138,
 "sha256":"6260bf8fb231143cebe62b71745b14f36405c1f6f3b500ce16513a84cb7a586b","files":74},
 "dependency_objects_included":False,"restoration_native_runs":0,
 "note":"Accepted import source/object pairs remain separately pinned prerequisites. Original donor artifact locators, receipts, canonical keys, trace bytes and337 standard-library identity records are retained. No old proof was repeated."})
dump("MATHEMATICAL_OBJECTS.json",{
 "schema":"p196-r59-remaining27-preserved-mathematics-v1","module":MOD,
 "source":{"path":"artifact/gate/lean_env/"+REL+".lean","bytes":560991,"sha256":SOURCE},
 "object":{"path":"artifact/gate/lean_env/"+REL+".olean","bytes":11185392,"sha256":OBJECT},
 "receipt":{"path":"artifact/gate/receipt.json","sha256":RECEIPT},"endpoint_count":81,
 "endpoint_sequence_sha256":receipt["endpoint_sequence_sha256"],"endpoints":receipt["endpoints"],
 "saved_action_ids":review["saved_action_ids"],"statement_types":"review/verified_statement_types.json",
 "audit_source":"artifact/gate/ImportedAudit.lean","audit_log":"artifact/gate/audit.log",
 "recorded_axiom_union":["propext","Quot.sound"],"axiom_free_endpoints":27,
 "original_native_stages":receipt["stages"],"new_acceptance_decisions":0,
 "original_bindings_remaining27_status_in_this_packet":"NOT_ESTABLISHED_PENDING_SEPARATE_GATE",
 "combined64_status_in_this_packet":"NOT_ESTABLISHED_PENDING_SEPARATE_GATE","P196_status_in_this_packet":"UNRESOLVED"})
dump("COORDINATION_SCOPE.json",{
 "schema":"p196-r59-remaining27-publication-scope-v1",
 "accepted_execution":{"run_id":51667405162,"job_id":159711135861,"artifact_id":17800929677,"head_sha":HEAD},
 "original_prerequisite_policy":"Only the exact prior acceptances bound by intake and actual receipt are used.",
 "owner_reported_unrelated_duplicate_workflows":{"credit":0,
 "original_local37_and_core37_replaced":False,"original_bindings37_replaced":False,
 "canceled_duplicate_originalbindings37_run_id":51667405005,
 "status":"Root reported cancellation visibly confirmed in UI; this packaging operation does not fetch or credit unrelated runs."},
 "new_native_executions":0,"new_acceptance_audits":0})
readme=f"""# Accepted Remaining27 proof preservation

This packet preserves the accepted result from GitHub run51667405162,
job159711135861, artifact17800929677, immutable commit{HEAD}.
The actual gate completed strict compilation, official replay of the identical
object, 和81 imported audits. Packaging performs byte-preservation checks only:
native calls0; new mathematical acceptance audits0.

## Exact mathematics

Module: {MOD}

The27 saved actions are20053..20062,20067..20070,20073..20079, 和20081..20086.
Each corresponding SavedStep namespace provides three accepted public theorems:

- localFormula_relabel: the complete ordered donor formula, relabeled by rename,
  equals the localFormula, including negated learned-clause units.
- saved_local_unsat: CNF.Unsat localFormula.
- saved_clause_entailment: EntailsClause savedHints savedLearned.

review/verified_statement_types.json retains all81 exact namespace-specific
formal signatures. The source supplies the complete literal lists 和 maps.

Source SHA256:{SOURCE};560991 bytes.
Object SHA256:{OBJECT};11185392 bytes.
Actual receipt SHA256:{RECEIPT}.
Independent actual-result review SHA256:{REVIEW}.
Compact actual-result record SHA256:{RESULT}.
The independent intake passed1111 preservation/evidence checks. The27 relabel
identity endpoints are axiom-free; the other54 use only propext 和 Quot.sound.

The original native stage durations were32.987960153 seconds for compilation,
6.586338380 seconds for official replay, 和0.472979848 seconds for the imported
audit. execution/actual_commands.json retains the literal original vectors 和
working directories. Compilation output consists only of the81 intended source
audit prints; it matches the imported-audit output exactly.

## Scope

This acceptance establishes the27 local formula consequences. Original global
bindings for these27 actions, combined64 results, a complete native22 refutation,
和 a P196 verdict are not established by this packet. Those remain separate
formal obligations. Old Local37/Core37/OriginalBindings37 workflow duplicates
receive zero mathematical credit here; original accepted prerequisites remain
bound to their original receipts.

## Complete preserved evidence

artifact/ contains58 of the59 original artifact members, byte-identical.
It includes the source/object, actual three-stage receipt 和 logs, imported
audit, exact accepted donor receipts, grouped canonical report/ledger/trace
evidence, checker-parent receipt, checker relocation/build evidence, 和21
official checker source files.

intake/ contains the exact25 executed intake files. execution/ retains the
original324692-byte intake archive, exact executed workflow, immutable GitHub
retrieval record, expected execution coordinates, 和 actual command vectors.
The intake archive SHA256 is{INTAKE}. Historical SOURCE_ONLY labels inside
frozen inputs remain unchanged; acceptance is recorded by the actual receipt.

review/ preserves the independent actual review/result, formal types, validator,
its preparation record, 和 reused source/controller review. transport/ retains
raw API responses, raw job log, metadata, all-member inventory, 和 storage
records. preservation/ retains the deterministic packaging program.

## External checker 和 accepted imports

Only original member {EXCLUDED} is excluded from this compact packet:
154840392 bytes, SHA256{CHECKER}. Its exact bytes were stream-hashed in the raw
ZIP. EXTERNAL_STANDARD_TOOL.json identifies the original artifact/member,
official commit/tree, original build receipt/log, relocation evidence, 和
the21 included upstream sources. The full raw ZIP remains at:
{SRC/RAW_NAME}
51606538 bytes; SHA256{RAW_PIN}.

The target imports exactly three accepted project modules: RupComposition,
SavedRupDirect19963, 和 SavedRupNewRepresentatives20024_20035.
IMPORT_RESTORATION_CONTEXT.json preserves all six source/object pins, immutable
donor artifact locators, exact actual prerequisite records, existing canonical
keys, 和337 reconciled standard-library source/object pairs. Accepted dependency
objects can be restored without rebuilding or replaying old proofs.

## Integrity

MANIFEST.json lists every payload file except itself with SHA256 和 byte size.
PACKET.json binds the complete archive, manifest, preservation checks, 和 Git
blob identifier. The archive uses sorted regular files, mode0644,uid/gid0,
empty owner/group names, tar time0, 和 gzip time0. Full-member readback 和
a second deterministic encoding verify only byte preservation.
Uploads 和 ref mutations performed by this program:0.
"""
write("README.md",readme.encode())
rows=[]
for path in sorted(PAYLOAD.rglob("*")):
 if not path.is_file():continue
 name=path.relative_to(PAYLOAD).as_posix()
 if name=="MANIFEST.json":continue
 need(not path.is_symlink() and name in origins,"Unexpected payload entry")
 rows.append({"path":name,"bytes":path.stat().st_size,"sha256":sha(path),"origin":origins[name],"regular_file":True})
manifest={
 "schema":"p196-r59-accepted-remaining27-preservation-manifest-v1",
 "status":"PRESERVES_EXISTING_ACCEPTED_RESULT_NO_NEW_NATIVE_OR_ACCEPTANCE_AUDIT",
 "original_run_id":51667405162,"original_job_id":159711135861,"original_artifact_id":17800929677,
 "original_archive_bytes":51606538,"original_archive_sha256":RAW_PIN,
 "original_artifact_file_count":59,"retained_original_artifact_files":58,
 "only_excluded_original_artifact_member":{"path":EXCLUDED,"bytes":154840392,"sha256":CHECKER},
 "original_raw_zip_included":False,"original_raw_zip_persistent_path":str(SRC/RAW_NAME),
 "executed_intake_file_count":25,"executed_intake_archive_sha256":INTAKE,
 "actual_review_sha256":REVIEW,"actual_result_sha256":RESULT,"source_controller_review_sha256":CONTROL_REVIEW,
 "new_native_calls":0,"new_acceptance_audits":0,"manifest_excludes_itself":True,"files":rows}
manifest_raw=encode(manifest);write("MANIFEST.json",manifest_raw)
(BASE/"MANIFEST.json").write_bytes(manifest_raw);(BASE/"README.md").write_bytes((PAYLOAD/"README.md").read_bytes())
files=sorted((p for p in PAYLOAD.rglob("*") if p.is_file()),key=lambda p:p.relative_to(PAYLOAD).as_posix())
def encode_archive(output):
 with gzip.GzipFile(filename="",mode="wb",fileobj=output,compresslevel=9,mtime=0) as gz:
  with tarfile.open(fileobj=gz,mode="w|",format=tarfile.PAX_FORMAT) as archive:
   for path in files:
    name=path.relative_to(PAYLOAD).as_posix()
    member=tarfile.TarInfo(name);member.size=path.stat().st_size;member.mode=0o644
    member.uid=member.gid=0;member.uname=member.gname="";member.mtime=0;member.type=tarfile.REGTYPE
    with path.open("rb") as stream:archive.addfile(member,stream)
temporary=BASE/(ARCHIVE_NAME+".building");target=BASE/ARCHIVE_NAME
with temporary.open("wb") as stream:encode_archive(stream);stream.flush();os.fsync(stream.fileno())
if target.exists():
 need(sha(target)==sha(temporary),"Existing publication package differs");temporary.unlink()
else:os.replace(temporary,target)
expected={r["path"]:(r["bytes"],r["sha256"]) for r in rows}
expected["MANIFEST.json"]=(len(manifest_raw),hashlib.sha256(manifest_raw).hexdigest())
with tarfile.open(target,"r:gz") as archive:
 members=archive.getmembers();need([m.name for m in members]==sorted(expected),"Exact sorted output member set")
 for member in members:
  need(member.isfile() and member.uid==member.gid==member.mtime==0 and member.mode==0o644 and member.uname==member.gname=="","Fixed regular archive metadata")
  with archive.extractfile(member) as stream:h=hashlib.file_digest(stream,"sha256").hexdigest()
  need((member.size,h)==expected[member.name],"Full archived member readback")
class DigestSink:
 def __init__(self):self.digest=hashlib.sha256();self.count=0
 def write(self,raw):self.digest.update(raw);self.count+=len(raw);return len(raw)
 def flush(self):pass
 def tell(self):return self.count
sink=DigestSink();encode_archive(sink)
need(sink.digest.hexdigest()==sha(target) and sink.count==target.stat().st_size,"Deterministic second encoding")
need(sha(SRC/RAW_NAME)==RAW_PIN,"Original raw ZIP remains unchanged")
gitblob=hashlib.sha1(b"blob "+str(target.stat().st_size).encode()+b"\0"+target.read_bytes()).hexdigest()
checks={"schema":"p196-r59-remaining27-packaging-checks-v1","status":"PASS_PRESERVATION_ONLY",
 "archive_sha256":sha(target),"archive_git_blob_sha1":gitblob,"all_original_nonchecker_members_retained":58,
 "executed_intake_members_retained":25,"full_member_readback":True,"second_encoding_byte_identical":True,
 "raw_zip_retained_unchanged":True,"new_native_calls":0,"new_acceptance_audits":0,"script_sha256":sha(Path(__file__)),"file_count":len(files)}
(BASE/"packaging_preservation_checks.json").write_bytes(encode(checks))
record={"schema":"p196-r59-accepted-remaining27-small-package-v1",
 "status":"READY_FOR_OWNER_UPLOAD_COMPLETE_READBACK_DETERMINISM_PASS",
 "filename":ARCHIVE_NAME,"archive_bytes":target.stat().st_size,"archive_sha256":sha(target),"archive_git_blob_sha1":gitblob,
 "manifest_sha256":hashlib.sha256(manifest_raw).hexdigest(),"preservation_checks_sha256":sha(BASE/"packaging_preservation_checks.json"),
 "payload_file_count":len(files),"payload_logical_bytes":sum(p.stat().st_size for p in files),
 "artifact_files_retained":58,"artifact_original_files":59,"executed_intake_files_retained":25,
 "original_endpoint_count":81,"new_math_source_object_pairs":1,"official_upstream_source_files":21,
 "external_checker_bytes":154840392,"external_checker_sha256":CHECKER,
 "original_raw_zip_included":False,"original_raw_zip_sha256":RAW_PIN,"original_raw_zip_path":str(SRC/RAW_NAME),
 "actual_review_sha256":REVIEW,"actual_result_sha256":RESULT,"actual_receipt_sha256":RECEIPT,"object_sha256":OBJECT,
 "object_bytes":11185392,"packaging_native_calls":0,"packaging_acceptance_audits":0,"uploads":0,"ref_mutations":0}
(BASE/"PACKET.json").write_bytes(encode(record))
print(json.dumps(record,indent=2))

