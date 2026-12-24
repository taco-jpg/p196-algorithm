#!/usr/bin/env python3
"""Independent audit of the standalone original-ID low-nine clause fragment.

This program never imports the provider, normalizer, solver, or a model builder.
It reads immutable inputs and writes one fresh audit report. It does not append
to a parent CNF, execute Lean, allocate SAT variables, or invoke a solver.
"""
import argparse
import gzip
import hashlib
import itertools
import json
import os
from pathlib import Path
import resource
import time

MAP_SHA256 = "7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e"
PROVIDER_SHA256 = "7d0b2715d71de79302cf90bcbc2d71b795c7da561eeab54a0042e7380164693e"
CLOCK_SHA256 = "af87bfa92107627ce5a864bd5da0cb73a8b88cdd0b4ff8f6e6972a8bca069470"
NORMALIZER_SHA256 = "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392"
ENCODING_SOURCE_SHA256 = "784cc4401f7afde3ca76dda6073bd98679c0e9d95106f0dbef550688590fcacc"
ENCODING_OBJECT_SHA256 = "c37405f4b464de11b1e3f1a0975a1a6cf59e65dd8b13360609802ef34a0dc3af"
ENCODING_REPORT_SHA256 = "023bc6f973b95e96098c62181204778f94cbf3a5bbcc6b7470f5d5e1a51f1bbc"
PHYSICAL_SOURCE_SHA256 = "e7acc9ce2c4876022c7cee2aa27e9f3b8f32e44d93102e516f4510279d80e15c"
PHYSICAL_OBJECT_SHA256 = "1e1f9d146c269dd6a6795d4f1fab7013ac8327adbaa9ddf2301d0f2360c126b9"
PHYSICAL_REPORT_SHA256 = "dfabf1bba170c78f9e48adf6450895f666544ff045578ea520c6a2fc334eb235"
NVAR = 218112
PERIOD = 228
WIDTH = 17
RAW_INSTANCES = 27360
RAW_LITERALS = 275310
MOVING_RESIDUES = frozenset((7,15,22,30,37,45,53,60,68,75))
MAX_FILE_BYTES = 64 * 1024**2
MAX_LINE_BYTES = 65536

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def digest(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "regular file required: " + str(path))
    n = 0
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(65536), b""):
            n += len(block)
            require(n <= MAX_FILE_BYTES, "file size limit: " + str(path))
            h.update(block)
    return {"sha256": h.hexdigest(), "bytes": n}

def strict_json(data):
    def object_pairs(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "duplicate JSON object key")
            result[key] = value
        return result
    def reject_constant(value):
        raise AssertionError("non-finite JSON number: " + value)
    return json.loads(data, object_pairs_hook=object_pairs, parse_constant=reject_constant)

def json_bytes(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()

def bounded_lines(stream, label):
    total = 0
    while True:
        line = stream.readline(MAX_LINE_BYTES + 1)
        if not line:
            return
        total += len(line)
        require(len(line) <= MAX_LINE_BYTES and total <= MAX_FILE_BYTES,
                "decompressed or line bound: " + label)
        require(line.endswith(b"\n"), "unterminated line: " + label)
        yield line

def bit(value, k):
    return (value >> k) & 1

# Each tuple is the assignment that makes one target-image clause FALSE.
# Thus these are independent semantic forbidden cases, not producer literals.
IMAGE_FALSE_ASSIGNMENTS = (
    ((2, 1),),
    ((0, 1), (3, 0)),
    ((0, 0), (3, 1)),
    ((1, 1), (4, 0)),
    ((1, 0), (4, 1)),
    ((0, 1), (1, 1)),
)

def semantic_checks():
    allowed = [v for v in range(32)
               if all(not all(bit(v, k) == a for k, a in condition)
                      for condition in IMAGE_FALSE_ASSIGNMENTS)]
    require(allowed == [0, 9, 18], "independent image truth table")
    require([v for v in range(32) if all(bit(v,k) == bit(9,k) for k in range(5))] == [9],
            "independent nine guard")
    for x in range(32):
        for y in range(32):
            clauses = [not (bit(x,k)==a and bit(y,k)==1-a)
                       for k in range(5) for a in (0,1)]
            require(all(clauses) == (x == y), "independent equality truth table")
    return {"image_values_checked":32, "pair_value_pairs_checked":1024,
            "image_allowed_values":allowed}

def clause_from_false_assignment(rows, conditions):
    """Complement a joint assignment, resolving signed IDs and constants."""
    assignment = {}
    for t, j, k, value in conditions:
        require(type(value) is int and value in (0,1), "Boolean condition")
        literal = rows[t][j][k]
        if abs(literal) == 1:
            if int(literal > 0) != value:
                return None
            continue
        variable = abs(literal)
        variable_value = value if literal > 0 else 1-value
        if variable in assignment and assignment[variable] != variable_value:
            return None
        assignment[variable] = variable_value
    return tuple(sorted(-v if value else v for v,value in assignment.items()))

def expected_instances(rows):
    for t in range(1, PERIOD, 2):
        target = (t + 1) % PERIOD
        moving = t % 76 in MOVING_RESIDUES
        tcol = 0 if moving else 1
        for j in range(15):
            first = j + tcol
            second = first + 1
            guard1 = [(t,j+1,k,bit(9,k)) for k in range(5)]
            guard2 = [(t,j+2,k,bit(9,k)) for k in range(5)]
            base = {
                "phase":t, "target_phase":target, "j":j,
                "required_high":False, "moving":moving,
                "target_column":first, "width_hypothesis":j+3,
            }
            for k, target_false in enumerate(IMAGE_FALSE_ASSIGNMENTS):
                conditions = guard1 + [(target,first,b,v) for b,v in target_false]
                yield complete_record(rows, dict(base, family="low_nine_image", k=k), conditions)
            for k in range(5):
                for direction in (False, True):
                    # direction=False forbids first=0, second=1;
                    # direction=True forbids first=1, second=0.
                    a = int(direction)
                    conditions = guard1 + guard2 + [
                        (target,first,k,a), (target,second,k,1-a)]
                    yield complete_record(rows, dict(base, family="low_nine_pair",
                        k=k, direction=direction, second_target_column=second), conditions)

def complete_record(rows, record, conditions):
    positions = [[t,j,k,1 if value==0 else -1] for t,j,k,value in conditions]
    raw = [sign * rows[t][j][k] for t,j,k,sign in positions]
    canonical = clause_from_false_assignment(rows, conditions)
    record.update(positions=positions, raw_literals=raw,
                  normalized_clause=None if canonical is None else list(canonical))
    return record

def clause_line(clause):
    return (" ".join(str(x) for x in clause) + (" " if clause else "") + "0\n").encode("ascii")

def validate_map(text):
    require(hashlib.sha256(text).hexdigest() == MAP_SHA256, "original map hash")
    mapped = strict_json(text)
    require(type(mapped) is dict and "rows" in mapped, "map structure")
    rows = mapped["rows"]
    require(type(rows) is list and len(rows)==229, "all 229 retained map rows")
    for row in rows:
        require(type(row) is list and len(row)==WIDTH, "map width")
        for cell in row:
            require(type(cell) is list and len(cell)==5, "LSB-first coefficient")
            require(all(type(lit) is int and 1<=abs(lit)<=NVAR for lit in cell),
                    "signed original IDs")
    return rows

def audit_fragment(output_root, rows):
    paths = {name: output_root/name for name in
             ("raw_instances.jsonl.gz","clauses.cnf","fragment.cnf.gz","result.json")}
    before = {name:digest(path) for name,path in paths.items()}
    seen = {}
    unique = []
    raw_literals = tautologies = duplicates = count = 0
    families = {"low_nine_image":0,"low_nine_pair":0}
    phases = {}
    raw_stream_hash = hashlib.sha256()
    raw_stream_bytes = 0
    with gzip.open(paths["raw_instances.jsonl.gz"], "rb") as stream:
        actual_lines = bounded_lines(stream, "raw instances")
        for index, (expected, line) in enumerate(itertools.zip_longest(
                expected_instances(rows), actual_lines)):
            require(expected is not None and line is not None, "exact raw record count")
            raw_stream_hash.update(line)
            raw_stream_bytes += len(line)
            actual = strict_json(line)
            canonical = expected["normalized_clause"]
            if canonical is None:
                ordinal = None
                tautologies += 1
            else:
                key = tuple(canonical)
                if key in seen:
                    ordinal = seen[key]
                    duplicates += 1
                else:
                    ordinal = len(unique)
                    seen[key] = ordinal
                    unique.append(key)
            expected["instance_index"] = index
            expected["unique_clause_index"] = ordinal
            # Canonical JSON comparison distinguishes Boolean values from 0/1.
            require(json_bytes(actual) == json_bytes(expected), "record mismatch at " + str(index))
            count += 1
            raw_literals += len(expected["raw_literals"])
            families[expected["family"]] += 1
            phase = expected["phase"]
            phases[str(phase)] = phases.get(str(phase),0)+1
    require(count == RAW_INSTANCES and raw_literals == RAW_LITERALS, "raw totals")
    require(families == {"low_nine_image":10260,"low_nine_pair":17100}, "family totals")
    require(len(phases)==114 and all(n==240 for n in phases.values()), "phase totals")
    require(sum(t%76 in MOVING_RESIDUES for t in range(1,PERIOD,2))==18,
            "18 moving / 96 stationary low phases")
    require(count == tautologies + duplicates + len(unique), "normalization partition")
    require(all(all(type(x) is int and 2<=abs(x)<=NVAR for x in c) for c in unique),
            "no native constant literals or new variables")
    header = ("p cnf "+str(NVAR)+" "+str(len(unique))+"\n").encode("ascii")
    body_hash = hashlib.sha256()
    body_bytes = 0
    with paths["clauses.cnf"].open("rb") as plain, gzip.open(paths["fragment.cnf.gz"],"rb") as compressed:
        require(compressed.readline(MAX_LINE_BYTES+1)==header, "standalone DIMACS header")
        plain_lines = bounded_lines(plain, "plain clauses")
        compressed_lines = bounded_lines(compressed, "gzip clauses")
        for clause, a, b in itertools.zip_longest(unique, plain_lines, compressed_lines):
            require(clause is not None and a is not None and b is not None, "exact unique clause count")
            encoded = clause_line(clause)
            require(a==encoded and b==encoded, "unique clause order/content")
            body_hash.update(encoded)
            body_bytes += len(encoded)
    after = {name:digest(path) for name,path in paths.items()}
    require(before == after, "output changed during audit")
    return {
        "raw_instances":count, "raw_literals":raw_literals,
        "tautologies":tautologies, "duplicate_instances":duplicates,
        "unique_clauses":len(unique), "unique_literals":sum(map(len,unique)),
        "family_counts":families, "phase_counts":phases,
        "low_phases":114, "moving_low_phases":18, "stationary_low_phases":96,
        "closing_source_phase":227, "closing_target_phase":0,
        "auxiliary_row_228_read":False,
        "raw_uncompressed_sha256":raw_stream_hash.hexdigest(),
        "raw_uncompressed_bytes":raw_stream_bytes,
        "clause_body_sha256":body_hash.hexdigest(), "clause_body_bytes":body_bytes,
        "files":before,
    }


EMITTER_SHA256 = "62b6e4de12aa07e42c277ec7988036e8e9630b5bb25591c7132746f800190e5e"
INTAKE_HELPER_SHA256 = "16de7f6ced0533fa713c4dddc450ee17eb1ee300719927a7d343b9f3a859370a"
INPUT_PINS = {
    "variables.json":(MAP_SHA256,238125),
    "emit_zero_triple_clauses.py":(NORMALIZER_SHA256,4457),
    "emit_aligned_parity_clauses.py":(CLOCK_SHA256,4519),
    "emit_low_nine_clauses.py":(PROVIDER_SHA256,4540),
    "emit_standalone_low9.py":(EMITTER_SHA256,14077),
    "verify_low9_artifact.py":(INTAKE_HELPER_SHA256,23163),
    "physical_report.json":(PHYSICAL_REPORT_SHA256,4665),
    "encoding_report.json":(ENCODING_REPORT_SHA256,4955),
}
PROOFS = {
    "physical":("P196.UniformCapGluing.RightLowNineCells",PHYSICAL_SOURCE_SHA256,
                PHYSICAL_OBJECT_SHA256,PHYSICAL_REPORT_SHA256,
                "51612924835","1f79ec8347b34e036089d829122db4ec768da1d9",2),
    "encoding":("P196.UniformCapGluing.RightLowNineEncoding",ENCODING_SOURCE_SHA256,
                ENCODING_OBJECT_SHA256,ENCODING_REPORT_SHA256,
                "51614368670","236195b41f1b2351d35ef598453ebdaae42176bc",5),
}

def read_json(path):
    digest(path)
    return strict_json(Path(path).read_bytes())

def match_record(record, actual, label):
    require(type(record) is dict and record.get("sha256")==actual["sha256"] and
            type(record.get("bytes")) is int and record["bytes"]==actual["bytes"],
            "hash/size record: "+label)

def inventory(root):
    names = {"raw_instances.jsonl.gz","clauses.cnf","fragment.cnf.gz",
             "source_manifest.json","result.json","inputs/PROOF_INTAKE.json"}
    names.update("inputs/"+name for name in INPUT_PINS)
    data=read_json(root/"FILES.json")
    require(data["schema"]=="p196.low9.standalone.file_manifest.v1" and
            set(data["files"])==names,"complete frozen inventory")
    actual={str(p.relative_to(root)) for p in root.rglob("*") if p.is_file()}
    require(actual==names|{"FILES.json"},"unexpected or missing output file")
    hashes={}
    for name in sorted(names):
        p=root/name
        require(p.resolve(strict=True).is_relative_to(root),"contained inventory path")
        hashes[name]=digest(p)
        match_record(data["files"][name],hashes[name],name)
    hashes["FILES.json"]=digest(root/"FILES.json")
    return hashes

def packet_bindings(root, hashes):
    for name,(sha,size) in INPUT_PINS.items():
        require(hashes["inputs/"+name]=={"sha256":sha,"bytes":size},
                "exact copied source/input: "+name)
    intake=read_json(root/"inputs"/"PROOF_INTAKE.json")
    require(intake.get("schema")=="p196.low9_clause_packet.proof_intake.v1" and
            intake.get("status")=="passed","actual intake accepted")
    require(intake["helper_sha256"]==intake["intake_helper_sha256"]==INTAKE_HELPER_SHA256,
            "pinned intake implementation")
    require(intake["artifact"]=={
        "id":17779459166,"bytes":17631321,
        "sha256":"b9f6ff5118f026bcf56976dfcafb93f5d119ec92d4e206dc2d0d743bf52f42a2",
        "source_commit":"236195b41f1b2351d35ef598453ebdaae42176bc",
        "run_id":"51614368670"},"exact accepted artifact")
    require((intake["module_count"],intake["dependency_count"],intake["baseline_count"],
             intake["physical_dependency_records_unchanged"])==(105,104,94,99),
            "complete accepted closure counts")
    closure={row["module"]:row for row in intake["closure"]}
    require(len(closure)==len(intake["closure"])==105,"unique complete closure")
    require(intake["source_imports_and_rules_checked"] is True,"actual source rules")
    for key in ("compiler_invocations","checker_invocations","solver_invocations","clauses_emitted"):
        require(type(intake[key]) is int and intake[key]==0,"no extra native work")
    for key in ("query_started","model_generated","P196_decided"):
        require(intake[key] is False,"no query/model/resolution")
    require(type(intake["selected_zip_bytes"]) is int and
            0<intake["selected_zip_bytes"]<=intake["selected_zip_limit_bytes"]==48*1024**2,
            "bounded actual selected-read inventory")
    manifest=read_json(root/"source_manifest.json")
    require(manifest["schema"]=="p196.low9.standalone.source_manifest.v1","source manifest")
    match_record(manifest["emitter"],hashes["inputs/emit_standalone_low9.py"],"emitter")
    match_record(manifest["artifact_intake_helper"],hashes["inputs/verify_low9_artifact.py"],"helper")
    match_record(manifest["artifact_intake_receipt"],hashes["inputs/PROOF_INTAKE.json"],"intake")
    require(manifest["upstream_required_accepted_source_object_pairs"]==105 and
            manifest["upstream_artifact_id"]==intake["artifact"]["id"] and
            manifest["upstream_artifact_sha256"]==intake["artifact"]["sha256"],"upstream artifact")
    original_names={
        "inputs/variables.json":"variables.json",
        "providers/emit_zero_triple_clauses.py":"emit_zero_triple_clauses.py",
        "providers/emit_aligned_parity_clauses.py":"emit_aligned_parity_clauses.py",
        "providers/emit_low_nine_clauses.py":"emit_low_nine_clauses.py"}
    require(set(manifest["inputs"])==set(original_names),"provider input inventory")
    for original,local in original_names.items():
        match_record(manifest["inputs"][original],hashes["inputs/"+local],original)
    require(set(manifest["proof_reports"])==set(manifest["proof_pairs"])==set(PROOFS),
            "both actual proof records")
    accepted={}
    for name,(module,source,obj,report_sha,run,commit,endpoint_count) in PROOFS.items():
        report=read_json(root/"inputs"/(name+"_report.json"))
        require(report["status"]=="passed" and report["errors"]==[] and
                report["source_commit"]==commit and report["run_id"]==run,"actual native provenance")
        target=report["targets"][module]
        require(target["passed"] is True and target["source_unchanged"] is True and
                target["source_sha256"]==source,"actual accepted source")
        for key in ("olean_sha256","compiled_olean_sha256","post_replay_olean_sha256"):
            require(target[key]==obj,"same compiled/replayed object")
        require([row["step"] for row in target["steps"]]==["compile","kernel_replay"],"native order")
        for row in target["steps"]:
            require(type(row["exit"]) is int and row["exit"]==0 and
                    type(row["native_returncode"]) is int and row["native_returncode"]==0,
                    "native zero exits")
        require(len(target["axioms"])==endpoint_count and
                all(set(x)<={"propext","Quot.sound"} for x in target["axioms"].values()),
                "complete standard axiom inventory")
        expected_pair={"module":module,"source":source,"object":obj,"report":report_sha,
                       "run":run,"commit":commit}
        pair=manifest["proof_pairs"][name]
        require({k:pair.get(k) for k in expected_pair}==expected_pair and
                set(pair["endpoints"])==set(target["axioms"]),"manifest proof pins")
        match_record(manifest["proof_reports"][name],hashes["inputs/"+name+"_report.json"],name)
        chosen=intake["accepted_"+name]
        require(chosen["source_sha256"]==source and chosen["object_sha256"]==obj and
                chosen["report_sha256"]==report_sha and
                chosen["compile_native_returncode"]==chosen["replay_native_returncode"]==0 and
                chosen["axioms"]==target["axioms"],"accepted intake target")
        require(closure[module]["source_sha256"]==source and closure[module]["object_sha256"]==obj,
                "target in actual 105-pair closure")
        accepted[name]={"module":module,"source_sha256":source,"object_sha256":obj,
                        "report_sha256":report_sha,"run_id":run,"source_commit":commit,
                        "axioms":target["axioms"]}
    for key in ("native_solver_calls","Lean_compiler_calls","Lean_checker_calls"):
        require(type(manifest[key]) is int and manifest[key]==0,"no emitter proof/query")
    return accepted

def result_binding(root, summary, hashes):
    result=read_json(root/"result.json")
    wanted={
        "schema":"p196.low9.standalone.fragment.result.v1",
        "status":"EMITTED_INDEPENDENT_ACTUAL_OUTPUT_AUDIT_REQUIRED",
        "scope":"standalone original-ID necessary clauses; not a complete model",
        "source_manifest_sha256":hashes["source_manifest.json"]["sha256"],
        "emitter_sha256":EMITTER_SHA256,"map_sha256":MAP_SHA256,
        "provider_sha256":PROVIDER_SHA256,"clock_sha256":CLOCK_SHA256,
        "normalizer_sha256":NORMALIZER_SHA256,"variables":NVAR,"fresh_variables":0,
        "raw_instances":RAW_INSTANCES,"raw_literals":RAW_LITERALS,
        "unique_clauses":summary["unique_clauses"],"unique_literals":summary["unique_literals"],
        "normalization":"1=true,-1=false; remove tautologies, signed sort/dedup",
        "deduplication":"exact normalized equality inside fragment, first occurrence order",
        "parent_CNF_loaded":False,"parent_deduplication_performed":False,
        "original_closing_row228_used":False,"old_residual_or_journal_imported":False,
        "native_solver_calls":0,"Lean_compiler_calls":0,"Lean_checker_calls":0,"P196_decided":False}
    require(json_bytes({k:result.get(k) for k in wanted})==json_bytes(wanted),"exact result contract")
    counts={"tautologies":summary["tautologies"],
            "normalized_instances":RAW_INSTANCES-summary["tautologies"],
            "duplicate_instances":summary["duplicate_instances"],
            "low_nine_image":10260,"low_nine_pair":17100,
            "moving":4320,"stationary":23040,"closing":240,"nonclosing":27120}
    require(json_bytes(result["counts"])==json_bytes(counts),"independent result totals")
    require(json_bytes(result["phase_counts"])==json_bytes(summary["phase_counts"]),"phase totals")
    names={"raw_instances.jsonl.gz","clauses.cnf","fragment.cnf.gz","source_manifest.json"}
    require(set(result["artifacts"])==names,"result artifact inventory")
    for name in names:
        match_record(result["artifacts"][name],hashes[name],name)
    limits=result["actual_limits"]
    for key,maximum in (("AS",512*1024**2),("FSIZE",32*1024**2),("CPU",120)):
        values=limits[key]
        require(type(values) is list and len(values)==2 and values[0]==values[1] and
                all(type(v) is int and 0<v<=maximum for v in values),"emitter limit "+key)
    require(limits["required_external_wall_seconds"]==180 and
            type(limits["affinity"]) is list and len(limits["affinity"])==1 and
            type(limits["affinity"][0]) is int and limits["affinity"][0]>=0,
            "one-CPU and external watchdog contract")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--output-root",type=Path,required=True)
    parser.add_argument("--report",type=Path,required=True)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU,(120,120))
    cpus=sorted(os.sched_getaffinity(0));require(bool(cpus),"available CPU")
    os.sched_setaffinity(0,{cpus[0]})
    started=time.monotonic()
    root=args.output_root.resolve(strict=True);require(root.is_dir(),"packet directory")
    destination=args.report.parent.resolve(strict=True)/args.report.name
    require(not destination.exists() and not destination.is_symlink() and
            not destination.is_relative_to(root),"fresh report outside immutable packet")
    before=inventory(root)
    proofs=packet_bindings(root,before)
    truth_tables=semantic_checks()
    rows=validate_map((root/"inputs"/"variables.json").read_bytes())
    summary=audit_fragment(root,rows)
    result_binding(root,summary,before)
    after=inventory(root)
    require(before==after,"all retained packet bytes unchanged")
    report={
        "schema":"p196.low9.standalone.independent_output_audit.v1","status":"PASS",
        "scope":"independent actual original-ID standalone clause correspondence",
        "auditor":digest(Path(__file__).resolve(strict=True)),
        "actual_native_proofs":proofs,"artifact_intake_helper_sha256":INTAKE_HELPER_SHA256,
        "independent_semantic_truth_tables":truth_tables,"actual_clause_audit":summary,
        "all_retained_files":after,
        "geometry":"source j+1,j+2; moving targets j,j+1; stationary targets j+1,j+2",
        "j_values":list(range(15)),"width":17,"original_closing_edge_checked":True,
        "auxiliary_row_228_used":False,
        "provider_imports":0,"normalizer_imports":0,"parent_CNF_reads":0,
        "native_solver_calls":0,"Lean_compiler_calls":0,"Lean_checker_calls":0,
        "artifact_ZIP_traversals_by_this_auditor":0,
        "parent_model_preservation_claimed":False,"SAT_or_UNSAT_claimed":False,
        "cap_witness_claimed":False,"P196_decided":False,
        "elapsed_seconds":time.monotonic()-started,
        "self_cpu_seconds":resource.getrusage(resource.RUSAGE_SELF).ru_utime+
                           resource.getrusage(resource.RUSAGE_SELF).ru_stime,
        "peak_self_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    with destination.open("x",encoding="utf-8",newline="\n") as stream:
        json.dump(report,stream,sort_keys=True,indent=2);stream.write("\n")
    print(json.dumps({"status":"PASS","report_sha256":digest(destination)["sha256"],
                      "raw_instances":summary["raw_instances"],
                      "unique_clauses":summary["unique_clauses"],
                      "native_solver_calls":0},sort_keys=True),flush=True)

if __name__=="__main__":
    main()
