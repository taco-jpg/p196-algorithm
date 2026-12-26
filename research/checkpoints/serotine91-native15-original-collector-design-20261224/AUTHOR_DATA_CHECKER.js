function verifyNative15Collector(files, configBase, hash) {
  const checks = [];
  const ck = (label, ok, detail) => {
    const row = {check: label, passed: !!ok};
    if (detail !== undefined) row.detail = detail;
    checks.push(row);
    if (!ok) throw Error(label);
  };
  const pin = s => { const b = hash.utf8(s); return {bytes: b.length, sha256: hash.sha256(b), git_blob_sha1: hash.gitBlob(b)}; };
  const parse = p => JSON.parse(files[p]);
  const src = files["collect_original.py"], wf = files["WORKFLOW.yml"];
  const base = files["baseline/r64/collect_original.py"];
  const span = (s, a, b) => {
    const i = s.indexOf(a), j = s.indexOf(b, i + 1);
    ck("unique span start: " + a, i >= 0 && s.indexOf(a, i + 1) < 0);
    ck("following span boundary: " + b, j > i);
    return s.slice(i, j);
  };
  const known = {
    "baseline/r64/collect_original.py": [64102,"27200bf1a8528cc9dba673a49d829db9f24c41c2c979cb7e1cf56a5cda29d73b","55a70b3b4bb0082336f5bcdf173a2006afbf4830"],
    "baseline/r64/WORKFLOW.yml": [5881,"14ee88e964ba14f12aa9de76e216ea2d3aaaefb2afe173438243095eb7568640","7be7140171afe4116b1619f7283f68971b0cf788"],
    "baseline/r64/GENUINE_ROOT_REVIEW.json": [17198,"7277060f0a34ee5bd5c43c69099baca12108d29e159d3ce82532ebf38da3d50e","13fbcc96144444ac55ee9b821a56efaecdebc06d"],
    "authority/ROOT_TERMINAL_PROVIDER_METADATA.json": [20483,"d4280569fb7de711619279a4c7e374c4d6a8495bb3855712b512614945aebbee","c7c1235feea779d112ea58842fb213c9e972fbdb"],
    "authority/EXPECTED_PREPARED_CONTROL.json": [310754,"642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627","93723032fe34ec90fca8a4c7cb4e0bcdbbb00421"],
    "authority/ORIGINAL_WORKFLOW.yml": [5104,"8e614c52e79986a8eee7efd1317916c25ef43cf9385965facd9030d1ad1e114c","03eb9021e4be959b2fde708c83afca7d3ae27cad"],
    "authority/NATIVE15_INDEPENDENT_CONTROLLER_REVIEW.json": [509228,"8d2a1c0bcd20095fa8ad3d0348a8714961e1dbe9af658402b6f51a7ad9744b02","9167710c66f87211aabfb7da8c1e3a879c8076ff"]
  };
  for (const [name, expected] of Object.entries(known)) {
    const actual = pin(files[name]);
    ck("genuine exact supplier: " + name,
       actual.bytes === expected[0] && actual.sha256 === expected[1] && actual.git_blob_sha1 === expected[2], actual);
  }
  const rootReview = parse("baseline/r64/GENUINE_ROOT_REVIEW.json");
  ck("R64 source is bound by its actual independent review",
     rootReview.source.sha256 === known["baseline/r64/collect_original.py"][1]
     && rootReview.data_only_intake_approved === true && rootReview.native_proof_execution_approved === false);
  const oldMetadata = '            allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN),\n                "/actions/jobs/" + str(ORIGINAL_JOB),\n                "/actions/artifacts/" + str(ORIGINAL_ARTIFACT)}\n';
  const newMetadata = '            allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN),\n                "/actions/runs/" + str(ORIGINAL_RUN) + "/attempts/1/jobs?per_page=100",\n                "/actions/runs/" + str(ORIGINAL_RUN) + "/artifacts?per_page=100"}\n';
  const currentUtility = span(src, "def check(", "def preflight(");
  const oldUtility = span(base, "def check(", "def preflight(");
  ck("exact protected utility/GitHub inverse",
     currentUtility.split(newMetadata).length === 2 && currentUtility.replace(newMetadata,oldMetadata) === oldUtility);
  ck("single-attempt transfer method is byte-identical",
     currentUtility.slice(currentUtility.indexOf("    def download_original_once("))
       === oldUtility.slice(oldUtility.indexOf("    def download_original_once(")));
  const oldArchive = span(base,"def archive_inventory(","def runtime_guard(");
  const newArchive = span(src,"def archive_inventory(","class RegularArchiveView:");
  ck("literal safe inventory and full CRC reader preserved", oldArchive === newArchive);
  const oldPublisher = span(base,"class DetachedPublisher:","def publish_custody(");
  const newPublisher = span(src,"class DetachedPublisher:","def phase_configuration(");
  ck("literal detached publisher except documentary commit message",
     newPublisher.replace("DATA only: preserve Native15 original 51948832002 attempt 1 without theorem admission",
       "DATA only: preserve exact successful Twenty/Nineteen original 51935118968 attempt 1") === oldPublisher);
  let inverseWorkflow = wf;
  const buildInputs = parse("BUILD_INPUTS.json");
  for (const row of buildInputs.workflow_deltas.slice().reverse()) {
    ck("workflow inverse exact offset count " + row.before,
       row.after_offsets.length === row.count && row.before_offsets.length === row.count);
    for (const offset of row.after_offsets.slice().reverse()) {
      ck("workflow inverse exact changed span " + row.before + "@" + offset,
         inverseWorkflow.slice(offset, offset + row.after.length) === row.after);
      inverseWorkflow = inverseWorkflow.slice(0, offset) + row.before + inverseWorkflow.slice(offset + row.after.length);
    }
  }
  ck("complete workflow inverse is accepted R64 workflow", inverseWorkflow === files["baseline/r64/WORKFLOW.yml"]);
  const build = new Function(files["BUILD_COLLECTOR.js"] + ";return buildNative15Collector;")();
  const rebuilt = build(buildInputs,{source:base,workflow:files["baseline/r64/WORKFLOW.yml"]});
  ck("source construction reproduces every byte", rebuilt.source === src);
  ck("workflow construction reproduces every byte", rebuilt.workflow === wf);
  ck("inactive source has no native-process launch imports",
     !/^import (?:subprocess|resource|signal|importlib|requests)\b/m.test(src) && !/^from (?:subprocess|importlib)\b/m.test(src));
  ck("no archived-code evaluation or ZIP extraction",
     !/\b(?:eval|exec|compile|__import__)\s*\(/.test(src) && !/\.(?:extract|extractall|system|popen|spawnv|execv)\s*\(/.test(src));
  ck("no ref API or provider log endpoint",
     !src.includes('"/git/refs') && !src.includes('"/actions/jobs/"') && !src.includes('"/logs"'));
  ck("Git API methods remain GET/POST and exact detached object routes",
     src.includes('method in ("GET", "POST")')
     && src.includes('path in ("/git/blobs", "/git/trees", "/git/commits")'));
  ck("one provider-original call site in main", (src.match(/client\.download_original_once\(cfg, out\)/g)||[]).length === 1);
  const main = src.slice(src.lastIndexOf("\ndef main():"));
  ck("remote reservation precedes one original request",
     main.indexOf("reservation = publish_reservation(") < main.indexOf("client.download_original_once("));
  ck("complete raw publication precedes archive interpretation",
     main.indexOf("raw_publication = publish_raw_archive(") < main.indexOf("inspect_archive("));
  ck("raw publication never opens or semantically reads the archive",
     !span(src,"def publish_raw_archive(","def publish_interpretation(").includes("zipfile.")
     && !span(src,"def publish_raw_archive(","def publish_interpretation(").includes("inspect_archive"));
  ck("full raw custody failure is not retried",
     main.includes("not raw_publication_attempted and NETWORK[")
     && main.includes("raw_publication_attempted = True"));
  ck("all original members receive inherited bounded CRC reading",
     src.includes('for name, info in infos.items():\n            body = bounded_member(archive, info, cfg["bounds"]["member_bytes"])'));
  ck("ordinary directory entries get independent empty CRC checks",
     src.includes('raw = bounded_member(archive, info, 0)'));
  ck("no mandatory inner ZIP or archive code execution",
     !src.includes("ORIGINAL_INNER.zip") && src.includes("DIRECT_UPLOAD_PATHS_NO_NESTED_ZIP_REQUIRED_OR_EXECUTED"));
  ck("absence and skipped statuses remain distinct",
     src.includes("ABSENT_FROM_ORIGINAL_ARCHIVE") && src.includes("SKIPPED_LITERAL_FILE_LIMIT")
     && src.includes("UNINSPECTED") && src.includes("NO_RECORDS_AFTER_ORIGINAL_REPORTED_FAILURE"));
  ck("malformed JSON retained as bytes without code execution",
     src.includes('record["json_status"] = "MALFORMED_OR_DUPLICATE_KEY_JSON"'));
  ck("report does not admit original modules",
     src.includes('"reported_prefix_is_not_collector_acceptance": True')
     && src.includes('"native_acceptance": None') && src.includes('"new_acceptance": 0'));
  ck("local original acquisition latch remains exclusive and fsynced",
     src.includes('with latch.open("xb")') && src.includes("os.fsync(stream.fileno())"));
  ck("safe signed redirects remove bearer credentials",
     src.includes('if hop:') && src.includes('headers = {"User-Agent": "p196-twenty-nineteen-data-custody", "Accept-Encoding": "identity"}'));
  ck("first-attempt review bootstrap remains before acquisition step",
     wf.indexOf("Authenticate the genuine inactive DATA review") < wf.indexOf("Acquire only the new original artifact once")
     && wf.includes('github.run_attempt == 1') && wf.includes('parents[1:] == [review["candidate"]["commit"]]'));
  ck("hosted Python AST guard is mandatory before collector execution",
     wf.includes('syntax=ast.parse((packet/"collect_original.py").read_text()')
     && wf.indexOf("syntax=ast.parse") < wf.indexOf('python3 -I -B "$P196_DATA_PACKET/collect_original.py"'));
  ck("active workflow matches dedicated branch and packet",
     wf.includes("branches: ["+configBase.proposed_branch+"]")
     && wf.includes("P196_DATA_PACKET: "+configBase.packet_root));
  ck("only inactive config supplied by author", configBase.enabled === false);
  ck("original counters preserve LOG1 zero bytes and ZIP0",
     configBase.root_counters.new_artifact_requests_before_collector === 0
     && configBase.root_counters.new_joblog_requests_before_collector === 1
     && configBase.root_counters.usable_joblog_bytes === 0);
  ck("exact archive root identity", configBase.original.outer.bytes === 78974707
     && configBase.original.outer.sha256 === "3c71f2e219d66499fd442b32a267890d56d19890dfc71cc7419c0a0c50ff75fa");
  ck("one transfer only with no provider-log or proof action",
     JSON.stringify(configBase.acquisition) === JSON.stringify({artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false}));
  const envelope = parse("authority/ROOT_TERMINAL_PROVIDER_METADATA.json");
  for (const [kind,row] of Object.entries(envelope.metadata_bodies)) {
    const actual = pin(row.content);
    ck("root metadata exact body " + kind,
       actual.bytes === row.pins.bytes && actual.sha256 === row.pins.sha256 && actual.git_blob_sha1 === row.pins.git_blob_sha1);
  }
  const originalRun = JSON.parse(envelope.metadata_bodies.run.content);
  const originalJob = JSON.parse(envelope.metadata_bodies.jobs.content).jobs[0];
  const artifact = JSON.parse(envelope.metadata_bodies.artifacts.content).artifacts[0];
  ck("original run identity and terminal failure", originalRun.id === configBase.original.run_id
     && originalRun.head_sha === configBase.original.head && originalRun.run_attempt === 1
     && originalRun.conclusion === "failure" && originalRun.workflow_id === configBase.original.workflow_id);
  ck("original job and artifact identity", originalJob.id === configBase.original.job_id
     && originalJob.conclusion === "failure" && artifact.id === configBase.original.artifact_id
     && artifact.size_in_bytes === configBase.original.outer.bytes && artifact.digest === "sha256:"+configBase.original.outer.sha256);
  ck("zero usable original log is not replaced by an invented diagnostic",
     envelope.original_log_usable_bytes === 0 && envelope.original_archive_downloads === 0
     && envelope.interpretation.failing_module === "UNKNOWN_UNTIL_ORIGINAL_ARCHIVE_RECOVERED");
  ck("all ten saved original steps preserved",
     originalJob.steps.length === 10
     && JSON.stringify(originalJob.steps.map(x=>x.number)) === JSON.stringify([1,2,3,4,5,6,7,8,16,17])
     && originalJob.steps.every(x=>x.conclusion === (x.number===5?"failure":"success")));
  const allow = parse("CONSOLE_ALLOWLIST.json");
  const text = files["authority/export_console_evidence.py"];
  const literal = /^ALLOWLIST = \(\n([\s\S]*?)^\)\n/m.exec(text);
  ck("original literal allowlist present", !!literal);
  const lines = literal[1].trimEnd().split("\n");
  const derived = lines.map(line=>{
    const m=/^    \("([^"]+)", ([0-9]+)\),$/.exec(line);
    ck("literal exporter tuple syntax", !!m);
    return [m[1],Number(m[2])];
  });
  ck("all242 literal paths/limits are exact", allow.length === 242
     && new Set(allow.map(r=>r[0])).size === 242 && JSON.stringify(derived) === JSON.stringify(allow));
  for (const [name,limit] of allow) {
    ck("safe literal path and bounded cap: "+name, !name.startsWith("/") && !name.split("/").some(p=>["",".",".."].includes(p))
       && !/[\\:\u0000-\u001f\u007f]/.test(name) && Number.isInteger(limit) && limit > 0 && limit <= configBase.bounds.member_bytes);
  }
  const target = parse("TARGET_BINDINGS.json"), control = parse("authority/EXPECTED_PREPARED_CONTROL.json");
  ck("complete expected scope", target.modules.length === 15 && target.modules.reduce((a,r)=>a+r.endpoints.length,0) === 19
     && Object.keys(target.old_modules).length === 43 && target.old_materials.length === 91);
  ck("expected control exact byte pin", JSON.stringify(pin(files["authority/EXPECTED_PREPARED_CONTROL.json"])) === JSON.stringify(target.prepared_control));
  ck("target dependencies match complete prepared control",
     JSON.stringify(target.old_modules) === JSON.stringify(control.dependencies));
  ck("expected original control lists397 files plus itself", Object.keys(control.files).length === 397 && !Object.hasOwn(control.files,"control.json") && target.prepared_total_files_including_control === 398);
  const pathSet = new Set(allow.map(r=>r[0]));
  for (const [index,row] of target.modules.entries()) {
    const expected=control.modules[index];
    ck("original ordered module full type authority "+index,
       row.module===expected.module && JSON.stringify(row.endpoints)===JSON.stringify(expected.endpoints)
       && row.source.sha256===expected.source_sha256 && row.source.bytes===expected.source_bytes
       && row.audit.sha256===expected.audit_sha256 && row.audit.bytes===expected.audit_bytes);
    for (const suffix of ["result.json","ImportedAudit.lean","evidence/dependency-reuse.json","evidence/control.json",
       "evidence/compile.json","evidence/compile.log","evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log"]) {
      ck("all original module status/receipt/log paths are literally allowlisted "+index+"/"+suffix,
         pathSet.has("r91-q5-whole-parent-fifteen-run/"+row.directory+"/"+suffix));
    }
    ck("new object and trace retain literal allowlist bindings "+index,
       pathSet.has("r91-q5-whole-parent-fifteen-run/"+row.object_path)
       && pathSet.has("r91-q5-whole-parent-fifteen-run/"+row.trace_path));
  }
  for (const row of target.old_materials) {
    const expected=control.files["work/"+row.module.replaceAll(".","/")+row.suffix];
    ck("old43 original file receipt binding "+row.module+row.suffix,
       !!expected && expected.bytes===row.bytes && expected.sha256===row.sha256);
  }
  for (const [path,wanted] of Object.entries(target.expected_receipts)) {
    const actual=pin(files["authority/expected_receipts/"+path.split("/").at(-1)]);
    ck("original receipt exact byte binding "+path, actual.bytes===wanted.bytes && actual.sha256===wanted.sha256
       && control.files[path].bytes===wanted.bytes && control.files[path].sha256===wanted.sha256);
  }
  ck("archive has no asserted interior ZIP", configBase.original.archive_layout === "DIRECT_UPLOAD_DIRECTORIES_NO_INNER_ZIP_REQUIRED");
  ck("bounded1MiB raw chunks cover the exact archive",
     configBase.bounds.chunk_bytes===1048576 && Math.ceil(configBase.original.outer.bytes/configBase.bounds.chunk_bytes)===76);
  const parent = parse("authority/ORIGINAL_HEAD_COMMIT.json"), trees=parse("PARENT_TREES.json");
  function gitTree(rows) {
    const order=rows.slice().sort((a,b)=>{
      const x=hash.utf8(a.path+(a.type==="tree"?"/":"")),y=hash.utf8(b.path+(b.type==="tree"?"/":""));
      for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];
      return x.length-y.length;
    });
    let body=[];
    for(const row of order){body.push(...hash.utf8((row.type==="tree"?"40000":row.mode)+" "+row.path+"\0"));
      for(let i=0;i<40;i+=2)body.push(parseInt(row.sha.slice(i,i+2),16));}
    return hash.sha1([...hash.utf8("tree "+body.length+"\0"),...body]);
  }
  ck("actual original head supplies exact publication parent", parent.sha===configBase.original.head
     && parent.tree.sha===configBase.publication.parent_tree && trees.root.sha===parent.tree.sha);
  for (const [name,tree] of Object.entries(trees))
    ck("complete original parent tree hash "+name, tree.truncated===false && gitTree(tree.tree)===tree.sha);
  ck("original tree hierarchy is exact",
     trees.root.tree.find(r=>r.path==="research").sha===trees.research.sha
     && trees.research.tree.find(r=>r.path==="checkpoints").sha===trees.checkpoints.sha);
  for (const key of ["reservation_root","raw_root","semantic_root"]) {
    const path=configBase.publication[key],parts=path.split("/");
    ck("new detached checkpoint path "+key,parts.length===4 && parts[0]==="research" && parts[1]==="checkpoints"
       && !trees.checkpoints.tree.some(r=>r.path===parts[2]));
  }
  return {schema:1,status:"PASS_AUTHOR_DATA_CONSTRUCTION_CHECKS_ONLY",
    checks,check_count:checks.length,failed:checks.filter(r=>!r.passed),
    source:pin(src),workflow:pin(wf),target:pin(files["TARGET_BINDINGS.json"]),
    source_author:"/root/support_witness_lean",independent_review:false,
    original_artifact_acquisitions:0,provider_log_acquisitions:0,host_calls:0,
    collector_executed:false,Python_executed:false,Python_AST_executed:false,
    Lean_checker_or_old_native_executions:0,ref_mutations:0};
}
