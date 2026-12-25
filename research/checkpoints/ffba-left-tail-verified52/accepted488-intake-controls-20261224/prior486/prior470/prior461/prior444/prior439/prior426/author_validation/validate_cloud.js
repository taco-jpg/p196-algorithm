function validateCloud(i, hash, utf8Length) {
  const checks = [];
  const canonical = value => Array.isArray(value) ? value.map(canonical) :
    value && typeof value === "object" ? Object.fromEntries(Object.keys(value).sort().map(k=>[k,canonical(value[k])])) : value;
  const same = (a,b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  const require = (condition,name) => { if (!condition) throw new Error(name); checks.push(name); };
  const c=i.config, core=i.core, gate=i.gate, targets=i.sourceManifest.targets;
  require(core.pairs.length===426 && same(core.pairs,i.rootExpected),"426 exact ordered Root-derived source/object/import tuples");
  require(same(core.pairs.slice(0,417),i.priorCore.pairs),"all417 previous pairs and order unchanged");
  require(new Set(core.pairs.map(r=>r.module)).size===426,"no duplicate accepted modules");
  const available=new Set();
  for(const r of core.pairs){require(r.imports.every(d=>!d.startsWith("P196.")||available.has(d)),"closed accepted imports "+r.module);available.add(r.module);}
  require(targets.length===23 && targets.reduce((n,r)=>n+r.endpoints.length,0)===45,"original23/45 selected source scope");
  const passed=gate.targets.filter(r=>r.status==="PASSED");
  require(passed.length===9 && passed.reduce((n,r)=>n+r.endpoints.length,0)===18,"actual9/18 original passes only");
  require(same(passed.map(r=>r.module),c.cohort.passed)
    && same(gate.failed_modules,c.cohort.failed) && same(gate.blocked_modules,c.cohort.blocked)
    && c.cohort.failed.length===7 && c.cohort.blocked.length===7,"original9/7/7 partition");
  require(gate.accepted_dependency_compilations_in_this_gate===0 && gate.accepted_dependency_replays===0
    && gate.accepted_object_pairs_unchanged===417 && gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED","whole failed gate and zero old proof actions retained");
  const rowsByName=Object.fromEntries(targets.map(r=>[r.module,r]));
  require(same(core.pairs.slice(417),passed.map(r=>({module:r.module,source_sha256:r.source_sha256,
    object_sha256:r.object_sha256,imports:rowsByName[r.module].imports}))),"all nine additions match original gate and frozen source imports");
  require([...c.cohort.failed,...c.cohort.blocked].every(n=>!available.has(n)),"failed and blocked sources excluded from accepted union");
  require(Object.keys(c.prior417_files).length===595 && i.priorPublication.files.length===595,"all595 prior controls retained");
  for(const r of i.priorPublication.files) require(same(c.prior417_files[r.relative_path],{sha256:r.sha256,bytes:r.bytes}),"prior control "+r.relative_path);
  require(same(c.prior_history_members,i.priorHistory) && Object.keys(i.priorHistory).length===3456,"exact3456 recovered original prior-history member pins");
  require(Object.keys(c.cohort.files).length===177,"177 explicit current metadata aliases");
  for(const [name,pin] of Object.entries(c.cohort.files)) require(same(i.currentPins[pin.member],{bytes:pin.bytes,sha256:pin.sha256}),"recovered original current metadata "+name);
  require(i.sourceTree.actual_tree_file_readbacks.length===122 && i.sourceTree.source_commit==="595db9639fe44cd151e6904efcdc3bb32bf312dc","immutable122 source publication");
  for(const r of i.sourceTree.actual_tree_file_readbacks) {
    const name="source_publication/"+r.path.slice((i.sourceTree.source_prefix+"/").length);
    const p=c.cohort.files[name]; require(p && p.sha256===r.source_sha256 && p.bytes===r.utf8_bytes,"source publication pin "+name);
  }
  const roots=targets.filter(r=>!targets.some(t=>t.imports.includes(r.module))).map(r=>r.module).sort();
  require(same(roots,[...c.new_registry_roots].sort()) && roots.length===4,"four roots derived from actual new-source DAG");
  require(same(c.source_scope,i.sourceManifest.scope) && same(c.accepted_context,i.sourceManifest.accepted_context),"full source scope and historical accepted context unchanged");
  require(Object.keys(c.supplemental_git_files).length===29 && Object.keys(i.origin.files).length===28 && i.origin.archive_members===false,"28 Git peer records and separate origin, not ZIP members");
  for(const row of i.peerTexts) {
    const rel="supplemental_git_evidence/completion28-peer-review-20261224/"+row.path.split("completion28-peer-review-20261224/").pop();
    require(same(c.supplemental_git_files[rel],{bytes:utf8Length(row.text),sha256:hash(row.text)}),"supplemental peer exact content "+rel);
  }
  require(i.recovery.report.status==="PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY"
    && i.recovery.report.zip_members===5758 && i.recovery.report.stdout_receipts_matched===21
    && i.recovery.report.prior_history_members===3456 && i.recovery.report.current_metadata_members===265,
    "actual hosted metadata recovery result");
  require(["accepted_rows_calls","checker_calls","compiler_calls","intake_calls","numeric_queries","object_member_reads","prepare_calls","read_intake_calls"].every(k=>i.recovery.report[k]===0),
    "metadata recovery had zero object/intake/proof calls");
  for(const [name,r] of Object.entries(i.recovery.records)) require(hash(r.raw)===r.sha256 && utf8Length(r.raw)===r.bytes,"recovered framed bytes "+name);
  require(hash(i.adapter)===i.adapterSha && hash(i.configText)===i.configSha,"frozen adapter/config bytes");
  require(!i.adapter.includes("__CONFIG_SHA__") && !i.adapter.includes("__COHORT_FILE_COUNT__"),"no unexpanded code placeholders");
  const fn=(text,name)=>{const p=text.indexOf("def "+name+"("),n=text.indexOf("\ndef ",p+1);return text.slice(p,n<0?text.indexOf("\nif __name__",p):n).trim()+"\n";};
  const mechanisms={};
  for(const name of ["check_context","prepare","read_intake","main"]) {
    const old=fn(i.priorAdapter,name),current=fn(i.adapter,name);
    const normalized=old.replaceAll("accepted417","accepted426").replaceAll("Accepted417","Accepted426")
      .replaceAll("Exact417","Exact426").replaceAll("exact417","exact426")
      .replaceAll("completion27","completion28 transport1").replace(/\b417\b/g,"426");
    require(normalized===current,"unchanged normalized mechanism "+name);
    mechanisms[name]={prior_sha256:hash(old),current_sha256:hash(current),normalized_text_identical:true};
  }
  return {schema:"p196-accepted426-cloud-source-data-validation/v1",status:"PASS_EXACT_SOURCE_DATA_BINDINGS",
    execution_context:"CLOUD_JAVASCRIPT_DATA_ONLY",checks:checks.length,
    accepted_pairs:426,prior_pairs:417,new_original_passes:9,original_audits:18,
    prior_control_files:595,prior_history_files:3456,current_aliases:177,supplemental_git_files:29,
    runtime_evidence_files:628,adapter_sha256:i.adapterSha,config_sha256:i.configSha,
    mechanisms,python_AST_execution:"NOT_EXECUTED_NATIVE_OFFLINE",adapter_imports:0,
    accepted_rows_calls:0,prepare_calls:0,read_intake_calls:0,object_reads:0,
    compiler_calls:0,checker_calls:0,numeric_queries:0,new_original_downloads:0,
    first_full_intake:"PENDING_INSIDE_COMPLETION29"};
}
