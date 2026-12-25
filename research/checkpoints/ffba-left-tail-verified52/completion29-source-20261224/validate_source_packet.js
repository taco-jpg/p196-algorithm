"use strict";
function stripLeanCommentsAndStrings(text) {
  let out = "", depth = 0, quoted = false, escaped = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i], n = text[i + 1];
    if (depth) {
      if (c === "/" && n === "-") { depth++; out += "  "; i++; }
      else if (c === "-" && n === "/") { depth--; out += "  "; i++; }
      else out += c === "\n" ? "\n" : " ";
    } else if (quoted) {
      out += c === "\n" ? "\n" : " ";
      if (escaped) escaped = false;
      else if (c === "\\") escaped = true;
      else if (c === '"') quoted = false;
    } else if (c === "/" && n === "-") { depth = 1; out += "  "; i++; }
    else if (c === "-" && n === "-") {
      while (i < text.length && text[i] !== "\n") { out += " "; i++; }
      if (i < text.length) out += "\n";
    } else if (c === '"') { quoted = true; out += " "; }
    else out += c;
  }
  if (depth || quoted) throw new Error("Unterminated Lean comment or string");
  return out;
}
function inspectLeanSource(text) {
  const clean = stripLeanCommentsAndStrings(text), imports = [], audits = [], declarations = {};
  const stack = [];
  let offset = 0;
  for (const line of clean.split("\n")) {
    let m;
    if ((m = /^\s*import\s+(.+?)\s*$/.exec(line))) imports.push(...m[1].split(/\s+/));
    if ((m = /^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) stack.push(m[1]);
    else if (/^\s*section(?:\s|$)/.test(line)) stack.push("");
    else if (/^\s*end(?:\s|$)/.test(line)) {
      if (!stack.length) throw new Error("Unbalanced namespace end");
      stack.pop();
    } else if ((m = /^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) {
      const ns = stack.filter(Boolean).join(".");
      audits.push(m[1].startsWith("_root_.") ? m[1].slice(7) : ns ? ns + "." + m[1] : m[1]);
    }
    if ((m = /^\s*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)(?=\s|:|\(|$)/.exec(line))) {
      const start = offset + line.search(/\S/), rest = clean.slice(start);
      const body = /:=\s*by\b/.exec(rest);
      if (!body) throw new Error("No explicit by proof at declaration " + m[1]);
      const ns = stack.filter(Boolean).join(".");
      const name = ns ? ns + "." + m[1] : m[1];
      declarations[name] = {header:text.slice(start,start + body.index + 2),start};
    }
    offset += line.length + 1;
  }
  if (stack.length) throw new Error("Unclosed namespace");
  return {imports,audits,declarations};
}

function validateCompletion29(packet, sha256, byteLength) {
  const checks = [];
  const check=(ok,name)=>{if(!ok)throw new Error(name);checks.push(name);};
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const read=path=>{check(typeof packet[path]==="string","file exists: "+path);return packet[path];};
  const json=path=>JSON.parse(read(path));
  const manifest=json("manifest.json"),registry=json("registry.json").Completion29;
  const coreText=read("accepted426_core.json"),core=JSON.parse(coreText),prior=json("context/accepted417_core.json");
  const gateText=read("context/completion28_gate.json"),gate=JSON.parse(gateText),bindings=json("context/completion28_original_bindings.json");
  const priorManifest=json("context/original28_source_manifest.json"),priorRows=new Map(priorManifest.targets.map(x=>[x.module,x]));
  const statements=json("endpoint_statements.json"),coverage=json("review_adoption.json"),plan=json("context/selection_plan.json");
  check(manifest.schema==="p196-source-only-completion29-v1","manifest schema");
  check(manifest.status==="SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING","own proof checks remain pending");
  check(core.pairs.length===426&&same(core.pairs.slice(0,417),prior.pairs),"exact417 predecessor order retained inside426");
  check(sha256(coreText)==="4bbd2eb62408512c3e6bf7e4a3afb64ae226ccf250d01b18b692519b65a3832d"&&manifest.accepted426_core_sha256===sha256(coreText),"exact authoritative426 core bytes");
  check(sha256(read("context/completion28_original_bindings.json"))==="7a03aabd9f1b00a52ed9d735fdbde6a78cd9506ebc416df3d884937dab54e3ce","exact original28 bindings");
  check(sha256(gateText)===bindings.gate_sha256,"exact original transport1 gate");
  check(sha256(read("context/root_original_evidence_review.json"))===bindings.root_original_review_sha256,"exact Root original426 acceptance review");
  const expectedText=read("context/original28_accepted426_expected_pairs.json"),expected=JSON.parse(expectedText);
  check(sha256(expectedText)===bindings.root_expected426_pairs_sha256&&same(core.pairs,Array.isArray(expected)?expected:expected.pairs),"Root independent expected426 tuples exactly match");
  const custody=json("context/original28_transport1_library_preservation_receipt.json");
  check(custody.artifact_id===bindings.artifact_id&&custody.sha256===bindings.artifact_sha256&&custody.gate_sha256===bindings.gate_sha256,"transport1 Library custody identifies the exact original artifact andgate");
  check(sha256(read("context/original28_zero_proof_library_receipt.json"))===bindings.original28_library_receipt_sha256,"earlier zero-proof HTTP503 artifact Library receipt preserved");
  check(sha256(read("context/original28_source_manifest.json"))===bindings.source_manifest_sha256,"original selected source manifest matches artifact binding");
  check(sha256(read("context/original28_source_registry.json"))===bindings.source_registry_sha256,"original endpoint registry matches artifact binding");
  const passes=gate.targets.filter(x=>x.status==="PASSED"),nonpasses=gate.targets.filter(x=>x.status!=="PASSED");
  const increment=passes.map(x=>({imports:priorRows.get(x.module).imports,module:x.module,object_sha256:x.object_sha256,source_sha256:x.source_sha256}));
  check(passes.length===9&&gate.endpoint_audits_checked===18,"nine original passes and18 original audits");
  check(same(core.pairs.slice(417),increment),"exact nine original source/object/import tuples");
  check(same(bindings.accepted_new_modules.map(x=>({imports:x.imports,module:x.module,object_sha256:x.object_sha256,source_sha256:x.source_sha256})),increment),"original binding accepted increment agrees");
  check(core.whole_original_gate_passed===false&&bindings.status==="ORIGINAL_INDIVIDUAL_PASSES_VERIFIED_WHOLE_GATE_FAILED","whole original gate not promoted");
  const accepted=new Map(core.pairs.map(x=>[x.module,x])),selected=new Set(manifest.targets.map(x=>x.module));
  check(selected.size===27&&manifest.targets.length===27&&manifest.endpoint_audit_count===52,"27 unique modules and52 endpoints");
  const done=new Set(),endpoints=[],actualDirect=new Set(),sourceBindings=[],parsed=new Map();
  let sourceBytes=0;
  for(const row of manifest.targets){
    const text=read(row.source_path),info=inspectLeanSource(text);parsed.set(row.module,info);
    check(!accepted.has(row.module),"accepted source is not selected: "+row.module);
    check(sha256(text)===row.source_sha256&&byteLength(text)===row.source_utf8_bytes,"exact source bytes: "+row.module);
    check(row.source_path==="source_text/"+row.module.replaceAll(".","/")+".lean.txt","source file path: "+row.module);
    check(row.target_source_path===row.module.replaceAll(".","/")+".lean","target module path: "+row.module);
    check(same(info.imports,row.imports),"ordered source imports: "+row.module);
    check(same(info.audits,row.endpoints),"all print-axiom endpoints: "+row.module);
    for(const imp of row.imports){
      check(done.has(imp)||accepted.has(imp),"topological accepted/new import: "+row.module+" -> "+imp);
      if(!selected.has(imp))actualDirect.add(imp);
    }
    for(const endpoint of row.endpoints){
      const d=info.declarations[endpoint],st=statements.endpoints.find(x=>x.endpoint===endpoint);
      check(!!d,"audited theorem declaration exists: "+endpoint);
      check(st&&st.module===row.module&&st.source_sha256===row.source_sha256,"endpoint source binding: "+endpoint);
      check(st.verbatim_header===d.header&&st.header_sha256===sha256(st.verbatim_header),"complete exact theorem header: "+endpoint);
      check(registry.endpoint_modules[endpoint]===row.module,"registry endpoint owner: "+endpoint);
      endpoints.push(endpoint);
    }
    sourceBytes+=byteLength(text);
    sourceBindings.push({module:row.module,source_sha256:row.source_sha256,source_utf8_bytes:row.source_utf8_bytes,imports:row.imports,endpoints:row.endpoints,scope:row.provenance.scope});
    done.add(row.module);
  }
  check(endpoints.length===52&&new Set(endpoints).size===52&&same(endpoints,registry.endpoints),"unique ordered52 endpoint registry");
  check(same(registry.modules,manifest.targets.map(x=>x.module)),"exact ordered27 module registry");
  check(Object.keys(registry.endpoint_modules).length===52,"no additional registry endpoints");
  check(statements.endpoint_count===52&&statements.endpoints.length===52,"complete52 endpoint type inventory");
  const direct=[...actualDirect].sort().map(x=>accepted.get(x));
  check(direct.length===12&&same(direct,manifest.accepted_direct_dependencies),"12 exact direct accepted source/object/import tuples");
  check(manifest.external_toolchain_imports.length===0,"no unbound external import");
  const used=new Set(manifest.targets.flatMap(x=>x.imports).filter(x=>selected.has(x)));
  const roots=manifest.targets.filter(x=>!used.has(x.module)).map(x=>x.module);
  check(roots.length===3&&same(roots,plan.new_roots),"three derived selected DAG roots");
  const selectedOld=manifest.targets.filter(x=>priorRows.has(x.module));
  check(selectedOld.length===14&&nonpasses.length===14,"all14 original nonpasses selected");
  let failed=0,blocked=0;
  for(const row of selectedOld){
    const record=nonpasses.find(x=>x.module===row.module),priorRow=priorRows.get(row.module),b=json(row.provenance.lineage_binding_path);
    check(!!record&&same(b.original_gate_record,record),"exact original target record: "+row.module);
    const before=read(b.original_source_path),beforeInfo=inspectLeanSource(before),afterInfo=parsed.get(row.module);
    check(sha256(before)===priorRow.source_sha256&&b.original_source_sha256===priorRow.source_sha256,"exact original selected source: "+row.module);
    check(b.current_source_sha256===row.source_sha256,"current repair binding: "+row.module);
    check(same(beforeInfo.imports,afterInfo.imports)&&same(beforeInfo.audits,afterInfo.audits),"original imports andaudits retained: "+row.module);
    const beforeHeaders=Object.fromEntries(Object.entries(beforeInfo.declarations).map(([k,v])=>[k,v.header]));
    const afterHeaders=Object.fromEntries(Object.entries(afterInfo.declarations).map(([k,v])=>[k,v.header]));
    check(same(beforeHeaders,afterHeaders),"all original theorem headers retained: "+row.module);
    const opts=t=>stripLeanCommentsAndStrings(t).split("\n").filter(x=>/^\s*set_option\b/.test(x));
    check(same(opts(before),opts(read(row.source_path))),"original options andlimits retained: "+row.module);
    if(record.status==="FAILED_NOT_ACCEPTED"){
      failed++;
      const rt=read(b.receipt_path),lt=read(b.compile_log_path),receipt=JSON.parse(rt),compile=receipt.steps.find(x=>x.name==="compile");
      check(sha256(rt)===record.builder_receipt_sha256&&b.receipt_sha256===sha256(rt),"actual original failed receipt: "+row.module);
      check(sha256(lt)===compile.log_sha256&&b.compile_log_sha256===sha256(lt),"complete actual compile log: "+row.module);
      check(receipt.module===row.module&&receipt.source_sha256===priorRow.source_sha256&&receipt.passed===false,"failed module/source attribution: "+row.module);
      check(compile.exit_code!==0&&receipt.steps.every(x=>x.name!=="official_kernel_replay"),"actual failed compile has no replay: "+row.module);
      check(row.provenance.scope==="repaired_actual_failure","repair status remains source-only: "+row.module);
      check(read(b.proof_diff_path).length>0,"exact proof delta retained: "+row.module);
    }else{
      blocked++;
      check(record.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&b.source_unchanged===true,"original blocked status retained: "+row.module);
      check(before===read(row.source_path)&&row.source_sha256===priorRow.source_sha256,"blocked source remains byte-identical: "+row.module);
      check(row.provenance.scope==="unchanged_blocked_source","unchanged blocked scope: "+row.module);
    }
  }
  check(failed===7&&blocked===7,"seven reviewed actual repairs andseven unchanged blocked sources");
  check(manifest.targets.filter(x=>!priorRows.has(x.module)).length===13,"thirteen reviewed outside28 additions");
  check(passes.every(x=>accepted.has(x.module)&&!selected.has(x.module))&&plan.original28_passes_selected===0,"allnine new original passes excluded");
  check(same(plan.original28_accepted_modules,passes.map(x=>x.module)),"original accepted module set exact");
  check(coverage.modules.length===27,"independent review coverage for27 modules");
  for(const pin of manifest.independent_reviews){
    check(sha256(read(pin.path))===pin.sha256&&byteLength(read(pin.path))===pin.utf8_bytes,"exact adopted peer review: "+pin.path);
  }
  for(const row of manifest.targets){
    const cv=coverage.modules.find(x=>x.module===row.module);
    check(cv&&cv.source_sha256===row.source_sha256&&cv.reviews.length>0,"review chain binds current source: "+row.module);
    for(const rp of cv.reviews)check(manifest.independent_reviews.some(x=>x.path===rp.path&&x.sha256===rp.sha256),"coverage review pin exists: "+row.module);
    check(cv.reviews.some(x=>read(x.path).includes(row.source_sha256)),"current fullsource hash in independent review: "+row.module);
  }
  check(manifest.accepted_context.compiler_calls===0&&manifest.accepted_context.checker_calls===0&&manifest.accepted_context.numeric_queries===0,"preparation execution boundary");
  return {
    schema:"p196-completion29-source-transport-validation/v1",
    status:"PASS_CLOUD_V8_DATA_ONLY_SOURCE_TRANSPORT_AND_INTERFACE",
    execution_context:"CLOUD_V8_TEXT_ONLY_NATIVE_ENVIRONMENT_OFFLINE",
    source_modules:27,endpoint_audits:52,accepted_count:426,source_utf8_bytes:sourceBytes,
    accepted_direct_dependencies:direct.length,new_roots:roots.length,roots,
    repaired_actual_failures:failed,unchanged_blocked_sources:blocked,new_reviewed_sources:13,
    original28_passes_selected:0,all_new_proof_checks:"PENDING",
    source_hashes_and_sizes_exact:true,topological_import_closure_exact:true,
    exact_original426_tuple_union:true,prior417_order_exact:true,
    all_original_theorem_headers_unchanged:true,all_print_axiom_targets_mapped:true,
    all_review_chain_hashes_exact:true,source_bindings:sourceBindings,
    compiler_calls:0,checker_calls:0,intake_calls:0,numeric_queries:0,
    accepted_object_reads:0,native_process_calls:0,artifact_downloads:0,
    source_mathematics_rederived:false,p196_decided:false,
    checks_completed:checks.length,checks
  };
}
