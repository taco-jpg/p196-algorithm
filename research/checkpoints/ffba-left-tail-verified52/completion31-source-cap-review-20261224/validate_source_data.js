/* Completion31 independent source transport validator. Text/JSON inputs only; no process, network, filesystem, intake, Lean or checker calls. Supply freshly read immutable Git evidence as input. */
// Data-only source and metadata validator. It contains no Lean or mathematical search execution.
function utf8(s){return Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));}
function sha256(s){
const b=utf8(s),n=b.length;
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
b.push(128);while(b.length%64!==56)b.push(0);
const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;
for(let j=3;j>=0;j--)b.push((hi>>>(j*8))&255);
for(let j=3;j>=0;j--)b.push((lo>>>(j*8))&255);
const R=(x,k)=>(x>>>k)|(x<<(32-k));
for(let off=0;off<b.length;off+=64){
const w=new Array(64);
for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2],a=R(x,7)^R(x,18)^(x>>>3),c=R(y,17)^R(y,19)^(y>>>10);w[t]=(w[t-16]+a+w[t-7]+c)>>>0;}
let [a,c,d,e,f,g,h,i]=H;
for(let t=0;t<64;t++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0;const t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
H=H.map((v,j)=>(v+[a,c,d,e,f,g,h,i][j])>>>0);
}return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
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




function validateSource31(input) {
  const packet = input.packet, checks = [], failures = [];
  const check = (id, ok, evidence) => {
    const row = {id, passed: Boolean(ok)};
    if (evidence !== undefined) row.evidence = evidence;
    checks.push(row); if (!ok) failures.push(row);
  };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const setSame = (a,b) => same([...a].sort(), [...b].sort());
  const parse = path => JSON.parse(packet[path]);
  const tuple = x => ({imports:x.imports,module:x.module,object_sha256:x.object_sha256,source_sha256:x.source_sha256});
  const projection = x => ({module:x.module,source_sha256:x.source_sha256,source_utf8_bytes:x.source_utf8_bytes,imports:x.imports,endpoints:x.endpoints,scope:x.provenance.scope});
  const manifest = parse("manifest.json"), aggregate = parse("source_interface_review.json");
  const registry = parse("registry.json").Completion31, inventory = parse("inventory.json");
  const statements = parse("endpoint_statements.json"), validation = parse("data_validation.json");
  const coverage = parse("module_review_coverage.json"), gate = parse("lineage/original30/gate_receipt.json");
  const oldBinding = parse("lineage/original30/source_tree_binding.json");
  const oldAggregate = parse("reviews/prior30/source_aggregate.json");
  const accepted = JSON.parse(input.accepted_core_text), acceptedMap = new Map(accepted.pairs.map(x=>[x.module,x]));
  const targets = manifest.targets, selected = new Map(targets.map((x,i)=>[x.module,{...x,index:i}]));
  const treeEntries = input.actual_tree.tree.filter(x=>x.type==="blob");
  const treeMap = new Map(treeEntries.map(x=>[x.path,x]));
  const readbackMap = new Map(input.readbacks.map(x=>[x.relative_path,x]));
  const oldReadbacks = new Map(oldBinding.actual_tree_file_readbacks.map(x=>[x.relative_path,x]));
  const paths=Object.keys(packet).sort(), sourcePaths=paths.filter(x=>x.startsWith("source_text/"));
  const parsed = {}, endpointNames = targets.flatMap(x=>x.endpoints), referenced = new Set(), direct = new Set();
  const expectedParents = [
    "1675ee5b2da5b4f7d8bf2375ff8fc5ece8ea4f55","a84aed596d0cf933bdefa4300addcdc08a41aecf",
    "084da993e7a7fbfdb0ae568b88aac0128c3a5f6d","299b297147b65911dc93205fcec190643e34f29d",
    "41cc8270ba6acc682483b73b2a226a799d0c22d9","05ba51532995ed90965c374b3a0d2b559460c575",
    "98621d2b552578b6a47ab2eefed7391e9e0970aa","b5ed4220bab06ebb029d3741e4b65002c948fd22",
    "0eb1edc49bcca5fe626612f6d45292e1b3291514"
  ];
  check("actual_commit",input.actual_commit.sha==="b22d15729847a0c1426bcc9da8dc617343092abc");
  check("actual_root_tree",input.actual_commit.tree.sha==="27020c645fe9eb7608f9560f4957c5024ef07a1d");
  check("actual_ordered_parents",same(input.actual_commit.parents.map(x=>x.sha),expectedParents));
  check("primary_base_tree",input.primary_parent.tree.sha==="6829628ef8494626652be5c168a2123d04b093ac");
  check("subtree_sha",input.actual_tree.sha==="5b33ea75a7f94d38ded460e26959a415a0e0d450");
  check("subtree_not_truncated",input.actual_tree.truncated===false);
  check("only_new_prefix_changed",input.tree_delta.length===4&&input.tree_delta.every(x=>x.unrelated_entries_equal===true)&&input.tree_delta[3].previous===null);
  check("actual_tree_scope",setSame(treeEntries.map(x=>x.path),paths));
  check("file_count",paths.length===101&&readbackMap.size===101&&treeEntries.length===101);
  check("all_files_regular",treeEntries.every(x=>x.mode==="100644"));
  check("packet_utf8_bytes",paths.reduce((n,p)=>n+utf8(packet[p]).length,0)===1813757);
  for (const path of paths) {
    const raw=packet[path], entry=treeMap.get(path), row=readbackMap.get(path), hash=sha256(raw), bytes=utf8(raw).length;
    check("file:"+path,Boolean(entry&&row)&&entry.sha===row.git_blob&&row.git_blob===row.git_blob_sha&&row.sha256===hash&&row.source_sha256===hash&&row.utf8_bytes===bytes&&row.bytes===bytes&&entry.size===bytes&&row.exact===true);
    check("file_path_aliases:"+path,Boolean(row)&&row.relative_path===path&&row.path===input.prefix+"/"+path&&row.fullpath===row.path);
  }
  check("inventory_excludes_self",inventory.inventory_self_excluded===true&&inventory.files.length===100&&!inventory.files.some(x=>x.path==="inventory.json"));
  check("inventory_exact_paths",setSame(inventory.files.map(x=>x.path),paths.filter(x=>x!=="inventory.json")));
  for (const row of inventory.files) check("inventory:"+row.path,sha256(packet[row.path])===row.sha256&&utf8(packet[row.path]).length===row.utf8_bytes);
  check("manifest_pin",sha256(packet["manifest.json"])==="467ef56a2bc8f329afcdd8553f03d3446d84109fd3d7403c65385624e937b4a9");
  check("registry_pin",sha256(packet["registry.json"])==="3ff961901496336bcc2d038ac66ae4a2df5dca3e8d003180b233a4f6828f3346");
  check("aggregate_pin",sha256(packet["source_interface_review.json"])==="496006c681412ea20410f2ff84dde6f32a980ccde481abad737d9c66ee2e70c4");
  check("inventory_pin",sha256(packet["inventory.json"])==="420e16505f60658498fe6a550d127f8d0150622cc3387f447516ba12f742dd64");
  check("statements_pin",sha256(packet["endpoint_statements.json"])==="62872f6851e5a28770ed25bcf44872caaf68e99db38f88186264dcc7e8a519d8");
  check("aggregate_dependencies",aggregate.manifest_sha256===sha256(packet["manifest.json"])&&aggregate.registry_sha256===sha256(packet["registry.json"])&&aggregate.validation_sha256===sha256(packet["data_validation.json"]));
  check("aggregate_status_preserved",aggregate.status==="PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING");
  check("aggregate_source_bindings",same(aggregate.source_bindings,targets.map(projection)));
  check("source_scopes_exact",same(manifest.scope,aggregate.scope));
  check("core_pin",sha256(input.accepted_core_text)==="98d054e45e981c1632920c326552ed9fae2e47a426c2eedbd01d184c5781c205"&&manifest.accepted444_core_sha256===sha256(input.accepted_core_text)&&aggregate.accepted444_core_sha256===sha256(input.accepted_core_text));
  check("accepted444_unique",accepted.pairs.length===444&&acceptedMap.size===444);
  check("source_counts",targets.length===45&&selected.size===45&&sourcePaths.length===45&&manifest.new_module_count===45&&manifest.endpoint_audit_count===80&&manifest.accepted_count===444&&manifest.total_module_count===489);
  check("all_sources_selected",setSame(sourcePaths,targets.map(x=>x.source_path)));
  check("source_utf8_total",targets.reduce((n,t)=>n+utf8(packet[t.source_path]).length,0)===335989);
  check("endpoint_names_unique",endpointNames.length===80&&new Set(endpointNames).size===80);
  check("registry_modules",same(registry.modules,targets.map(x=>x.module)));
  check("registry_endpoints",same(registry.endpoints,endpointNames));
  check("registry_endpoint_map",setSame(Object.keys(registry.endpoint_modules),endpointNames));
  for(const t of targets){
    const raw=packet[t.source_path], data=inspectLeanSource(raw); parsed[t.module]=data;
    check("target_source:"+t.module,sha256(raw)===t.source_sha256&&utf8(raw).length===t.source_utf8_bytes);
    check("target_path:"+t.module,t.source_path==="source_text/"+t.module.replaceAll(".","/")+".lean.txt"&&t.target_source_path===t.module.replaceAll(".","/")+".lean");
    check("accepted_exclusion:"+t.module,!acceptedMap.has(t.module));
    check("exact_imports:"+t.module,same(data.imports,t.imports));
    check("exact_print_axioms:"+t.module,same(data.audits,t.endpoints));
    check("registry_owners:"+t.module,t.endpoints.every(x=>registry.endpoint_modules[x]===t.module));
    for(const imp of t.imports){
      const local=selected.get(imp), prior=acceptedMap.get(imp);
      check("import:"+t.module+":"+imp,Boolean(local||prior||manifest.external_toolchain_imports.includes(imp)));
      if(local){referenced.add(imp);check("topological:"+t.module+":"+imp,local.index<selected.get(t.module).index);}
      if(prior) direct.add(imp);
    }
  }
  const roots=targets.map(x=>x.module).filter(x=>!referenced.has(x));
  const directTuples=[...direct].sort().map(x=>tuple(acceptedMap.get(x)));
  check("root_set",roots.length===6&&setSame(roots,aggregate.source_packet.roots));
  check("direct_tuple_array",directTuples.length===30&&same(directTuples,manifest.accepted_direct_dependencies.map(tuple))&&same(directTuples,aggregate.accepted_direct_dependencies.map(tuple)));
  check("external_imports",same(manifest.external_toolchain_imports,["Lean.PrivateName"]));
  check("statements_scope",statements.length===80&&setSame(statements.map(x=>x.name),endpointNames));
  for(const row of statements){
    const source=selected.get(row.module), decl=parsed[row.module]?.declarations[row.name];
    const header=decl?.header.replace(/\s*:=\s*$/,"").trim();
    check("statement:"+row.name,Boolean(decl&&source)&&header===row.header&&sha256(row.header)===row.header_sha256&&source.source_sha256===row.source_sha256&&row.actual_axiom_audit_executed===false);
  }
  check("coverage_exact",same(coverage,aggregate.module_review_coverage)&&coverage.length===45&&setSame(coverage.map(x=>x.module),targets.map(x=>x.module)));
  const reviewNodes = obj => {
    const out=[];
    const visit=x=>{if(!x||typeof x!=="object") return; if(!Array.isArray(x)&&typeof x.module==="string")out.push(x); for(const v of Object.values(x))visit(v);};
    visit(obj); return out;
  };
  const hashKeys=["source_sha256","current_source_sha256","new_sha256","successor_sha256","sha256"];
  const adopted = new Map(aggregate.adopted_review_bindings.map(x=>[x.path,x]));
  for(const row of aggregate.adopted_review_bindings){
    const raw=packet[row.path], obj=JSON.parse(raw), tree=treeMap.get(row.path);
    check("review_origin:"+row.path,sha256(raw)===row.sha256&&utf8(raw).length===row.utf8_bytes&&obj.status===row.status&&tree.sha===row.origin.git_blob);
    check("review_pass:"+row.path,row.status.startsWith("PASS_"));
  }
  for(const row of coverage){
    const target=selected.get(row.module);
    check("coverage_source:"+row.module,target?.source_sha256===row.source_sha256&&target.provenance.scope===row.historical_scope&&row.reviews.length>0);
    for(const rb of row.reviews){
      const origin=adopted.get(rb.path), obj=parse(rb.path), nodes=reviewNodes(obj);
      const exactNode=nodes.some(n=>n.module===row.module&&hashKeys.some(k=>n[k]===row.source_sha256));
      check("coverage_review:"+row.module+":"+rb.path,Boolean(origin)&&origin.sha256===rb.sha256&&origin.status===rb.status&&same(origin.origin,rb.origin)&&origin.modules.includes(row.module)&&exactNode);
    }
  }
  check("prior_gate_hash",sha256(packet["lineage/original30/gate_receipt.json"])==="59c0ecb0ec931b1237fa460c81d929ab896e0f96d9a7e093b48aff504c9d8024");
  check("prior_root_review_hash",sha256(packet["lineage/original30/root_original_review.json"])==="ff43470d5cc4430c3b44c8459be72b6411550ca13a89be301c12c5dfa23b24b7");
  check("prior_binding_blob",treeMap.get("lineage/original30/source_tree_binding.json").sha==="6e758c0c14c6993d8b621ea6b84aa7d4ccce26a9");
  const oldGateMap=new Map(gate.targets.map(x=>[x.module,x]));
  const oldSourceMap=new Map(oldAggregate.source_bindings.map(x=>[x.module,x]));
  const repair=targets.filter(x=>x.provenance.scope==="repaired_actual_completion30_failure");
  const blocked=targets.filter(x=>x.provenance.scope==="unchanged_completion30_blocked_source");
  const added=targets.filter(x=>x.provenance.scope==="new_reviewed_complete_word_source");
  const passes=gate.targets.filter(x=>x.status==="PASSED");
  check("original_partition",gate.targets.length===36&&passes.length===5&&gate.failed_modules.length===9&&gate.blocked_modules.length===22&&gate.endpoint_audits_checked===11);
  check("selection_partition",repair.length===9&&blocked.length===22&&added.length===14);
  check("all_original_nonpasses",setSame([...repair,...blocked].map(x=>x.module),[...gate.failed_modules,...gate.blocked_modules]));
  check("all_original_passes_excluded",passes.every(x=>!selected.has(x.module)&&acceptedMap.has(x.module)));
  check("new_sources_not_old_targets",added.every(x=>!oldGateMap.has(x.module)));
  let unchangedHeaders=0; const newHelpers=[],failureEvidence=[],blockedEvidence=[];
  for(const t of blocked){
    const old=oldGateMap.get(t.module), oldRow=oldReadbacks.get(t.source_path), oldSource=oldSourceMap.get(t.module), current=readbackMap.get(t.source_path);
    check("blocked_status:"+t.module,old?.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&gate.blocked_modules.includes(t.module));
    check("blocked_bytes:"+t.module,Boolean(oldRow&&oldSource)&&t.source_sha256===oldRow.source_sha256&&t.source_sha256===old.source_sha256&&current.git_blob===oldRow.git_blob_sha&&t.source_utf8_bytes===oldRow.utf8_bytes&&same(projection(t),{...oldSource,scope:t.provenance.scope}));
    blockedEvidence.push({module:t.module,source_sha256:t.source_sha256,git_blob_sha:current.git_blob,original_status:old?.status});
  }
  for(const t of repair){
    const base="lineage/original30/"+t.module.split(".").pop()+"/";
    const oldRaw=packet[base+"original_source.lean.txt"], receiptRaw=packet[base+"receipt.json"], logRaw=packet[base+"compile.log"];
    const receipt=JSON.parse(receiptRaw), old=oldGateMap.get(t.module), compile=receipt.steps.find(x=>x.name==="compile"), oldRow=oldReadbacks.get(t.source_path);
    check("repair_status:"+t.module,old?.status==="FAILED_NOT_ACCEPTED"&&receipt.passed===false&&gate.failed_modules.includes(t.module));
    check("repair_old_source:"+t.module,receipt.module===t.module&&sha256(oldRaw)===old.source_sha256&&receipt.source_sha256===old.source_sha256&&t.provenance.original_source_sha256===old.source_sha256&&oldRow.source_sha256===old.source_sha256&&treeMap.get(base+"original_source.lean.txt").sha===oldRow.git_blob_sha);
    check("repair_receipt:"+t.module,sha256(receiptRaw)===old.builder_receipt_sha256&&t.provenance.original_builder_receipt_sha256===old.builder_receipt_sha256);
    check("repair_log:"+t.module,Boolean(compile)&&sha256(logRaw)===compile.log_sha256&&compile.exit_code!==0);
    check("repair_endpoint_contract:"+t.module,same(t.endpoints,old.endpoints));
    const before=inspectLeanSource(oldRaw),after=parsed[t.module];
    for(const [name,decl] of Object.entries(before.declarations)){
      check("old_header:"+t.module+":"+name,after.declarations[name]?.header===decl.header);
      unchangedHeaders++;
    }
    for(const name of Object.keys(after.declarations))if(!before.declarations[name])newHelpers.push(name);
    failureEvidence.push({module:t.module,original_source_sha256:old.source_sha256,current_source_sha256:t.source_sha256,receipt_sha256:sha256(receiptRaw),compile_log_sha256:sha256(logRaw),compile_log_utf8_bytes:utf8(logRaw).length,original_compile_exit_code:compile.exit_code});
  }
  const increment=parse("lineage/original30/accepted5_pairs.json");
  const inc=Array.isArray(increment)?increment:increment.pairs;
  check("accepted_increment",inc.length===5&&setSame(inc.map(x=>x.module),passes.map(x=>x.module))&&inc.every(x=>same(tuple(x),tuple(acceptedMap.get(x.module)))));
  const revision=parse("selection_revision.json"), priorManifest=parse("history/prefreeze44/manifest.json"), priorSources=parse("history/prefreeze44/selected_sources.json");
  check("revision_copies",same(revision,manifest.selection_revision)&&same(revision,validation.selection_revision));
  check("prefreeze_manifest",sha256(packet["history/prefreeze44/manifest.json"])===revision.prior_manifest_sha256&&priorManifest.targets.length===44);
  check("prefreeze_count",priorSources.rows.length===44&&Object.keys(priorSources.sources).length===44);
  check("prefreeze_unchanged44",priorSources.rows.every(t=>selected.has(t.module)&&priorSources.sources[t.module]===packet[selected.get(t.module).source_path]&&t.source_sha256===selected.get(t.module).source_sha256)&&priorManifest.targets.every(t=>priorSources.sources[t.module]===packet[selected.get(t.module).source_path]));
  check("prefreeze_never_executed_claim_preserved",revision.existing44_source_bytes_changed===false&&revision.prior_source_tree_dispatched===false&&revision.prior_ref_or_run_activated===false);
  check("one_added_module",same(targets.filter(t=>!priorSources.rows.some(r=>r.module===t.module)).map(t=>t.module),[revision.added_module]));
  const phase7=selected.get(revision.added_module),phase7Old=packet["history/phase7/original_unexecuted_source.lean.txt"],delta=parse("history/phase7/preventive_delta.json");
  check("phase7_exact_delta",sha256(phase7Old)===delta.original_source_sha256&&phase7Old.split(delta.before).length===2&&phase7Old.replace(delta.before,delta.after)===packet[phase7.source_path]);
  check("phase7_exact_review",phase7.source_sha256===revision.added_source_sha256&&sha256(packet["reviews/outside30/phase7.json"])===revision.independent_review_sha256&&Boolean(revision.historical_review_scope));
  check("all_proofs_pending",manifest.status==="SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"&&validation.all_selected_native_gates==="PENDING"&&aggregate.accepted_context.all_selected_proof_checks==="PENDING");
  check("no_execution_recorded",["compiler_calls","checker_calls","intake_calls","numeric_queries"].every(k=>validation[k]===0));
  check("counts_cross_control",validation.modules===45&&validation.endpoints===80&&validation.source_utf8_bytes===335989&&validation.accepted_pairs===444&&validation.accepted_modules_selected===0&&validation.direct_accepted_dependencies===30&&same(validation.registry_roots,aggregate.source_packet.roots));
  return {
    schema:"p196-completion31-independent-source-data-validation/v1",
    status:failures.length?"FAIL_DATA_CHECKS":"PASS_SOURCE_TRANSPORT_INTERFACE_PROVENANCE_AND_ACTUAL_TREE",
    execution_context:"FUNCTIONS_V8_TEXT_JSON_ONLY_NATIVE_ENVIRONMENT_OFFLINE",
    checks:checks.length,failures,check_results:checks,
    summary:{files:paths.length,utf8_bytes:1813757,selected_modules:45,lean_utf8_bytes:335989,endpoints:80,accepted:444,direct_accepted:30,roots:6,repairs:9,unchanged_blocked:22,reviewed_new:14,preserved_original_declaration_headers:unchangedHeaders,added_private_helpers:newHelpers},
    original_failure_bindings:failureEvidence,unchanged_blocked_bindings:blockedEvidence,
    registry_roots:aggregate.source_packet.roots,accepted_direct_dependencies:manifest.accepted_direct_dependencies,
    compiler_calls:0,checker_calls:0,native_calls:0,intake_calls:0,numeric_queries:0,accepted_object_reads:0,accepted_proof_reruns:0,source_edits:0,branch_or_ref_updates:0
  };
}

