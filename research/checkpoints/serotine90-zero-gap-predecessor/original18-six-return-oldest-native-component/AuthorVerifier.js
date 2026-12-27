/* Source/data author checks only. This executable does not run Python, Lean,
   a checker, a provider request, or an accepted proof. */
function verifyOriginal18SixComponent(input) {
  const checks = [];
  function check(name, ok, detail) {
    checks.push({name, pass: Boolean(ok), ...(detail === undefined ? {} : {detail})});
  }
  function canonical(x) {
    if (x === null || typeof x !== "object") return JSON.stringify(x);
    if (Array.isArray(x)) return "[" + x.map(canonical).join(",") + "]";
    return "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + canonical(x[k])).join(",") + "}";
  }
  const same = (a,b) => canonical(a) === canonical(b);
  const pin = r => ({bytes:r.bytes, sha256:r.sha256,
                    git_blob:r.git_blob || r.computed_git_blob || r.git_blob_sha1});
  const pins = r => Object.fromEntries(Object.entries(r).map(([k,v]) => [k,pin(v)]));
  const source = ref => input.pool[ref].body;
  const utilityRaw = source(input.evidence.utility_ref);
  const U = Function(utilityRaw + ";return P196RawDataBytes;")();
  function rawIdentity(body, encoding="utf-8") {
    return pin(U.rawIdentity(encoding === "base64" ?
      U.decodeCanonicalBase64(body, U.LIMITS.logical_record_bytes) :
      U.utf8Encode(body, U.LIMITS.logical_record_bytes)));
  }
  function occurrences(body, needle) {
    if (!needle) return -1;
    let n=0,at=0;
    while ((at=body.indexOf(needle,at)) >= 0) {n++;at+=needle.length;}
    return n;
  }
  function namedBlock(body, start, end) {
    const a=body.indexOf(start), b=body.indexOf(end,a+start.length);
    if (a<0 || b<0) throw Error("Missing block "+start);
    return body.slice(a,b);
  }
  function inspectPythonLexically(body) {
    const stack=[]; let string=null, triple=false, comment=false;
    for(let i=0;i<body.length;i++) {
      const c=body[i];
      if(comment){if(c==="\n")comment=false;continue;}
      if(string){
        if(c==="\\"){i++;continue;}
        if(triple && body.slice(i,i+3)===string.repeat(3)){i+=2;string=null;triple=false;}
        else if(!triple && c===string)string=null;
        continue;
      }
      if(c==="#"){comment=true;continue;}
      if(c==="'"||c==='"'){string=c;triple=body.slice(i,i+3)===c.repeat(3);if(triple)i+=2;continue;}
      if("([{".includes(c))stack.push(c);
      else if(")]}".includes(c)){if(stack.pop()!==({")":"(","]":"[","}":"{"})[c])return false;}
    }
    return !string && stack.length===0 && !body.includes("\0") && body.endsWith("\n");
  }
  check("complete source fixture schema",input.schema==="p196-original18-six-complete-source-author-input-v1");
  check("exact byte utility",rawIdentity(utilityRaw).git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  for(const [key,item] of Object.entries(input.pool)) {
    const actual=rawIdentity(item.body,item.encoding);
    check("complete pool identity "+key,same(actual,item.record) &&
      key===item.encoding+":"+actual.git_blob);
  }
  const files=Object.fromEntries(input.files.map(f=>[f.path,{...f,body:source(f.body_ref)}]));
  check("exact44 unique final artifact files",input.files.length===44 && Object.keys(files).length===44);
  for(const f of input.files)check("final file body reference "+f.path,
    same(input.pool[f.body_ref].record,f.record) && input.pool[f.body_ref].encoding===f.encoding);
  const old=Object.fromEntries(input.baseline.files.map(f=>[f.path,{...f,body:source(f.body_ref)}]));
  for(const f of input.baseline.files)check("complete before body "+f.path,
    same(input.pool[f.body_ref].record,f.record));
  const scope=JSON.parse(files["scope.json"].body);
  const binding=JSON.parse(files["run-binding.inactive.json"].body);
  const supplier=JSON.parse(files["accepted-suppliers.json"].body);
  const api=JSON.parse(files["API.json"].body);
  const closure=JSON.parse(files["SourceClosure.json"].body);
  const contract=JSON.parse(files["Contract.json"].body);
  const readClosure=JSON.parse(files["ReadClosure.json"].body);
  const controller=files["original18_six.py"].body;
  const authorityHelper=files["helpers/accepted_suppliers.py"].body;
  const baseScope=JSON.parse(old["scope.json"].body);
  const baseController=old["fresh2.py"].body;
  const gap=JSON.parse(source(input.evidence.gap_ref));
  const gapInput=JSON.parse(source(input.evidence.gap_input_ref));
  const targets=scope.targets;
  check("exact selected controller",files["original18_six.py"].record.git_blob==="95e39b33cff2fd07476650c91f3816828db2c967");
  check("exact selected scope",files["scope.json"].record.git_blob==="51ea71f438e04c776ac401df305a6c7c34c70b05");
  check("exact selected supplier helper",files["helpers/accepted_suppliers.py"].record.git_blob==="407d221861526c044ae7d059f8260a55a9e252fb");
  check("exact selected supplier manifest",files["accepted-suppliers.json"].record.git_blob==="246e23132c769c7be2b167f93e0d6a1d95a8d810");
  check("exact original gap source",input.pool[input.evidence.gap_ref].record.git_blob==="407a5fcc36c624b3fa34103e4baf1923efca644d");
  check("exact complete original gap input",input.pool[input.evidence.gap_input_ref].record.git_blob==="df1e4cc053af7f264b661b55f8c83aa0b2d8343c");
  const expectedSources=[
    "82091ca43fcf6ff6f4a08db3e18467c4bac57de7","d1f140f1034e85047d3d9d053500c12c9b85b035",
    "101928abb47a6613283d3faf110e5f326fccdaeb","cda85373a961e58e93dca6d3280027665973a498",
    "cd4347e17eacf427489f238979cc701f237c0fb4","9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"];
  const expectedAudits=[
    "f10b110e03dd714ed923dbb10030ff052b52de32","efbc0c5578ebb05a3dcd038bfacf606b0e06df93",
    "90d65c0bd47f92809fb9728685ebb9eb2635a013","023285c44b1076781c335e6600d796f550d26581",
    "7f0456bebfb02f80b5d196308d6a4bab6366a279","f8550ed8b47a98f846aef6e4bf49f6e6763fd44a"];
  check("exact six selected source identities",same(targets.map(t=>t.source.git_blob),expectedSources));
  check("exact six selected execution audits",same(targets.map(t=>t.audit.git_blob),expectedAudits));
  check("full8 argument lists include closed0",same(targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[18],[18],[18],[0,6,18],[18],[18]]));
  check("exact8 endpoints and114 arguments",targets.flatMap(t=>t.full_statements).length===8 &&
    targets.flatMap(t=>t.full_statements).reduce((n,s)=>n+s.explicit_arguments,0)===114);
  const originalRows=[...gapInput.selected_rows,gapInput.optional_successor.row];
  const originalAudits=[...gapInput.selected_audits,gapInput.optional_successor.audit];
  const sourceMap={...gapInput.original_sources};
  for(const row of gapInput.source_overlays)sourceMap[row.module]=row.body;
  sourceMap[gapInput.optional_successor.row.module]=gapInput.optional_successor.source_body;
  for(let n=0;n<targets.length;n++){
    const t=targets[n],src=files[t.source.path].body,audit=files[t.audit.path].body,row=originalRows[n];
    check("source literal "+t.module,src===sourceMap[t.module]&&same(pin(t.source),files[t.source.path].record));
    check("execution audit literal "+t.module,audit===originalAudits[n].execution&&same(pin(t.audit),files[t.audit.path].record));
    check("original audit identity "+t.module,same(rawIdentity(originalAudits[n].original),pin(t.original_audit)));
    check("existing suffix unchanged "+t.module,originalAudits[n].original+t.execution_audit_append_only_suffix===audit);
    check("exact source imports "+t.module,same([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports));
    check("exact source local options "+t.module,same(src.split("\n").filter(l=>l.startsWith("set_option ")),t.source_options));
    check("source prints preserve all full endpoints "+t.module,
      src.split("\n").filter(l=>l.startsWith("#print axioms ")).length===t.full_statements.length);
    check("full imported example count "+t.module,
      [...audit.matchAll(/^example(?=\s|$)/gm)].length===t.full_statements.length);
    for(let j=0;j<t.full_statements.length;j++){
      const st=t.full_statements[j],origin=row.endpoints[j];
      check("full public type literal "+st.endpoint,st.public_header===origin.full_public_header &&
        occurrences(src,st.public_header+" := by")===1);
      check("full imported type literal "+st.endpoint,st.full_header===origin.full_imported_header &&
        st.header_delimiter===":= by" && occurrences(audit,st.full_header+st.header_delimiter)===1);
      check("literal complete audit invocation "+st.endpoint,occurrences(audit,st.full_call)===1);
      check("all original explicit arguments "+st.endpoint,st.explicit_arguments===origin.arity &&
        same(st.argument_types,origin.explicit_arguments) &&
        same(st.argument_names,origin.explicit_arguments.map(x=>x.name)));
    }
  }
  check("Fifteen exact two print queries retained",
    [...files[targets[2].audit.path].body.matchAll(/^#print axioms /gm)].length===2 &&
    targets[2].full_statements.length===1);
  check("full API equals runtime target types",api.ordered_targets.every((row,i)=>
    same(row.full_statements,targets[i].full_statements) &&
    same(row.execution_audit,targets[i].audit)));
  check("PrefixAge full0 local options preserved",
    targets[3].full_statements[0].explicit_arguments===0 &&
    targets[3].source_options.includes("set_option maxHeartbeats 0 in") &&
    targets[3].source_options.includes("set_option maxRecDepth 100000 in"));
  for(const path of ["helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"])
    check("whole established helper literal "+path,files[path].body===old[path].body);
  check("complete CompactInput reader literal",
    namedBlock(controller,"class CompactInput:","class OriginalSix(")===
    namedBlock(baseController,"class CompactInput:","class FreshTwo("));
  check("whole original317 receipt validator literal",
    namedBlock(controller,"    def validate_parent_receipt(","    def prepare(")===
    namedBlock(baseController,"    def validate_parent_receipt(","    def prepare("));
  check("whole original raw-export guard literal",
    namedBlock(controller,"    def export(","    def validate_parent_receipt(")===
    namedBlock(baseController,"    def export(","    def validate_parent_receipt("));
  check("whole original observed-compiler wrapper literal",
    namedBlock(controller,"    def observed_compiler(","    def run(")===
    namedBlock(baseController,"    def observed_compiler(","    def run("));
  check("unchanged native resource limits",same(scope.limits,baseScope.limits));
  check("only raw file-count limit changes",same({...scope.exporter_limits,raw_export_max_files:64},baseScope.exporter_limits) &&
    scope.exporter_limits.raw_export_max_files===128);
  check("exact123 complete-success exports",contract.complete_success_raw_exports===18*6+2*5+5);
  check("unchanged exact R95 runtime",same(scope.runtime,baseScope.runtime));
  check("unchanged original317 authority and25 context",same(scope.admitted_parent,baseScope.admitted_parent) &&
    same(scope.parent_contract,baseScope.parent_contract) && same(scope.parent_context,baseScope.parent_context));
  check("unchanged compact producer contract",same(scope.compact_producer,baseScope.compact_producer));
  check("unchanged artifact preparation limits",same(scope.preparation_limits,baseScope.preparation_limits));
  check("no infrastructure compilation",scope.infrastructure.length===0);
  const prepare=namedBlock(controller,"    def prepare(self):\n        s, paths, parent","    def stage(");
  check("base validation before merge before fresh sources",
    prepare.indexOf('self.validate_parent_receipt(receipt)') <
    prepare.indexOf('self.export("required", "compact25-validation.json")') &&
    prepare.indexOf('self.export("required", "compact25-validation.json")') <
    prepare.indexOf('a.restore(g, self, HERE, supplier_manifest, supplier_raw)') &&
    prepare.indexOf('a.restore(g, self, HERE, supplier_manifest, supplier_raw)') <
    prepare.indexOf('for row in s["targets"]:'));
  check("merge authority read from exact supplied file",
    prepare.includes('g.read_pinned(HERE, descriptor["path"], descriptor, descriptor["bytes"]') &&
    same(pin(scope.accepted_suppliers_manifest),files["accepted-suppliers.json"].record));
  check("exact helper binding in controller",
    controller.includes("SUPPLIER_HELPER = "+JSON.stringify(files["helpers/accepted_suppliers.py"].record)));
  check("scope hash embedded in controller",controller.includes("SPEC = "+JSON.stringify(files["scope.json"].record)));
  check("full scope/controller binding",same(binding.scope_record,files["scope.json"].record) &&
    same(binding.controller_record,files["original18_six.py"].record));
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name",
                   "root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])
    check("current binding remainsNULL "+key,binding[key]===null);
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record",
                   "selection_record","primary_binding_record","selected_files","archive_files",
                   "primary_artifact_id","primary_archive_record","root_custody_review"])
    check("future compact binding remainsNULL "+key,binding.compact_parent[key]===null);
  check("provider count iszero",binding.provider_requests_by_component===0 &&
    scope.provider_requests_by_component===0);
  const adapter=namedBlock(controller,"    def stage(self, number, kind, row, classification):","    def observed_compiler(");
  for(const token of [
    'if kind != "audit" or row["module"] != duplicate["module"]:',
    'return super().stage(number, kind, row, classification)',
    'row["audit"] == duplicate["audit"]',
    'require(expected == [duplicate["endpoint"]] and allowed == self.scope["allowed_axioms"]',
    'len(found) == 2 and all(v[1] == duplicate["endpoint"] for v in found)',
    'found[0][2] == found[1][2]',
    'set(found[0][2]) <= set(allowed)',
    '"printed_lists": [found[0][2], found[1][2]]',
    'finally:\n            g.observed_axioms = original_parser'])
    check("exact one-audit parser guard "+token,adapter.includes(token));
  check("original strict duplicate rejection remains",
    files["helpers/standalone_gate.py"].body.includes('require(name not in values, "Duplicate printed axiom endpoint")'));
  check("duplicate endpoint multiplicity onlyone selected audit",
    targets.every((t,i)=>same(t.audit_print_occurrences,
      t.endpoints.map(endpoint=>({endpoint,count:i===2?2:1})))) &&
    same(scope.duplicate_audit_observation.audit,targets[2].audit));
  const run=namedBlock(controller,"    def run(self):","    def close_receipt(");
  check("only ordered fresh native triples",
    run.includes('for row in self.scope["targets"]:') &&
    run.includes('for kind in ("compile", "replay", "audit"):') &&
    run.includes('self.stage(number, kind, row, "NEW_SOURCE")'));
  check("full strict source/audit axiom equality",run.includes('observations["compile"] == observations["audit"]'));
  check("all18 exact stages required",run.includes('len(self.stage_records) == 18') &&
    run.includes('all(r["status"] == "PASS" for r in self.stage_records)'));
  check("old28 whole fingerprints preserved",
    run.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())') &&
    run.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
  check("original base25 preserved separately",run.includes('all(final[p] == old for p, old in self.base_parent_snapshot.items())'));
  check("raw export mandatory and failure custody retained",
    run.includes('not self.export_errors and not self.raw_exporter.missing_members') &&
    controller.includes('finally:\n                    self.export("stage", name)') &&
    controller.includes('"partial_object_presence_is_not_acceptance": True'));
  for(const path of ["original18_six.py","helpers/accepted_suppliers.py"])
    check("static Python lexical balance only "+path,inspectPythonLexically(files[path].body));
  check("new supplier helper has no process/network path",
    !/^(?:import|from)\s+(?:subprocess|requests|urllib|socket)\b/m.test(authorityHelper) &&
    !/\b(?:Popen|urlopen)\s*\(/.test(authorityHelper) &&
    !/\.stage\(|\.process\(|\.compiler_observation\(/.test(authorityHelper));
  check("three-supplier authority body matches declared pinned helper",
    same(pin(scope.accepted_suppliers_helper),files["helpers/accepted_suppliers.py"].record));
  check("supplier exact16 input files",supplier.files.length===16 &&
    new Set(supplier.files.map(x=>x.path)).size===16);
  for(const f of supplier.files)check("pinned accepted input "+f.path,
    files[f.path] && same(files[f.path].record,f.record));
  const readRecord=d=>JSON.parse(files[d.path].body);
  const root320=readRecord(supplier.actual320.files.root);
  const peer320=readRecord(supplier.actual320.files.peer);
  const receipt320=readRecord(supplier.actual320.files.acceptance);
  const original320=U.parseLosslessJSON(files[supplier.actual320.files.acceptance.path].body).value;
  check("320 Root and raw admission status",root320.schema===supplier.actual320.root_schema &&
    root320.status===supplier.actual320.root_status &&
    receipt320.schema===supplier.actual320.acceptance_schema &&
    receipt320.status===supplier.actual320.acceptance_status);
  check("320 independent status",peer320.schema===supplier.actual320.peer_schema &&
    peer320.status===supplier.actual320.peer_status);
  for(const [key,value]of Object.entries(supplier.actual320.execution))
    check("320 real execution join "+key,root320[key]===value&&receipt320[key]===value&&peer320.original_execution[key]===value);
  check("320 original parent317 authority",same(receipt320.parent_authority,supplier.base_parent)&&
    root320.original_root317_admission===supplier.base_parent.root_admission_record.git_blob);
  check("320 original acceptance identity",same(pin(root320.original_acceptance),pin(supplier.actual320.files.acceptance)));
  check("320 complete retained25 byte identities",same(pins(receipt320.retained25_objects),supplier.base_parent_objects)&&
    same(root320.parent25_objects,supplier.base_parent_objects));
  for(const [module,record]of Object.entries(original320.retained25_objects))
    check("320 whole original same-epoch fingerprint "+module,
      U.equalLosslessValues(record,original320.final27_objects[module]));
  check("320 complete27/68 authority",same(pins(receipt320.final27_objects),supplier.actual320.final27_objects)&&
    same(root320.final27_objects,supplier.actual320.final27_objects)&&
    same(pins(receipt320.final68_context_records),supplier.actual320.final68_context)&&
    same(root320.final68_context,supplier.actual320.final68_context));
  check("320 exact four original stage identities",same(receipt320.stage_records.map(r=>({
    name:r.name,module:r.module,kind:r.kind,status:r.status,record:pin(r.record)})),supplier.actual320.successful_stage_records));
  check("320 native count scope",same(Object.fromEntries(
    ["source_compiles","parent_replays","object_replays","full_audit_files","full_endpoints","explicit_arguments",
     "new_mathematical_credit","provider_requests_by_component"].map(k=>[k,receipt320[k]])),{
      source_compiles:0,parent_replays:0,object_replays:2,full_audit_files:2,full_endpoints:8,
      explicit_arguments:68,new_mathematical_credit:0,provider_requests_by_component:0}));
  check("320 original NULL keys and no ledger synthesis",receipt320.canonical_keys===null&&
    receipt320.canonical_ledger_written===false&&receipt320.whole_genuine_ledger_changed===false&&
    receipt320.trace_synthesized===false);
  check("320 runtime matches current R95",receipt320.runtime_manifest_sha256===scope.runtime.manifest_sha256&&
    root320.runtime_manifest_sha256===scope.runtime.manifest_sha256&&root320.compiler_sha256===scope.runtime.lean_sha256);
  for(const row of supplier.additional_suppliers.filter(x=>x.authority==="actual320")){
    const module=row.module,raw=receipt320.candidate_modules[module],root=root320.modules[module];
    for(const kind of ["source","audit","object","ilean"])
      check(module+" original "+kind+" identity",same(pin(raw[kind]),pin(root[kind]))&&same(pin(root[kind]),pin(row[kind])));
    check(module+" complete existing full interfaces",same(raw.full_statements,root.full_statements)&&
      same(root.full_statements,row.full_statements));
    check(module+" preserved original capsule",same(pin(raw.original_capsule),pin(root.original_capsule))&&
      same(pin(root.original_capsule),pin(row.capsule)));
    check(module+" genuine scoped object result",raw.status===row.status&&raw.canonical_replay_key===null&&
      raw.ledger_written===false&&raw.trace===null&&raw.new_mathematical_credit===0);
    const cap=readRecord(row.capsule);
    check(module+" capsule complete provenance",cap.schema===row.capsule_schema&&
      cap.run_id===row.capsule_run_id&&cap.stage_id===row.capsule_stage_id&&
      same(cap.files.map(x=>x.path),row.capsule_exact_members));
    for(const [name,kind]of [[row.capsule_object,"object"],[row.capsule_ilean,"ilean"]]){
      const payload=cap.files.filter(x=>x.path===name);
      check(module+" one exact "+kind+" payload",payload.length===1&&payload[0].encoding==="base64");
      const actual=rawIdentity(payload[0].content,"base64");
      check(module+" decoded "+kind+" whole bytes",same(actual,pin(row[kind]))&&
        actual.bytes===payload[0].identity.bytes&&actual.sha256===payload[0].identity.sha256);
    }
  }
  const s65=supplier.accepted65,root65=readRecord(s65.files.root),
    native65=readRecord(s65.files.native),intake65=readRecord(s65.files.intake),
    verify65=readRecord(s65.files.verification),row65=supplier.additional_suppliers.find(x=>x.authority==="accepted65");
  const selected65=root65.targets.find(x=>x.module===s65.module),
    nativeRow65=native65.targets.find(x=>x.module===s65.module);
  check("65 genuine Root/native/intake statuses",root65.schema===s65.root_schema&&root65.status===s65.root_status&&
    native65.schema===s65.native_schema&&native65.status==="passed"&&
    intake65.schema===s65.intake_schema&&intake65.status==="passed");
  check("65 completed prior verification retained without rerun",verify65.status===s65.verification_status&&
    verify65.failed===0&&verify65.root_actual_reproduction_complete_byte_identical===true);
  check("65 real original execution",same(root65.original_run,s65.original_run)&&
    root65.original_run.aggregate==="success"&&native65.source_commit===s65.original_run.head);
  check("65 published receipt/intake identities",same(pin(root65.native_receipt),pin(s65.files.native))&&
    native65.intake_sha256===s65.files.intake.sha256&&verify65.selected_custody===s65.published_commit);
  for(const kind of ["source","audit","object"])
    check("65 exact published "+kind,same(pin(selected65[kind]),pin(row65[kind]))&&
      same(selected65[kind],row65["published_"+kind])&&selected65[kind].commit===s65.published_commit);
  check("65 three original successful native stages",
    same(native65.stages.filter(x=>x.module===s65.module),selected65.stages)&&
    same(selected65.stages,s65.historical_native_stages)&&
    same(selected65.stages.map(x=>x.stage),["compile","official_replay","imported_audit"])&&
    selected65.stages.every(x=>x.status==="passed"&&x.returncode===0&&
      x.postcheck.new_object_hashes[row65.context_object]===row65.object.sha256));
  check("65 original NULL canonical key/trace",nativeRow65.trace_sha256===null&&nativeRow65.canonical_replay_key===null);
  check("65 full source/runtime identity compatibility",same(root65.runtime,native65.runtime)&&
    same(root65.runtime,s65.runtime)&&root65.runtime.inventory.sha256===scope.runtime.manifest_sha256&&
    root65.runtime.compiler_sha256===scope.runtime.lean_sha256&&
    root65.runtime.checker_binary_sha256===scope.runtime.checker_sha256);
  const foundation=intake65.modules.find(x=>x.module===s65.foundation.module);
  check("65 exact original Foundation source/object",foundation.source_bytes===s65.foundation.source.bytes&&
    foundation.source_sha256===s65.foundation.source.sha256&&
    foundation.object_bytes===s65.foundation.object.bytes&&foundation.object_sha256===s65.foundation.object.sha256);
  check("Foundation missingilean not invented",s65.foundation.ilean_present===false&&
    !Object.keys(supplier.merged_parent_context).includes("P196/Foundations/LychrelDigitSums.ilean"));
  check("65 published binary whole file",same(files[row65.object_file.path].record,row65.object)&&
    files[row65.object_file.path].encoding==="base64"&&row65.object.git_blob==="9b16e4c1859095a54460011f993de620ad42e068");
  const expectedContext={...scope.parent_context},expectedObjects={...supplier.base_parent_objects};
  const seen=new Set(Object.keys(expectedObjects));
  for(const row of supplier.additional_suppliers){
    check("accepted supplier dependency order "+row.module,row.imports.every(m=>seen.has(m)));
    seen.add(row.module);
    for(const [path,record]of [[row.context_source,row.source],[row.context_audit,row.audit],
      [row.context_object,row.object],...(row.ilean?[[row.context_ilean,row.ilean]]:[])]){
      check("disjoint merged file "+path,!expectedContext[path]);
      expectedContext[path]=pin(record);
    }
    expectedObjects[row.module]=pin(row.object);
  }
  check("exact28/71 merged context",Object.keys(expectedObjects).length===28&&Object.keys(expectedContext).length===71&&
    same(expectedObjects,supplier.merged_parent_objects)&&same(expectedContext,supplier.merged_parent_context)&&
    same(expectedObjects,scope.merged_parent_objects)&&same(expectedContext,scope.merged_parent_context));
  for(const [path,record]of Object.entries(scope.parent_context))
    check("base60 byte record retained "+path,same(record,scope.merged_parent_context[path]));
  for(const t of targets){
    check("topological new compile order "+t.module,t.imports.every(m=>m==="Std"||seen.has(m)));
    seen.add(t.module);
  }
  check("final34 object set",seen.size===34);
  check("six initial83/final89 file arithmetic",71+6*2===scope.counts.initial_context_files&&
    71+6*3===scope.counts.final_context_files&&scope.counts.final_context_objects===34);
  const nodes=new Map(closure.nodes.map(x=>[x.module,x]));
  check("whole34-node49-edge source cone",nodes.size===34&&
    closure.nodes.reduce((n,r)=>n+r.imports.filter(x=>x!=="Std"&&x!=="Init").length,0)===49);
  for(const node of closure.nodes){
    check("complete selected source closure "+node.module,
      sourceMap[node.module]!==undefined&&same(rawIdentity(sourceMap[node.module]),node.source)&&
      same([...sourceMap[node.module].matchAll(/^import (\S+)$/gm)].map(x=>x[1]),node.imports)&&
      node.imports.every(x=>x==="Std"||x==="Init"||nodes.has(x)));
  }
  check("effective historical two repairs explicit",
    same(scope.historical_source_overlays.map(x=>[x.before.computed_git_blob,x.after.computed_git_blob]),[
      ["85e756170d855889076d8d7137ebfc0e48f68d35","d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd"],
      ["33b56d8917311374d2ce15a77902f8bb61eccda6","829795348d9a806c05d88c48f8745f137b978ae3"]]));
  const inverse=input.inverse;
  check("complete44 inverse pairs79 stages",inverse.pairs.length===44&&inverse.counts.files===44&&
    inverse.pairs.reduce((n,p)=>n+p.stages.length,0)===79);
  let positions=0;
  for(const pair of inverse.pairs){
    let body=source(pair.before_ref),before=body;
    if(pair.encoding==="base64"){
      check("literal binary creation "+pair.path,pair.stages.length===1&&
        pair.stages[0].positions.length===1&&pair.stages[0].positions[0].at===0&&before==="");
      body=source(pair.after_ref);
      positions++;
      check("binary whole inverse "+pair.path,same(input.pool[pair.after_ref].record,pair.after_record));
    } else {
      for(const stage of pair.stages)for(const p of stage.positions){
        const oldText=source(p.old_ref),newText=source(p.new_ref);
        check("forward exact span "+pair.path+" / "+stage.label,body.slice(p.at,p.at+oldText.length)===oldText);
        body=body.slice(0,p.at)+newText+body.slice(p.at+oldText.length);
        positions++;
      }
    }
    check("full forward final body "+pair.path,body===source(pair.after_ref)&&body===files[pair.path].body);
    if(pair.encoding!=="base64"){
      for(const stage of [...pair.stages].reverse())for(const p of [...stage.positions].reverse()){
        const oldText=source(p.old_ref),newText=source(p.new_ref);
        check("inverse exact span "+pair.path+" / "+stage.label,body.slice(p.at,p.at+newText.length)===newText);
        body=body.slice(0,p.at)+oldText+body.slice(p.at+newText.length);
      }
      check("full inverse before body "+pair.path,body===before);
    }
    check("whole inverse selected identity "+pair.path,
      same(pair.after_record,files[pair.path].record)&&same(pair.before_record,input.pool[pair.before_ref].record));
  }
  check("exact79 inverse positions",positions===79&&inverse.counts.positions===79);
  check("all38 required runtime source inputs",
    readClosure.required_repository_file_count===38&&readClosure.required_repository_files.length===38&&
    new Set(readClosure.required_repository_files.map(r=>r.path)).size===38&&
    readClosure.required_repository_files.every(r=>{
      const path=r.path.slice(readClosure.all_publication_paths_below.length+1);
      return files[path]&&same(files[path].record,r.record);
    }));
  check("no current execution/provider/native claim",
    contract.operations_performed.python_parse_or_execution===false&&
    contract.operations_performed.lean_compile===false&&
    contract.operations_performed.accepted_replay===false&&
    contract.operations_performed.original_provider_calls===0&&
    contract.operations_performed.reference_changes===0&&
    input.native_execution===null&&input.current_carrier===null&&input.original_operations_repeated===false);
  check("no new outer host or activation",contract.outer_host_contract.new_host_authored===false&&
    contract.outer_host_contract.selected_current_carrier===null&&
    contract.outer_host_contract.new_base===null&&contract.outer_host_contract.new_run===null&&
    contract.outer_host_contract.new_job===null&&
    input.files.every(f=>!f.path.includes(".github/workflows/")));
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-original18-six-source-author-checks-v1",
    status:failed.length?"FAIL_SOURCE_DATA":"PASS_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND",
    passed:checks.length-failed.length,failed:failed.length,
    scope:{modules:6,full_endpoints:8,explicit_arguments:114,native_stages:18,
      base_objects:25,base_files:60,merged_objects:28,merged_files:71,final_objects:34,final_files:89},
    complete_files:44,complete_source_nodes:34,complete_source_edges:49,
    inverse:{pairs:44,stages:79,positions:79},
    python_ast_or_execution:false,native_execution:false,accepted_proof_execution:false,
    provider_requests:0,reference_updates:0,inherited_verifiers_reexecuted:false,checks};
}
