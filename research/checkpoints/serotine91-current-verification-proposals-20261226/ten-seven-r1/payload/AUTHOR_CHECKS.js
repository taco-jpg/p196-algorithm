function verifyNative15Controller(H,assembled,built,base,facts,sourceBinding,oldBinding,oldSources,simulation,allowlist,originalContextReportRaw,sourceReportRaw){
  const checks=[],P=raw=>H.pinText(raw),J=x=>JSON.stringify(x),S=x=>JSON.stringify(x,null,2)+"\n";
  const ok=(value,name)=>{if(!value)throw Error(name);checks.push(name);};
  const eq=(a,b,name)=>ok(J(a)===J(b),name);
  const files=assembled.files,input=built.input,old=oldBinding.object,source=sourceBinding.spec;
  function strip(src){
    let out="",i=0,depth=0;
    while(i<src.length){
      const tokens=depth?["/-","-/"]:["/-","--",'"'];let j=src.length,token=null;
      for(const t of tokens){const k=src.indexOf(t,i);if(k>=0&&(k<j||(k===j&&t<token))){j=k;token=t;}}
      const chunk=src.slice(i,j);out+=depth?(chunk.match(/\n/g)||[]).join(""):chunk;
      if(token===null)break;i=j+token.length;
      if(token==="/-")depth++;else if(depth)depth--;else if(token==='"'){
        out+='""';const m=src.slice(j).match(/^"(?:\\.|[^"\\])*"/s);i=m?j+m[0].length:src.length;
      }else{const end=src.indexOf("\n",i);i=end<0?src.length:end;}
    }return out;
  }
  const imports=s=>[...strip(s).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const funcs=s=>{const a=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
  function block(s,a,z){const i=s.indexOf(a),j=s.indexOf(z,i);ok(i>=0&&j>i,"Exact span delimiters: "+a.trim());return s.slice(i,j);}
  function audit(row){return row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join("");}
  const exactScope={new_module_count:15,new_endpoint_count:19,new_native_processes:45,old_module_count:43,old_native_processes:0,project_import_closure_count:58};
  eq(input.scope,exactScope,"Exact authorized15/full19/45/old43/closure58 scope");
  eq(input.modules.map(r=>r.module),source.module_order,"Exact current source order");
  eq(input.modules.map(r=>r.endpoints.length),[1,3,3,1,1,1,1,1,1,1,1,1,1,1,1],"Exact full19 endpoint vector");
  eq(input.dependencies,old.dependencies,"Verbatim accepted dependency map");
  eq(input.source_origins,sourceBinding.source_origins,"Exact current source/review origins");
  ok(Object.keys(input.dependencies).length===43&&new Set(source.module_order).size===15,"Distinct43-old/15-new inventories");
  ok(source.module_order.every(n=>!Object.hasOwn(old.dependencies,n)),"No accepted dependency is recompiled as a new target");
  ok(Object.keys(old.evidence).length===216&&assembled.old_source_map.length===43,"Complete216 original evidence and43 source texts");
  eq(P(files["ACCEPTED_CONTEXTS.json"]),oldBinding.pin,"Frozen original-context authority pin");
  eq(P(files["SOURCE_AUTHORITIES.json"]),sourceBinding.pin,"Frozen current-source authority pin");
  const actualOld=JSON.parse(originalContextReportRaw),actualSource=JSON.parse(sourceReportRaw);
  ok(P(originalContextReportRaw).git_blob==="5524e3518cf1b9807d3a5ac1f2e0064fe94c2ad0"&&actualOld.check_count===1652&&actualOld.checks.length===1652,"Actual reproduced original-context1652 report");
  ok(actualSource.status==="PASS_EXACT_CURRENT_SOURCE_REVIEW_BINDINGS"&&actualSource.check_count===631,"Actual current-source631 report");
  eq(actualOld.original_context_groups,simulation.expected_receipts.context.original_context_groups,"Original-context validator and hosted projection agree");
  ok(actualOld.object_bodies_read_by_author===0&&actualOld.old_native_processes===0,"No old original objects reacquired or executed");
  const sources={},graph={};
  for(const entry of assembled.old_source_map){
    const raw=files[entry.path],expected=old.materials[entry.module].material[".lean"];
    eq(P(raw),{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob},"Exact accepted source identity: "+entry.module);
    ok(raw===oldSources[entry.module].raw,"Whole cached accepted source retained: "+entry.module);
    sources[entry.module]=raw;graph[entry.module]=imports(raw).filter(n=>n.startsWith("P196."));
  }
  const available=new Set(old.semantic_order),allEndpoints=[],seenReviews=new Set();
  for(let i=0;i<input.modules.length;i++){
    const row=input.modules[i],item=source.modules[i],short=row.module.split(".").pop();
    const raw=files["sources/"+short+".lean.txt"],araw=files[row.audit_path];
    eq(P(raw),item.source,"Exact new source: "+row.module);
    eq(P(araw),item.audit,"Exact full audit: "+row.module);
    eq(imports(raw),row.imports,"Literal source imports: "+row.module);
    eq(imports(araw),[row.module],"Literal full audit import: "+row.module);
    ok(araw===audit(row),"Literal expanded full audit reconstruction: "+row.module);
    ok(row.type_examples.length===row.endpoints.length&&row.audit_layout==="batched"&&row.audit_query_order==="examples_then_queries","Complete frozen type examples and query order: "+row.module);
    ok([...strip(araw).matchAll(/^(?:example(?:\s|:)|example$)/gm)].length===row.endpoints.length,"Full intended type example count: "+row.module);
    const active=strip(raw);
    ok(!/(^|[^\p{L}\p{N}_.'\u2032])(sorry|admit|native_decide)(?![\p{L}\p{N}_'\u2032])/u.test(active)&&! /^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s/m.test(active),"No new admitted or custom-axiom source: "+row.module);
    ok(!/(^|[^\p{L}\p{N}_.'\u2032])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\p{L}\p{N}_'\u2032])/u.test(active),"No new native/meta bypass source: "+row.module);
    graph[row.module]=row.imports.filter(n=>n.startsWith("P196."));
    ok(graph[row.module].every(n=>available.has(n)),"Topological new-source order: "+row.module);
    available.add(row.module);sources[row.module]=raw;allEndpoints.push(...row.endpoints);
    eq(row.source_origin,input.source_origins[row.module],"Current source origin row: "+row.module);
    ok(row.original_source_commit===null,"No source packet mislabeled as a commit: "+row.module);
    for(const review of item.reviews){eq(P(files[review.file]),review.pin,"Exact independent review body: "+row.module+" "+review.pin.git_blob);seenReviews.add(review.pin.git_blob);}
  }
  ok(allEndpoints.length===19&&new Set(allEndpoints).size===19&&seenReviews.size===18,"Exact19 distinct full endpoints and18 independent reviews");
  const visited=new Set(),stack=[...source.module_order];
  while(stack.length){const name=stack.pop();if(visited.has(name))continue;ok(Object.hasOwn(sources,name),"Source supplied for reached import: "+name);visited.add(name);stack.push(...graph[name]);}
  eq([...visited].sort(),[...source.module_order,...old.semantic_order].sort(),"Actual complete58-source semantic closure");
  ok(old.validation_only_source_modules.length===7&&old.validation_only_source_modules.every(n=>!visited.has(n)),"Seven historical modules remain validation-only");
  for(const [path,p]of Object.entries(old.evidence))eq(P(files[path]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},"Frozen original evidence body: "+path);
  const copied=simulation.expected_receipts.copies.files;
  ok(copied.length===91&&copied.filter(x=>x.suffix===".lean").length===43&&copied.filter(x=>x.suffix===".olean").length===43&&copied.filter(x=>x.suffix===".trace").length===5,"Exact91 copied materials:43 sources/43 objects/5 traces");
  for(const item of copied){const p=old.materials[item.module].material[item.suffix];eq({bytes:item.bytes,sha256:item.sha256,git_blob:item.git_blob},{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},"Copied-material receipt identity: "+item.module+item.suffix);}
  const gate=files[facts.driver],prep=files[facts.preparer],oldGate=base["eight_six_incoming_gate.py"],oldPrep=base["prepare_eight_six.py"];
  const nstart='            records.append(h.run_stage("compile"',nend='            axioms = h.parse_axioms';
  const native=block(gate,nstart,nend);
  ok(native===block(oldGate,nstart,nend),"Byte-identical inherited native stage calls");
  eq(P(native),{bytes:686,sha256:"dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5",git_blob:"d710b30e5b33686c0fdab07a1006b7f6aaa08aca"},"Exact686-byte native span");
  for(const path of["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])ok(files[path]===base[path],"Whole unchanged protected helper: "+path);
  const engine=files["successor_gate.py"],ef=funcs(engine),gf=funcs(gate),ogf=funcs(oldGate),pf=funcs(prep),opf=funcs(oldPrep);
  eq(P(engine),{bytes:29007,sha256:"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6",git_blob:"1168180f307e7f4dd05e81a8a07198923e75fbac"},"Exact29007-byte accepted stage engine");
  eq(P(ef.run_stage.trimEnd()+"\n"),{bytes:2118,sha256:"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2",git_blob:"3c2e6b3470bc02babcb41ac9e3ed7653fb22d9a7"},"Exact2118-byte actual run_stage");
  for(const name of["digest","load","expected_audit"])ok(gf[name]===ogf[name],"Unchanged driver helper: "+name);
  for(const name of Object.keys(opf).filter(n=>n!=="main"))ok(pf[name]===opf[name],"Unchanged preparer helper: "+name);
  ok(engine.includes('mem_bytes=8*1024**3')||/8\s*\*\s*1024\s*\*\*\s*3/.test(engine)||engine.includes("8589934592"),"Original8GiB limit present");
  ok(engine.includes("1200")&&gate.includes('LEAN_NUM_THREADS="1"')&&native.includes('"-DwarningAsError=true", "-j1"'),"Strict1200s/thread1/warnings-as-errors policy");
  ok(gate.includes('h.NATIVE_PROCESSES == 45')&&gate.includes('result["native_processes"] == 3'),"Exactly45 total/3 per-target new native stages");
  ok(gate.includes('h.require(not obj.exists(), "New target object must be absent")')&&gate.includes('h.require(obj.is_file(), "Compilation produced no object")'),"No new preexisting object or missing compile object accepted");
  ok(gate.includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")')&&gate.includes('h.check_snapshots(snapshots)')&&gate.includes('h.validate_runtime(args, control)'),"Same-object/snapshot/runtime post-stage guards preserved");
  ok(gate.includes('"accepted_prior_targets": [')&&gate.includes('for item in accepted')&&gate.includes('"failed_module": current')&&gate.includes('"Only separately completed module results retain acceptance"'),"Ordered accepted prefix and exact failures preserved");
  ok(prep.includes("'Payload membership differs'")&&prep.includes("set(manifest['files'])|{'payload_manifest.json'}")&&prep.includes("'Fresh output required'"),"Strict payload membership and fresh preparation output");
  ok(prep.includes("raw=fetch(descriptor)")&&prep.includes("old_adapter.make_copy_receipt")&&prep.includes("old_adapter.validate_contexts"),"Actual hosted copied bytes must satisfy full original receipt validation");
  ok(prep.includes("source_adapter.validate_sources")&&gate.includes("source_adapter.validate_sources"),"Both preparation and driver validate complete current source review chain");
  ok(prep.includes("'schema']=='p196-r91-q5-whole-parent-fifteen-input-v1'")||prep.includes("spec['schema']=='p196-r91-q5-whole-parent-fifteen-input-v1'"),"Exact current input schema");
  ok(prep.includes("raise")&&prep.includes("copied_old_blobs=copied")&&prep.includes("native_processes=0"),"Preparation failures preserve copied-material evidence without native");
  for(const helper of["accepted_context_binding.py","source_authority_binding.py"]){
    const raw=files[helper];
    ok(!/\b(subprocess|urllib|requests|os\.system|os\.exec|os\.spawn|socket|eval|exec)\s*[.(]/.test(raw),"Data-only helper has no process/network/ref execution: "+helper);
    ok(!raw.includes("run_stage(")&&!/\bNATIVE_PROCESSES\s*=(?!=)/.test(raw),"Data helper cannot launch or reset native counters: "+helper);
  }
  ok(files["accepted_context_binding.py"].includes('parse_axioms(raw(staged["log_file"]).decode(), row["endpoints"])'),"Original axiom checks reuse unchanged real parser");
  ok(files["accepted_context_binding.py"].includes('original_approval["corrected_publisher_executed"] is False')&&files["accepted_context_binding.py"].includes('correction["old_literal"][1:] == correction["new_literal"]'),"Original17 failed publisher and one-literal recovery remain explicit");
  ok(files["accepted_context_binding.py"].includes('approval["original_log_requests"] == 2')&&files["accepted_context_binding.py"].includes('approval["original_log_bytes_acquired"] == 0')&&files["accepted_context_binding.py"].includes('approval["original_archive_acquisitions"] == 1'),"Original Q5 absent joblog and sole actual archive provenance retained");
  ok(files["accepted_context_binding.py"].includes('approval["checks_passed"] == 143 and len(approval["checks"]) == 145'),"Original143-declared/145-actual documentation preserved");
  ok(files["source_authority_binding.py"].includes('gap["historical_307_plus_24_raw_recovered"] is False')&&files["source_authority_binding.py"].includes("00451b247b10efbb4ee48a53311369960f7c7669"),"Current fresh Q4 review resolves gap without fabricated old review");
  const be=funcs(base["export_console_evidence.py"]),ce=funcs(files["export_console_evidence.py"]);
  for(const name of["sha256","line","regular_bytes","frames"])ok(be[name]===ce[name],"Exact exporter byte/framing helper: "+name);
  ok(ce.main===be.main.replace('"old_foundation_bodies_exported": False,\n','"old_foundation_bodies_exported": False,\n        "old_accepted_source_object_bodies_exported": False,\n'),"Exporter main changes only explicit old-body exclusion metadata");
  ok(allowlist.length===242&&new Set(allowlist.map(x=>x[0])).size===242,"Exact242 unique literal console members");
  const exporter=files["export_console_evidence.py"];
  ok(exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&exporter.includes("CHUNK_BYTES = 32768")&&exporter.includes("FOOTER_RESERVE_BYTES = 262144"),"Bounded original console/framing limits and fixed footer reserve");
  for(const [path,limit]of allowlist){ok(path.startsWith(facts.namespace+"-")&&!path.includes("..")&&!path.startsWith("/")&&Number.isSafeInteger(limit)&&limit>0,"Safe fixed evidence allowlist member: "+path);}
  ok(allowlist.filter(x=>x[0].endsWith(".olean")).length===15&&allowlist.filter(x=>x[0].endsWith(".trace")).length===15,"Only15 new object/trace pairs are allowlisted");
  ok(allowlist.every(([path])=>!old.semantic_order.some(n=>path.endsWith(n.replaceAll(".","/")+".lean")||path.endsWith(n.replaceAll(".","/")+".olean")||path.endsWith(n.replaceAll(".","/")+".trace"))),"Old accepted source/object/trace bodies excluded from console export");
  const template=files["workflow.template.yml"];
  ok(template.includes("contents: read\n  actions: read")&&!template.includes("contents: write")&&!template.includes("pull-requests:"),"Read-only hosted repository permissions");
  ok(template.includes("defaults:\n  run:\n    shell: bash")&&template.includes("cancel-in-progress: false")&&template.includes("timeout-minutes: 210"),"Explicit bash/fixed noncanceling210-minute job");
  ok(template.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&template.includes("persist-credentials: false")&&template.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),"Exact accepted checkout/upload implementations");
  ok(template.includes("/actions/artifacts/17786433755/zip")&&template.includes("sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown \"$USER\" /workspace/scratch/ffba608bf883"),"Unchanged runtime artifact and narrowly authorized destination setup");
  ok(!/git\s+(?:push|commit)|gh\s+|workflow_dispatch|continue-on-error|sudo chown[^\n]*-R/.test(template),"No ref publication/manual dispatch/error bypass/broad ownership change");
  ok((template.match(/__PAYLOAD_MANIFEST_SHA256__/g)||[]).length===1&&(template.match(/__PREPARED_CONTROL_SHA256__/g)||[]).length===3,"Exact deterministic workflow substitutions");
  ok(template.includes("if: always()\n        uses: actions/upload-artifact")&&template.includes("retention-days: 30"),"Complete success/failure originals uploaded unchanged");
  for(const entry of assembled.baseline_map)eq(P(files[entry.current_path]),entry.pin,"Complete baseline body retained: "+entry.original_path);
  ok(assembled.recipes.length===19&&assembled.baseline_map.length===168,"Exact19 reversible control recipes and168 baseline bodies");
  eq(P(simulation.raw),simulation.pin,"Deterministic prepared control identity");
  eq(JSON.parse(simulation.raw),simulation.control,"Prepared control exact JSON projection");
  eq(simulation.control.modules,input.modules,"Prepared15 current source rows");
  eq(simulation.control.dependencies,input.dependencies,"Prepared43 exact original dependency identities");
  eq(simulation.control.source_origins,input.source_origins,"Prepared independent source authorities");
  ok(Object.keys(simulation.files).length===397,"Exact397 prepared files before control");
  ok(Object.keys(simulation.files).filter(n=>n.endsWith(".olean")).length===43&&Object.keys(simulation.files).filter(n=>n.endsWith(".trace")).length===5,"Prepared old object/trace counts only");
  for(const[path,raw]of Object.entries(simulation.text_bodies))eq(simulation.files[path],{bytes:P(raw).bytes,sha256:P(raw).sha256},"Deterministic exact staged text: "+path);
  ok(simulation.simulation.Python_executed===false&&simulation.simulation.Lean_executed===false&&simulation.simulation.actual_old_binary_bodies_read===false,"No hosted/native/binary execution implied by static projection");
  const nonints=[];function nums(v,p){if(typeof v==="number"&&!Number.isSafeInteger(v))nonints.push(p);else if(v&&typeof v==="object")for(const[k,x]of Object.entries(v))nums(x,p+"/"+k);}nums(simulation.control,"");
  ok(nonints.length===0,"Prepared JSON projection has no float-format ambiguity");
  for(const[path,raw]of Object.entries(files)){ok(typeof raw==="string"&&path.length>0&&!path.startsWith("/")&&!path.split("/").some(p=>p==="."||p==="..")&&!path.includes("\\")&&!path.includes("\0"),"Safe exact payload member: "+path);}
  return {schema:"p196-r91-native15-author-controller-review-v1",status:"PASS_COMPLETE_CONCRETE_FIFTEEN_CONTROLLER_STATIC_AND_DATA_CHECKS",
    author:"verification_route",independent_review:false,check_count:checks.length,checks,
    scope:exactScope,prepared_control:simulation.pin,prepared_members:Object.keys(simulation.files).length,
    source_validation:P(sourceReportRaw),original_context_validation:P(originalContextReportRaw),
    baseline_controller:"9d21002361f7cec96d9f076310cf336e46ec4bc4",retained_baseline_bodies:168,recipes:assembled.recipes.length,
    native_span:P(native),engine:P(engine),run_stage:P(ef.run_stage.trimEnd()+"\n"),
    full_current_source_order:source.module_order,semantic_old_order:old.semantic_order,
    validation_only_modules:old.validation_only_source_modules,actual_import_graph:graph,
    limitations:{Python_executed:false,AST_executed:false,Lean_or_checker_executed:false,
      generated_preparer_executed:false,old_binary_bodies_read:false,provider_original_acquisitions:0,ref_mutations:0,
      hosted_actual91_material_fetch_and_hash_required:true,independent_controller_review_pending:true,
      full_original_uploaded_archive_authoritative:true,console_budget_can_omit_late_new_objects:true}};
}
