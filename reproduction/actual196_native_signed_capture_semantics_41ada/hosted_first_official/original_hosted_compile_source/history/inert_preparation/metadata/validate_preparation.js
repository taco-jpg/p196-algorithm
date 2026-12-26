"use strict";
return function validatePreparation(I,H) {
  const checks = [];
  function check(name, ok, detail) {
    checks.push({name,pass:ok === true,...(detail === undefined ? {} : {detail})});
    if (ok !== true) throw new Error("Metadata check failed: " + name);
  }
  const eq=(a,b)=>JSON.stringify(H.canonical(a))===JSON.stringify(H.canonical(b));
  const data=path=>JSON.parse(I.current[path]);
  const source=data("reference/signed_source/import_inventory.json");
  const pairDoc=data("data/known_required_pairs.json");
  const pairs=pairDoc.modules, byName=Object.fromEntries(pairs.map(r=>[r.module,r]));
  const lookup="P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture";
  const numeric="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause";
  const target="P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSignedCaptureSemantics";
  const root="/workspace/scratch/41adaf5a294f/";
  check("source byte identity",eq(H.identity(I.current["reference/signed_source/NativeSignedCaptureSemantics.lean"]),{
    bytes:13047,git_blob:"1ff04f27cb357748418b12fa3a096edfdea6981f",
    sha256:"a8ef2b36534cb3f9dcccf454d4a49dc51536fd586d26ef116c3ba4a11b3855f4"}));
  check("historical 89 plus one",source.accepted_import_module_count===89&&
    source.pending_import_module_count===1&&source.all_import_module_count===90&&
    source.target_closure_module_count===91&&source.pending_modules[0].module===lookup);
  check("exact two direct imports",eq(source.direct_p196_imports,[lookup,numeric]));
  check("90 unique prospective pairs",pairs.length===90&&Object.keys(byName).length===90&&!(target in byName));
  const rootApi=data("reference/root_signed_source_api.json");
  check("genuine unchanged Root source/API",rootApi.status==="PASS_NATIVE_SIGNED_CAPTURE_SEMANTICS_SOURCE_API"&&
    rootApi.reviewed_commit==="ee270bd6beb72b5d0f2fea0bba8085a7bb723b9f"&&
    rootApi.source_sha256===source.source.sha256&&rootApi.source_bytes===13047&&
    rootApi.accepted_import_module_count===89&&rootApi.pending_import_module_count===1&&
    rootApi.all_import_module_count===90&&rootApi.complete_target_closure===91&&rootApi.root_source_checks_pass===true);
  const full=data("reference/numeric/root_full_acceptance.json"), primary=data("reference/numeric/actual_full_primary.json");
  check("Numeric FULL acceptance identity",full.status==="PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE"&&
    full.all_checks_pass===true&&full.primary_sha256===H.identity(I.current["reference/numeric/actual_full_primary.json"]).sha256);
  check("Numeric real array schema",Array.isArray(primary.incomplete_modules)&&primary.incomplete_modules.length===0);
  check("Numeric 85 plus target",Object.keys(primary.accepted_module_pins).length===85&&
    primary.accepted_dependency_modules===85&&primary.logical_module_count===86&&primary.modules.length===1&&
    primary.modules[0].module===numeric&&eq(full.module,primary.modules[0]));
  const union=JSON.parse(JSON.stringify(primary.accepted_module_pins));
  union[numeric]={source:primary.modules[0].source_sha256,object:primary.modules[0].object_sha256};
  const lookupInventory=data("reference/signed_source/reference/lookup/import_inventory.json");
  check("Lookup historical repaired inventory",lookupInventory.modules.length===31&&
    lookupInventory.accepted_import_module_count===31&&lookupInventory.pending_import_module_count===0&&
    lookupInventory.source.sha256==="2ac1897d7200a2a21c3df329ac954d16124247b04854e12131962beef511adfb");
  let common=0;
  for(const row of lookupInventory.modules){
    const pin={source:row.source_sha256,object:row.object_sha256};
    if(union[row.module]){common++;check("overlap "+row.module,eq(union[row.module],pin));}
    union[row.module]=pin;
  }
  check("exact accepted union89",Object.keys(union).length===89&&common===28);
  check("source89 preserves union",eq(Object.fromEntries(source.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}])),union));
  const strict=data("reference/lookup_strict/root_strict_adoption.json");
  const receipt=data("reference/lookup_strict/compile_receipt.json"), report=data("reference/lookup_strict/compiled_only_report.json");
  check("Lookup strict only",strict.status==="ACCEPTED_STRICT_COMPILE_ONLY_OFFICIAL_PENDING"&&
    strict.strict_compilation_adopted===true&&strict.full_kernel_acceptance===false&&strict.official_replays===0&&
    strict.source_commit==="65fc6d30d22512894ac2e7cc45c9951876efb1d4"&&
    strict.run_id===51952887336&&strict.job_id===160628530165&&strict.attempt===1&&
    strict.accepted_imports===31&&strict.total_closure===32&&strict.protected_inputs===82&&strict.original_intake_closed===true);
  check("Lookup original receipt binding",strict.compile_receipt_sha256===H.identity(I.current["reference/lookup_strict/compile_receipt.json"]).sha256&&
    receipt.status==="COMPILER_SUCCESS"&&receipt.returncode===0&&
    receipt.source_sha256===byName[lookup].source_sha256&&receipt.object_sha256===byName[lookup].object_sha256&&
    receipt.object_bytes===764320&&Object.keys(receipt.protected_inputs_before).length===82&&
    eq(receipt.protected_inputs_before,receipt.protected_inputs_after)&&receipt.protected_inputs_unchanged===true);
  check("Lookup published report binding",strict.compile_report_sha256===H.identity(I.current["reference/lookup_strict/compiled_only_report.json"]).sha256&&
    report.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&report.accepted_dependencies===31&&report.full_kernel_acceptance===false&&
    Object.keys(report.complete_closure).length===32);
  for(const row of lookupInventory.modules)
    check("actual Lookup imported pair "+row.module,eq(report.complete_closure[row.module],{
      source:row.source_sha256,object:row.object_sha256}));
  check("actual Lookup object pair",eq(report.complete_closure[lookup],{
    source:byName[lookup].source_sha256,object:byName[lookup].object_sha256}));
  union[lookup]=report.complete_closure[lookup];
  const locators=data("data/known_content_locators.json").contents;
  const donorNumeric=JSON.parse(I.donors.numeric),donorLookup=JSON.parse(I.donors.lookup);
  for(const row of pairs){
    check("required pair "+row.module,eq(union[row.module],{source:row.source_sha256,object:row.object_sha256}));
    for(const kind of ["source","object"]){
      const sha=row[kind+"_sha256"],c=locators[sha];
      check("locator bytes "+row.module+"/"+kind,c.sha256===sha&&c.bytes===row[kind+"_bytes"]);
      check("canonical path "+row.module+"/"+kind,row[kind]==="anchored_successor_normalization/native/lean/"+
        row.module.replaceAll(".","/")+(kind==="source"?".lean":".olean"));
      check("retained locator origin "+row.module+"/"+kind,eq(c,donorNumeric.contents[sha])||
        eq(c,donorLookup.contents[sha])||(row.module===lookup&&c.kind==="git_blob"&&
        c.blob===row[kind+"_git_blob"]&&c.repository==="taco-jpg/p196-algorithm"));
    }
    for(const imported of row.direct_p196_imports)check("closed import graph "+row.module+" -> "+imported,imported in byName);
  }
  const reached=new Set(),active=new Set();
  function visit(name){
    check("acyclic dependency visit "+name,!active.has(name));
    if(reached.has(name))return;
    active.add(name);
    for(const child of byName[name].direct_p196_imports)visit(child);
    active.delete(name);reached.add(name);
  }
  visit(lookup);visit(numeric);
  check("exact reachable 90 imports",reached.size===90&&pairs.every(r=>reached.has(r.module)));
  const req=data("data/future_requirements.template.json"), ev=data("data/evidence_alias_template.json");
  check("201 prospective inputs",req.destinations.length===201&&new Set(req.destinations.map(r=>r.path)).size===201&&
    req.required_paths===201&&ev.evidence_paths===19&&ev.source_object_paths===180&&ev.tool_paths===2);
  check("202 compile protections after target source",ev.prospective_compile_protection_entries===202);
  check("eight deliberately unbound metadata hashes",req.destinations.filter(r=>r.sha256===null).length===8);
  check("no target source or object in prior input map",!req.destinations.some(r=>r.path.endsWith("/NativeSignedCaptureSemantics.lean")||
    r.path.endsWith("/NativeSignedCaptureSemantics.olean")));
  check("fresh artifact set",eq(req.artifacts,donorNumeric.artifacts)&&
    eq(req.artifacts.map(r=>r.artifact_id),[17786433755,17789011542,17794383142]));
  check("original runtime pins unchanged",eq(req.runtime,donorLookup.runtime));
  const checkout=data("data/known_checkout_payload_index.json");
  const git={};
  for(const c of Object.values(locators)){
    const g=c.kind==="git_blob"?c:c.carrier;
    if(g)git[g.sha256]={sha256:g.sha256,git_blob:g.blob,bytes:g.bytes};
  }
  check("118 known checkout source/object carriers",checkout.entries.length===118&&
    eq(checkout.entries,Object.values(git).sort((a,b)=>a.sha256.localeCompare(b.sha256))));
  check("known checkout sum and maximum",checkout.total_payload_bytes===15746590&&checkout.maximum_payload_bytes===3154488);
  const gzip=Object.values(locators).filter(r=>r.kind==="gzip_decode");
  check("one exact retained gzip carrier",gzip.length===1&&gzip[0].carrier.blob==="2fb014886f2b6db9cd0e187350fdfb1e6f000294");
  let opCount=0,subCount=0;
  for(const d of I.derivations){
    let raw=I.baseline[d.path];
    check("derivation parent "+d.path,eq(H.identity(raw),d.parent));
    for(const op of d.steps){
      check("step input "+d.path+"/"+opCount,eq(H.identity(raw),op.input));
      check("nonempty bounded replacement "+d.path+"/"+opCount,typeof op.before==="string"&&op.before.length>0&&
        op.count>0&&op.positions.length===op.count&&op.after_positions.length===op.count);
      check("exact literal count "+d.path+"/"+opCount,raw.split(op.before).length-1===op.count);
      for(let j=op.positions.length-1;j>=0;j--){
        const at=op.positions[j];
        check("forward literal "+d.path+"/"+opCount+"/"+j,raw.slice(at,at+op.before.length)===op.before);
        raw=raw.slice(0,at)+op.after+raw.slice(at+op.before.length);
      }
      check("step output "+d.path+"/"+opCount,eq(H.identity(raw),op.output));
      opCount++;subCount+=op.count;
    }
    check("exact derived template "+d.path,raw===I.templates[d.path]&&eq(H.identity(raw),d.current));
    for(const op of d.steps.slice().reverse()){
      for(let j=op.after_positions.length-1;j>=0;j--){
        const at=op.after_positions[j];
        check("inverse literal "+d.path+"/"+j,raw.slice(at,at+op.after.length)===op.after);
        raw=raw.slice(0,at)+op.before+raw.slice(at+op.after.length);
      }
    }
    check("lossless exact inverse "+d.path,raw===I.baseline[d.path]);
  }
  check("seven exact derivatives",I.derivations.length===7&&opCount===80&&subCount===134);
  const co=I.templates["run_first_compile.py"],rest=I.templates["restore_inputs.py"],harness=I.templates["compile_source/harness/compile_new_module.py"];
  for(const endpoint of rootApi.ordered_endpoints)check("current endpoint literal "+endpoint,co.includes(endpoint));
  check("both current source byte checks",co.split("plan['source_sha256'], 13047").length-1===2);
  check("same compiler limits",harness.includes("resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))")&&harness.includes('"-j1"')&&
    harness.includes('"-DwarningAsError=true"')&&harness.includes('262144'));
  check("FULL gate precedes provider context",co.indexOf("lookup_full = require_lookup_full")<co.indexOf("provenance = context("));
  check("provider API helper unchanged",I.unchanged.api===true);
  check("bound gate blocks unresolved FULL",co.includes("need(plan['lookup_full_acceptance_pending'] is False"));
  check("restorer supports retained gzip",rest.includes("elif kind == 'gzip_decode':")||rest.includes("if kind == 'gzip_decode':"));
  check("restorer read-only checkout checks retained",rest.includes("os.O_NOFOLLOW")&&rest.includes("git_h.hexdigest() == row['blob']"));
  const protocol=data("owned_stdout_contract.json");
  check("23 roles and unchanged bounds",protocol.role_count===23&&protocol.ordered_roles.length===23&&
    protocol.maximum_file_bytes===4194304&&protocol.maximum_total_bytes===16777216&&protocol.chunk_bytes===3072&&
    protocol.maximum_original_utf8_bytes===67108864&&protocol.decoder_source===null);
  check("producer raw pin",eq({...protocol.producer,path:undefined}, {...H.identity(I.templates["print_retained_diagnostics.py"]),path:undefined}));
  const future=data("future_lookup_full.unbound.json");
  check("all FULL actual slots remain null",future.full_acceptance_pending===true&&
    ["actual_full_acceptance","actual_full_primary","actual_official_receipt","actual_invocation_receipt",
      "actual_official_report","actual_independent_full_review","actual_full_schemas","actual_full_status_selectors",
      "actual_full_root_field_selectors","actual_full_primary_field_selectors","actual_full_source_commit",
      "actual_full_run_id","actual_full_job_id","actual_full_attempt"].every(k=>future[k]===null));
  const contract=data("preparation_contract.json");
  check("preparation cannot authorize execution",contract.execution_authorized===false&&
    contract.final_operations_freeze_pending===true&&contract.final_independent_operations_review_pending===true&&
    contract.activation_dispatch===null&&contract.workflow_activation===null);
  check("no source, original or proof invocation",["python_calls","lean_calls","parser_calls","fixture_calls","subject_calls",
    "decoder_calls","proof_calls","original_log_calls","original_artifact_calls","ref_mutations"].every(k=>contract[k]===0));
  return {schema:"p196-signed-capture-compile-preparation-metadata-result-v1",
    status:"PASS_INERT_COMPILE_PREPARATION_METADATA_LOOKUP_FULL_PENDING",
    checks:checks.length,all_checks_pass:true,records:checks,source_derivatives:7,
    exact_operations:opCount,exact_substitutions:subCount,accepted_imports:89,pending_imports:1,
    required_imports:90,target_closure:91,prospective_inputs:201,prospective_compile_protections:202,
    source_only:true,execution_authorized:false,subject_calls:0,proof_calls:0,original_calls:0};
};
