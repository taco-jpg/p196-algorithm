
function verify277SchemaRepair(input) {
  const U = Function(input.utility_factory)();
  const id = raw => U.rawIdentity(U.utf8Encode(raw));
  const checks = [], details = {};
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const canon = x => x && typeof x==="object" ? Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])) : x;
  const same = (a,b) => eq(canon(a),canon(b));
  const assert = (name,pass) => { checks.push({name,pass:!!pass}); if(!pass) throw Error(name); };
  const inv=input.author_input.inverse, pairs=Object.fromEntries(inv.pairs.map(p=>[p.filename,p]));
  const S=JSON.parse(input.author_input.spec267), C=JSON.parse(input.author_input.carrier273);
  const extra=input.sources;
  const raw=k=>extra[k].raw;
  const O=JSON.parse(raw("older257spec")), G=JSON.parse(raw("older263spec")), L=JSON.parse(raw("legacy255spec"));
  const before=n=>pairs[n].before, after=n=>pairs[n].after;
  const bridge=after("original273_authority.py"), fetch=after("fetch_original273.py"), core=after("restore_inputs.py");
  const inner=raw("inner"), older=raw("older");
  function fn(source,name) {
    const start=source.indexOf("def "+name+"(");
    if(start<0)throw Error("Missing function "+name);
    const next=source.indexOf("\ndef ",start+1), endmain=source.indexOf("\nif __name__",start+1);
    return source.slice(start,Math.min(next<0?source.length:next,endmain<0?source.length:endmain)).trimEnd();
  }
  function dict(source,needle) {
    const a=source.indexOf(needle);if(a<0)throw Error("Missing constructor "+needle);
    const st=source.indexOf("{",a+needle.length-1); let depth=0,quote="",esc=false,comment=false;
    for(let j=st;j<source.length;j++){
      const ch=source[j];
      if(comment){if(ch==="\n")comment=false;continue;}
      if(quote){if(esc){esc=false;continue;}if(ch==="\\"){esc=true;continue;}if(ch===quote)quote="";continue;}
      if(ch==='"'||ch==="'"){quote=ch;continue;}if(ch==="#"){comment=true;continue;}
      if(ch==="{")depth++;if(ch==="}"&&--depth===0)return source.slice(st,j+1);
    }
    throw Error("Unclosed constructor");
  }
  function keysOfDict(block) {
    const result=[];let depth=0;
    for(let i=0;i<block.length;i++){
      const ch=block[i];if(ch==="{"||ch==="["||ch==="("){depth++;continue;}
      if(ch==="}"||ch==="]"||ch===")"){depth--;continue;}
      if(ch==='"'||ch==="'"){
        let end=i+1,esc=false;for(;end<block.length;end++){if(esc){esc=false;continue;}if(block[end]==="\\"){esc=true;continue;}if(block[end]===ch)break;}
        const value=block.slice(i+1,end);let j=end+1;while(/\s/.test(block[j]||"")&&j<block.length)j++;
        if(depth===1&&block[j]===":")result.push(value);i=end;
      }
    }
    return [...new Set(result)];
  }
  function keysRead(source,name) {
    return [...new Set([...source.matchAll(new RegExp("\\b"+name+"\\[\\\"([^\\\"]+)\\\"\\]","g"))].map(m=>m[1]))];
  }
  function hasKeys(keys,required){return required.every(k=>keys.includes(k));}
  function valueKeys(source,name) {
    const out=keysOfDict(dict(source,name+" = {"));
    for(const m of source.matchAll(new RegExp("\\b"+name+"\\[\\\"([^\\\"]+)\\\"\\]\\s*=","g")))out.push(m[1]);
    for(const m of source.matchAll(new RegExp("\\b"+name+"\\.update\\(\\{","g")))out.push(...keysOfDict(dict(source.slice(m.index),name+".update({")));
    return [...new Set(out)];
  }
  assert("six exact source pairs",inv.pairs.length===6);
  assert("eleven positioned stages",inv.positioned_stages.length===11);
  for(const p of inv.pairs) {
    assert("before raw identity "+p.filename, same(id(p.before),p.before_identity));
    assert("after raw identity "+p.filename, same(id(p.after),p.after_identity));
  }
  for(const [name,r]of Object.entries(extra))assert("held source identity "+name,id(r.raw).computed_git_blob===r.pin);
  assert("direct267 spec identity",id(input.author_input.spec267).computed_git_blob==="ce23dbc0a38552249fb150dc6846a45df19d118b");
  assert("outer273 spec identity",id(input.author_input.carrier273).computed_git_blob==="bfdf00ad6faa9e1b91588f997f631de448797e18");
  const groups=[["original273_authority.py",0,2],["fetch_original273.py",2,3],["collect_evidence.py",3,4],["restore_inputs.py",4,7],["workflow.yml",7,11]];
  for(const [name,a,b]of groups){
    let s=before(name);
    for(const stage of inv.positioned_stages.slice(a,b)){
      assert("positioned stage "+stage.label,s.slice(stage.offset,stage.offset+stage.before.length)===stage.before);
      s=s.slice(0,stage.offset)+stage.after+s.slice(stage.offset+stage.before.length);
    }
    assert("whole forward "+name,s===after(name));
    for(const stage of [...inv.positioned_stages.slice(a,b)].reverse()){
      if(s.slice(stage.offset,stage.offset+stage.after.length)!==stage.after)throw Error("Reverse offset");
      s=s.slice(0,stage.offset)+stage.before+s.slice(stage.offset+stage.after.length);
    }
    assert("whole inverse "+name,s===before(name));
  }
  let mb=JSON.parse(before("candidate-inputs.json")),ma=JSON.parse(after("candidate-inputs.json"));
  const transformed=JSON.parse(JSON.stringify(mb));
  for(const n of ["original273_authority.py","fetch_original273.py","collect_evidence.py"])transformed.helper_blobs[n]=pairs[n].after_identity.computed_git_blob;
  transformed.restorer_source_git_blob=pairs["restore_inputs.py"].after_identity.computed_git_blob;
  assert("manifest only four propagated fields",same(transformed,ma)&&Object.keys(ma).length===69);
  assert("manifest both bases NULL",mb.base_commit===null&&ma.base_commit===null);
  assert("manifest unchanged complete mathematical scope",ma.expected_new_modules===5&&ma.expected_new_builds===5&&ma.expected_first_replays===5&&ma.expected_full_endpoints===5&&ma.expected_explicit_arguments===53&&ma.expected_retained_products===70&&ma.expected_final_products===105);
  assert("manifest same source public types audits limits and ledger",["targets","endpoints","audit_public_types","audit_result_types","imported_audit_inputs","audit_explicit_argument_counts","resource_limits","ledger_policy","genuine_current267_baseline_ledger"].every(k=>same(mb[k],ma[k])));
  assert("repair declares no mathematical or runtime changes",inv.mathematical_sources_changed===0&&inv.resource_changes===0&&inv.native_executed===false&&inv.provider_requests===0);
  assert("two original missing direct repository lookups",before("original273_authority.py").split('SPEC["repository"]').length-1===2&&!Object.hasOwn(S,"repository"));
  assert("literal repository and outer URL binding",bridge.includes('CARRIER273["repository"] == "taco-jpg/p196-algorithm"')&&bridge.includes('"https://api.github.com/repos/" + CARRIER273["repository"]')&&!bridge.includes('SPEC["repository"]'));
  const roots={SPEC:S,CARRIER273:C,CARRIER:C,"a.a.SPEC":O,"a.a.legacy.CARRIER":L};
  const refs=[];
  for(const [name,source]of Object.entries({bridge,fetch,core})){
    const re=/(?<![\w.])(a\.a\.legacy\.CARRIER|a\.a\.SPEC|SPEC|CARRIER273|CARRIER)((?:\["[^"]+"\])+)/g;
    for(const m of source.matchAll(re)){
      let v=roots[m[1]],ks=[...m[2].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]);
      for(const k of ks){if(v===null||typeof v!=="object"||!Object.hasOwn(v,k))throw Error(name+" missing "+m[0]);v=v[k];}
      refs.push({file:name,expression:m[0],line:source.slice(0,m.index).split("\n").length});
    }
  }
  details.direct_spec_references=refs;
  assert("every complete direct and qualified JSON path resolves",refs.length===45);
  assert("bridge exports correct direct and nested authority aliases",bridge.includes("c, n, a, f, require = p267.c, p267.n, p267.a, p267.f, p267.require")&&bridge.includes("SPEC, SPEC_RAW = p267.SPEC, p267.SPEC_RAW"));
  assert("inner imports historical authority h.a",inner.includes("a, t, f = h.a, h.t, h.f")&&inner.includes('SPEC["historical"]["core_git_blob"]'));
  assert("older authority authenticates actual compiler spec",older.includes('SPEC_BLOB = "7d6ef9aeac1ce61e18869c9aaa4cb8f732f416bc"')&&older.includes('SPEC = c.parse_json(SPEC_RAW, "Original257 native5 authority specification")'));
  assert("compiler alias equals frozen manifest contract",same(ma.compiler_observation_contract,O.compiler_observation)&&O.compiler_observation.timeout_seconds===30&&O.compiler_observation.stderr_used_for_version===false);
  assert("historical provider and runtime specs unchanged",same(ma.current_acquisition_carrier,C)&&same(ma.historical_helper_blobs,S.historical.helper_pins));
  const p=C.parent,donor=C.retained267;
  assert("complete failed273 carrier fixed",C.repository==="taco-jpg/p196-algorithm"&&p.source_commit==="ef611e2872c02e4f0a7676bc9c1a396a7e11adeb"&&p.base_commit==="81e263b9eb97c6466420c17e96be8c9ab5c8a818"&&p.run_id===51982401479&&p.job_id===160721664950&&p.run_attempt===1&&p.terminal_conclusion==="failure");
  assert("artifact literal and repository derived URL",p.artifact.id===17925770736&&p.artifact.bytes===2323165684&&p.artifact.sha256==="8fa4b40cdc67a7ce0e6151d492cab932233dc42728c1166e0584730be2c21a5d"&&p.artifact.api_url==="https://api.github.com/repos/"+C.repository+"/actions/artifacts/"+p.artifact.id&&p.artifact.archive_download_url===p.artifact.api_url+"/zip");
  assert("retained267 exact parent",same(donor.parent,S.parent)&&donor.member==="original/original267.zip"&&donor.historical_authority_spec_git_blob==="ce23dbc0a38552249fb150dc6846a45df19d118b"&&donor.exact_record.bytes===S.parent.artifact.bytes&&donor.exact_record.sha256===S.parent.artifact.sha256);
  assert("complete failed carrier counts",p.expected_payloads===122&&p.expected_total_files===123&&p.expected_missing.length===118&&new Set(p.expected_missing).size===118&&p.custody_errors.length===0&&Object.keys(p.expected_unverified_diagnostic_files).length===0);
  assert("no failed273 product admitted",same(C.historical_failed_fresh_scope,{source_commit:p.source_commit,new_builds:0,first_replays:0,full_audits:0,complete_fresh_sets:0,reusable_fresh_products:[],rejected_partial_products:[]}));
  assert("all inner dynamic limit keys exist and match",Object.entries(S.limits).every(([k,v])=>C.limits[k]===v)&&C.limits.outer_small_members_total_bytes===256*1024*1024);
  assert("exact current scope",same(C.scope,{retained_modules:10,retained_products:70,genuine_ledger_bytes:11217,installed_files_including_ledger:71,actual_imported_accepted_modules:8,fresh_modules:5,new_builds:5,first_replays:5,full_endpoints:5,explicit_arguments:53,fresh_products:35,final_products:105}));
  assert("future current identity remains NULL",same(C.current_native5,{source_commit:null,base_commit:null,run_id:null,job_id:null,run_attempt:null,artifact:null,receipt:null,keys:null,ready:false}));
  assert("original267 ledger remains exact",same(C.custody.current_baseline_ledger,S.historical.current_ledger)&&same(S.historical.current_ledger,ma.genuine_current267_baseline_ledger));
  const bound=JSON.parse(JSON.stringify(C.historical_bound_manifest));bound.base_commit=null;
  assert("historical bound to NULL is exact single field",same(bound,C.historical_null_manifest));
  assert("historical fixed-file count",Object.keys(C.historical_fixed_file_records).length===33);
  const paths=[...Object.values(C.runtime),...Object.values(S.runtime),...Object.values(O.runtime),...Object.values(G.runtime),
    C.runtime.zip_name+".partial",S.runtime.zip_name+".partial",G.runtime.zip_name+".partial",O.runtime.zip_name+".partial",
    O.runtime.retained255_zip_name+".partial",O.runtime.retained251_zip_name+".partial",L.runtime.binding_name];
  assert("thirty actual protected runtime paths exist and are disjoint",paths.length===30&&new Set(paths).size===30&&paths.every(x=>typeof x==="string"&&!x.includes("/")));
  assert("older runtime keys used by CORE and fetch exist",hasKeys(Object.keys(O.runtime),["zip_name","retained255_zip_name","retained251_zip_name","foundation_view_name"])&&hasKeys(Object.keys(G.runtime),["zip_name","view_name","binding_name","download_receipt"]));
  assert("nested carrier alias comes from original263",older.includes('CARRIER263_BLOB = "3db1b55d168cccda8af2e490fa0eec60d6a7efa3"')&&fn(older,"current_carrier_paths").includes('CARRIER263["runtime"].items()'));
  const provider=JSON.parse(raw("provider")), failure=JSON.parse(raw("failure")),summary=C.historical_observations.collector;
  assert("saved provider raw identity",id(raw("provider")).computed_git_blob===p.provider_metadata_git_blob);
  assert("saved provider exact artifact and workflow fields",provider.id===p.artifact.id&&provider.name===p.artifact.name&&provider.size_in_bytes===p.artifact.bytes&&provider.digest==="sha256:"+p.artifact.sha256&&provider.url===p.artifact.api_url&&provider.archive_download_url===p.artifact.archive_download_url&&provider.workflow_run.id===p.run_id&&provider.workflow_run.head_sha===p.source_commit);
  assert("saved failure raw identity",id(raw("failure")).computed_git_blob===p.failure_receipt_git_blob);
  assert("saved failure fields consumed by fetch exist",hasKeys(Object.keys(failure),keysRead(fn(fetch,"saved_provider_records"),"failure")));
  assert("saved exact failure boundary and no native output",failure.schema==="P196.Root179.Native273Failure.v1"&&failure.source_commit===p.source_commit&&failure.base_commit===p.base_commit&&failure.run_id===p.run_id&&failure.job_id===p.job_id&&failure.run_attempt===1&&failure.conclusion==="failure"&&failure.artifact_id===p.artifact.id&&failure.artifact_acquired===false&&same(failure.provider,provider)&&failure.original267_acquisitions===1&&failure.job_log_intakes===1&&failure.original273_artifact_acquisitions===0&&failure.old_provider_acquisitions===0&&failure.failed_stage===8&&failure.failed_function==="original267_authority.authenticate_five_two"&&failure.failed_line===743&&failure.new_builds===0&&failure.new_first_replays===0&&failure.new_full_audits===0&&failure.new_acceptance===null);
  const job=failure.jobs[0],steps=Object.fromEntries(job.steps.map(x=>[x.number,x.conclusion]));
  assert("historical step projection exact",failure.jobs.length===1&&job.id===p.job_id&&job.run_id===p.run_id&&job.status==="completed"&&job.conclusion==="failure"&&[3,4,5,6,7,12,13].every(n=>steps[n]==="success")&&steps[8]==="failure"&&[9,10,11].every(n=>steps[n]==="skipped"));
  assert("summary consumed fields exist",hasKeys(Object.keys(summary),keysRead(fn(fetch,"saved_provider_records"),"summary")));
  assert("summary pinned identities match actual spec",same(summary.binding,p.binding)&&summary.copied_files===122&&same(summary.missing,p.expected_missing)&&summary.custody_errors.length===0&&same(summary.unverified_diagnostic_files,{})&&summary.original267_complete_zip_retained===true&&summary.current_parent_acquisition_count_known===true&&summary.current_parent_acquisitions===1&&summary.acceptance_claimed===false);
  const collector=raw("historicalCollector"),bindingKeys=keysOfDict(dict(fn(collector,"main"),"binding = {"));
  assert("every historical binding key has actual collector constructor",hasKeys(bindingKeys,keysRead(fn(bridge,"validate_current_binding"),"b")));
  assert("historical binding exact schema and provenance constructors",collector.includes('"schema": "p196-exact-nine-complete-original267-and-current-evidence-v1"')&&collector.includes('"original267_artifact": SPEC["parent"]["artifact"]')&&collector.includes('"retained_original263_record": SPEC["historical"]["retained_original263_record"]')&&collector.includes('"selected_original239_prefix_in_251": SPEC["five_two"]["original239_prefix"]'));
  const historicalDownloadKeys=valueKeys(fn(raw("historicalFetch"),"main"),"receipt"),newDownloadKeys=valueKeys(fn(fetch,"main"),"receipt");
  assert("every historical download field has original constructor",hasKeys(historicalDownloadKeys,keysRead(fn(bridge,"validate_historical_observations"),"download")));
  assert("every current download field has current constructor",hasKeys(newDownloadKeys,keysRead(fn(core,"validate_acquisition"),"download")));
  const originalSelectionKeys=keysOfDict(dict(fn(inner,"prepare_raw_views"),"return {"));
  const newSelectionKeys=[...new Set([...originalSelectionKeys,...[...fn(bridge,"prepare_raw_views").matchAll(/selection\["([^"]+)"\]\s*=/g)].map(m=>m[1])])];
  const expectedSelectionKeys=keysOfDict(dict(fn(core,"validate_acquisition"),"expected_selection = {"));
  assert("current full selection keyset matches exact producer",same([...newSelectionKeys].sort(),[...expectedSelectionKeys].sort()));
  assert("historical selection consumer fields all present",hasKeys(originalSelectionKeys,keysRead(fn(bridge,"validate_historical_observations"),"selection")));
  const authKeys=keysOfDict(dict(fn(inner,"authenticate_inputs"),"return {"));
  const augmentedAuthKeys=[...new Set([...authKeys,...[...fn(bridge,"authenticate_inputs").matchAll(/authority\["([^"]+)"\]\s*=/g)].map(m=>m[1])])];
  assert("all CORE live authority keys provided",hasKeys(augmentedAuthKeys,keysRead(core,"authority")));
  assert("historical raw selection live comparison keys provided",hasKeys(originalSelectionKeys,["outer267","outer263","outer257","retained255","foundation_raw_records","foundation_binding_derived_records","clock_raw_records","five_two_raw_records"])&&hasKeys(authKeys,["outer267","outer263","outer257","retained255","foundation_records","foundation_resolved_records","clock_records","five_two_records"]));
  assert("compiler record shape matches own producer",hasKeys(valueKeys(fn(core,"measured_compiler"),"observation"),keysRead(fn(fetch,"require_preacquisition_compiler"),"observation")));
  const historicalCore=raw("historicalCore");
  const sameFunctions=["regular_bytes","require_application_target_pins","current_manifest","validate_packet_sources","validate_checkout_sources","write_receipt","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","measured_compiler","compiler_observation_record","check_compiler_before_acquisition","install_exact","prepare_restore_admit","validate_intake","validate_current_canonical","validate_full_imported"];
  assert("nineteen inherited CORE function bodies remain literal",sameFunctions.every(name=>fn(core,name)===fn(historicalCore,name)));
  assert("receipt cannot authorize restoration",fn(core,"prepare_restore_admit").indexOf("a.authenticate_inputs(root, remaining)")<fn(core,"prepare_restore_admit").indexOf("install_exact(root, name, raw, authority)")&&fn(bridge,"authenticate_inputs").includes('authority["_live273"] = _LIVE273'));
  assert("after phase freshly authenticates current and nested raw authority",fn(core,"finish_after_and_check").includes("authority = a.authenticate_inputs(root, remaining)")&&fn(bridge,"require_live_authority").includes('authority.get("_live273") is _LIVE273'));
  assert("unchanged actual five FIRST and full-statement gates",fn(core,"validate_current_canonical")===fn(historicalCore,"validate_current_canonical")&&fn(core,"validate_full_imported")===fn(historicalCore,"validate_full_imported"));
  const workflow=after("workflow.yml");
  assert("selected helper hashes propagate to CORE manifest and workflow",["original273_authority.py","fetch_original273.py","collect_evidence.py"].every(n=>core.includes(pairs[n].after_identity.computed_git_blob)&&ma.helper_blobs[n]===pairs[n].after_identity.computed_git_blob&&workflow.includes(pairs[n].after_identity.computed_git_blob))&&workflow.includes(pairs["restore_inputs.py"].after_identity.computed_git_blob));
  assert("author43 was reproduced exactly",input.author_reproduction.status==="PASS_SOURCE_ONLY"&&input.author_reproduction.checks_passed===43&&input.author_reproduction.checks_failed===0&&input.author_reproduction.checks.every(x=>x.passed===true));
  details.runtime_paths=paths;
  details.selection_keys=newSelectionKeys.sort();
  details.authority_keys=augmentedAuthKeys.sort();
  details.historical_binding_keys=bindingKeys.sort();
  details.inherited_core_functions=sameFunctions;
  return {schema:"p196-original277-repository-key-independent-schema-review-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks_failed:0,checks,details,native_executed:false,python_executed:false,provider_requests:0,source_edits:0};
}