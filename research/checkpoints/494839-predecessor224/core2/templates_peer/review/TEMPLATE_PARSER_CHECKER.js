function reviewCore97Templates(ctx,H) {
  const checks=[], records={parser_bodies:[],workflow_regions:[],input_fields:[]};
  const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
  const same=(a,b)=>canonical(a)===canonical(b), has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const add=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
  const pinMatch=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
  const verify=(name,text,pin)=>add(name,pinMatch(H.pin(text),pin),{expected:pin,actual:H.pin(text)});
  const I=ctx.inputs.value,IV=ctx.inputs_inverse.value,B=JSON.parse(IV.complete_previous_source);
  const C=ctx.contract.value,R=ctx.restoration.value,A=ctx.controller_api.value,K=ctx.constants;
  const W=ctx.workflow.text,WB=ctx.workflow_baseline.text,WV=ctx.workflow_inverse.value;
  const P=ctx.parser.text,PV=ctx.parser_inverse.value,PB=PV.whole_previous_source;
  for(const key of ["inputs","inputs_inverse","workflow","workflow_inverse","workflow_baseline","parser","parser_inverse","contract","restoration","controller","controller_api","handoff","index","history"])
    verify("whole identity "+key,ctx[key].text,ctx[key].pin);
  verify("recorded INPUTS baseline",IV.complete_previous_source,IV.baseline);
  verify("recorded parser baseline",PB,PV.baseline);
  add("INPUTS inverse current pin",pinMatch(ctx.inputs.pin,IV.current));
  add("workflow inverse baseline/current pins",pinMatch(ctx.workflow_baseline.pin,WV.baseline)&&pinMatch(ctx.workflow.pin,WV.current));
  add("parser inverse current pin",pinMatch(ctx.parser.pin,PV.current));
  add("37 INPUTS operations",IV.operations.length===37);
  add("37 unique INPUTS keys",new Set(IV.operations.map(o=>o.key)).size===37);
  add("baseline field order recorded",same(Object.keys(B),IV.baseline_key_order));
  add("current field order recorded",same(Object.keys(I),IV.current_key_order));
  add("43 baseline/48 current fields",Object.keys(B).length===43&&Object.keys(I).length===48);
  const forward=JSON.parse(IV.complete_previous_source);
  for(const o of IV.operations) {
    add("INPUTS forward precondition "+o.key,has(forward,o.key)===o.before_exists&&(!o.before_exists||same(forward[o.key],o.before)));
    if(o.after_exists)forward[o.key]=o.after;else delete forward[o.key];
    add("INPUTS current field "+o.key,has(I,o.key)===o.after_exists&&(!o.after_exists||same(I[o.key],o.after)));
    records.input_fields.push({key:o.key,before_exists:o.before_exists,after_exists:o.after_exists,
      before_pin:o.before_exists?H.pin(JSON.stringify(o.before,null,2)+"\n"):null,
      after_pin:o.after_exists?H.pin(JSON.stringify(o.after,null,2)+"\n"):null});
  }
  const reorder=(o,order)=>Object.fromEntries(order.map(k=>[k,o[k]]));
  add("INPUTS complete forward semantic equality",same(forward,I));
  add("INPUTS complete forward exact bytes",JSON.stringify(reorder(forward,IV.current_key_order),null,2)+"\n"===ctx.inputs.text);
  const reverse=JSON.parse(ctx.inputs.text);
  for(const o of [...IV.operations].reverse()) {
    add("INPUTS inverse precondition "+o.key,has(reverse,o.key)===o.after_exists&&(!o.after_exists||same(reverse[o.key],o.after)));
    if(o.before_exists)reverse[o.key]=o.before;else delete reverse[o.key];
  }
  add("INPUTS complete reverse semantic equality",same(reverse,B));
  add("INPUTS complete reverse exact bytes",JSON.stringify(reorder(reverse,IV.baseline_key_order),null,2)+"\n"===IV.complete_previous_source);
  const changed=new Set(IV.operations.map(o=>o.key));
  for(const key of Object.keys(B).filter(k=>!changed.has(k)))add("unchanged complete input field "+key,same(B[key],I[key]));
  add("predecessor INPUTS retained verbatim",I.baseline_provenance.complete_predecessor_inputs_json===IV.complete_previous_source);
  add("predecessor configuration pin",pinMatch(I.baseline_provenance.configuration,IV.baseline));
  add("prior source packet retained",same(I.baseline_provenance.prior_source_packet,B.source_packet));
  add("prior author validation retained",same(I.baseline_provenance.prior_author_validation,B.author_validation));
  add("previous controller inverses retained",same(I.source_controller_inverses.previous_history,B.source_controller_inverses));
  add("current controller inverse pin",pinMatch(I.source_controller_inverses.current,ctx.controller_inverse.pin));
  for(const key of ["schema","repository","branch","workflow","source_checkpoint","source_checkpoint_role"]) {
    const ck=key==="schema"?"inputs_schema":key;
    add("INPUTS/contract "+key,same(I[key],C[ck]));
  }
  for(const key of ["scope","additional_originals_api","additional_metadata_bindings","selected_additional_modules","additional_originals","prior_additional_verifications","current_recent_selection"])
    add("INPUTS/contract full "+key,same(I[key],C[key]));
  add("execution limits exact contract",same(I.limits,C.execution_limits));
  add("fixed38 exact contract",I.required_synthetic_tests===38&&I.required_synthetic_tests===C.required_synthetic_cases);
  add("scope arithmetic",I.scope.subjects===2&&I.scope.original_dependencies===45&&I.scope.accepted191_dependencies===37&&I.scope.other_original_dependencies===8&&I.scope.total_modules===47&&I.scope.new_source_axiom_commands===4);
  add("no-replay/adoption scope flags",["old_source_compiles","old_proof_replays","old_object_keys_recomputed","diagnostic_object_adoption"].every(k=>I.scope[k]===0)&&I.scope.canonical_acceptance===false&&I.scope.ledger_adoption===false);
  for(const key of ["scope","branch","workflow","source_checkpoint","source_checkpoint_role","official_success_authentication_basis","selected_official_modules","late_metadata_bindings","selected_late_modules","recent_originals_api","recent_metadata_bindings","selected_recent_modules","forward_official_provenance_binding","forward_official_provenance_review","additional_originals_api","additional_metadata_bindings","selected_additional_modules","additional_originals","prior_additional_verifications","current_recent_selection"])
    add("INPUTS/RESTORATION full "+key,same(I[key],R[key]));
  add("controller whole binding",pinMatch(I.controller,ctx.controller.pin));
  add("restoration whole binding",pinMatch(I.restoration,ctx.restoration.pin));
  add("contract whole binding",pinMatch(I.source_packet.runtime_contract,ctx.contract.pin));
  add("source packet exact two current sources",same(I.source_packet.current_sources,C.subjects.map(s=>({module:s.module,source:s.source}))));
  add("source packet order exact",same(I.source_packet.selected_modules,C.subjects.map(s=>s.module)));
  add("exact source index",pinMatch(I.source_packet.source_index,C.source_index));
  add("exact source inventory",pinMatch(I.source_packet.source_inventory,C.projection));
  add("closed source peer preserved",pinMatch(I.source_packet.closed_source_review,C.source_peer));
  add("closed graph peer preserved",pinMatch(I.source_packet.closed_graph_provenance_review,C.graph_provenance_peer));
  add("original 45 rows unchanged by template",R.foundation_bundle.selected.length===37&&R.original_objects.length===8&&same(R.original_objects,C.original_objects)&&same(R.foundation_bundle,C.foundation_bundle));
  add("exact 47 import module names",Object.keys(R.imports).length===47&&same(R.imports,C.imports));
  add("exact four subject print commands",R.subjects.reduce((n,s)=>n+s.axiom_commands.length,0)===4);
  const constantFields={late_metadata_bindings:"LATE_METADATA_BINDINGS",recent_originals_api:"RECENT_ORIGINALS_API",recent_metadata_bindings:"RECENT_METADATA_BINDINGS",selected_recent_modules:"SELECTED_RECENT_MODULES",forward_official_provenance_binding:"FORWARD_PROVENANCE_BINDING",forward_official_provenance_review:"FORWARD_PROVENANCE_REVIEW",additional_originals_api:"CORE97_ADDITIONAL_ORIGINALS_API",additional_metadata_bindings:"CORE97_ADDITIONAL_METADATA_BINDINGS",selected_additional_modules:"CORE97_ADDITIONAL_MODULES",additional_originals:"CORE97_ADDITIONAL_ROWS",current_recent_selection:"CORE97_CURRENT_RECENT_SELECTION"};
  for(const [key,constName] of Object.entries(constantFields))add("INPUTS/controller literal "+key,same(I[key],K[constName]));
  for(const [batch,record] of Object.entries(I.prior_additional_verifications)) add("INPUTS/controller reduced batch "+batch,same(K.CORE97_ADDITIONAL_BATCHES[batch],{identity:record.original_identity,selected_modules:record.selected_modules,counts:record.counts,result_schema:record.result_schema}));
  add("inert ready false",I.ready===false);
  for(const key of ["source_stage_commit","source_stage_tree","tests","restoration_review","restoration_comparison","controller_review","controller_comparison","fixture_author","fixture_inverse"])
    add("pending field remains null "+key,I[key]===null);
  add("author no invocation counters",["fixture_invocations","controller_invocations","subject_invocations","Python_AST_invocations","original_payload_actions"].every(k=>I.author_validation[k]===0));
  add("hosted AST plus38 still required",I.author_validation.mandatory_hosted_AST===true&&I.author_validation.mandatory_hosted_cases===38);
  add("historical recent5 preserved exactly",same(I.recent_originals_api,B.recent_originals_api)&&same(I.recent_metadata_bindings,B.recent_metadata_bindings)&&same(I.selected_recent_modules,B.selected_recent_modules));
  add("historical Native33 Local2 modules only metadata",I.current_recent_selection.metadata_only_modules.length===2&&I.current_recent_selection.metadata_only_rows_never_restored===true&&I.current_recent_selection.metadata_only_modules.every(m=>!R.original_objects.some(r=>r.module===m)));
  add("current recent install5 exact",I.current_recent_selection.current_modules.length===5&&same(I.current_recent_selection.current_modules,C.current_recent_selection.current_modules));
  add("metadata inventories exact8/15/12",Object.keys(I.late_metadata_bindings).length===8&&Object.keys(I.recent_metadata_bindings).length===15&&Object.keys(I.additional_metadata_bindings).length===12);
  add("import layout exact45/2",I.import_layout_verification.retained_read_only_original_links===45&&I.import_layout_verification.new_output_links===2&&I.import_layout_verification.old_objects_in_new_output_library===0);
  add("history/full raw gates visible",I.qualification.includes("metadata-only")&&I.qualification.includes("never installed")&&I.qualification.includes("Every raw object identity must be verified before installation")&&I.qualification.includes("Canonical acceptance and ledger adoption remain false"));
  add("historical authentication selected none",I.historical_authentication_basis.selected_original_count===0&&I.historical_authentication_basis.unselected_historical_objects_not_installed===true);
  add("14 workflow operations",WV.operations.length===14);
  let wf=WB;
  for(const [index,o] of WV.operations.entries()) {
    const count=wf.split(o.before).length-1;
    add("workflow forward occurrence "+index,count===o.occurrences,{label:o.label,actual:count,expected:o.occurrences});
    records.workflow_regions.push({index,label:o.label,before:o.before,after:o.after,occurrences:o.occurrences,before_pin:H.pin(o.before),after_pin:H.pin(o.after)});
    wf=wf.split(o.before).join(o.after);
  }
  add("workflow whole forward exact",wf===W);
  let wr=W;
  for(const [index,o] of [...WV.operations].reverse().entries()) {
    const count=wr.split(o.after).length-1;
    add("workflow reverse occurrence "+index,count===o.occurrences,{label:o.label,actual:count,expected:o.occurrences});
    wr=wr.split(o.after).join(o.before);
  }
  add("workflow whole reverse exact",wr===WB);
  const contains=(name,text)=>add(name,W.includes(text));
  contains("workflow current branch","      - "+I.branch+"\n");
  contains("workflow current input digest","      P196_INPUTS_SHA256: "+ctx.inputs.pin.sha256+"\n");
  contains("workflow owned sparse root","            /"+C.owned_prefix+"/\n");
  contains("workflow exact physical workflow","            /"+I.workflow+"\n");
  contains("workflow read-only permissions","permissions:\n  contents: read\n");
  contains("workflow fixed concurrency group","  group: p196-remaining97-core-two-source-verification\n  cancel-in-progress: false\n");
  contains("workflow checkout immutable action","        uses: "+I.actions.checkout+"\n");
  contains("workflow checkout current SHA","          ref: ${{ github.sha }}\n");
  contains("workflow three generations","          fetch-depth: 3\n");
  contains("workflow no persistent credentials","          persist-credentials: false\n");
  contains("workflow exact105-minute job","    timeout-minutes: "+I.limits.job_timeout_minutes+"\n");
  contains("workflow input raw SHA gate",'if hashlib.sha256(raw).hexdigest() != os.environ["P196_INPUTS_SHA256"]:');
  contains("workflow readiness plus first attempt",'if cfg["ready"] is not True or os.environ["GITHUB_RUN_ATTEMPT"] != "1":');
  contains("workflow all three identity fields",'if any(actual[k] != pin[k] for k in ("bytes", "sha256", "git_blob")):');
  const directPairs=[["controller.py","controller"],["tests.py","tests"],["RESTORATION.json","restoration"],["OFFICIAL_AUTHENTICATION_BASIS.json","official_success_authentication_basis"],["RECENT_ORIGINALS_API.json","recent_originals_api"],["CORE97_ADDITIONAL_ORIGINALS_API.json","additional_originals_api"],["FORWARD_PROVENANCE_BINDING.json","forward_official_provenance_binding"],["FORWARD_PROVENANCE_REVIEW.json","forward_official_provenance_review"]];
  for(const [file,field] of directPairs)contains("workflow frozen file "+file,'("'+file+'", "'+field+'")');
  for(const key of ["late_metadata_bindings","recent_metadata_bindings","additional_metadata_bindings"])
    contains("workflow complete "+key,'          for filename, pin in cfg["'+key+'"].items():\n              verify((gate / filename).read_bytes(), pin)');
  contains("workflow both Python sources AST",'          for filename in ("controller.py", "tests.py"):\n              data = (gate / filename).read_bytes()\n              ast.parse(data.decode("utf-8"), filename=str(gate / filename))');
  contains("workflow subject source bytes",'          for subject in manifest["subjects"]:\n              verify((root / subject["stored_source"]).read_bytes(), subject["source"])');
  contains("workflow exact38 guard",'          if cfg["required_synthetic_tests"] != 38:\n              raise RuntimeError("synthetic case count")');
  contains("workflow fixture120s","          timeout --signal=TERM --kill-after=5s 120s python3 - \\\n");
  contains("workflow fixture2GiB","          resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))");
  contains("workflow fixture core dumps disabled","          resource.setrlimit(resource.RLIMIT_CORE, (0, 0))");
  contains("workflow complete fixture outputs",'>"$RUNNER_TEMP/p196-remaining97-core-two-source-fixtures/STDOUT.txt" \\\n            2>"$RUNNER_TEMP/p196-remaining97-core-two-source-fixtures/STDERR.txt"');
  contains("workflow propagates fixture exit",'          exit "$fixture_rc"');
  add("workflow step ordering",W.indexOf("Verify frozen files")<W.indexOf("Restore45 exact")&&W.indexOf('exit "$fixture_rc"')<W.indexOf("Restore45 exact"));
  contains("workflow bounded controller90m","          timeout --signal=TERM --kill-after=15s 90m python3 -u \\\n");
  contains("workflow pipeline exit custody",'          controller_pipeline=("${PIPESTATUS[@]}")\n          controller_rc="${controller_pipeline[0]}"\n          stdout_tee_rc="${controller_pipeline[1]}"');
  contains("workflow controller wall receipt",'"wall_limit_minutes": 90, "kill_grace_seconds": 15,');
  contains("workflow separate tee failure",'          if [ "$controller_rc" -ne 0 ]; then exit "$controller_rc"; fi\n          exit "$stdout_tee_rc"');
  contains("workflow always retain output","        if: always()\n        uses: "+I.actions.upload_artifact+"\n");
  for(const suffix of ["fixtures/","control/","evidence/","work/new-lib/"])contains("workflow retention "+suffix,"${{ runner.temp }}/p196-remaining97-core-two-source-"+suffix);
  contains("workflow retention90 compression0 no overwrite","          retention-days: 90\n          compression-level: 0\n          overwrite: false\n");
  add("workflow no job dispatch/candidate selection",!W.includes("workflow_dispatch")&&!W.includes("repository_dispatch")&&!W.includes("permissions:\n  contents: write"));
  add("workflow old route eliminated",!W.includes("fresh18-eleven")&&!W.includes("fresh18_eleven"));
  add("parser exact125-byte addition",H.pin(PV.insertion).bytes===125&&ctx.parser.pin.bytes-PV.baseline.bytes===125);
  add("parser insertion anchor exact once",PB.split(PV.after).length-1===1&&PV.after==="  const protocols = {\n");
  add("parser whole forward exact",PB.replace(PV.after,PV.after+PV.insertion)===P);
  add("parser whole inverse exact",P.split(PV.insertion).length-1===1&&P.replace(PV.insertion,"")===PB);
  const parseProtocols=s=>{
    const start=s.indexOf("  const protocols = {\n"),end=s.indexOf("  };",start);
    const block=s.slice(start,end+4),arr=[...block.matchAll(/^\s+(\w+): \{prefix: "([^"]+)", schema: "([^"]+)"\},?$/gm)].map(m=>({key:m[1],prefix:m[2],schema:m[3]}));
    return {start,end,block,arr};
  };
  const pp=parseProtocols(P),bp=parseProtocols(PB);
  add("parser old23/current24 protocols",bp.arr.length===23&&pp.arr.length===24);
  add("parser unique24 names",new Set(pp.arr.map(x=>x.key)).size===24);
  add("parser all23 existing entries exact",same(pp.arr.slice(1),bp.arr));
  const entry=pp.arr[0];
  add("parser exact new registry entry",entry.key==="remaining97_core_two"&&entry.prefix===C.retained_marker_prefix&&entry.schema===C.retained_schema);
  for(const q of bp.arr)add("parser preserved protocol "+q.key,pp.arr.some(x=>same(x,q)));
  const bodySpans=s=>{
    const starts=[...s.matchAll(/^  function (\w+)\([^\n]*\) \{/gm)];
    const ending=s.lastIndexOf("  return {protocols,");
    return starts.map((m,n)=>({name:m[1],start:m.index,end:n+1<starts.length?starts[n+1].index:ending,full:s.slice(m.index,n+1<starts.length?starts[n+1].index:ending)}));
  };
  const bs=bodySpans(PB),ps=bodySpans(P);
  add("parser nine complete inner declarations",bs.length===9&&ps.length===9);
  for(const before of bs) {
    const after=ps.find(x=>x.name===before.name);
    add("parser whole inner body "+before.name,!!after&&after.full===before.full);
    records.parser_bodies.push({name:before.name,baseline_source:PV.baseline,current_source:ctx.parser.pin,
      baseline_byte_start:H.utf8(PB.slice(0,before.start)).length,
      baseline_byte_end:H.utf8(PB.slice(0,before.end)).length,
      current_byte_start:H.utf8(P.slice(0,after.start)).length,
      current_byte_end:H.utf8(P.slice(0,after.end)).length,
      full:after.full,pin:H.pin(after.full)});
  }
  add("parser entire content after registry unchanged",P.slice(pp.end+4)===PB.slice(bp.end+4));
  const emit=A.definitions.find(x=>x.name==="emit_retained_text").complete_source,main=A.definitions.find(x=>x.name==="main").complete_source;
  add("parser/controller retained schema same",emit.includes('"schema": "'+entry.schema+'"'));
  for(const suffix of ["RETAINED_BEGIN_BASE64=","RETAINED_PART_BASE64=","RETAINED_END_BASE64="])
    add("parser/controller retained marker "+suffix,emit.includes(entry.prefix+"_"+suffix)&&P.includes(suffix));
  add("parser/controller final marker same",C.result_marker===entry.prefix+"_SOURCE_RESULT_BASE64="&&main.includes('"'+C.result_marker+'"')&&P.includes('const prefix = protocol.prefix + "_"')&&P.includes('["RESULT", "SOURCE_RESULT_BASE64="]'));
  add("prepublication findings retained",ctx.history.value.status==="LOCAL_PREPARATION_FINDINGS_CORRECTED_BEFORE_STAGE_OR_EXECUTION"&&ctx.history.value.findings.length===2&&ctx.history.value.source_subjects_changed===0&&ctx.history.value.native_invocations===0);
  add("author template index contains history",ctx.index.value.files.some(x=>x.git_blob===ctx.history.pin.git_blob));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-remaining97-core-two-independent-inert-template-parser-comparison-v1",
    status:failed.length?"REVIEWER_COMPARISON_FAILURE":"CLOSED_INERT_TEMPLATE_PARSER_SOURCE_ONLY",
    subjects:{inputs:ctx.inputs.pin,workflow:ctx.workflow.pin,parser:ctx.parser.pin,controller:ctx.controller.pin,restoration:ctx.restoration.pin,contract:ctx.contract.pin},
    counts:{checks:checks.length,passed:checks.length-failed.length,failures:failed.length,input_operations:37,workflow_operations:14,parser_insertion_bytes:125,preserved_parser_inner_bodies:9,preserved_protocols:23},
    checks,failed,records,
    invocation_counts:{parser_factory:0,parser_method:0,Python_AST:0,fixture:0,controller:0,native:0,original_endpoint:0,payload:0},
    qualification:"Fixed38 fixture, final literal bindings, immutable stage/candidate, parent release, raw identity verification, native invocation remain separate obligations."};
}