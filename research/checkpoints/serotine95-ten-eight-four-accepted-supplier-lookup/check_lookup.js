function checkLookup(input, H) {
  const checks=[];
  function check(name,pass,actual,expected){checks.push({name,pass:!!pass,actual,expected});}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("Exactly the three authorized prefixes",same(input.queries,[[10,8,4],[5,4,2],[2,12,0]]),input.queries,[[10,8,4],[5,4,2],[2,12,0]]);
  for(const [key,v]of Object.entries(input.sources))check("Full source pin: "+key,same(H(v.content),v.pin),H(v.content),v.pin);
  const records={};
  for(const [key,v]of Object.entries(input.acceptance)){check("Full saved acceptance pin: "+key,same(H(v.content),v.pin),H(v.content),v.pin);records[key]=JSON.parse(v.content);}
  for(const key of ["five_small","five_actual","five_history"]){
    const r=records[key],s=input.sources[key+"_source"],a=input.sources[key+"_audit"];
    check("Saved target acceptance: "+key,r.status==="passed",r.status,"passed");
    check("Accepted source identity: "+key,r.source.blob===s.pin.git_blob&&r.source.bytes===s.pin.bytes&&r.source.sha256===s.pin.sha256,r.source,s.pin);
    check("Accepted full audit identity: "+key,r.imported_audit_source.blob===a.pin.git_blob&&r.imported_audit_source.bytes===a.pin.bytes&&r.imported_audit_source.sha256===a.pin.sha256,r.imported_audit_source,a.pin);
    check("Accepted theorem reuse has no current integration claim: "+key,r.canonical_active_integration==="BLOCKED_SEPARATE_GATE_REQUIRED",r.canonical_active_integration,"BLOCKED_SEPARATE_GATE_REQUIRED");
  }
  check("Global saved standalone acceptance",records.global.status==="STANDALONE_ACCEPTED_MODULE",records.global.status,"STANDALONE_ACCEPTED_MODULE");
  check("Global accepted source digest",records.global.source_sha256===input.sources.global_source.pin.sha256&&records.global.source_bytes===input.sources.global_source.pin.bytes,{bytes:records.global.source_bytes,sha256:records.global.source_sha256},input.sources.global_source.pin);
  check("Global original three stages PASS",records.global.stage_receipts.length===3&&records.global.stage_receipts.every(x=>x.status==="PASS"),records.global.stage_receipts.map(x=>x.status),["PASS","PASS","PASS"]);
  for(const r of input.forward_accepted_provenance.full_rows){
    const key=r.module.endsWith("ForwardPrefix")?"forward_prefix":"A124W3Final",s=input.sources[key];
    check("Existing accepted source row: "+r.module,r.source.bytes===s.pin.bytes&&r.source.sha256===s.pin.sha256,r.source,s.pin);
    check("Existing acceptance key retained: "+r.module,typeof r.original_acceptance.replay_key==="string"&&r.original_acceptance.replay_key===r.original_acceptance.record_module_entry.accepted_kernel_key,r.original_acceptance.replay_key,r.original_acceptance.record_module_entry.accepted_kernel_key);
  }
  const knownTable=["forward_prefix","A124W3Final","Agent124Forward","code_cert","fset_tree","fset_data000","fset_data001"];
  for(const key of knownTable){
    const v=input.sources[key],pin=input.forward_accepted_provenance.source_pins.find(x=>x.blob===v.pin.git_blob);
    check("Unchanged published source context: "+key,!!pin&&pin.bytes===v.pin.bytes&&pin.sha256===v.pin.sha256,v.pin,pin||null);
  }
  function rawType(source,name){const at=source.indexOf("theorem "+name),end=source.indexOf(" := by",at);if(at<0||end<0)throw Error("Missing exact public declaration "+name);return source.slice(at+("theorem "+name).length,end);}
  for(const a of input.public_interfaces)check("Exact full public type: "+a.endpoint,rawType(input.sources[a.source_key].content,a.short_name)===a.raw_type,rawType(input.sources[a.source_key].content,a.short_name),a.raw_type);
  for(const key of ["five_small","five_actual","five_history"]){
    const examples=[...input.sources[key+"_audit"].content.matchAll(/\bexample\b([\s\S]*?)\s*:=/g)].map(x=>x[1].trim());
    const api=input.public_interfaces.filter(x=>x.source_key===key+"_source");
    check("Literal imported full types: "+key,examples.length===api.length&&api.every(x=>examples.includes(x.raw_type.trim())),examples,api.map(x=>x.raw_type.trim()));
  }
  const guard=input.public_interfaces.find(x=>x.short_name==="late_prefix_mem");
  check("Late actual-row guard preserved",guard.raw_type.includes("(ht : 100 ≤ t)")&&guard.raw_type.includes("Canonical (orbit 196 t) d L"),guard.clock_premise,"100 <= t");
  const actual=input.public_interfaces.find(x=>x.short_name==="actual196_five_small_incoming");
  check("Positive clock actual cover remains a cover",actual.raw_type.includes("(ht : 0 < t)")&&actual.raw_type.includes("ActualFiveSmallIncoming t U h")&&!actual.raw_type.includes("False"),actual.clock_premise,"0 < t");
  const global=input.public_interfaces.find(x=>x.short_name==="actual196_outer_one_tail");
  check("Global tail has no extra clock or width guard",!global.raw_type.includes("0 < t")&&!global.raw_type.includes("≤ t")&&!global.raw_type.includes("≤ W")&&global.raw_type.includes("columnSum d W 1 ≤ columnSum d W 2 + 2"),global.clock_premise,"No clock or width premise");
  check("Published wordCode interpretation",input.sources.code_cert.content.includes("def codeStep (a d : Nat) : Nat := 19 * a + d")&&input.sources.code_cert.content.includes("wordCode w = w.foldl codeStep 1"),"base19, initial marker1","base19, initial marker1");
  check("All-times table theorem is palindrome-only",input.sources.A124W3Final.content.includes("¬ PalStartsL pre (orbit 196 T)"),true,true);
  const table={A124W3Tree:input.sources.fset_tree.content,A124W3Data000:input.sources.fset_data000.content,A124W3Data001:input.sources.fset_data001.content};
  const queries=pointLookups(table,input.queries);
  check("Exact historical three point paths reproduced",same(queries,input.prior_measured_paths),queries,input.prior_measured_paths);
  for(const q of queries)check("Absent published key "+q.word.join(","),q.result===null&&q.terminal==="empty",{code:q.code,result:q.result,terminal:q.terminal},{code:q.code,result:null,terminal:"empty"});
  check("No prohibited execution in the packet",Object.values(input.scope).every(x=>x===false),input.scope,"All fields false");
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196-documentary-point-lookup-checks-v1",
    status:failed.length?"FAIL":"PASS_DOCUMENTARY_ONLY_NO_NEW_LEAN_ACCEPTANCE",
    passed:checks.length-failed.length,failed:failed.length,checks,queries,
    mathematical_scope:{
      actual_row_exclusion:"Only with the same canonical row at clock t >= 100.",
      early_clock_exclusion:"Not established by this packet.",
      generic_FiveSmall:"A two-column incoming cover, not an obstruction.",
      Global:"Existing all-times outer-one tail restriction; no new predecessor edge proved."
    },
    execution:{unique_point_queries:3,post_reset_point_program_runs:1,new_closure:0,new_scalar_census:0,Lean:0,accepted_proof_replay:0,native:0,original_logs_archives_objects:0,refs:0}
  };
}
