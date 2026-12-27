function checkActual196LastOneActualControlsSource(input,U) {
  const checks=[];
  const ok=(condition,label)=>{if(!condition)throw Error("Source check "+(checks.length+1)+": "+label);checks.push(label);};
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const same=(a,b,label)=>ok(U.equalLosslessValues(a,b),label);
  const pin=r=>{
    ok(r&&typeof r==="object"&&Number.isSafeInteger(r.bytes)&&r.bytes>=0,"Complete source record byte count");
    const git=r.computed_git_blob||r.git_blob;
    ok(typeof git==="string"&&/^[0-9a-f]{40}$/.test(git)&&typeof r.sha256==="string"&&/^[0-9a-f]{64}$/.test(r.sha256),"Complete source record hashes");
    if(r.git_blob&&r.computed_git_blob)ok(r.git_blob===r.computed_git_blob,"Consistent source Git aliases");
    return {bytes:r.bytes,sha256:r.sha256,computed_git_blob:git};
  };
  const rid=body=>U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
  const eqpin=(a,b,label)=>same(pin(a),pin(b),label);
  const project=value=>Object.fromEntries(Object.entries(value).map(([k,v])=>[k,pin(v)]));
  const occ=(text,fragment)=>{let count=0,pos=0;while((pos=text.indexOf(fragment,pos))>=0){count++;pos+=fragment.length;}return count;};
  const has=(text,fragment,label)=>ok(text.includes(fragment),label);
  const only=(text,fragment,label)=>ok(occ(text,fragment)===1,label);
  const parse=w=>JSON.parse(w.body);
  ok(input.schema==="p196-actual196-last1-native-controls-complete-source-input-v1","Exact source-only input schema");
  ok(input.status==="COMPLETE_SOURCE_ONLY_CURRENT_EXECUTION_AND_RAW_DATA_UNBOUND","Input remains source-only");
  ok(input.pool&&input.refs,"Whole authenticated body pool and role map");
  for(const [git,w]of Object.entries(input.pool)){
    ok(typeof w.body==="string","Complete pooled body "+git);
    eqpin(rid(w.body),w.record,"Whole pooled bytes "+git);
    ok(pin(w.record).computed_git_blob===git,"Pooled Git key "+git);
  }
  const get=role=>{const git=input.refs[role];ok(typeof git==="string"&&own(input.pool,git),"Whole role "+role);return input.pool[git];};
  const Vw=get("verifier"),Tw=get("template"),Cw=get("contract"),Rw=get("recipe"),Iw=get("inverse");
  const V=Vw.body,T=parse(Tw),C=parse(Cw),R=parse(Rw),INV=parse(Iw);
  const controller=get("controller"),scopeW=get("scope"),inactiveW=get("inactive"),helper=get("parent_helper"),apiW=get("api");
  const P=controller.body,H=helper.body,S=parse(scopeW),B=parse(inactiveW),A=parse(apiW);
  const donor=get("baseline_reader"),oldTemplate=get("baseline_template");
  const handoff=get("handoff"),hand=parse(handoff),rootW=get("root395"),peerW=get("peer395"),partialW=get("partial395");
  const source=get("source"),audit=get("audit"),ROOT=parse(rootW),PEER=parse(peerW),PART=parse(partialW);
  const literalArray=(text,marker,label)=>{
    const pos=text.indexOf(marker);ok(pos>=0,"Array marker "+label);
    const start=text.indexOf("[",pos+marker.length),end=text.indexOf("]",start);
    ok(start>=0&&end>=start,"Bounded literal array "+label);
    return JSON.parse(text.slice(start,end+1));
  };
  function dictionaryAt(text,marker,label) {
    const begin=text.indexOf(marker);ok(begin>=0,"Dictionary marker "+label);
    const start=text.indexOf("{",begin),stack=[],keys=[];let end=-1;
    ok(start>=0,"Dictionary start "+label);
    for(let i=start;i<text.length;i++){
      const ch=text[i];
      if(ch==="'"||ch==='"'){
        const quote=ch;let j=i+1,value="";
        for(;j<text.length;j++){if(text[j]==="\\"){value+=text[j]+text[j+1];j++;continue;}if(text[j]===quote)break;value+=text[j];}
        ok(j<text.length,"Complete quoted literal "+label);
        let k=j+1;while(k<text.length&&/\s/.test(text[k]))k++;
        if(stack.length===1&&text[k]===":")keys.push(value);
        i=j;continue;
      }
      if(ch==="{"||ch==="["||ch==="(")stack.push(ch);
      else if(ch==="}"||ch==="]"||ch===")"){
        const open=stack.pop();ok((open==="{"&&ch==="}")||(open==="["&&ch==="]")||(open==="("&&ch===")"),"Balanced producer dictionary "+label);
        if(stack.length===0){end=i+1;break;}
      }
    }
    ok(end>start,"Complete producer dictionary "+label);
    ok(new Set(keys).size===keys.length,"Distinct dictionary fields "+label);
    return {keys,body:text.slice(start,end)};
  }
  const between=(text,start,end,label)=>{
    const a=text.indexOf(start),b=text.indexOf(end,a+start.length);
    ok(a>=0&&b>a,"Complete source section "+label);return text.slice(a,b);
  };
  only(V,"function verifyActual196LastOneActual(input, U)","Exact pure last1 native entry");
  Function(V);
  ok(!/\b(?:fetch|XMLHttpRequest|spawn|execFile)\s*\(/.test(V),"No I/O or process-launch calls in actual reader");
  ok(!V.includes("tools.")&&!V.includes("child_process")&&!V.includes("node:")&&!/\brequire\(\s*["']/.test(V),"No external execution machinery in reader");
  only(V,"function readActual196FixedAccepted395Authority(input,U)","One fixed-authority helper");
  has(V,'input.schema==="p196-actual196-last1-after395-actual-input-v1"',"Exact future input discriminator");
  same(T.schema,"p196-actual196-last1-after395-actual-input-v1","Template input schema");
  eqpin(T.source_verifier,Vw.record,"Template selected native reader");
  same(T.source_entry,"verifyActual196LastOneActual(input,U)","Template native entry");
  same(C.entry,T.source_entry,"Contract native entry");
  eqpin(C.native_verifier,Vw.record,"Contract selected reader");
  eqpin(C.input_template,Tw.record,"Contract selected NULL template");
  eqpin(R.native_verifier,Vw.record,"Recipe selected reader");
  eqpin(R.template,Tw.record,"Recipe selected NULL template");
  eqpin(R.output_contract,Cw.record,"Recipe exact complete contract");
  same(R.native_entry,T.source_entry,"Recipe native entry");
  const ex=Object.keys(parse(oldTemplate).external_expected);
  ok(ex.length===22&&new Set(ex).size===22,"Existing22 external fields retained");
  same(Object.keys(T.external_expected),ex,"Template exact22 external fields");
  same(Object.keys(R.external_expected),ex,"Recipe exact22 external fields");
  same(C.current_external_fields,ex,"Contract exact22 external fields");
  same(literalArray(V,"  keys(e,","native external bridge"),ex,"Reader exact22 external fields");
  for(const key of ex){
    ok(T.external_expected[key]===null,"Template current NULL "+key);
    ok(R.external_expected[key]===null,"Recipe current NULL "+key);
    ok(C.current_external_defaults[key]===null,"Contract current NULL "+key);
  }
  ok(T.raw_files===null&&R.raw_files===null&&C.current_raw_files===null,"No fabricated current native originals");
  for(const key of ["current_execution","current_raw_files","current_binding_originals","current_carrier","current_admission"])ok(input[key]===null,"Source input current NULL "+key);
  for(const[key,value]of Object.entries(input.operations))ok(value===0,"No source-work prohibited operation "+key);
  eqpin(T.fixed_scope.record,scopeW.record,"Template literal scope");
  same(T.fixed_scope.body,scopeW.body,"Template complete scope body");
  eqpin(T.fixed_binding_template.record,inactiveW.record,"Template literal inactive binding");
  same(T.fixed_binding_template.body,inactiveW.body,"Template whole inactive binding");
  eqpin(T.fixed_handoff.record,handoff.record,"Template full existing source handoff");
  same(T.fixed_handoff.body,handoff.body,"Template complete source handoff body");
  for(const[role,key]of [["peer395","fixed_parent395_peer"],["partial395","fixed_parent395_root_partial"],["original_attempt395","fixed_original395_attempt"]]){
    const w=get(role);eqpin(T[key].record,w.record,"Template fixed "+role);same(T[key].body,w.body,"Template whole fixed "+role);
  }
  const fixedExpected={controller:"1abc9365ef175eaecf4037e65558a28f0d5900c7",scope:"63e313bab947d0d8f40047ca36205fc5c691e192",inactive:"a491117bd2acd4dbc62238e81d1560a3e3038174",parent_helper:"aaa5b55c042b19f8e49ade8067be4a8bc29e91fd",api:"41c968790cb3cf3b648366c00214ec01977c4a4a"};
  for(const[role,git]of Object.entries(fixedExpected))ok(pin(get(role).record).computed_git_blob===git,"Exact saved producer "+role);
  for(const role of ["controller","scope","inactive","parent_helper","source","audit","handoff"])eqpin(A.selected[role],get(role).record,"API selected "+role);
  eqpin(C.producer.component_source_index,get("component_index").record,"Final immutable component source index");
  eqpin(C.producer.source_author_review,get("component_author_review").record,"Final saved component author review");
  eqpin(C.producer.source_output_contract,get("component_output_contract").record,"Final component output contract");
  same(parse(get("component_author_review")).status,"AUTHOR837_SOURCE_DATA_INVERSE_PASS_NATIVE_UNRUN","Author837 source result reused without invocation");
  eqpin(B.controller_record,controller.record,"Inactive controller pin");
  eqpin(B.scope_record,scopeW.record,"Inactive scope pin");
  has(P,"SPEC = "+JSON.stringify({bytes:scopeW.record.bytes,sha256:scopeW.record.sha256,git_blob:scopeW.record.computed_git_blob}),"Controller authenticates literal selected scope");
  has(P,"class Actual196LastOne(g.StandaloneGate):","Literal selected native class");
  has(P,"def __init__(self, spec, spec_raw, binding, binding_raw):","Exact class constructor");
  has(P,'g.WORK_NAME = spec["paths"]["work_directory"]',"Exact current work-directory selection");
  same(S.paths.work_directory,A.work_directory,"Scope/API current working directory");
  same(S.paths.controller,"actual196_last1.py","Literal selected controller filename");
  same(S.schema,"p196-actual196-last1-after395-spec-v1","Literal selected scope schema");
  same(S.status,"INACTIVE_SOURCE_ONLY_ACCEPTED395_AND_REPAIRED_LAST1_BOUND","Literal source scope state");
  has(P,'spec["schema"] == "'+S.schema+'"',"Producer scope schema entry guard");
  has(P,'spec["status"] == "'+S.status+'"',"Producer scope status entry guard");
  has(V,'scope.schema==="'+S.schema+'"&&scope.status==="'+S.status+'"',"Native reader exact scope entry guards");
  same(B.state,"INACTIVE_SOURCE_ONLY_ACCEPTED395_BOUND_NO_CURRENT_EXECUTION","Literal inactive state");
  has(V,'inactive.state==="'+B.state+'"',"Reader literal inactive state");
  same(B.schema,A.binding.schema,"Binding schema producer/API");
  same(B.supplier_mode,A.binding.supplier_mode,"Binding supplier mode producer/API");
  same(Object.keys(B),A.binding.keys,"Exact24 inactive binding keys");
  same(literalArray(P,"BINDING_KEYS = ","producer binding"),A.binding.keys,"Producer exact24 binding keys");
  same(literalArray(V,"  keys(binding,","reader binding"),A.binding.keys,"Reader exact24 binding keys");
  ok(A.binding.keys.length===24,"Native binding24");
  for(const[field,value]of [["schema",A.binding.schema],["state",A.binding.state],["supplier_mode",A.binding.supplier_mode]]){
    has(P,'binding["'+field+'"] == "'+value+'"',"Producer current binding "+field);
    has(V,'binding.'+field+'==="'+value+'"',"Reader current binding "+field);
  }
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","host_input_validation_record"])ok(B[key]===null,"Native source binding current NULL "+key);
  ok(B.provider_requests_by_component===0&&B.accepted_dependency_native_runs===0&&B.current_native_prior_attempts===4,"Binding zero operations and cumulative prior4");
  same(S.counts,A.counts,"Literal producer counts/API");
  const cm=/^COUNTS = (\{[^\n]+\})$/m.exec(P);ok(cm,"Producer whole COUNTS literal");same(JSON.parse(cm[1]),S.counts,"Producer executable exact COUNTS");
  same(S.counts,{fresh_modules:1,new_full_endpoints:1,explicit_arguments:5,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_parent_objects:3,retained_parent_context_files:8,new_fixed_source_audit_files:2,initial_context_objects:3,initial_context_files:10,final_context_objects:4,final_context_files:11,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:5,supplemental_explicit_arguments:0,full_audit_examples:1},"Only full5 new triple with strict3/8→3/10→4/11");

  same(S.targets,hand.targets,"Literal full5 handoff target");
  ok(S.targets.length===1,"Exactly one fresh target");
  const target=S.targets[0],statement=target.full_statements[0];
  eqpin(target.source,source.record,"Exact repaired source bytes");
  eqpin(target.audit,audit.record,"Exact unchanged imported audit bytes");
  same(target.imports,[S.parent395.accepted_generic_module],"Only the admitted generic import");
  same(target.endpoints,["P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded"],"Exact qualified actual196 endpoint");
  same(target.source_axiom_endpoints,target.endpoints,"Complete source query set");
  same(target.audit_axiom_endpoints,target.endpoints,"Complete imported query set");
  same(target.source_print_names,target.endpoints,"Literal full source print name");
  ok(target.audit_examples===1&&target.full_statements.length===1&&target.supplemental_statements.length===0,"One complete caller and no supplemental expansion");
  same(statement.argument_names,["t","d","L","hc","hL"],"Exact five explicit argument names and order");
  ok(statement.explicit_arguments===5&&target.audit_explicit_arguments===5,"Exact full5 counts");
  only(source.body,statement.public_header+" := by","Literal entire public theorem header");
  only(audit.body,statement.full_block,"Literal entire imported caller");
  only(audit.body,statement.full_header+statement.header_delimiter,"Literal imported type and delimiter");
  only(audit.body,statement.full_call,"Literal full5 application");
  same([...source.body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports,"Source import closure unchanged");
  same([...audit.body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[target.module],"Imported audit only imports current module");
  same([...source.body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.source_print_names,"Literal source queries");
  same([...audit.body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.audit_axiom_endpoints,"Literal imported audit queries");
  ok(!/\b(sorry|admit|axiom|unsafe)\b/.test(source.body)&&!/\b(sorry|admit|axiom|unsafe)\b/.test(audit.body),"No admitted proof placeholders in fixed source or audit");
  ok(target.prior_native_attempts===0&&target.selected_source_native_attempts===0&&target.source_native_acceptance===null,"Selected repaired source remains unattempted");
  same(S.source_control.logical_module_prior_attempts,[1],"One historical logical wrapper attempt");
  same(S.source_control.selected_source_native_attempts,[0],"Zero exact selected-source attempts");
  same(S.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Unchanged allowed standard axioms");
  same(S.prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Exact cumulative ancestry debit");
  same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged cumulative finite caps");
  same(A.remaining_native_budget,{wall_seconds:969,cpu_seconds:1043},"Exact remaining budget");
  same(C.costs.prior,S.prior_native_costs,"Contract cumulative debit");
  same(C.costs.caps,S.native_group_caps,"Contract cumulative caps");
  same(C.costs.strict_limits,S.limits,"Contract literal strict limits");
  ok(S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3,"Exact8GiB one-CPU audit60 cleanup3");
  ok(S.full28_native_costs_included===false&&C.costs.full28_native_costs_included===false,"Separate full28 native budget");
  has(P,'caps["wall_seconds"] - prior["wall_seconds"]',"Producer cumulative prior wall subtraction");
  has(P,'caps["cpu_seconds"] - prior["cpu_seconds"]',"Producer cumulative prior CPU subtraction");
  has(V,"r.prior_wall_seconds===231&&r.prior_cpu_seconds===157&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200","Reader exact prior-inclusive cost fields");
  has(V,"availableGroupWall===969&&availableGroupCPU===1043","Reader exact remaining envelope");
  const originalAttempt=U.parseLosslessJSON(get("original_attempt395").body).value;
  same(originalAttempt.prior_native_history,S.retry_history,"Literal378 history retained");
  same(originalAttempt.current_retry_native_history,S.retry_history385,"Literal385 history retained");
  same(originalAttempt.continuation391_native_history,S.retry_history391,"Literal391 history retained");
  const currentHistory=S.retry_history395;
  same(currentHistory.execution,S.parent395.execution,"Separate395 history execution");
  same(currentHistory.measured_cost_lexemes,{wall_seconds:"29.358157342",measured_child_cpu_seconds:"4.507999"},"Original395 decimal lexemes");
  same(currentHistory.previous_charge,{attempts:3,wall_seconds:201,cpu_seconds:152},"Previous ancestry charge remains historical");
  same(currentHistory.current_charge,{attempts:1,wall_seconds:30,cpu_seconds:5},"Positive decimal ceilings of395 costs");
  same(currentHistory.cumulative_charge,S.prior_native_costs,"Ancestry4/231/157 charged once");
  same(currentHistory.remaining_budget,A.remaining_native_budget,"Exact remaining969/1043");
  ok(currentHistory.charged_integers_are_measurements===false&&currentHistory.method==="EXACT_POSITIVE_DECIMAL_CEILING","Conservative charge is not a measured value");
  ok(currentHistory.accepted_generic_native_reruns===0&&currentHistory.failed_wrapper_object_installed===false,"No accepted rerun or old failed object");
  for(const [field,role]of [["root_adoption_record","root395"],["root_prefix_record","partial395"],["independent_review_record","peer395"],["original_stage03_record","original_stage03"]])eqpin(S.parent395[field],get(role).record,"Exact fixed395 authority "+field);
  same(S.parent395.execution,ROOT.execution,"Scope fixed395 original execution");
  same(project(S.parent395.accepted_context),project(ROOT.accepted_context),"Scope and Root literal accepted8 projection");
  same(project(S.parent395.accepted_context),project(PEER.accepted_context),"Scope and peer literal accepted8 projection");
  same(project(S.parent395.accepted_context),project(PART.accepted_context),"Scope and historical partial decision projection");
  ok(Object.keys(S.parent395.accepted_context).length===8&&Object.keys(S.parent395.accepted_context).filter(p=>p.endsWith(".olean")).length===3,"Accepted3-object8-file parent only");
  ok(S.parent395.future_physical_carrier_equality_to_historical395===false,"Future carrier is not required to equal historical395");
  ok(!V.includes('pinned(binding.current_carrier_record,scope.parent395.historical_primary_artifact')&&!V.includes('same(validation.parent_execution,accepted395.root.execution'),"No historical/current carrier or parent execution conflation");
  same(A.direct_input_paths,S.direct_input_paths,"API literal direct13 paths");
  ok(A.direct_input_file_count===13&&new Set(S.direct_input_paths).size===13,"Exactly13 distinct direct files");
  same(literalArray(V,"same(scope.direct_input_paths,","reader direct paths"),S.direct_input_paths,"Reader literal direct13 set");
  same(literalArray(V,"  keys(validation,","reader host validation"),A.host_input_validation.required_fields,"Exact37 host validation fields");
  same(A.host_input_validation.required_fields,S.host_input_validation_contract.required_fields,"Producer/API host receipt37");
  ok(A.host_input_validation.required_fields.length===37,"Host receipt field count37");
  has(V,'validation.schema==="'+A.host_input_validation.schema+'"&&validation.status==="'+A.host_input_validation.status+'"',"Reader literal host receipt schema/status");
  has(H,'validation["schema"] == "'+A.host_input_validation.schema+'"',"Producer literal host receipt schema");
  has(H,'validation["status"] == "'+A.host_input_validation.status+'"',"Producer literal host receipt status");
  has(H,'physical_parent["terminal_conclusion"] in ("success", "failure")',"Producer lower-case physical parent outcome");
  has(V,'["success","failure"].includes(validation.parent_execution.terminal_conclusion)',"Reader lower-case physical parent outcome");
  has(V,'same(validation.accepted395_execution,accepted395.root.execution',"Historical395 execution has a separate field");
  has(V,'pinned(validation.current_carrier_record,binding.current_carrier_record',"Current physical-carrier join");
  has(V,'for(const k of ["primary_binding_record","parent_custody_validation_record"])require(pin(validation[k]).bytes>0',"Positive current physical receipt identities");
  has(V,'require(pin(validation.runtime_materialization_record).bytes>0',"Positive current R95 materialization receipt");
  has(H,'for key in ("primary_binding_record", "parent_custody_validation_record", "runtime_materialization_record"):',"Producer requires all three positive physical receipt identities");
  eqpin(S.parent395.exact_runtime_zip_record,{bytes:563141676,computed_git_blob:"8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68",sha256:"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},"Exact approved R95 archive metadata");
  has(V,'pinned(validation.exact_runtime_zip_record,parent395.exact_runtime_zip_record',"Reader exact approved R95 bytes");
  has(V,'validation.runtime_manifest_sha256===scope.runtime.manifest_sha256&&validation.runtime_regular_file_count===scope.runtime.regular_file_count',"Reader exact approved R95 tree");
  same(S.runtime.manifest_sha256,"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9","Exact R95 manifest");
  ok(S.runtime.regular_file_count===4672,"Exact R95 regular member count");
  const parentBase=dictionaryAt(H,'    return {"schema": "p196-actual196-last1-accepted395-parent-validation-v1"',"helper parent receipt");
  const parentExtra=dictionaryAt(P,"parent_receipt.update(","producer parent receipt update");
  const parentFields=[...parentBase.keys,...parentExtra.keys];
  ok(parentBase.keys.length===24&&parentExtra.keys.length===3&&new Set(parentFields).size===27,"Helper24 plus producer3 gives27 native parent fields");
  same(literalArray(V,"    keys(parent,","reader native parent"),parentFields,"Reader exact native parent27 field order");
  const acceptance=dictionaryAt(P,"        receipt = ","native acceptance");
  const attemptDictionary=dictionaryAt(P,'        result = {"schema": "p196-actual196-last1-attempt-v1"',"native attempt");
  for(const field of ["prior_native_history","current_retry_native_history","continuation391_native_history","continuation395_native_history","logical_module_prior_attempts","selected_source_native_attempts","full28_native_costs_included","native_costs"]){
    ok(acceptance.keys.includes(field),"Acceptance emitted field "+field);
    ok(attemptDictionary.keys.includes(field),"Attempt emitted field "+field);
    has(V,field,"Reader checks history/cost field "+field);
  }
  for(const [field,schemaField]of [["prior_native_history","retry_history"],["current_retry_native_history","retry_history385"],["continuation391_native_history","retry_history391"],["continuation395_native_history","retry_history395"]]){
    has(P,'"'+field+'": self.scope["'+schemaField+'"]',"Producer literal history role "+field);
    has(V,"r."+field+",", "Reader compares history role "+field);
  }
  const stageNames=["01-compile","02-replay","03-audit"];
  same(S.output_contract.native_stage_prefixes,stageNames,"Exact three new stage names");
  same(C.native_output.stage_names,stageNames,"Contract exact serial triple");
  const successFiles=[];
  for(const phase of ["compiler-before-native","compiler-after-native"]){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])successFiles.push("stages/"+phase+"/"+tail);successFiles.push(phase+".json");}
  for(const name of stageNames){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])successFiles.push("stages/"+name+"/"+tail);successFiles.push("stage-inputs/"+name+".json","stage-results/"+name+".json");}
  successFiles.push("accepted395-parent-validation.json","actual196-last1-acceptance.json","attempt-result.json");
  same(A.output.native_success_members,successFiles,"Exact literal31-member API set and order");
  same(C.native_output.native_success_members,successFiles,"Contract exact31-member set");
  ok(successFiles.length===31&&new Set(successFiles).size===31&&A.output.native_success_count===31,"31 distinct native originals");
  for(const path of A.output.host_separate_export.members)ok(!successFiles.includes(path),"Separate host original outside native31 "+path);
  has(V,'expectedSuccess.length===31&&new Set(expectedSuccess).size===31',"Executable complete31 success requirement");
  has(P,'self.observed_compiler("before-native")',"Producer before-native compiler observation");
  has(P,'self.observed_compiler("after-native")',"Producer after-native compiler observation");
  has(P,'for kind in ("compile", "replay", "audit"):',"Producer compile replay audit order");
  has(P,'observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")',"Only selected new source triple");
  has(P,'observations["compile"] == observations["audit"]',"Producer source/audit axiom equality");
  has(P,'len(self.accepted) == 1 and len(self.objects) == 4 and len(final) == 11',"Producer final strict4/11");
  has(P,'len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records)',"Producer all three completed stages");
  has(P,'all(final[p] == old for p, old in self.parent_snapshot.items())',"Producer accepted8 epoch immutability");

  same(between(V,"  const require = ","  require(obj(input)","current byte primitives"),
       between(donor.body,"  const require = ","require(obj(input)","donor byte primitives"),
       "Unchanged lossless number, byte, fingerprint and identity primitives");
  same(between(V,"  function checkProcess(","  function printed(","current process"),
       between(donor.body,"  function checkProcess(","  function printed(","donor process"),
       "Unchanged exact process/command/resource checker");
  same(between(V,"  require(obj(input.raw_files)","  const missingSuccess=","current raw bridge"),
       between(donor.body,"  require(obj(input.raw_files)","  const missingSuccess=","donor raw bridge"),
       "Unchanged raw extraction-index bijection and canonical bytes");
  same(between(V,"  for(const [i,name]of attempted.entries())","  pass(\"Exact attempted prefix","current attempted stages"),
       between(donor.body,"  for(const [i,name]of attempted.entries())","  pass(\"Exact attempted prefix","donor attempted stages"),
       "Unchanged serial attempted-stage/process/full-interface joins");
  has(V,'e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0',"Complete original membership mandatory for success");
  has(V,'e.terminal_outcome==="FAILURE"',"Explicit genuine partial-failure branch");
  has(V,'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',"Partial failures cannot yield new admission");
  has(V,'no_missing_context_or_stream_reconstructed:true,checks,check_count:checks.length};',"Partial result count after every normalization");
  has(V,'aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds),\n    checks,check_count:checks.length};',"Success count after every normalization");
  has(V,'full_component_originals_matched:true,full_host_or_archive_admission:false',"Native success remains distinct from outer admission");
  has(V,'same(parent.original_stage03_context,accepted395.originalContext',"Native preserves complete original395 ten-file epoch");
  has(V,'same(projection(parent.accepted_context_identity),accepted395.acceptedContext',"Native restores only admitted8 byte projection");
  has(V,'Object.keys(baseEpoch).length===8&&Object.keys(baseEpoch).filter(path=>path.endsWith(".olean")).length===3',"Current restored3/8 epoch gate");
  has(V,'keys(parent.initial_context_records,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])]',"Initial3/10 exact two added source/audit paths");
  has(V,'for(const path of Object.keys(baseEpoch))same(finalEpoch[path],baseEpoch[path]',"Final epoch preserves every accepted file");
  has(V,'same(r.continuation395_native_history,history395',"Exact fourth history join in actual receipts");
  const host=A.output.host_separate_export;
  for(const [key,value]of Object.entries(host))same(C.separate_host_output[key],value,"Contract separate host field "+key);
  same(host.members,["receipts/current-component-binding.json","receipts/host-accepted395-input-validation.json"],"Two separate original members");
  ok(host.prefix==="ACTUAL196_LAST1_HOST_BINDING"&&host.first_transfer_id===9600000000&&host.maximum_files===2,"Exact separate prefix and transfer pair");
  ok(host.chunk_raw_bytes===12288&&host.chunk_base64_bytes===16384&&host.per_file_bytes===1048576&&host.total_original_bytes===2097152&&host.console_bytes===4194304&&host.wall_seconds===20,"Unchanged bounded separate framing");
  ok(host.native_raw_members_added===0&&host.original_bytes_rewritten===0&&host.missing_originals_synthesized===0&&host.provider_requests===0&&host.native_processes===0,"Separate originals add no native members or work");
  ok(C.separate_host_output.source_decoder===null,"Future separate decoder identity remains external");
  eqpin(C.decoder.native,get("generic_decoder").record,"Unchanged generic native decoder");
  eqpin(C.decoder.utility,get("utility").record,"Unchanged byte/lossless utility");
  same(R.steps[1].options,{expectedLog:null,expectedChunkBytes:32768},"Exact generic decoder options without fabricated log");
  eqpin(R.steps[1].source,get("generic_decoder").record,"Recipe generic decoder source");
  ok(R.steps[2].source===null,"Separate host decoder stays externally selected");
  same(R.steps[2].ids,[9600000000,9600000001],"Separate decoder transfer IDs");
  same(R.steps[2].members,host.members,"Separate decoder exact two members");
  for(const key of ["actual_chunk_counts","actual_stream_sizes","new_object_sizes","current_raw_files"])ok(C.native_output[key]===null,"Unknown actual quantity remainsNULL "+key);
  ok(C.costs.current_measured_costs===null&&C.costs.current_new_ceiling_charge===null,"Future measured and charged costs not invented");
  for(const key of ["future_execution","future_current_carrier","future_runtime_location","future_native_acceptance"])ok(A[key]===null,"Producer API currentNULL "+key);
  for(const [key,value]of Object.entries(R.source_only_operations))ok(value===0,"Recipe source-only zero "+key);
  ok(typeof input.authorship_disclosure==="string"&&input.authorship_disclosure.includes("actual395")&&input.authorship_disclosure.includes("not an independent actual acceptance"),"Prior infrastructure and actual395 authorship disclosed");
  ok(INV.current_execution===null&&INV.actual_reader_invocations===0&&INV.fixture_invocations===0,"Inverse is source-only and unbound");
  ok(INV.pair_count===6&&INV.stage_count===37&&INV.position_count===40&&INV.pairs.length===6,"Complete6/37/40 positioned inverse");
  for(const [git,w]of Object.entries(INV.pool)){eqpin(rid(w.body),w.record,"Inverse whole pooled body "+git);ok(pin(w.record).computed_git_blob===git,"Inverse pooled body key "+git);}
  let stages=0,positions=0;
  for(const pair of INV.pairs){
    eqpin(rid(pair.before.body),pair.before.record,"Pair complete before "+pair.name);
    eqpin(rid(pair.after.body),pair.after.record,"Pair complete after "+pair.name);
    let body=pair.before.body;
    for(const step of pair.stages){
      stages++;eqpin(rid(body),step.before,"Forward stage before "+pair.name+"/"+step.label);
      ok(Array.isArray(step.spans)&&step.spans.length>0,"Positioned stage edits "+pair.name+"/"+step.label);
      const spans=[...step.spans].sort((a,b)=>a.position-b.position);let previousEnd=0;
      for(const span of spans){
        positions++;ok(Number.isSafeInteger(span.position)&&span.position>=previousEnd,"Ordered nonoverlapping span");
        ok(typeof span.old_text==="string"&&typeof span.new_text==="string","Whole literal before/after span");
        same(body.slice(span.position,span.position+span.old_text.length),span.old_text,"Exact source-position before text");
        if(own(span,"byte_offset"))same(U.utf8Encode(body.slice(0,span.position),U.LIMITS.logical_record_bytes).length,span.byte_offset,"Exact UTF8 span offset");
        previousEnd=span.position+span.old_text.length;
      }
      for(const span of [...spans].reverse())body=body.slice(0,span.position)+span.new_text+body.slice(span.position+span.old_text.length);
      eqpin(rid(body),step.after,"Forward stage after "+pair.name+"/"+step.label);
    }
    same(body,pair.after.body,"Complete forward reconstruction "+pair.name);
    for(const step of [...pair.stages].reverse()){
      eqpin(rid(body),step.after,"Inverse stage after "+pair.name+"/"+step.label);
      let delta=0;const shifted=[...step.spans].sort((a,b)=>a.position-b.position).map(span=>{const out={...span,new_position:span.position+delta};delta+=span.new_text.length-span.old_text.length;return out;});
      for(const span of [...shifted].reverse()){
        same(body.slice(span.new_position,span.new_position+span.new_text.length),span.new_text,"Exact inverse current text");
        body=body.slice(0,span.new_position)+span.old_text+body.slice(span.new_position+span.new_text.length);
      }
      eqpin(rid(body),step.before,"Inverse stage before "+pair.name+"/"+step.label);
    }
    same(body,pair.before.body,"Complete inverse reconstruction "+pair.name);
  }
  ok(stages===37&&positions===40,"Every stage and position checked in both directions");
  for(const [name,role]of [["ActualVerifier.js","verifier"],["InputTemplate.json","template"],["OutputContract.json","contract"],["Recipe.json","recipe"]]){
    const pair=INV.pairs.find(p=>p.name===name);ok(pair,"Selected complete pair "+name);
    eqpin(pair.after.record,get(role).record,"Selected final pair identity "+name);
    same(pair.after.body,get(role).body,"Selected final pair whole body "+name);
  }
  return {
    schema:"p196-actual196-last1-native-controls-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NATIVE_ACTUAL_AND_FIXTURE_UNRUN",
    entry:"checkActual196LastOneActualControlsSource(input,U)",
    selected:Object.fromEntries(["verifier","template","contract","recipe","inverse","controller","scope","inactive","parent_helper","api","component_index"].map(role=>[role,pin(get(role).record)])),
    scope:{new_modules:1,full_endpoints:1,explicit_arguments:5,native_stages:3,native_originals:31,separate_host_originals:2,direct_inputs:13,binding_fields:24,host_validation_fields:37,parent_validation_fields:27},
    contexts:{accepted:{objects:3,files:8},initial:{objects:3,files:10},final:{objects:4,files:11}},
    prior_native_costs:S.prior_native_costs,cumulative_caps:S.native_group_caps,remaining:A.remaining_native_budget,
    full_inverse:{pairs:6,stages,positions},external_null_fields:22,current_execution:null,current_admission:null,
    authorship_disclosure:input.authorship_disclosure,
    operations:{actual_reader:0,fixed_authority_reader:0,fixture:0,decoder:0,native:0,provider:0,old_source_gate:0},
    checks,check_count:checks.length
  };
}
