function independentlyReviewLeftIntake(B,H,G) {
  const checks=[], canon=x=>JSON.stringify(H.canon(x)), equal=(a,b)=>canon(a)===canon(b);
  function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
  function eq(id,a,b){check(id,equal(a,b),equal(a,b)?undefined:{actual:a,expected:b});}
  function pinOf(x){return {git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes};}
  function text(sha){if(typeof B.texts[sha]!=="string")throw Error("Missing complete ordinary input "+sha);return B.texts[sha];}
  function json(sha){return JSON.parse(text(sha));}
  function pin(id,s,p){eq(id,G.textPin(s),pinOf(p));}
  function positions(s,needle){if(!needle.length)throw Error("Empty transform");const a=[];for(let p=0;(p=s.indexOf(needle,p))>=0;p+=needle.length)a.push(p);return a;}
  const PK=json(B.packet),API=json(PK.metadata.api.git_blob||PK.metadata.control_api?.git_blob||B.api),INV=json(B.inverse);
  const O=json(PK.controls.outer_plan.git_blob), W=text(PK.controls.wrapper.git_blob), WF=text(PK.controls.workflow.git_blob);
  const C=json(B.contract),A=json(PK.root_acceptance.git_blob),M=json(B.manifest),CU=json(B.custody);
  eq("fixed.subject",B.candidate,"48ab9fb80893cd9a43fb52e6bcc1124c132af48d");
  eq("fixed.parent",PK.fixed_parent.commit,"140372f457960cd2412348b3154efc1cf9595280");
  eq("fixed.tree",B.tree,"1ca9183b4a749b7e8e7fa4f553798085e8757d5a");
  eq("fixed.baseline",PK.executed_baseline.commit,"34366a32808be1ea14271829882a93a09d7a5c8a");
  const bodyPins=new Map();
  for(const r of M.payloads){pin("readback."+r.path,text(r.pin.git_blob),r.pin);bodyPins.set(r.pin.git_blob,r.pin);}
  eq("custody.payload_count",M.payloads.length,75);
  eq("custody.payload_bytes",M.payloads.reduce((s,r)=>s+r.pin.bytes,0),16132049);
  eq("custody.manifest_count",M.payload_count,M.payloads.length);
  eq("custody.manifest_bytes",M.payload_bytes,16132049);
  eq("custody.unique_paths",new Set(M.payloads.map(r=>r.path)).size,M.payloads.length);
  eq("custody.author_count",CU.payload_count,M.payload_count);
  eq("custody.author_bytes",CU.payload_bytes,M.payload_bytes);
  eq("custody.actual_map_null",PK.actual_output.modules,null);
  eq("custody.actual_receipt_null",PK.actual_output.intake_receipt,null);
  const expectedGroups={wrapper:31,assembler:17,workflow:12},expectedRoots={outer_plan:11,result_plan:2,directory:5};
  for(const [name,T] of Object.entries(INV.transformations)){
    const before=text(T.baseline.git_blob),after=text(T.current.git_blob);
    pin("inverse."+name+".baseline",before,T.baseline);pin("inverse."+name+".current",after,T.current);
    if(T.groups){
      eq("inverse."+name+".group_count",T.groups.length,expectedGroups[name]);
      let forward=before;
      for(const [i,g] of T.groups.entries()){
        eq("inverse."+name+"."+i+".index",g.index,i);
        pin("inverse."+name+"."+i+".before_identity",forward,g.before_pin);
        eq("inverse."+name+"."+i+".positions",positions(forward,g.before),g.positions_before_utf16);
        eq("inverse."+name+"."+i+".occurrences",positions(forward,g.before).length,g.count);
        forward=forward.split(g.before).join(g.after);
        eq("inverse."+name+"."+i+".after_positions",g.positions_before_utf16.map((q,j)=>q+j*(g.after.length-g.before.length)),g.positions_after_utf16);
        check("inverse."+name+"."+i+".after_slices",g.positions_after_utf16.every(q=>forward.slice(q,q+g.after.length)===g.after));
        pin("inverse."+name+"."+i+".after_identity",forward,g.after_pin);
      }
      eq("inverse."+name+".complete_forward",forward,after);
      let reverse=after;
      for(let i=T.groups.length-1;i>=0;i--){const g=T.groups[i];
        const ps=g.positions_after_utf16;for(let j=ps.length-1;j>=0;j--){const q=ps[j];
          check("inverse."+name+"."+i+".reverse_slice."+j,reverse.slice(q,q+g.after.length)===g.after);
          reverse=reverse.slice(0,q)+g.before+reverse.slice(q+g.after.length);}
        pin("inverse."+name+"."+i+".reverse_identity",reverse,g.before_pin);
      }
      eq("inverse."+name+".complete_reverse",reverse,before);
    } else {
      eq("inverse."+name+".root_count",T.roots.length,expectedRoots[name]);
      let f=JSON.parse(before),r=JSON.parse(after);
      eq("inverse."+name+".unique_roots",new Set(T.roots.map(x=>x.key)).size,T.roots.length);
      const roots=new Set(T.roots.map(x=>x.key));
      for(const g of T.roots){eq("inverse."+name+"."+g.key+".old",f[g.key],g.before);eq("inverse."+name+"."+g.key+".new",r[g.key],g.after);f[g.key]=g.after;r[g.key]=g.before;}
      eq("inverse."+name+".semantic_forward",f,JSON.parse(after));eq("inverse."+name+".semantic_reverse",r,JSON.parse(before));
      eq("inverse."+name+".unchanged_roots",Object.keys(JSON.parse(before)).filter(k=>!roots.has(k)).map(k=>[k,JSON.parse(before)[k]]),Object.keys(JSON.parse(after)).filter(k=>!roots.has(k)).map(k=>[k,JSON.parse(after)[k]]));
      eq("inverse."+name+".exact_forward",JSON.stringify(f,null,2)+"\n",after);
      eq("inverse."+name+".exact_reverse",JSON.stringify(r,null,2)+"\n",before);
    }
  }
  function headerEnd(s,start){let depth=0,q=null,esc=false;for(let i=start;i<s.length;i++){const c=s[i];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c===q)q=null;continue;}if(c==='"'||c==="'"){q=c;continue;}if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c===":"&&depth===0)return i+1;}throw Error("Header terminator absent");}
  const fullGroups=[...API.complete_declarations,...API.baseline_wrapper_and_assembler_declarations];
  const groupMap=new Map();
  for(const [gi,g] of fullGroups.entries()){
    const s=text(g.source.git_blob);pin("api.source."+gi,s,g.source);
    const matches=[...s.matchAll(/^([ \t]*)def\s+([A-Za-z_][A-Za-z_0-9]*)\(/gm)];
    eq("api.declarations_complete."+gi,g.declarations.map(d=>[d.start_utf16,d.name,d.indent]),matches.map(m=>[m.index,m[2],m[1].length]));
    for(const [di,d] of g.declarations.entries()){
      const id="api.slice."+gi+"."+di;
      eq(id+".complete_text",s.slice(d.start_utf16,d.end_utf16),d.text);
      eq(id+".header",s.slice(d.start_utf16,d.header_end_utf16).trimEnd(),d.header.trimEnd());
      pin(id+".identity",d.text,d.pin);
      eq(id+".exact_signature",d.header.trimEnd(),s.slice(d.start_utf16,headerEnd(s,d.start_utf16)));
      check(id+".bounds",Number.isInteger(d.start_utf16)&&d.start_utf16>=0&&d.header_end_utf16>d.start_utf16&&d.end_utf16>=d.header_end_utf16&&d.end_utf16<=s.length);
    }
    if(g.entrypoint){const e=g.entrypoint;eq("api.entrypoint."+gi,s.slice(e.start_utf16,e.end_utf16),e.text);pin("api.entrypoint_identity."+gi,e.text,e.pin);}
    groupMap.set((gi<API.complete_declarations.length?"current:":"baseline:")+g.role,g);
  }
  eq("api.current_declaration_count",API.complete_declarations.reduce((s,g)=>s+g.declarations.length,0),183);
  const comparisons=[];
  for(const g of API.complete_declarations){
    const bg=groupMap.get("baseline:"+g.role)||g;
    for(const d of g.declarations){
      const old=bg.declarations.find(x=>x.name===d.name&&x.indent===d.indent);
      check("api.counterpart."+g.role+"."+d.name,!!old);
      if(!old)continue;
      comparisons.push({role:g.role,name:d.name,indent:d.indent,baseline:old.pin,current:d.pin,header_unchanged:old.header===d.header,complete_body_unchanged:old.text===d.text});
    }
  }
  eq("api.complete_comparison",comparisons,API.function_comparison);
  eq("api.unchanged_count",comparisons.filter(x=>x.complete_body_unchanged).length,175);
  check("api.all_signatures_unchanged",comparisons.every(x=>x.header_unchanged));
  eq("api.changed_function_names",comparisons.filter(x=>!x.complete_body_unchanged).map(x=>[x.role,x.name]),[
    ["wrapper","common"],["wrapper","result_contract"],["wrapper","exact_native_bundle"],["wrapper","intake_plan"],
    ["wrapper","actual_intake"],["wrapper","intake"],["wrapper","pack"],["saved_original_assembler","main"]]);
  const oldWF=text(INV.transformations.workflow.baseline.git_blob);
  const blocks=s=>[...s.matchAll(/^          python3 - <<'PY'\n([\s\S]*?)^          PY$/gm)].map(m=>({text:m[1],start:m.index+m[0].indexOf("\n")+1}));
  const currentBlocks=blocks(WF),priorBlocks=blocks(oldWF);
  eq("workflow.python_block_count",currentBlocks.length,3);
  for(let i=0;i<currentBlocks.length;i++){const a=API.workflow_python_blocks[i],b=currentBlocks[i];eq("workflow.block."+i+".text",a.text,b.text);eq("workflow.block."+i+".start",a.start_utf16,b.start);eq("workflow.block."+i+".end",a.end_utf16,b.start+b.text.length);pin("workflow.block."+i+".identity",a.text,a.pin);pin("workflow.block."+i+".old_identity",priorBlocks[i].text,a.baseline_pin);}
  function literal(name,s=W){const m=s.match(new RegExp("^"+name+" = (.*)$","m"));if(!m)throw Error("Missing fixed constant "+name);return JSON.parse(m[1].replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null"));}
  const L={};for(const n of ["REPO","BRANCH","WORKFLOW","SCHEMA","BASE","BASE_TREE","SOURCE","SOURCE_TREE","SOURCE_PLAN_PATH","SOURCE_PLAN_SHA","SOURCE_PLAN_BYTES","BUNDLE_SHA","BUNDLE_BYTES","PARENT_INTAKE","PARENT_INTAKE_PATH","RESULT_INTAKE","RESULT_INTAKE_PATH","CURRENT_RESULT_INTAKE","CURRENT_RESULT_INTAKE_PATH","OUTPUT_TRANSPORT","ORIGINAL_RESULT_FILE","LIMITS","PARENT","HELPERS","SOURCE_BINDING","ORIGINAL_INTAKE","APPROVALS","RESULT_ARTIFACT","RESULT_CONTROL","EXPECTED_RESULT","RESULT_PLAN_CONTROL","TARGET_ORDER","ACCEPTED_TARGET_ORDER","TARGET_COUNTS","ARTIFACTS"])L[n]=literal(n);
  eq("runtime.repository",O.repository,L.REPO);eq("runtime.branch",O.branch,L.BRANCH);eq("runtime.workflow",O.workflow_path,L.WORKFLOW);eq("runtime.schema",O.schema,L.SCHEMA);
  for(const [field,key] of [["helpers","HELPERS"],["source","SOURCE_BINDING"],["original_intake","ORIGINAL_INTAKE"],["accepted_parent","PARENT"],["approvals","APPROVALS"],["limits","LIMITS"],["expected_result","EXPECTED_RESULT"]])eq("runtime.literal."+field,O[field],L[key]);
  eq("runtime.runner",O.runner,{path:PK.control_directory+"/hosted_prefix_intake.py",sha256:PK.controls.wrapper.sha256,bytes:PK.controls.wrapper.bytes});
  const RP=json(INV.transformations.result_plan.current.git_blob),PP=json(PK.input.plan.git_blob),MAP=json(PK.input.modules.git_blob),REQ=json(PK.input.required.git_blob||B.required100),DEP=json(B.dependencies);
  const SOURCEPLAN=json(PK.original_failed_batch.source_plan.git_blob||B.original_plan);
  eq("runtime.result_plan_controls",Object.fromEntries(Object.keys(L.RESULT_PLAN_CONTROL).map(k=>[k,RP[k]])),L.RESULT_PLAN_CONTROL);
  eq("runtime.result_plan_status",RP.status,"ORIGINAL_LEFT_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN");
  eq("runtime.result_selected_helper",RP.intake_sha256,L.CURRENT_RESULT_INTAKE);
  eq("runtime.original_intake_hash",SOURCEPLAN.intake_sha256,L.PARENT_INTAKE);
  eq("runtime.original_result_required",SOURCEPLAN.required_result_intake,{path:L.RESULT_INTAKE_PATH,sha256:L.RESULT_INTAKE,bytes:78898});
  eq("runtime.original_native_input",SOURCEPLAN.native_input,L.PARENT);
  eq("runtime.parent_contract",L.PARENT,C.input.native_contract);
  eq("runtime.original_order",SOURCEPLAN.target_order,L.TARGET_ORDER);
  eq("runtime.original_counts",SOURCEPLAN.target_counts,L.TARGET_COUNTS);
  eq("runtime.exact_passed_prefix",RP.transport_artifact.accepted_target_order,SOURCEPLAN.target_order.slice(0,1));
  eq("runtime.accepted_order",L.ACCEPTED_TARGET_ORDER,[A.module]);
  eq("runtime.excluded_order",L.EXPECTED_RESULT.excluded_target_order,L.TARGET_ORDER.slice(1));
  eq("runtime.original_status",L.EXPECTED_RESULT.parent_master_status,"failed");
  eq("runtime.no_retained_failed_objects",L.EXPECTED_RESULT.unaccepted_objects,{});
  eq("runtime.successor_arithmetic",[L.EXPECTED_RESULT.pairs,L.EXPECTED_RESULT.reused_existing_pair_count,L.EXPECTED_RESULT.accepted_target_count,L.EXPECTED_RESULT.accepted_endpoint_count],[624,623,1,5]);
  const fixedHelpers={
    current_intake:"df79cd16ec1e326832c9e4a311bfd2c4f0b54cce",historical_intake:"c45838dcea434ff52728e78acfd5a5039999550d",input_restore:"48add92f70cab692fe1da801a2eaf7677b4e9805",output_transport:"6c2687255db826d7738b0284360124805c1c6b29"};
  for(const [key,sha]of Object.entries(fixedHelpers)){eq("helpers.fixed."+key,API.selected[key].git_blob,sha);pin("helpers.complete."+key,text(sha),API.selected[key]);}
  const oldO=json(INV.transformations.outer_plan.baseline.git_blob);
  eq("limits.exact_baseline",O.limits,oldO.limits);
  eq("limits.exact_result_plan",RP.limits,json(INV.transformations.result_plan.baseline.git_blob).limits);
  eq("limits.fixed",{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260,intake_wall_seconds:3600},O.limits);
  const changedGroup=INV.transformations.wrapper.groups.find(x=>x.label==="exact root LEFT acceptance schema adapter");
  eq("schema_adapter.documented",API.root_schema_adapter,changedGroup);
  check("schema_adapter.exact_current_block",W.includes(changedGroup.after));
  eq("approval.exact_pin",PK.root_acceptance.git_blob,"c58c123435a9aaff115d505448cb362c503957cb");
  const conditions=[
    ["schema",A.schema==="p196.e8.left-native01.root-accepted-prefix-v1"],
    ["status",A.status==="ACCEPTED_EXACT_PASSED_PREFIX_ONE_MODULE_FIVE_ENDPOINTS"],
    ["count",A.accepted_module_count===1&&A.accepted_endpoint_count===5],
    ["module",A.module===L.ACCEPTED_TARGET_ORDER[0]],
    ["endpoints",equal(A.endpoints,PK.accepted_target.endpoints)],
    ["public_type_names",equal(A.exact_public_types.map(x=>x.name),A.endpoints)],
    ["input_kind",A.accepted_inputs.kind==="EXACT_ACCEPTED_CROP623_WITH_ORIGINAL100_REQUIRED_CLOSURE"],
    ["input_contract",equal(A.accepted_inputs.native_input_contract,L.PARENT)],
    ["input_map",A.accepted_inputs.parent_map.sha256===L.PARENT.modules_sha256],
    ["input_receipt",A.accepted_inputs.parent_receipt.sha256===L.PARENT.intake_receipt_sha256],
    ["input_plan",A.accepted_inputs.parent_plan.sha256===L.PARENT.source_plan_sha256],
    ["required",A.accepted_inputs.required_project_suppliers===100],
    ["reused",A.accepted_inputs.all_reused_records===623&&A.accepted_inputs.verified_import_bindings_count===623],
    ["no_new_proofs",A.accepted_inputs.new_compilation===false&&A.accepted_inputs.new_replay===false],
    ["producer",equal(A.producer,{commit:"c3798ff60d4fefb362d00fda4e67fc531260043b",run:52183335851,job:161365721351,attempt:1,overall_master:"FAILED"})],
    ["local_identity",A.actual_unpushed_source.commit===L.SOURCE&&A.actual_unpushed_source.tree===L.SOURCE_TREE&&A.actual_unpushed_source.storage==="LOCAL_TO_ORIGINAL_RUN_NEVER_GET"],
    ["master",A.master.sha256===L.EXPECTED_RESULT.execution_sha256],
    ["compiler",A.compiler.sha256===L.RESULT_PLAN_CONTROL.runtime.compiler_sha256],
    ["checker",A.checker.sha256===L.RESULT_PLAN_CONTROL.runtime.checker_sha256&&A.checker.commit===L.RESULT_PLAN_CONTROL.runtime.checker_commit],
    ["same_object",A.strict_object_and_replayed_object_identical===true&&A.source_and_object_unchanged===true],
    ["axioms",equal(A.standard_axioms,["propext","Classical.choice","Quot.sound"])],
    ["strict",A.strict_receipt.sha256==="5b99d36a8991d89e0aff855bd7a24a2ce2e35672c5d6063aba0a53605115214f"],
    ["replay",A.replay_receipt.sha256==="3238ea54c088b46352ce65d73895da4822d3a66ba89e70e7e397d653c76a8cea"],
    ["audit",A.imported_audit_receipt.sha256==="fe091cb4fe43d5809a6d53bd7011dea7fa355be706f8a5991cbe33b284b14adb"],
    ["excluded",equal(A.excluded,[{module:"P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam",status:"ORIGINAL_STRICT_COMPILE_FAILED"},{module:"P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions",status:"UNRUN"}])],
    ["no_map",A.new_derived_input_map===null]
  ];
  for(const [k,v] of conditions)check("approval.runtime_predicate."+k,v);
  eq("approval.source",pinOf(A.source),pinOf(PK.accepted_target.source));
  eq("approval.object",pinOf(A.object),pinOf(PK.accepted_target.object));
  eq("approval.result_target",RP.transport_artifact.accepted_targets,{[A.module]:{source_sha256:A.source.sha256,object_sha256:A.object.sha256,receipt_sha256:A.target_receipt.sha256}});
  const crop=json(PK.input.admission.git_blob||B.crop_root);
  eq("approval.crop_status",crop.status,"ADMITTED_EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP_ONLY");
  eq("approval.crop_exact_tuple",crop.actual_tuple,L.PARENT);
  check("approval.crop_allchecks",crop.all_checks_pass===true&&crop.all622_complete_records_identical===true);
  const SRC=text(A.source.git_blob);
  eq("scope.source",API.source_api.source,pinOf(A.source));
  eq("scope.types",API.source_api.exact_public_types,A.exact_public_types);
  eq("scope.contract_types",C.source.exact_public_types,A.exact_public_types);
  for(const [i,t]of A.exact_public_types.entries()){check("scope.type."+i+".source",SRC.includes(t.type));pin("scope.type."+i+".pin",t.type,t.type_pin);}
  eq("scope.full623_count",Object.keys(MAP).length,623);
  eq("scope.required_count",Object.keys(REQ.records).length,100);
  eq("scope.dependency_count",Object.keys(DEP.records).length,100);
  for(const [name,r]of Object.entries(REQ.records)){eq("scope.required."+name,r,MAP[name]);eq("scope.dependency."+name,DEP.records[name],r);}
  eq("scope.required_no_pending",DEP.pending_dependencies,[]);
  check("scope.left_not_preexisting",!(A.module in MAP));
  const targetRecord=SOURCEPLAN.modules[A.module];
  eq("scope.original_module_record",API.source_api.original_module_record,targetRecord);
  eq("scope.original_endpoint_list",targetRecord.endpoints,A.endpoints);
  eq("scope.original_source_identity",[targetRecord.sha256,targetRecord.bytes],[A.source.sha256,A.source.bytes]);
  eq("scope.original_import",targetRecord.imports,["P196.NeutralNineCap.EightBulkLocalColumns"]);
  const MASTER=json(A.master.git_blob),TR=json(A.target_receipt.git_blob),FAILED=json(B.failed_receipt);
  eq("prefix.master_failed",MASTER.status,"failed");
  eq("prefix.master_completed",MASTER.completed_targets,[A.module]);
  eq("prefix.target_passed",TR.status,"passed");
  eq("prefix.target_endpoints",TR.endpoints,A.endpoints);
  eq("prefix.target_hashes",[TR.source_sha256,TR.object_sha256],[A.source.sha256,A.object.sha256]);
  check("prefix.same_objects",TR.object_unchanged_after_replay===true&&TR.object_unchanged===true&&TR.source_unchanged===true&&TR.strict_object_and_replayed_object_identical===true);
  eq("prefix.failed_receipt",FAILED.status,"failed");
  eq("prefix.failed_name",FAILED.module,L.TARGET_ORDER[1]);
  check("prefix.unrun_not_target",!(L.TARGET_ORDER[2] in MASTER.targets));
  eq("prefix.master_reuse_count",MASTER.reused_source_object_pairs,623);
  check("prefix.no_existing_compilation",MASTER.existing_pairs_compilation===false);
  check("prefix.no_existing_replay",MASTER.existing_pairs_replay===false);
  const checkout=json(B.checkout),sparseBlock=WF.match(/          sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode:/);
  check("checkout.sparse_block_present",!!sparseBlock);
  const paths=sparseBlock?sparseBlock[1].trim().split("\n").map(x=>x.trim().replace(/^\//,"")):[];
  eq("checkout.exact_selector_list",paths,checkout.paths);
  eq("checkout.count",paths.length,119);eq("checkout.unique",new Set(paths).size,paths.length);
  check("checkout.noncone",WF.includes("sparse-checkout-cone-mode: false"));
  const descriptors=[];
  function walk(v,path){if(v&&typeof v==="object"){if(typeof v.path==="string"&&typeof v.sha256==="string"&&Number.isInteger(v.bytes))descriptors.push({pointer:path,path:v.path,sha256:v.sha256,bytes:v.bytes});for(const[k,x]of Object.entries(v))walk(x,path+"/"+k);}}
  walk(O,"");
  descriptors.push({pointer:"/result_intake/controller",path:O.result_intake.controller_path,sha256:O.result_intake.controller_sha256,bytes:O.result_intake.controller_bytes});
  eq("checkout.complete_runtime_descriptors",descriptors,checkout.runtime_descriptors);
  for(const d of descriptors){
    const b=checkout.bindings[d.path];
    if(b){const q=b.pin||bodyPins.get(b.git_blob); if(q)eq("checkout.descriptor."+d.pointer,[q.sha256,q.bytes],[d.sha256,d.bytes]);else {eq("checkout.opaque_identity."+d.pointer,[b.git_blob,b.bytes],[PK.original_failed_batch.native_source_bundle.git_blob,PK.original_failed_batch.native_source_bundle.bytes]);eq("checkout.opaque_hash."+d.pointer,d.sha256,PK.original_failed_batch.native_source_bundle.sha256);}}
    else check("checkout.generated."+d.pointer,checkout.generated_not_sparse_selected.includes(d.path));
  }
  const generated=L.ORIGINAL_RESULT_FILE.path;
  eq("checkout.only_generated_archive",checkout.generated_not_sparse_selected,[generated]);
  check("checkout.generated_before_common",WF.indexOf("id: reconstruct")<WF.indexOf("id: restore"));
  check("checkout.exact_source_bundle",paths.includes(L.SOURCE_BINDING.bundle.path));
  check("checkout.no_wrong_carry_prefix",!paths.some(x=>/AfterCarry624|AfterTail623/.test(x)));
  const CD=PK.control_directory;
  const mandatory=[O.runner.path,...Object.values(O.helpers).map(x=>x.path),O.original_intake.plan.path,O.result_intake.plan.path,...Object.values(O.approvals).map(x=>x.path),O.source.bundle.path];
  for(const path of mandatory)check("checkout.mandatory."+path,paths.includes(path));
  eq("controls.fixed_baseline_resource_body",API.function_comparison.find(x=>x.role==="wrapper"&&x.name==="resource_limits").complete_body_unchanged,true);
  for(const name of ["first_attempt","command","restore","original_recovered","result_archive","main"]){
    const r=API.function_comparison.find(x=>x.role==="wrapper"&&x.name===name);check("controls.unchanged."+name,r?.complete_body_unchanged===true);
  }
  check("controls.historical_and_selected_distinct",L.CURRENT_RESULT_INTAKE!==L.RESULT_INTAKE&&L.RESULT_INTAKE===L.PARENT_INTAKE);
  check("controls.mandatory_adjacent_history",O.helpers.historical_result_intake.path===CD+"/intake_after_scalar_moving622_c458_history.py"&&O.helpers.historical_result_intake.sha256===L.RESULT_INTAKE);
  check("controls.no_proof_command",!/(\b(lake|lean|leanchecker)\b[^\n]*subprocess|subprocess[^\n]*\b(lake|lean|leanchecker)\b)/.test(W));
  eq("scope.expected_successor_nulls",PK.actual_output,{run:null,intake_receipt:null,modules:null,packed_transport:null});
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196.left-on-crop623-independent-control-checks-v1",checks,check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,source_proofs_repeated:0,original_requests:0,opaque_body_reads:0,compiler_invocations:0,ref_actions:0};
}
