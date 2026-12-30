"use strict";
function reviewFoundation177NativeActualSource(I,U){
 const checks=[],need=(v,m)=>{if(!v)throw Error("Independent Foundation177 native source: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const hash=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const auth=(w,label)=>{need(w&&typeof w.body==="string","Whole "+label);same(hash(w.body),norm(w.record),label+" exact bytes");return JSON.parse(w.body);};
 need(I.schema==="p196-foundation177-native-controls-independent-source-input-v1","Exact independent input schema");
 const A=auth(I.author_input,"saved author source input"),index=auth(I.author_index,"sole author index"),review=auth(I.author_review,"saved author review");
 const inv=A.inverse,pool=inv.pool;
 same(hash(JSON.stringify(inv,null,2)+"\n"),norm(A.inverse_record),"Whole retained inverse serialization");
 need(inv.pair_count===4&&inv.stage_count===57&&inv.position_count===90&&Object.keys(pool).length===61,"Complete4/57/90/61 inverse accounting");
 for(const [git,w]of Object.entries(pool)){same(hash(w.body),norm(w.record),"Pooled complete body "+git);need(norm(w.record).computed_git_blob===git,"Pool Git key "+git);}
 const rolePins={actual_reader:A.selected.reader,input_template:A.selected.template,output_contract:A.selected.contract,actual_recipe:A.selected.recipe};
 let stages=0,spans=0;
 for(const p of inv.pairs){
  let prior=pool[norm(p.before).computed_git_blob].body;
  for(const s of p.stages){
   same(hash(prior),norm(s.before),"Whole before stage "+p.role+"/"+s.label);
   const after=pool[norm(s.after).computed_git_blob].body;
   let forward=prior,backward=after;
   const positions=[...s.spans].sort((x,y)=>x.before_offset-y.before_offset);
   for(const q of positions){
    need(prior.slice(q.before_offset,q.before_offset+q.deleted.length)===q.deleted,"Exact deleted span "+p.role+"/"+s.label);
    need(after.slice(q.after_offset,q.after_offset+q.inserted.length)===q.inserted,"Exact inserted span "+p.role+"/"+s.label);
    need(U.utf8Encode(prior.slice(0,q.before_offset),33554432).length===q.before_byte_offset&&U.utf8Encode(after.slice(0,q.after_offset),33554432).length===q.after_byte_offset,"Exact UTF8/UTF16 positioned coordinates "+p.role+"/"+s.label);
   }
   for(const q of [...positions].reverse())forward=forward.slice(0,q.before_offset)+q.inserted+forward.slice(q.before_offset+q.deleted.length);
   for(const q of [...positions].sort((x,y)=>y.after_offset-x.after_offset))backward=backward.slice(0,q.after_offset)+q.deleted+backward.slice(q.after_offset+q.inserted.length);
   need(forward===after&&backward===prior,"Complete reversible stage "+p.role+"/"+s.label);
   prior=after;stages++;spans+=positions.length;
  }
  same(hash(prior),norm(p.after),"Selected pair endpoint "+p.role);
  same(norm(p.after),norm(rolePins[p.role]),"Sole selected source role "+p.role);
 }
 need(stages===57&&spans===90,"All inverse stages and positions reviewed");
 const V=pool[A.selected.reader.computed_git_blob].body,T=JSON.parse(pool[A.selected.template.computed_git_blob].body),C=JSON.parse(pool[A.selected.contract.computed_git_blob].body),R=JSON.parse(pool[A.selected.recipe.computed_git_blob].body);
 need(A.selected.reader.computed_git_blob==="4118b7eb964043d9d51eb055e49aa0d3c87964e9"&&A.selected.template.computed_git_blob==="18c43854afcf580169d5cfc57433b7df0e5af5e5"&&A.selected.contract.computed_git_blob==="9881b4b24917989b816beacdc827fef27b132614"&&A.selected.recipe.computed_git_blob==="b2885286dd77fab4d710750c760cf15f53af7ade","Exact selected final native controls");
 Function(V);need(true,"JavaScript definition parses; actual reader uninvoked");
 const checkpoint=auth(A.producer_checkpoint,"whole native producer checkpoint");
 const runtime={};
 for(const w of checkpoint.runtime_files){same(hash(w.body),norm(w.record),"Exact runtime file "+w.path);need(!runtime[w.path],"Unique runtime file "+w.path);runtime[w.path]=w;}
 need(checkpoint.runtime_files.length===29,"Whole29 native source files available");
 const NC=runtime["foundation177_relaxed_witness.py"].body,NS=JSON.parse(runtime["scope.json"].body),NB=JSON.parse(runtime["run-binding.inactive.json"].body);
 need(norm(runtime["foundation177_relaxed_witness.py"].record).computed_git_blob==="838fb7e602899c3e2b496f7e866ccf09c5e5774f"&&norm(runtime["scope.json"].record).computed_git_blob==="3f6d9baed545a434669d22cdf5c7a9120bd1bebd"&&norm(runtime["run-binding.inactive.json"].record).computed_git_blob==="77352204b40ecda1ee3faba765414ac8c6964351","Exact producer838fb7/3f6d9b/773522");
 same(hash(T.fixed_scope.body),norm(runtime["scope.json"].record),"Template embeds entire selected scope");
 same(hash(T.fixed_binding_template.body),norm(runtime["run-binding.inactive.json"].record),"Template embeds literal inactive binding");
 const root=auth(A.component_root_source_review,"existing Root producer integration review");
 need(root.status==="ROOT_INDEPENDENT_SOURCE_INTEGRATION_PASS_NATIVE_UNRUN"&&root.check_count===52,"Existing Root52 reused without invocation");
 const arities=[[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]];
 same(NS.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),arities,"All12 full caller arities");
 need(NS.targets.length===6&&arities.flat().reduce((a,b)=>a+b,0)===177&&NS.counts.new_full_endpoints===12,"Six modules twelve endpoints177");
 same(NS.targets.map(t=>t.endpoints.length),[5,1,1,2,1,2],"Five public-source177 modules plus exact two-endpoint witness");
 let endpoints=0;
 for(const [ti,t]of NS.targets.entries()){
  const source=runtime[t.source.path],audit=runtime[t.audit.path];
  need(source&&audit,"Complete literal source/audit "+t.module);
  same(norm(source.record),norm(t.source),"Source scope identity "+t.module);same(norm(audit.record),norm(t.audit),"Audit scope identity "+t.module);
  same(t.imports,["P196.Foundations.LychrelDigitSums"],"Only accepted Foundation imported "+t.module);
  for(const s of t.full_statements){
   need(source.body.includes(s.public_header),"Literal complete public header "+s.endpoint);
   need(audit.body.includes(s.full_block),"Literal complete imported caller "+s.endpoint);
   need(s.argument_names.length===s.explicit_arguments&&s.arguments.length===s.explicit_arguments,"Explicit argument names/types/count "+s.endpoint);
   need(t.endpoints.includes(s.endpoint)&&s.audit_git_blob===norm(t.audit).computed_git_blob,"Qualified endpoint audit identity "+s.endpoint);endpoints++;
  }
  const sourceQueries=[...source.body.matchAll(/^\s*#print\s+axioms\s+(\S+)/gm)].map(m=>m[1]);
  same(sourceQueries,t.source_query_tokens,"Exact raw source queries "+t.module);
  const auditQueries=[...audit.body.matchAll(/^\s*#print\s+axioms\s+(\S+)/gm)].map(m=>m[1]);
  same(auditQueries,t.audit_axiom_endpoints,"Exact qualified full audit queries "+t.module);
  same(t.source_axiom_endpoints,ti===2?[]:t.endpoints,"Only NG7 has absent source print observations");
  need(t.source_axiom_query_status===(ti===2?"NOT_QUERIED":"ALL_PUBLIC_ENDPOINTS_QUERIED"),"Truthful source observation qualification "+t.module);
 }
 need(endpoints===12,"All12 full public headers/callers retained");
 const expected=[];
 for(const n of ["compiler-before-native","compiler-after-native"]){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+n+"/"+tail);expected.push(n+".json");}
 for(let n=1;n<=18;n++){const name=String(n).padStart(2,"0")+"-"+["compile","replay","audit"][(n-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+name+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expected.push(dir+"/"+name+".json");}
 expected.push("foundation177-relaxed-foundation-validation.json","foundation177-relaxed-acceptance.json","attempt-result.json");
 same(C.native_output.success_members.slice().sort(),expected.slice().sort(),"Literal exact121 original inventory");
 need(expected.length===121&&new Set(expected).size===121&&C.native_output.success_count===121,"Native121 bijection");
 same(C.scope.full_argument_arities,arities,"Contract exact public arities");
 need(C.scope.parent_context_objects===1&&C.scope.parent_context_files===2&&C.scope.initial_context_objects===1&&C.scope.initial_context_files===14&&C.scope.final_context_objects===7&&C.scope.final_context_files===20,"Contract exact1/2 ->1/14 ->7/20");
 const fields=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
 same(Object.keys(T.external_expected),fields,"Exact22 external bridge fields");
 need(Object.values(T.external_expected).every(x=>x===null),"Every current external field is NULL");need(T.raw_files===null,"No current raw originals; selected source template uses NULL");
 same(R.external_expected_required,fields,"Recipe exact22 bridge");
 need(R.future_host_framing===null&&R.future_separate_decoder===null&&R.current_input===null&&R.current_result===null,"No outer framing/result invented");
 same(NS.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Prior0 literal");
 same(NS.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative1200 wall/CPU caps");
 need(NS.limits.virtual_memory_bytes===8589934592&&NS.limits.threads===1&&NS.limits.one_cpu===true&&NS.limits.per_audit_wall_seconds===60,"8GiB oneCPU j1 audit60 retained");
 const exactTokens=[
  ["Safe full source/audit type joins",'same(fresh.full_statements,row.full_statements,"Literal complete177 and zero-argument witness type/call/argument order")'],
  ["Native success all121 originals",'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0'],
  ["Exact six target order",'same(targets.map(r=>r.module),'],
  ["Contiguous original native prefix",'same(attempted,stageNames.slice(0,attempted.length)'],
  ["Raw map externally authenticated",'keys(input.raw_files,Object.keys(e.raw_file_records)'],
  ["Whole original raw byte authentication",'U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")'],
  ["Lossless all original JSON",'U.parseLosslessJSON(U.utf8Decode(bytes))'],
  ["Source-query subset versus full audit",'kind==="compile"?row.source_axiom_endpoints:row.audit_axiom_endpoints'],
  ["Source print raw-map equality",'same(fresh.source_print_observations,compile.observed_axioms'],
  ["Unqueried source remains NULL",'same(fresh.source_observed_axioms,row.source_axiom_endpoints.length?compile.observed_axioms:null'],
  ["Full imported audit evidence origin",'fresh.observed_axioms_origin==="FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"'],
  ["Observation guard applies diagnostic map",'checkAcceptedSourceObservations(f,row,stages[triple[0]],stages[triple[2]]'],
  ["Observation guard applies successful map",'checkAcceptedSourceObservations(fresh,row,stages[String(3*ti+1).padStart(2,"0")+"-compile"],stages[auditName]'],
  ["Copied sole Foundation pair",'keys(baseEpoch,Object.keys(scope.foundation_context)'],
  ["Only one object added by compile",'keys(after,[...Object.keys(epoch),path]'],
  ["Same whole replay/audit epoch",'else same(r.context_after,epoch,"Same complete object/context epoch through "+name)'],
  ["No accepted object overwrite",'require(!own(epoch,path),"New compilation cannot overwrite an accepted object")'],
  ["Exact dependencies actual epoch",String.raw`same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\./g,"/")+".olean"]`],
  ["Whole current carrier externally bound",'pinned(binding.current_carrier_record,e.current_carrier_expected'],
  ["Historical compact provenance only",'pinned(copy.historical_compact_record,fa.compact_record'],
  ["Historical Root authority authored parse",'const value=JSON.parse(w.body)'],
  ["Outer result identity required",'["host_source_review","host_actual_output_review","source_commit","base_commit"]'],
  ["Three literal materialization paths",'keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]'],
  ["Native binding exact key set",'keys(binding,Object.keys(inactive)'],
  ["Current copy exact30",'keys(copy,scope.foundation_copy_contract.required_fields'],
  ["Same-object replay strict command",'[checker,"-v",s.row.module]'],
  ["All strict flags",'"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"'],
  ["Strict source/current execution",'start.source_commit===e.source_commit'],
  ["Compiler exact version",'c.version===scope.runtime.expected_version'],
  ["Compiler original executable epoch preserved",'same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity'],
  ["All18 before compiler after",'attempted.length===18 && Object.values(stages).every(r=>r.status==="PASS")'],
  ["Both compilers required for success",'keys(observedCompilers,["before-native","after-native"]'],
  ["Current resource timeout min",'cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0'],
  ["Acceptance wall finite",'between(r.current_wall_seconds,0,availableGroupWall'],
  ["Acceptance CPU finite",'between(r.current_measured_child_cpu_seconds,0,availableGroupCPU'],
  ["Raw standard axiom allowlist",'list.every(x=>scope.allowed_axioms.includes(x))'],
  ["No sorry warning",'declaration uses'],
  ["No automatic failed-batch acceptance",'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"'],
  ["No failed-batch component admission",'full_component_admission:false'],
  ["NULL failed process/context retained",'r.process===null&&r.context_after===null'],
  ["Completed triple required for diagnostic module",'triple.every(n=>stages[n]&&stages[n].status==="PASS")'],
  ["Only complete18 success",'require(haveParent&&attempted.length===18&&Object.values(stages).every(r=>r.status==="PASS")'],
  ["Final7/20",'Object.keys(finalEpoch).length===20&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===7'],
  ["Attempt source/acceptance map exact",'same(attempt.accepted_fresh_modules,a.fresh_modules'],
  ["Raw export success required",'attempt.raw_export_errors.length===0'],
  ["Witness no orbit/global inference",'relaxed_witness_is_actual196_or_global_P196_claim:false'],
  ["No binary payload authentication claimed",'binary_payloads_acquired_or_authenticated_by_this_verifier:false']
 ];
 for(const [label,token]of exactTokens)need(V.includes(token),label);
 const failureAt=V.indexOf('if(e.terminal_outcome==="FAILURE"){'),successAt=V.indexOf('require(haveParent&&attempted.length===18');
 need(failureAt>0&&failureAt<successAt,"Failure return precedes complete-success admission path");
 const donor=pool[inv.pairs.find(p=>p.role==="actual_reader").before.computed_git_blob].body;
 function segment(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);need(i>=0&&j>i,"Bounded retained segment exists "+a);return s.slice(i,j);}
 same(segment(V,"  const numericLexeme =","  require(obj(input)"),segment(donor,"  const numericLexeme =","  require(obj(input)"),"Literal numeric/fingerprint verification retained");
 same(segment(V,"  function checkProcess(name, requirePass)","  function printed("),segment(donor,"  function checkProcess(name, requirePass)","  function printed("),"Literal complete process/environment/resource verifier retained");
 same(segment(V,"  const raw = {}, values = {}, analyses = {};","  const missingSuccess="),segment(donor,"  const raw = {}, values = {}, analyses = {};","  const missingSuccess="),"Literal base64/parts/raw number transport retained");
 for(const [k,v]of Object.entries(I.operations))need(v===0,"Source review no invocation "+k);
 need(review.source_gate.checks===1362||review.source_gate.check_count===1362,"Existing1362 result retained without rerun");
 return{schema:"p196-foundation177-native-controls-independent-source-check-v1",status:"PASS_SOURCE_INTERFACE_INVERSE_NO_SELECTED_CORRECTION",selected:A.selected,producer:checkpoint.selected,counts:{checks:checks.length,inverse_pairs:4,inverse_stages:stages,inverse_positions:spans,complete_inverse_bodies:Object.keys(pool).length,runtime_files:checkpoint.runtime_files.length,modules:6,endpoints:12,args:177,native_originals:121,separate_originals:2,current_null_fields:22},checks,check_count:checks.length,author1362_reexecutions:0,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixture_invocations:0,provider_requests:0,archive_requests:0};
}
