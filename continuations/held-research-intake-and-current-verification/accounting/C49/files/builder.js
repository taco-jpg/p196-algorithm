return function build(H,E,I){
 const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),ck=E.ck;
 const O=JSON.parse(I.overlay),P=JSON.parse(I.plan),D=JSON.parse(I.DATA),A=JSON.parse(I.actualAdoption),B=new Map(JSON.parse(I.inventory).files.map(x=>[x.path,x])),pairs=JSON.parse(I.correspondence).pairs;
 ck("fixed current source",H.pin(I.source).git_blob==="acfed71492baae837134926f2a9ad104f0a44fd0"&&H.pin(I.overlay).git_blob==="9187b5ada229fa1e612d83ca96cff3bfcc8de145");
 ck("accepted predecessor",H.pin(I.plan).git_blob==="71f14fdee03bc0b623ce3cdd58884f2aaffc47b0"&&H.pin(I.DATA).git_blob==="292e98677285d3c7d7a8e3434128ed535cc0fc6b");
 ck("genuine Main32 adoption",A.canonical_candidate_adopted===true&&A.actual.commit==="e56859eee2209522fd8dcc6ed04b20a9e551a210"&&A.actual.tree===O.after_tree);
 ck("exact old candidate",P.candidate.commit==="920d99f361323dade87e9a5501627220bab0751f"&&P.candidate.tree===O.before_tree&&eq(D.candidate,P.candidate));
 ck("complete exact original cut",B.size===18886&&H.pin(I.inventory).git_blob==="3a2a08ea4cf4d336722bb9cd1d2f06cd9e9407cd");
 const entries=[],joins=[];
 for(const[i,o]of O.operations.entries()){
  ck("allowed operation "+i,["ADD","MODIFY"].includes(o.kind)&&o.path.startsWith("research/"));ck("absent original destination "+i,!B.has(o.path));
  let origin=null,spans=[];const historical=!!o.origin;
  if(o.kind==="ADD"){
   ck("true addition "+i,o.before===null);
   if(historical){const x=o.origin;ck("exact literal origin "+i,x.commit==="e768c5b48702faa91f19655cfb655d4b40c98bc8"&&x.tree==="4b02a9217562718c2bead3994754f2f2181e845d"&&pinEq(x.identity,o.after)&&x.mode===o.after.mode&&o.source_to_current===null);origin={commit:x.commit,tree:x.tree,path:x.path,identity:{mode:x.mode,...x.identity}};}
  }else{
   ck("current metadata replacement "+i,!historical&&o.before.mode===o.after.mode&&o.before.git_blob!==o.after.git_blob);
   const p=pairs.find(p=>p.path===o.path&&pinEq(p.before_identity,o.before)&&pinEq(p.after_identity,o.after));ck("complete exact current pair "+i,!!p&&p.whole_inverse_exact===true);
   origin={commit:P.candidate.commit,tree:P.candidate.tree,path:o.path,identity:o.before};spans=p.sequential_utf8_spans.map(s=>({offset:s.offset_utf8,old:s.removed_utf8,new:s.inserted_utf8}));
  }
  entries.push({path:o.path,before:o.before,after:o.after,policy:historical?"historical":"live",immutable:historical,origin,source_to_current:spans,source_pointer:"/operations/"+i});
  joins.push({path:o.path,original_source_cut:null,kind:o.kind,existing_current_addition_replaced:o.kind==="MODIFY"});
 }
 ck("exact679/676/3/672 domains",entries.length===679&&entries.filter(e=>e.before===null).length===676&&entries.filter(e=>e.before!==null).length===3&&entries.filter(e=>e.immutable).length===672);
 ck("three whole pairs four spans",pairs.length===3&&pairs.reduce((n,p)=>n+p.sequential_utf8_spans.length,0)===4);
 const component=JSON.parse(I.previousComponent);ck("exact previous component",H.pin(I.previousComponent).git_blob==="bb3a9f1767a7cfed8538251a7ee984351627b372");
 component.status="INERT_C49_MAIN32_ACTUAL_ADOPTED_STRICT_ARCHIVAL_WORKER_PENDING";component.slot=49;
 component.components=[{name:"C49-predecessor-profiles-and-guarded-word-publication-history",source:H.pin(I.overlay),entries}];
 component.source_context={SOURCE:H.pin(I.source),Root_SOURCE:H.pin(I.sourceAdoption),Root_ACTUAL:H.pin(I.actualAdoption),independent_ACTUAL:H.pin(I.peerActual),fixed_original_tip:"e768c5b48702faa91f19655cfb655d4b40c98bc8"};
 component.physical_operations=679;component.logical_operations=679;
 component.qualification="All672 original roles remain literal historical bytes with exact original context. Four new current guides/maps and three current metadata replacements are live. Three replaced canonical paths were introduced earlier and are absent at the original cut, so their already-counted distinct paths remain counted once. Active Lean, registries, tools and workflows remain unchanged.";
 const body=J(component,null,2)+"\n",candidate={commit:A.actual.commit,tree:A.actual.tree},old=P.counts;
 const counts={...old,change_records:old.change_records+679,distinct_changed_paths:old.distinct_changed_paths+676,additions:old.additions+676,replacement_operations:old.replacement_operations+3,candidate_files:old.candidate_files+676,physical_leaf_operations:old.physical_leaf_operations+679};
 ck("exact derived counts",counts.change_records===21766&&counts.physical_leaf_operations===21769&&counts.distinct_changed_paths===21706&&counts.additions===21373&&counts.replacement_operations===393&&counts.net_modified_paths===330&&counts.candidate_files===40256);
 const countProof={schema:"p196.accounting.C49.incremental-count-proof.v1",status:"EXACT_STATIC_SNAPSHOT_DELTA_NOT_FRESH_GLOBAL_CENSUS",source_cut_inventory:H.pin(I.inventory),physical_overlay:H.pin(I.overlay),Root_actual:H.pin(I.actualAdoption),selected_previous_counts:old,joins,delta:{logical:679,physical:679,distinct:676,additions:676,replacements:3,net_modified:0,retirements:0,renames:0,files:676},after:counts,qualification:"All679 destinations are absent at the original cut.676 additions introduce new current paths;3 modifications replace previously introduced current paths. No new original net-modified path."},countBody=J(countProof,null,2)+"\n";
 const append={schema:"p196.accounting.C49.Main32-append.v1",author:"/root",previous_plan:H.pin(I.plan),previous_DATA:H.pin(I.DATA),component:H.pin(body),physical_SOURCE:H.pin(I.source),physical_overlay:H.pin(I.overlay),physical_Root_SOURCE:H.pin(I.sourceAdoption),physical_Root_ACTUAL:H.pin(I.actualAdoption),physical_independent_ACTUAL:H.pin(I.peerActual),count_proof:H.pin(countBody),whole_text_correspondence:H.pin(I.correspondence),candidate,counts,preserved_parts:45,preserved_all_prior_aliases:168,current_parts:46,current_components:47,current_aliases:171,new_implicit_fallback_tuples:0,required_worker_successor:null,native31:null,docs32:null,final_candidate:null,final_INPUT:null,authority:null,actual_map:null,actual_runtime:null};
 const pe=E.edit(I.plan,"C49-plan");pe.replace(["status"],component.status);pe.replace(["candidate"],candidate);pe.replace(["counts"],counts);pe.replace(["parts"],[...P.parts,H.pin(body)]);pe.append("current_main32_append",append);const plan=pe.finish();
 const aliases=E.clone(D.request_template.inputs);for(const pin of[plan.after.identity,H.pin(body),H.pin(I.overlay)]){ck("new exact alias "+pin.git_blob,!Object.hasOwn(aliases,pin.git_blob));aliases[pin.git_blob]={file:"objects/"+pin.git_blob+".json",identity:pin};}
 const de=E.edit(I.DATA,"C49-DATA");de.replace(["status"],component.status);de.replace(["candidate"],candidate);de.replace(["source_plan"],plan.after.identity);de.replace(["request_template","candidate"],candidate);de.replace(["request_template","plan"],plan.after.identity);de.replace(["request_template","inputs"],aliases);de.append("main32_accounting_append",{...append,current_plan:plan.after.identity});const data=de.finish();
 const pa=JSON.parse(plan.after.complete_utf8),da=JSON.parse(data.after.complete_utf8);ck("46parts171aliases",pa.parts.length===46&&Object.keys(aliases).length===171);
 P.parts.forEach((x,k)=>ck("old part literal "+k,eq(x,pa.parts[k])));for(const k of Object.keys(D.request_template.inputs))ck("old alias literal "+k,eq(da.request_template.inputs[k],D.request_template.inputs[k]));
 ck("authority remains null",da.request_template.execution_authority===null);
 const sizes=Object.values(aliases).map(x=>x.identity.bytes),fit={schema:"p196.accounting.C49.selected-descriptor-fit.v1",status:"INERT_SELECTED_DESCRIPTORS_ONLY_NOT_COMPLETE_FINAL_RUNTIME_FIT",parts:46,components:47,aliases:171,total_declared_bytes:sizes.reduce((a,b)=>a+b,0),max_declared_bytes:Math.max(...sizes),per_input_limit:33554432,total_limit:335544320,new_implicit_fallback_tuples:0,inherited_implicit_tuples:222,inherited_fixed_contexts:24,current_candidate:candidate,required_worker_successor:null,final_native31:null,final_docs32:null,final_INPUT:null,actual_runtime:null};ck("unchanged descriptor caps",fit.max_declared_bytes<=fit.per_input_limit&&fit.total_declared_bytes<=fit.total_limit);
 return{component:body,countProof:countBody,plan,data,fit,checks:E.checks,whole_correspondence:{schema:"p196.accounting.C49.plan-DATA-whole-correspondence.v1",pairs:[plan,data],forward_spans:plan.forward.length+data.forward.length,inverse_spans:plan.inverse.length+data.inverse.length}};
};