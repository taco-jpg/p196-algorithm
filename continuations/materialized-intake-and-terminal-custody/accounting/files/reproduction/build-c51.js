return function build(H,E,I){
 const J=JSON.stringify, eq=(a,b)=>J(a)===J(b), pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]), ck=E.ck;
 const O=JSON.parse(I.overlay), R=JSON.parse(I.routing), P=JSON.parse(I.plan), D=JSON.parse(I.DATA), N=JSON.parse(I.correspondence), C=JSON.parse(I.contexts), A=JSON.parse(I.baselineAdoption), S=JSON.parse(I.inventory), B=new Map(S.files.map(x=>[x.path,x])), history=JSON.parse(I.history);
 const id=raw=>H.pin(raw);
 ck("exact accepted current-reader plan",id(I.plan).git_blob==="5c8b783d00ceaec7d96107c7e7aa773577cf8956");
 ck("exact accepted current-reader DATA",id(I.DATA).git_blob==="314e15ff76c580ca41fc5dc40b615c8d17bc245e");
 ck("exact accepted current-reader Root adoption",id(I.baselineAdoption).git_blob==="099c65df0a64db32375479e52f8297a70c342880"&&A.status==="ACCEPTED_INERT_CURRENT_READER_SELECTION");
 ck("exact Main34 source and overlay",id(I.source).git_blob==="4414d4cb446b1c1e4f27f57a6e3911005e192ff8"&&id(I.overlay).git_blob==="622e73647975ee07605cba6a0819355fe7e1c363");
 ck("exact Main34 routing and original history",id(I.routing).git_blob==="b2b43c8252a47f566b8ec5215b87aed2cff77f8c"&&id(I.history).git_blob==="b699a8b36313db30230ffbf0e981e4ca85049b67");
 ck("exact original source cut inventory",id(I.inventory).git_blob==="3a2a08ea4cf4d336722bb9cd1d2f06cd9e9407cd"&&S.source_commit==="0103aef8bfa7f5d153a4650076caad8e4dd0421c"&&S.leaf_count===18886&&B.size===18886);
 ck("accepted base and prospective tree",P.candidate.commit==="4b98d64a776f183dc4d5737efcc03f1ccb3879ac"&&P.candidate.tree===O.before_tree&&eq(D.candidate,P.candidate)&&O.after_tree==="bbc008045d79104b3462f70537687f0f1758399d"&&O.actual_commit===null);
 ck("current 47 parts and 174 aliases",P.parts.length===47&&Object.keys(D.request_template.inputs).length===174);
 ck("current sidecar and worker",P.required_runtime_source_contexts.sidecar_prerequisites.git_blob==="e290d5a4164354b4e41028257de73a4461a8e1a9"&&P.current_reader_selection.selected.worker_core.git_blob==="422b982489e3b6190a5fe432239185722e06fa53"&&D.worker_source_manifest.git_blob==="7564adea0d6569dc0e891fb1f20a4ab10f7203aa");
 const asBytes=s=>H.utf8(s), byteEq=(a,b)=>a.length===b.length&&a.every((x,k)=>x===b[k]);
 function apply(raw,spans){let out=asBytes(raw);for(const [i,s] of spans.entries()){const old=asBytes(s.delete_utf8),fresh=asBytes(s.insert_utf8);ck("navigation exact UTF8 preimage "+i,Number.isSafeInteger(s.start_byte)&&s.start_byte>=0&&byteEq(out.slice(s.start_byte,s.start_byte+old.length),old));const next=new Uint8Array(out.length-old.length+fresh.length);next.set(out.slice(0,s.start_byte));next.set(fresh,s.start_byte);next.set(out.slice(s.start_byte+old.length),s.start_byte+fresh.length);out=next;}return out;}
 ck("navigation whole before identity",pinEq(id(N.before.complete_utf8),N.before.identity));
 ck("navigation whole after identity",pinEq(id(N.after.complete_utf8),N.after.identity));
 ck("navigation full forward",byteEq(apply(N.before.complete_utf8,N.forward_spans),asBytes(N.after.complete_utf8)));
 ck("navigation full inverse",byteEq(apply(N.after.complete_utf8,N.inverse_spans),asBytes(N.before.complete_utf8)));
 ck("navigation single span each direction",N.forward_spans.length===1&&N.inverse_spans.length===1);
 const contexts=new Map(C.Main34_original_contexts.map(x=>[x.commit,x.tree])), historicalTrees=new Map(history.commits.map(x=>[x.commit,x.tree]));
 ck("exact twelve new original contexts",contexts.size===12&&eq([...contexts.keys()].sort(),R.selected_physical_origin_contexts));
 for(const [commit,tree]of contexts)ck("whole history context "+commit,historicalTrees.get(commit)===tree);
 const rows=new Map(R.rows.filter(x=>!x.reuse).map(x=>[x.canonical_path,x]));
 const entries=[],joins=[],originKeys=new Set();
 for(const [i,o]of O.operations.entries()){
  ck("research operation domain "+i,["ADD","MODIFY"].includes(o.kind)&&o.path.startsWith("research/")&&!B.has(o.path));
  ck("fixed whole typed after "+i,o.after.mode==="100644"&&Number.isSafeInteger(o.after.bytes)&&o.after.bytes>=0&&/^[0-9a-f]{40}$/.test(o.after.git_blob)&&/^[0-9a-f]{64}$/.test(o.after.sha256));
  let origin=null,spans=[];const historical=!!o.origin;
  if(o.kind==="ADD"){
   ck("addition preimage null "+i,o.before===null);
   if(historical){
    const x=o.origin,row=rows.get(o.path),key=J([x.commit,x.path]);
    ck("literal original identity "+i,contexts.get(x.commit)===x.tree&&pinEq(x.identity,o.after)&&x.mode===o.after.mode&&o.source_to_current===null);
    ck("whole routing original join "+i,!!row&&!row.reuse&&pinEq(row.identity,o.after)&&eq(row.selected_origin,{commit:x.commit,tree:x.tree,path:x.path}));
    ck("distinct exact original endpoint "+i,!originKeys.has(key));originKeys.add(key);
    origin={commit:x.commit,tree:x.tree,path:x.path,identity:{mode:x.mode,...x.identity}};
   }else ck("only authored current guide or origin map "+i,["README.md","ORIGIN_MAP.json"].some(name=>o.path===R.subject_root+"/"+name));
  }else{
   ck("exact current navigation replacement "+i,!historical&&o.path===N.path&&o.before.mode===o.after.mode&&pinEq(o.before,N.before.identity)&&pinEq(o.after,N.after.identity));
   origin={commit:P.candidate.commit,tree:P.candidate.tree,path:o.path,identity:o.before};
   spans=N.forward_spans.map(s=>({offset:s.start_byte,old:s.delete_utf8,new:s.insert_utf8}));
  }
  entries.push({path:o.path,before:o.before,after:o.after,policy:historical?"historical":"live",immutable:historical,origin,source_to_current:spans,source_pointer:"/operations/"+i});
  joins.push({path:o.path,source_cut_presence:false,kind:o.kind,existing_current_addition_replaced:o.kind==="MODIFY"});
 }
 ck("exact 611 row domain",entries.length===611&&new Set(entries.map(x=>x.path)).size===611&&entries.filter(x=>x.before===null).length===610&&entries.filter(x=>x.before!==null).length===1);
 ck("608 literal originals and three authored rows",entries.filter(x=>x.immutable).length===608&&originKeys.size===608&&entries.filter(x=>!x.immutable).length===3);
 ck("zero new implicit fallback tuples",entries.filter(x=>x.origin&&x.origin.identity.git_blob!==x.after.git_blob&&x.source_to_current==null).length===0);
 const previous=JSON.parse(I.previousComponent),oldNav=previous.components.flatMap(x=>x.entries).find(x=>x.path===N.path);
 ck("previous navigation ownership and endpoint",id(I.previousComponent).git_blob==="bb9e1bc4976c46f59dd8936666c871e4c238c4bb"&&!!oldNav&&pinEq(oldNav.after,N.before.identity));
 const status="INERT_C51_MAIN34_SOURCE_PREPARATION_CANDIDATE_UNBOUND";
 const selected=E.clone(P.current_reader_selection.selected),component={
  schema:"p196.complete-union-accounting.component-data.v1",status,author:"/root/prior_migration_review",slot:51,
  components:[{name:"C51-orbit-bands-and-carry-histories",source:id(I.overlay),entries}],
  source_context:{SOURCE:id(I.source),INDEX:id(I.index),routing:id(I.routing),original_history:id(I.history),accepted_accounting_Root:id(I.baselineAdoption),accepted_base:P.candidate,prospective_tree:O.after_tree,required_original_parent:R.original_head,original_contexts:Object.fromEntries(contexts),physical_Root_SOURCE:null,physical_ACTUAL:null,physical_independent_ACTUAL:null,physical_Root_adoption:null},
  physical_operations:611,logical_operations:611,new_implicit_fallback_tuples:0,
  required_worker:{core:selected.worker_core,manifest:selected.worker_manifest,checkpoint_helper:selected.checkpoint_helper,accepted_reader_SOURCE:P.current_reader_selection.reader_SOURCE,Root_reader_SOURCE_acceptance:P.current_reader_selection.reader_Root_SOURCE_acceptance,algorithms_and_caps_unchanged:true},
  native31:null,documentation32:null,final_candidate:null,final_INPUT:null,authority:null,actual_runtime:null,
  qualification:"608 distinct original bodies are immutable historical additions with complete source identity and 12 exact commit/tree contexts. Three already-present literal bodies are reused by the physical source and are not re-added. Two authored additions and one explicit navigation inverse are live. No canonical Lean/tool/workflow or native acceptance changes. Actual candidate binding and complete map/history/runtime fit remain separate."
 };
 const componentBody=J(component,null,2)+"\n",old=P.counts;
 const counts={...old,change_records:old.change_records+611,distinct_changed_paths:old.distinct_changed_paths+610,additions:old.additions+610,replacement_operations:old.replacement_operations+1,candidate_files:old.candidate_files+610,physical_leaf_operations:old.physical_leaf_operations+611};
 ck("exact derived count algebra",counts.change_records===22676&&counts.physical_leaf_operations===22679&&counts.distinct_changed_paths===22614&&counts.additions===22281&&counts.replacement_operations===395&&counts.net_modified_paths===330&&counts.candidate_files===41164&&counts.rename_operations===3&&counts.retired_source_cut_paths===3);
 const countProof={schema:"p196.accounting.C51.incremental-count-proof.v1",status:"EXACT_STATIC_SOURCE_DELTA_NOT_FRESH_GLOBAL_CENSUS",accepted_plan:id(I.plan),source_cut_inventory:id(I.inventory),physical_overlay:id(I.overlay),previous_component:id(I.previousComponent),selected_previous_counts:old,joins,delta:{logical:611,physical:611,distinct:610,additions:610,replacements:1,net_modified:0,retirements:0,renames:0,files:610},after:counts,actual_candidate:null,qualification:"All611 destinations are absent at the original source cut.610 are newly added paths under a new subject root; the one navigation path is a previously accounted addition and its exact prior after-image is the current preimage."},countBody=J(countProof,null,2)+"\n";
 const append={schema:"p196.accounting.C51.Main34-append.v1",author:"/root/prior_migration_review",previous_plan:id(I.plan),previous_DATA:id(I.DATA),accepted_predecessor_Root:id(I.baselineAdoption),component:id(componentBody),physical_SOURCE:id(I.source),physical_INDEX:id(I.index),physical_overlay:id(I.overlay),physical_routing:id(I.routing),whole_text_correspondence:id(I.correspondence),count_proof:id(countBody),context_domains:id(I.contexts),accepted_base:P.candidate,prospective_tree:O.after_tree,required_original_parent:R.original_head,candidate:null,physical_Root_SOURCE:null,physical_ACTUAL:null,physical_independent_ACTUAL:null,physical_Root_adoption:null,counts,preserved_parts:47,preserved_all_prior_aliases:174,current_parts:48,current_components:49,current_aliases:177,new_implicit_fallback_tuples:0,current_reader_selection_preserved:true,selected_runtime_sources:selected,native31:null,docs32:null,final_candidate:null,final_INPUT:null,authority:null,actual_map:null,complete_final_fit:null,actual_runtime:null};
 const pe=E.edit(I.plan,"C51-plan");pe.replace(["status"],status);pe.replace(["candidate"],null);pe.replace(["counts"],counts);pe.replace(["parts"],[...P.parts,id(componentBody)]);pe.append("current_main34_append",append);const plan=pe.finish();
 const aliases=E.clone(D.request_template.inputs);
 for(const p of[plan.after.identity,id(componentBody),id(I.overlay)]){ck("new exact input alias "+p.git_blob,!Object.hasOwn(aliases,p.git_blob));aliases[p.git_blob]={file:"objects/"+p.git_blob+".json",identity:p};}
 const de=E.edit(I.DATA,"C51-DATA");de.replace(["status"],status);de.replace(["candidate"],null);de.replace(["source_plan"],plan.after.identity);de.replace(["request_template","candidate"],null);de.replace(["request_template","plan"],plan.after.identity);de.replace(["request_template","inputs"],aliases);de.append("main34_accounting_append",{...append,current_plan:plan.after.identity});const data=de.finish();
 const pa=JSON.parse(plan.after.complete_utf8),da=JSON.parse(data.after.complete_utf8);
 ck("48 parts and 177 aliases",pa.parts.length===48&&Object.keys(aliases).length===177);
 P.parts.forEach((x,k)=>ck("old part literal "+k,eq(x,pa.parts[k])));for(const k of Object.keys(D.request_template.inputs))ck("old alias literal "+k,eq(da.request_template.inputs[k],D.request_template.inputs[k]));
 ck("current reader exact in plan and DATA",eq(pa.current_reader_selection,P.current_reader_selection)&&eq(da.current_reader_selection,D.current_reader_selection)&&eq(pa.required_runtime_source_contexts,P.required_runtime_source_contexts)&&eq(da.worker_source_manifest,D.worker_source_manifest));
 ck("old sidecar alias absent, selected alias retained",!Object.hasOwn(aliases,"99d4b5efa3804ca0cc3a1daba09399657b24be69")&&Object.hasOwn(aliases,"e290d5a4164354b4e41028257de73a4461a8e1a9"));
 ck("execution controls remain unbound",pa.candidate===null&&da.candidate===null&&da.request_template.candidate===null&&da.request_template.execution_authority===null);
 const sizes=Object.values(aliases).map(x=>x.identity.bytes),sum=sizes.reduce((a,b)=>a+b,0),maximum=Math.max(...sizes);
 const fit={schema:"p196.accounting.C51.selected-descriptor-fit.v1",status:"INERT_SELECTED_INPUT_FIT_NOT_COMPLETE_MAP_OR_RUNTIME_FIT",baseline_fit:id(I.baselineFit),parts:48,components:49,aliases:177,total_declared_bytes:sum,maximum_declared_input_bytes:maximum,incremental_declared_bytes:sum-JSON.parse(I.baselineFit).total_declared_bytes,limits:{per_input_bytes:33554432,aggregate_input_bytes:335544320,aliases:256,components:64,tracked:65536,logical_operations:32768,map_bytes:167772160},logical_operations:counts.change_records,physical_leaf_operations:counts.physical_leaf_operations,derived_tracked_files:counts.candidate_files,sidecar_context_count:8,inherited_implicit_tuples:222,new_implicit_tuples:0,bootstrap_fixed_context_count:24,bootstrap_candidate:null,bootstrap_context_upper_bound_with_one_candidate:25,bootstrap_context_limit:40,Main34_frozen_origin_context_count:12,checkpoint_history_complete_domain:null,checkpoint_history_limit:256,complete_map_bytes:null,complete_output_fit:null,complete_custody_fit:null,complete_final_context_fit:null,native31:null,docs32:null,final_candidate:null,final_INPUT:null,authority:null,actual_runtime:null,context_domains:id(I.contexts),qualification:"All prior descriptors remain literal. Aggregate is the sum of exactly177 declared input files, not source-payload bytes or the final map size. The 12 provenance contexts contribute to the later exact map-history list, not to the unchanged implicit-body-fetch predicate."};
 ck("all selected descriptor bounds",maximum<=33554432&&sum<=335544320&&fit.aliases<=256&&fit.components<=64&&counts.candidate_files<=65536&&counts.change_records<=32768);
 ck("exact inherited input sum",Object.values(D.request_template.inputs).reduce((n,x)=>n+x.identity.bytes,0)===JSON.parse(I.baselineFit).total_declared_bytes);
 return{component:componentBody,countProof:countBody,plan,data,fit,checks:E.checks,whole_correspondence:{schema:"p196.accounting.C51.plan-DATA-whole-correspondence.v1",pairs:[plan,data],forward_spans:plan.forward.length+data.forward.length,inverse_spans:plan.inverse.length+data.inverse.length}};
};