return function build(H,E,I){
 const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),ck=E.ck;
 const O=JSON.parse(I.overlay),P=JSON.parse(I.plan),D=JSON.parse(I.DATA),A=JSON.parse(I.actualAdoption),B=new Map(JSON.parse(I.inventory).files.map(x=>[x.path,x])),pairs=JSON.parse(I.correspondence).pairs;
 ck("fixed current source",H.pin(I.source).git_blob==="0b60c72a1fd4547e944fe6ff28c16f07f32aa77c"&&H.pin(I.overlay).git_blob==="b24d94e69953264f621301e4d70eb6dbf1f8aeae");
 ck("accepted predecessor",H.pin(I.plan).git_blob==="c71ded7dd3c3619c09fcba92d461f4dde55a7e20"&&H.pin(I.DATA).git_blob==="229d58d6c6eb099ab255267c4d98d2aef6c5cb17");
 ck("genuine Main33 adoption",A.canonical_candidate_adopted===true&&A.actual.commit==="4b98d64a776f183dc4d5737efcc03f1ccb3879ac"&&A.actual.tree===O.after_tree);
 ck("exact old candidate",P.candidate.commit==="e56859eee2209522fd8dcc6ed04b20a9e551a210"&&P.candidate.tree===O.before_tree&&eq(D.candidate,P.candidate));
 ck("complete exact original cut",B.size===18886&&H.pin(I.inventory).git_blob==="3a2a08ea4cf4d336722bb9cd1d2f06cd9e9407cd");
 const contexts={"9b8209e865bf78c5108dc6fa548de3c27adde983":"1f15282c23b54a91e2e8f1825774d720199ef54e","54a827c2180ebecb8e590a7bcbd2303abd243d6d":"54d2722be6647eaebcd7f4b0a7932681cf04556e"};
 const bytes=s=>Array.from(H.utf8(s)),bytesEq=(a,b)=>a.length===b.length&&a.every((x,k)=>x===b[k]);
 function apply(raw,ss,label){let out=bytes(raw);for(const [k,s]of ss.entries()){const old=bytes(s.remove_utf8),fresh=bytes(s.insert_utf8);ck(label+" exact slice "+k,Number.isInteger(s.offset_bytes)&&s.offset_bytes>=0&&bytesEq(out.slice(s.offset_bytes,s.offset_bytes+old.length),old));out.splice(s.offset_bytes,old.length,...fresh);}return out;}
 ck("one complete physical text pair",pairs.length===1&&pairs[0].forward.length===1&&pairs[0].inverse.length===1);
 for(const p of pairs){ck("before text identity",pinEq(H.pin(p.before.complete_utf8),p.before.identity));ck("after text identity",pinEq(H.pin(p.after.complete_utf8),p.after.identity));ck("whole physical forward",bytesEq(apply(p.before.complete_utf8,p.forward,"forward"),bytes(p.after.complete_utf8)));ck("whole physical inverse",bytesEq(apply(p.after.complete_utf8,p.inverse,"inverse"),bytes(p.before.complete_utf8)));}
 const entries=[],joins=[];
 for(const[i,o]of O.operations.entries()){
  ck("allowed operation "+i,["ADD","MODIFY"].includes(o.kind)&&o.path.startsWith("research/"));ck("absent original destination "+i,!B.has(o.path));
  let origin=null,spans=[];const historical=!!o.origin;
  if(o.kind==="ADD"){
   ck("true addition "+i,o.before===null);
   if(historical){const x=o.origin;ck("exact literal origin "+i,contexts[x.commit]===x.tree&&pinEq(x.identity,o.after)&&x.mode===o.after.mode&&o.source_to_current===null);origin={commit:x.commit,tree:x.tree,path:x.path,identity:{mode:x.mode,...x.identity}};}
  }else{
   ck("current metadata replacement "+i,!historical&&o.before.mode===o.after.mode&&o.before.git_blob!==o.after.git_blob);
   const p=pairs.find(p=>p.path===o.path&&pinEq(p.before.identity,o.before)&&pinEq(p.after.identity,o.after));ck("complete exact current pair "+i,!!p);
   origin={commit:P.candidate.commit,tree:P.candidate.tree,path:o.path,identity:o.before};spans=p.forward.map(s=>({offset:s.offset_bytes,old:s.remove_utf8,new:s.insert_utf8}));
  }
  entries.push({path:o.path,before:o.before,after:o.after,policy:historical?"historical":"live",immutable:historical,origin,source_to_current:spans,source_pointer:"/operations/"+i});
  joins.push({path:o.path,original_source_cut:null,kind:o.kind,existing_current_addition_replaced:o.kind==="MODIFY"});
 }
 ck("exact299/298/1/296 domains",entries.length===299&&entries.filter(e=>e.before===null).length===298&&entries.filter(e=>e.before!==null).length===1&&entries.filter(e=>e.immutable).length===296);
 const component=JSON.parse(I.previousComponent);ck("exact previous component",H.pin(I.previousComponent).git_blob==="79d1b3480777b2c351c04fef8c1ad6b19c7a7b34");
 component.status="INERT_C50_MAIN33_ACTUAL_ADOPTED_CURRENT_WORKER_BINDING_PENDING";component.slot=50;
 component.components=[{name:"C50-first-hit-predecessors-and-growing-carry-publication-history",source:H.pin(I.overlay),entries}];
 component.source_context={SOURCE:H.pin(I.source),Root_SOURCE:H.pin(I.sourceAdoption),Root_ACTUAL:H.pin(I.actualAdoption),independent_ACTUAL:H.pin(I.peerActual),fixed_original_tip:"9b8209e865bf78c5108dc6fa548de3c27adde983",original_contexts:contexts};
 component.physical_operations=299;component.logical_operations=299;
 component.qualification="All296 distinct original nongenerated bodies remain literal historical bytes with exact original contexts, including seven superseded versions. Two current guide/map additions and one navigation replacement are live. The replaced canonical path was introduced earlier and is absent at the original cut, so the already-counted distinct path remains counted once. Active Lean, registries, tools and workflows remain unchanged.";
 const body=J(component,null,2)+"\n",candidate={commit:A.actual.commit,tree:A.actual.tree},old=P.counts;
 const counts={...old,change_records:old.change_records+299,distinct_changed_paths:old.distinct_changed_paths+298,additions:old.additions+298,replacement_operations:old.replacement_operations+1,candidate_files:old.candidate_files+298,physical_leaf_operations:old.physical_leaf_operations+299};
 ck("exact derived counts",counts.change_records===22065&&counts.physical_leaf_operations===22068&&counts.distinct_changed_paths===22004&&counts.additions===21671&&counts.replacement_operations===394&&counts.net_modified_paths===330&&counts.candidate_files===40554);
 const countProof={schema:"p196.accounting.C50.incremental-count-proof.v1",status:"EXACT_STATIC_SNAPSHOT_DELTA_NOT_FRESH_GLOBAL_CENSUS",source_cut_inventory:H.pin(I.inventory),physical_overlay:H.pin(I.overlay),Root_actual:H.pin(I.actualAdoption),selected_previous_counts:old,joins,delta:{logical:299,physical:299,distinct:298,additions:298,replacements:1,net_modified:0,retirements:0,renames:0,files:298},after:counts,qualification:"All299 destinations are absent at the original cut.298 additions introduce new current paths; one modification replaces a previously introduced current path. No new original net-modified path."},countBody=J(countProof,null,2)+"\n";
 const append={schema:"p196.accounting.C50.Main33-append.v1",author:"/root",previous_plan:H.pin(I.plan),previous_DATA:H.pin(I.DATA),component:H.pin(body),physical_SOURCE:H.pin(I.source),physical_overlay:H.pin(I.overlay),physical_Root_SOURCE:H.pin(I.sourceAdoption),physical_Root_ACTUAL:H.pin(I.actualAdoption),physical_independent_ACTUAL:H.pin(I.peerActual),count_proof:H.pin(countBody),whole_text_correspondence:H.pin(I.correspondence),candidate,counts,preserved_parts:46,preserved_all_prior_aliases:171,current_parts:47,current_components:48,current_aliases:174,new_implicit_fallback_tuples:0,required_worker_successor:null,native31:null,docs32:null,final_candidate:null,final_INPUT:null,authority:null,actual_map:null,actual_runtime:null};
 const pe=E.edit(I.plan,"C50-plan");pe.replace(["status"],component.status);pe.replace(["candidate"],candidate);pe.replace(["counts"],counts);pe.replace(["parts"],[...P.parts,H.pin(body)]);pe.append("current_main33_append",append);const plan=pe.finish();
 const aliases=E.clone(D.request_template.inputs);for(const pin of[plan.after.identity,H.pin(body),H.pin(I.overlay)]){ck("new exact alias "+pin.git_blob,!Object.hasOwn(aliases,pin.git_blob));aliases[pin.git_blob]={file:"objects/"+pin.git_blob+".json",identity:pin};}
 const de=E.edit(I.DATA,"C50-DATA");de.replace(["status"],component.status);de.replace(["candidate"],candidate);de.replace(["source_plan"],plan.after.identity);de.replace(["request_template","candidate"],candidate);de.replace(["request_template","plan"],plan.after.identity);de.replace(["request_template","inputs"],aliases);de.append("main33_accounting_append",{...append,current_plan:plan.after.identity});const data=de.finish();
 const pa=JSON.parse(plan.after.complete_utf8),da=JSON.parse(data.after.complete_utf8);ck("47parts174aliases",pa.parts.length===47&&Object.keys(aliases).length===174);
 P.parts.forEach((x,k)=>ck("old part literal "+k,eq(x,pa.parts[k])));for(const k of Object.keys(D.request_template.inputs))ck("old alias literal "+k,eq(da.request_template.inputs[k],D.request_template.inputs[k]));
 ck("authority remains null",da.request_template.execution_authority===null);
 const sizes=Object.values(aliases).map(x=>x.identity.bytes),fit={schema:"p196.accounting.C50.selected-descriptor-fit.v1",status:"INERT_SELECTED_DESCRIPTORS_ONLY_NOT_COMPLETE_FINAL_RUNTIME_FIT",parts:47,components:48,aliases:174,total_declared_bytes:sizes.reduce((a,b)=>a+b,0),max_declared_bytes:Math.max(...sizes),per_input_limit:33554432,total_limit:335544320,new_implicit_fallback_tuples:0,inherited_implicit_tuples:222,inherited_fixed_contexts:24,current_candidate:candidate,required_worker_successor:null,final_native31:null,final_docs32:null,final_INPUT:null,actual_runtime:null};ck("unchanged descriptor caps",fit.max_declared_bytes<=fit.per_input_limit&&fit.total_declared_bytes<=fit.total_limit);
 return{component:body,countProof:countBody,plan,data,fit,checks:E.checks,whole_correspondence:{schema:"p196.accounting.C50.plan-DATA-whole-correspondence.v1",pairs:[plan,data],forward_spans:plan.forward.length+data.forward.length,inverse_spans:plan.inverse.length+data.inverse.length}};
};