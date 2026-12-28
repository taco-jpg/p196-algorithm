return function(){
const H=new Function(load("root275BoundedHashHelperSource"))(),C=new Function(load("canonicalJsonSource"))(),R=load("c35_bound_records"),U=load("c35_records"),checks=[];
const same=(a,b)=>C(a)===C(b),pins=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
function apply(body,spans,label){let at=0,out="";for(let i=0;i<spans.length;i++){const x=spans[i];ck(label+" span "+i+" preimage",Number.isSafeInteger(x.offset_utf16)&&x.offset_utf16>=at&&body.slice(x.offset_utf16,x.offset_utf16+x.preimage.length)===x.preimage);out+=body.slice(at,x.offset_utf16)+x.replacement;at=x.offset_utf16+x.preimage.length;}return out+body.slice(at);}
for(const[k,v]of Object.entries(R))ck("complete inline identity "+k,pins(H.pin(v.body),v.pin));
const stages=[load("c35_bound_previous_correspondence"),load("c35_bound_current_correspondence")], roles=[["plan","current-plan"],["DATA","current-DATA"],["fit","current-fit"],["recipe","current-recipe"]];
let spans=0;
for(let s=0;s<stages.length;s++){const q=stages[s];ck("stage "+s+" complete identity",pins(H.pin(q.body),q.pin));ck("stage "+s+" four complete pairs",q.doc.pairs.length===4);let n=0;
 for(let i=0;i<4;i++){const p=q.doc.pairs[i],label=s+":"+roles[i][0];ck(label+" before whole hash",pins(H.pin(p.before.complete_utf8),p.before));ck(label+" after whole hash",pins(H.pin(p.after.complete_utf8),p.after));ck(label+" forward full equality",apply(p.before.complete_utf8,p.forward,label+" forward")===p.after.complete_utf8);ck(label+" inverse full equality",apply(p.after.complete_utf8,p.inverse,label+" inverse")===p.before.complete_utf8);ck(label+" equal directional span counts",p.forward.length===p.inverse.length);n+=p.forward.length;
  if(s===0)ck(label+" accepted unbound body",p.before.complete_utf8===U[roles[i][0]].body);
  else {ck(label+" exact intervening body",p.before.complete_utf8===stages[0].doc.pairs[i].after.complete_utf8);ck(label+" exact current body",p.after.complete_utf8===R[roles[i][1]].body);}
 }ck("stage "+s+" declared span count",n===q.doc.counts.forward_spans&&n===q.doc.counts.inverse_spans);spans+=n;}
ck("eight whole pairs and163 each-direction spans",spans===163);
const p=R["current-plan"].doc,d=R["current-DATA"].doc,f=R["current-fit"].doc,r=R["current-recipe"].doc;
const u=U.plan.doc||JSON.parse(U.plan.body),ud=U.DATA.doc||JSON.parse(U.DATA.body),uf=U.fit.doc||JSON.parse(U.fit.body);
const candidate={commit:"c07bf68a3203125c57a72f1bbcf2fe0fbb97bedb",tree:"a47d7340e6a84ed54c8eade736556821c6c436a1"};
ck("actual adopted canonical identity",same(candidate,{commit:load("current_canonical_candidate").commit,tree:load("current_canonical_candidate").tree}));
for(const[name,v]of Object.entries({plan:p.candidate,DATA:d.candidate,request:d.request_template.candidate,planAppend:p.current_main21_main22_append.actual_candidate,dataAppend:d.main21_main22_accounting_append.actual_physical_candidate,fit:f.actual_physical_candidate,recipe:r.source_only_actuals.physical_candidate}))ck(name+" exact actual candidate",same(v,candidate));
ck("C35 component complete bytes retained",R["unchanged-C35-component"].body===U.component35.body);
ck("physical manifest complete bytes retained",R["unchanged-physical-source-manifest"].body===U["physical-source-manifest"].body);
ck("all32 part descriptors literal",p.parts.length===32&&same(p.parts,u.parts));
ck("all operation counts literal",same(p.counts,u.counts)&&p.counts.change_records===18086&&p.counts.candidate_files===36613);
ck("all resource limits literal",same(f.limits,uf.limits));
const inp=d.request_template.inputs,old=ud.request_template.inputs;let nonplan=0,sum=0,max=0;
ck("exact132 input aliases",Object.keys(inp).length===132);
for(const[a,v]of Object.entries(old)){if(a===U.plan.pin.git_blob)continue;ck("unchanged nonplan alias "+a,same(inp[a],v));nonplan++;}
ck("exact131 nonplan aliases",nonplan===131);
ck("old plan alias removed",!Object.prototype.hasOwnProperty.call(inp,U.plan.pin.git_blob));
ck("sole new alias is current plan",Object.keys(inp).filter(k=>!Object.prototype.hasOwnProperty.call(old,k)).length===1&&Object.prototype.hasOwnProperty.call(inp,R["current-plan"].pin.git_blob));
ck("current plan alias bound",pins(inp[R["current-plan"].pin.git_blob].identity,R["current-plan"].pin));
for(const[a,v]of Object.entries(inp)){sum+=v.identity.bytes;max=Math.max(max,v.identity.bytes);ck("measurement literal "+a,f.complete_alias_measurement.some(x=>x.alias===a&&x.file===v.file&&pins(x.identity,v.identity)));}
ck("complete alias measurement length132",f.complete_alias_measurement.length===132);
ck("measured aggregate and maximum",sum===141674487&&max===31124752&&f.current.declared_input_bytes===sum&&f.current.maximum_declared_input_bytes===max);
ck("sole aggregate increase3493",sum-uf.current.declared_input_bytes===3493&&R["current-plan"].pin.bytes-U.plan.pin.bytes===3493);
ck("input cap and headroom correct",sum<=f.limits.aggregate_input_bytes&&max<=f.limits.complete_input_bytes&&f.current.aggregate_headroom===f.limits.aggregate_input_bytes-sum&&f.current.individual_headroom===f.limits.complete_input_bytes-max);
for(const v of [d.source_plan,d.request_template.plan,d.main21_main22_accounting_append.source_plan,f.current.plan,r.subjects.plan])ck("current plan dependency"+checks.length,pins(v,R["current-plan"].pin));
for(const v of [f.current.DATA,r.subjects.DATA])ck("current DATA dependency"+checks.length,pins(v,R["current-DATA"].pin));
ck("current fit dependency",pins(r.subjects.fit,R["current-fit"].pin));
const pinKeys={"Root-actual-receipt":"main2122_root_actual","independent-physical-SOURCE-ACTUAL-review":"main2122_independent_review","independent-physical-evidence-index":"main2122_independent_evidence_index","Root-physical-adoption":"main2122_root_adoption","Root-unbound-C35-SOURCE-review":"c35_root_unbound_review"};
for(const[role,key]of Object.entries(pinKeys)){const held=load(key);ck("genuine independently held "+role,!!held&&R[role].body===held.body&&pins(R[role].pin,held.pin));}
const app=p.current_main21_main22_append;
ck("genuine physical adoption pointer",pins(app.actual_physical_Root_adoption,R["Root-physical-adoption"].pin));
ck("genuine physical independent pointer",pins(app.actual_physical_independent_review,R["independent-physical-SOURCE-ACTUAL-review"].pin));
ck("source field refers only to qualified physical review",pins(app.independent_SOURCE_review,R["independent-physical-SOURCE-ACTUAL-review"].pin)&&app.active_context_rule.includes("current candidate-binding SOURCE review, final INPUT and runtime are still separate"));
for(const[name,v]of Object.entries({native31:app.reserved_native31.actual,docs32:app.reserved_docs32.actual,finalCandidate:app.final_candidate,finalCounts:app.final_counts,finalNative:app.actual_final_native,finalAccounting:app.actual_final_accounting,map:app.actual_generated_map_identity,mapFit:app.actual_generated_map_fit,authority:app.actual_authority,runtime:app.actual_runtime,INPUT:r.source_only_actuals.final_INPUT,recipeAuthority:r.source_only_actuals.execution_authority,recipeAccounting:r.source_only_actuals.actual_accounting,recipeNative:r.source_only_actuals.actual_native}))ck("pending remains null "+name,v===null);
ck("native acceptance remains false",p.native_acceptance===false);
ck("component and byte proof unchanged from343-check accepted unbound review",R["Root-unbound-C35-SOURCE-review"].doc.status.includes("PASS")&&load("c35_root_unbound_review").doc.checks.length===343);
return{schema:"p196.root.C35.actual-adoption-binding.independent-review.v1",status:"PASS_FINITE_SOURCE_BINDING_ONLY",reviewer:"/root",author:"/root/prior_migration_review",checks,inputs:{source:load("c35_bound_source").pin,index:load("c35_bound_index").pin,current_correspondence:stages[1].pin,previous_correspondence:stages[0].pin,accepted_unbound_review:load("c35_root_unbound_review").pin},candidate,counts:{whole_pairs:8,spans_each_direction:spans,components:33,parts:32,aliases:132,nonplan_aliases_unchanged:nonplan,operations:18086,input_bytes:sum,maximum_input_bytes:max},qualification:"Independent exact two-stage body, inverse, dependency, alias, fit and genuine physical adoption check. Reuses accepted unbound C35 scope for unchanged75 operations and41 UTF8 byte hunks. This review is not final INPUT, current controller/authority, output-map/runtime fit, native compilation, official replay or final publication acceptance.",native:false,canonical_mutation:false,controller_mutation:false};
};