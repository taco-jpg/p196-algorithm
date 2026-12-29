return function checkC51Binding(H,E,I,B,binderText,editorText){
 const checks=[],models=[],J=JSON.stringify,eq=(a,b)=>J(a)===J(b),clone=x=>JSON.parse(J(x));
 const ck=(name,ok)=>{checks.push({check:name,pass:!!ok});if(!ok)throw Object.assign(Error(name),{checks});};
 const C=JSON.parse(I.component),P=JSON.parse(I.plan),D=JSON.parse(I.DATA),F=JSON.parse(I.fit),BP=JSON.parse(I.baselinePlan),BD=JSON.parse(I.baselineDATA);
 const A=JSON.parse(B.component.after.complete_utf8),Q=JSON.parse(B.plan.after.complete_utf8),R=JSON.parse(B.data.after.complete_utf8),T=JSON.parse(B.fit.after.complete_utf8);
 const samePin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const tuples={physical_ACTUAL:H.pin(I.physicalActual),physical_independent_ACTUAL:H.pin(I.physicalPeer),physical_Root_adoption:H.pin(I.physicalAdoption)};
 for(const p of B.pairs){E.verifyPair(p);ck("after pin exact/"+p.role,samePin(H.pin(p.after.complete_utf8),p.after.identity));}
 ck("four complete core pairs",B.pairs.length===4&&B.pairs.reduce((n,p)=>n+p.forward.length,0)===22&&B.pairs.reduce((n,p)=>n+p.inverse.length,0)===22);
 for(const[k,v]of Object.entries(tuples)){
  ck("exact evidence across all current carriers/"+k,samePin(A.source_context[k],v)&&samePin(Q.current_main34_append[k],v)&&samePin(R.main34_accounting_append[k],v)&&samePin(T[k],v));
 }
 function nullPaths(v,p="",out=[]){if(v===null)out.push(p);else if(v&&typeof v==="object")for(const k of Object.keys(v))nullPaths(v[k],p+"/"+k,out);return out;}
 function at(v,p){for(const k of p.slice(1).split("/"))v=v[k];return v;}
 for(const[name,before,after,allowed]of [
 ["component",C,A,new Set(Object.keys(tuples).map(k=>"/source_context/"+k))],
 ["plan",P,Q,new Set(Object.keys(tuples).map(k=>"/current_main34_append/"+k))],
 ["DATA",D,R,new Set(Object.keys(tuples).map(k=>"/main34_accounting_append/"+k))],
 ["fit",F,T,new Set(Object.keys(tuples).map(k=>"/"+k))]
 ]){
  for(const p of nullPaths(before))if(!allowed.has(p))ck(name+"/null retained"+p,at(after,p)===null);
 }
 ck("exact component and operation cardinality",A.components.length===1&&A.components[0].entries.length===611&&A.physical_operations===611&&A.logical_operations===611);
 for(let n=0;n<C.components[0].entries.length;n++)ck("whole operation unchanged/"+n,eq(C.components[0].entries[n],A.components[0].entries[n]));
 ck("all component container metadata literal",A.components[0].name===C.components[0].name&&eq(A.components[0].source,C.components[0].source));
 const paths=A.components[0].entries.map(r=>r.path);ck("all paths remain unique",new Set(paths).size===611);
 ck("610 additions and one replacement",A.components[0].entries.filter(r=>r.before===null).length===610&&A.components[0].entries.filter(r=>r.before!==null).length===1);
 ck("608 historical owners and literal source policy",A.components[0].entries.filter(r=>r.immutable===true&&r.policy==="historical").length===608);
 for(let n=0;n<47;n++)ck("prior part retained/"+n,eq(Q.parts[n],BP.parts[n]));
 ck("last component tuple matches source",Q.parts.length===48&&samePin(Q.parts[47],H.pin(B.component.after.complete_utf8)));
 ck("append selected component matches",samePin(Q.current_main34_append.component,Q.parts[47])&&samePin(R.main34_accounting_append.component,Q.parts[47]));
 ck("all current plan joins",samePin(R.source_plan,B.plan.after.identity)&&samePin(R.request_template.plan,B.plan.after.identity)&&samePin(R.main34_accounting_append.current_plan,B.plan.after.identity));
 for(const[k,v]of Object.entries(BD.request_template.inputs))ck("original alias exact/"+k,eq(R.request_template.inputs[k],v));
 const oldKeys=Object.keys(D.request_template.inputs),newKeys=Object.keys(R.request_template.inputs),overlay=P.current_main34_append.physical_overlay.git_blob;
 ck("three finite current aliases only",newKeys.length===177&&oldKeys.length===177&&Object.keys(BD.request_template.inputs).length===174&&eq(R.request_template.inputs[overlay],D.request_template.inputs[overlay]));
 ck("current alias ordered positions preserved",eq(newKeys.slice(0,174),oldKeys.slice(0,174))&&newKeys[174]===B.plan.after.identity.git_blob&&newKeys[175]===B.component.after.identity.git_blob&&newKeys[176]===overlay);
 for(const[k,v]of Object.entries(R.request_template.inputs)){
  ck("alias key and full descriptor/"+k,k===v.identity.git_blob&&v.file==="objects/"+k+".json"&&Number.isSafeInteger(v.identity.bytes)&&v.identity.bytes>0&&/^[0-9a-f]{64}$/.test(v.identity.sha256));
 }
 const sizes=Object.values(R.request_template.inputs).map(v=>v.identity.bytes);
 ck("exact independent177-descriptor sum",sizes.reduce((n,x)=>n+x,0)===164493823&&T.total_declared_bytes===164493823&&B.measurement.declared_input_bytes===164493823);
 ck("exact two-alias byte delta",B.component.after.identity.bytes-B.component.before.identity.bytes===537&&B.plan.after.identity.bytes-B.plan.before.identity.bytes===420&&T.total_declared_bytes-F.total_declared_bytes===957);
 ck("maximum remains exact",Math.max(...sizes)===31124752&&T.maximum_declared_input_bytes===31124752);
 ck("DATA bytes reported separately",B.data.after.identity.bytes===329405&&B.measurement.serialized_DATA_bytes===329405&&!Object.hasOwn(R.request_template.inputs,B.data.after.identity.git_blob));
 ck("count map identical",eq(Q.counts,P.counts)&&eq(R.main34_accounting_append.counts,P.counts)&&eq(P.counts,JSON.parse(I.guidance).invariant_fields.counts));
 ck("all runtime source selection exact",eq(Q.current_reader_selection,P.current_reader_selection)&&eq(R.current_reader_selection,D.current_reader_selection)&&eq(Q.required_runtime_source_contexts,P.required_runtime_source_contexts)&&eq(Q.current_main34_append.selected_runtime_sources,P.current_main34_append.selected_runtime_sources)&&eq(R.worker_source_manifest,D.worker_source_manifest)&&eq(R.worker_source_review,D.worker_source_review));
 ck("author-time candidate observation preserved",eq(A.source_context.candidate_selector_observation,C.source_context.candidate_selector_observation)&&eq(T.actual_selector_observation,F.actual_selector_observation));
 ck("all existing limits exact",eq(T.limits,F.limits)&&T.bootstrap_context_limit===40&&T.checkpoint_history_limit===256&&T.inherited_implicit_tuples===222&&T.new_implicit_tuples===0);
 ck("no executable or actual authority changes",R.request_template.action==="account-and-render"&&R.request_template.execution_authority===null&&R.request_template.source_manifest===null&&R.request_template.source_review===null&&R.request_template.input_review===null&&R.request_template.interpreter===null&&Object.values(R.request_template.owner).every(x=>x===null));
 const cases=[
  ["wrong physical candidate", "physicalAdoption",raw=>{const q=JSON.parse(raw);q.commit="0000000000000000000000000000000000000000";return J(q,null,2)+"\n";}],
  ["wrong ordered physical parents","physicalActual",raw=>{const q=JSON.parse(raw);q.ordered_parents.reverse();return J(q,null,2)+"\n";}],
  ["partial evidence body","physicalPeer",raw=>raw.slice(0,-19)],
  ["modified preservation row","component",raw=>{const q=JSON.parse(raw);q.components[0].entries[0].path+="-changed";return J(q,null,2)+"\n";}],
  ["activated request rejected","DATA",raw=>{const q=JSON.parse(raw);q.request_template.execution_authority={unreviewed:true};return J(q)+"\n";}]
 ];
 for(const[name,key,mutate]of cases){
  const input={...I,[key]:mutate(I[key])};let message=null;
  try{new Function(binderText)()(H,new Function(editorText)()(H),input);}catch(e){message=String(e.message||e);}
  const expected="exact complete input/"+key,pass=message===expected;
  models.push({name,method:"Actual pure JavaScript binder invocation with one altered complete input; rejected before output generation",expected,observed:message,pass});
  ck("negative exact-input boundary/"+name,pass);
 }
 return{schema:"p196.C51.physical-adoption-source-checks.v1",passed:checks.length,failed:checks.filter(x=>!x.pass).length,checks,pair_checks:E.checks,qualified_JS_models:models,Python_execution:false,worker_execution:false,authority_issued:false};
};