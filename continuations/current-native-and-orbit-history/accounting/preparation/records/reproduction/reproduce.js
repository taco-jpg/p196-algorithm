return async function reproduceC52(H,sourceRaw,indexRaw,bySha,onStage=async()=>{}){
 const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),same=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]),need=(v,m)=>{if(!v)throw Error(m);};
 const S=JSON.parse(sourceRaw),X=JSON.parse(indexRaw),files={};
 need(same(H.pin(sourceRaw),X.SOURCE),"Complete SOURCE/index identity");
 need(S.record_count===S.records.length&&X.record_count===S.records.length,"Complete record count");
 for(const [i,r]of S.records.entries()){
  need(!Object.hasOwn(files,r.path),"Duplicate record path");
  const raw=Object.hasOwn(r,"complete_utf8")?r.complete_utf8:bySha[r.identity.git_blob];
  need(typeof raw==="string"&&same(H.pin(raw),r.identity),"Complete record identity "+r.path);
  const indexed=X.records.find(z=>z.path===r.path);need(indexed&&same(indexed.identity,r.identity),"Indexed record "+r.path);files[r.path]=raw;
  if((i+1)%8===0)await onStage({stage:"whole-record-authentication",records:i+1,total:S.records.length});
 }
 const spec=JSON.parse(files["reproduction/inputs.json"]),readMap=m=>Object.fromEntries(Object.entries(m).map(([k,path])=>{need(typeof files[path]==="string","Missing complete input "+path);return[k,files[path]];}));
 const T=new Function(files[spec.helpers.raw_tree])(),E=new Function(files[spec.helpers.editor])()(H);
 const expectedEvidence=JSON.parse(files["verification/complete-evidence.json"]);
 const contexts=new Function(files[spec.context_builder.program])()(H,readMap(spec.context_builder.inputs));
 need(contexts.raw===files[spec.context_builder.expected]&&contexts.checks.length===spec.context_builder.checks&&eq(contexts.checks,expectedEvidence.context_builder.checks),"Exact context reproduction");
 await onStage({stage:"context-domain-reproduction",checks:contexts.checks.length});
 const built=new Function(files[spec.append_builder.program])()(H,E,T,readMap(spec.append_builder.inputs));
 const actual={component:built.component,countProof:built.countProof,plan:built.plan.after.complete_utf8,DATA:built.data.after.complete_utf8,fit:J(built.fit,null,2)+"\n",correspondence:J(built.whole_correspondence,null,2)+"\n"};
 for(const [key,path]of Object.entries(spec.append_builder.expected))need(actual[key]===files[path],"Exact appended output "+key);
 need(built.checks.length===spec.append_builder.checks&&eq(built.checks,expectedEvidence.append_builder.checks),"Exact builder evidence");
 await onStage({stage:"complete-append-reproduction",checks:built.checks.length});
 const checked=new Function(files[spec.checker.program])()(H,T,readMap(spec.checker.before),readMap(spec.checker.after));
 need(checked.checks_passed===spec.checker.checks&&checked.qualified_JS_models.length===spec.checker.qualified_JS_models&&eq(checked,expectedEvidence.source_checker.result),"Exact source-checker evidence");
 await onStage({stage:"complete-source-checker",checks:checked.checks_passed});
 const total=contexts.checks.length+built.checks.length+checked.checks_passed;
 need(total===spec.expected_checks&&total===9227,"Whole finite check count");
 return{schema:"p196.C52.whole-package-reproduction-result.v1",SOURCE:H.pin(sourceRaw),INDEX:H.pin(indexRaw),record_count:S.records.length,complete_records_authenticated:S.records.length,context_checks:contexts.checks.length,builder_checks:built.checks.length,checker_checks:checked.checks_passed,total_checks:total,failures:0,qualified_JS_models:checked.qualified_JS_models.length,whole_plan_DATA_pairs:2,forward_spans:12,inverse_spans:12,all_selected_afterimages_reproduced:true,actual_candidate:null,Python:null,worker:null,native:null,authority:null};
};
