function checkObserver34(H,canonical,x){
 const checks=[];const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});
 const {plan,oldPlan,manifest,authority,planPin,source,oldSource,sourceEdits,schema,context,adoption}=x;
 eq("plan fixed status",plan.status,"EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE");
 for(const k of ["task","checkpoint_root","workflow_path","activation_path","counts","limits","runtime","current_consumption_context","guard33_consumption_snapshot"])eq("plan manifest "+k,plan[k],manifest[k]);
 eq("schema plan identity",schema.expected_plan,planPin);eq("targets19",plan.targets.length,19);
 eq("context955",context.count,955);eq("context current33 status",context.status,"CURRENT_AFTER_COMPLETE_ORIGINAL33_PARTITION");
 eq("original33 zero admission",adoption.source_and_type_admissions.length,0);
 eq("original33 findings numeric zero",adoption.findings,0);
 eq("original33 closed status",adoption.status,"VERIFIED_ORIGINAL_PARTITION_ZERO_SOURCE_OR_TYPE_ADMISSIONS");
 for(const k of ["providers","prior_descriptor","restoration_helper","prior_carrier_catalog","prior_catalogue_metadata","omission_contract","foundation_carrier","foundation_relation","prior_authority_inputs","prior_scope","global_qualification_policy","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","adopted_guard25","guard26_consumption_snapshot","adopted_guard26","guard27_consumption_snapshot","adopted_guard27","guard28_consumption_snapshot","adopted_guard28","saved_affine_snapshot","saved_affine","guard29_consumption_snapshot","guard30_consumption_snapshot","adopted_guard30","guard31_consumption_snapshot","adopted_guard31","guard32_consumption_snapshot","adopted_guard32"])eq("literal prior54 plan "+k,plan[k],oldPlan[k]);
 for(const k of ["prior_descriptor","current_consumption_context","guard33_consumption_snapshot","counts"])eq("authority plan "+k,authority[k],plan[k]);
 eq("new source bytes",plan.targets.reduce((s,t)=>s+t.source.bytes,0),216161);
 eq("new driver bytes",plan.targets.reduce((s,t)=>s+t.driver.source.bytes,0),92556);
 eq("public75",plan.targets.reduce((s,t)=>s+t.driver.public_type_count,0),75);
 eq("audits60",plan.targets.reduce((s,t)=>s+t.ordered_audits.length,0),60);
 for(let i=0;i<19;i++){const p=plan.targets[i],m=manifest.build_order[i],d=H.textPin(canonical(m));
  for(const k of ["index","module","source","relative_source","role","imports","evidence_kind"])eq("target"+i+" "+k,p[k],m[k]);
  eq("target"+i+" whole exact consumed target digest",p.whole_target_digest,{sha256:d.sha256,bytes:d.bytes});
  eq("target"+i+" full driver",p.driver,m.public_type_audit);eq("target"+i+" audits",p.ordered_audits,m.audits);
  eq("target"+i+" literal audits",p.literal_ordered_audits,m.literal_ordered_audits);
  eq("target"+i+" API",p.source_api,m.author_api);eq("target"+i+" peer",p.closed_source_peer,m.independent_peer);
  eq("target"+i+" source member",p.source_path,"source_"+i+"/SOURCE.lean.txt");
  eq("target"+i+" object member",p.source_object_path,"source_"+i+"/"+p.module.split(".").pop()+".olean");
  eq("target"+i+" type folder",p.type_folder,"source_"+i+"_public_types");
  eq("target"+i+" unconsumed",context.excluded_source_ids.includes(p.source.git_blob),false);
 }
 let inverse=source;
 for(const e of sourceEdits.slice().reverse()){eq("source exact inverse edit "+e.before.slice(0,65),inverse.split(e.after).length-1,e.occurrences);inverse=inverse.split(e.after).join(e.before);}
 eq("whole103332 source restoration",inverse,oldSource);
 eq("fixed source19 accounting",source.includes("entered.length+uninvoked.length===19"),true);
 eq("fixed context955",source.includes("excluded_previously_entered_or_qualified_source_ids:955,"),true);
 eq("strict byte callback retained",source.includes("const b=await readMember(path,p.bytes),q=bytesPin(b)"),true);
 eq("pure source no tool access",/\btools\./.test(source),false);
 eq("pure source no fetch call",/\bfetch\s*\(/.test(source),false);
 return {schema:"P196_ROOT_OBSERVER34_AUTHOR_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks};
}