"use strict";
function verify(X) {
 const {c,d,b,v,q,r,metas,activation,delta,ordinaryPins,casePin,outputPrefix}=X;
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(x,y)=>JSON.stringify(canonical(x))===JSON.stringify(canonical(y));
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok});
 for(const[tag,parent]of[["core",activation],["descriptor",r.groups[0].data_core_commit],["batch",r.groups[0].descriptor_origin.commit]]){const m=metas[tag];ck(tag+":sole actual parent",m.parents.length===1&&m.parents[0].sha===parent);}
 ck("descriptor schema/status",d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED");
 ck("batch schema/status",b.schema==="p196-verified-one-original-three-fourth-four-bundle-batch-v1"&&b.status==="VERIFIED");
 ck("one exact archive",d.received_original_requests===1&&b.received_original_requests===1&&q.original_download_requests===1);
 ck("zero new native/replay/ref",["native_processes","accepted_proof_processes","ref_mutations"].every(k=>d[k]===0&&b[k]===0));
 ck("original identity",eq(d.original,c.original)&&eq(q.original,c.original));
 ck("original partition",eq(d.original_partition,c.original_partition)&&eq(v.original_partition,c.original_partition));
 ck("historical126",d.historical_context_provider_count===126&&v.historical_context_provider_count===126&&d.dependency_context_sha256===c.dependency_context_sha256&&eq(d.expected_old_objects,c.expected_old_objects));
 ck("exact order",eq(d.module_order,c.providers.map(x=>x.module))&&eq(b.module_order,d.module_order)&&eq(v.module_order,d.module_order));
 ck("exact scope",b.selected_module_count===3&&b.full_endpoint_count===7&&b.selected_member_count===24&&b.original_stage_receipts===9&&d.original_stage_receipts===9&&d.accepted_records.length===3);
 ck("receiver actual identity",d.receiver.head===activation&&d.receiver.run_id===52355566497&&d.receiver.run_attempt===1&&d.receiver.reviewed_source_commit==="fb7ed819f4c66800efc6fb71cb7183845aab7c42");
 ck("exact bytes verified",q.original_bytes_verified===true&&q.selected_members_verified===true&&q.actual_zip.bytes===c.original.zip_bytes&&q.actual_zip.sha256===c.original.zip_sha256&&q.actual_tar_gzip.bytes===c.original.tar_bytes&&q.actual_tar_gzip.sha256===c.original.tar_sha256);
 for(const p of c.providers){const x=d.providers[p.module];
  ck(p.module+":source byte/hash pins",["bytes","sha256"].every(k=>x.source[k]===p.source[k])&&v.selected_members[p.member_paths.source].git_blob===p.source.git_blob);
  ck(p.module+":object/imports",eq(x.object,p.object)&&eq(x.imports,p.imports));
  ck(p.module+":complete imported types",eq(d.full_public_types[p.module],p.full_type));
  ck(p.module+":accepted record",d.accepted_records.some(z=>eq(z,p.accepted_record)));
  ck(p.module+":no invented keys",x.accepted_key===null&&d.canonical_keys[p.module]===null);
 }
 ck("selected members exact24",Object.keys(v.selected_members).length===24&&Object.keys(d.carrier.members).length===24);
 ck("carrier actual core",d.carrier.commit===r.groups[0].data_core_commit&&d.carrier.tree===metas.core.tree.sha);
 for(const o of Object.values(d.carrier.members)){const p=v.selected_members[o.original_member];ck("carrier:"+o.original_member,!!p&&o.commit===d.carrier.commit&&o.path===c.output_prefix+"/members/"+o.original_member&&["bytes","sha256","git_blob"].every(k=>o[k]===p[k]));}
 ck("actual32add-only",delta.length===32&&delta.every(x=>!x.before&&x.after?.type==="blob"&&x.path.startsWith(outputPrefix+"/")));
 for(const[name,p]of Object.entries(v.selected_members)){const leaf=delta.find(x=>x.path===c.output_prefix+"/members/"+name)?.after;ck("actual leaf:"+name,leaf?.sha===p.git_blob&&leaf.size===p.bytes);}
 for(const x of ordinaryPins){const leaf=delta.find(t=>t.path===x.path)?.after;ck("ordinary leaf:"+x.tag,leaf?.sha===x.pin.git_blob&&leaf.size===x.pin.bytes);}
 const cl=delta.find(t=>t.path===c.output_prefix+"/CASE.json")?.after;ck("literal original case",cl?.sha===casePin.git_blob&&cl.size===casePin.bytes);
 return {schema:"p196-root95-three-fourth-four-receiving-admission-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={verify};
