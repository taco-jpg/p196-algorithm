"use strict";
const U=require("./review_utils.cjs");
function checkData(I){
 const F=I.files,Q=[],c=(n,p)=>Q.push({name:n,pass:p===true}),eq=(n,a,b)=>c(n,U.same(a,b)),J=p=>JSON.parse(F[p]);
 const S=J("scope.json"),T=J("FULL_TYPE_INVENTORY.json"),P=J("PROJECT_CLOSURE.json"),B=J("PROVIDER_UNION139.json"),N=J("PROVIDER_UNION141.json"),plan=J("EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json");
 const A=JSON.parse(I.received.admission_final_alias),D=JSON.parse(I.received.descriptor),batch=JSON.parse(I.received.batch),C=J("received-task51-high-family-groups/run-52428315379/CASE.json"),base=JSON.parse(I.baseline.scope),pair=base.targets.slice(0,2).map(x=>x.module);
 eq("fixed-scope",[S.new_module_count,S.new_endpoint_count,S.old_module_count,S.new_native_stages],[6,15,141,18]);eq("selected-suffix",S.targets.map(x=>x.module),base.targets.slice(2).map(x=>x.module));
 eq("full-fifteen-types",T.modules,JSON.parse(I.baseline.types).modules.slice(2));eq("ready-counts",[N.provider_count,N.ready_provider_count,N.providers.length,N.source_object_files,N.ready_source_object_files],[141,141,141,282,282]);
 eq("literal139-rows",N.providers.slice(0,139),B.providers);eq("literal139-order",N.order.slice(0,139),B.order);eq("literal139-union",B,JSON.parse(I.baseline.union139));
 eq("new-import-only-pair",N.order.slice(139),pair);c("accepted-pair-excluded",pair.every(m=>!S.targets.some(t=>t.module===m)));
 c("Task33-retained-import-only",B.providers.some(x=>x.module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction")&&!S.targets.some(x=>x.module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 eq("plan-status",plan.status,"VERIFIED_RECEIVED_MEMBERS");eq("plan-counts",[plan.provider_count_before,plan.provider_count_after,plan.extra_provider_count,plan.source_object_files_before,plan.source_object_files_added,plan.source_object_files_after],[139,141,2,278,4,282]);
 eq("actual-descriptor",plan.groups[0].descriptor_origin,A.descriptor);eq("actual-carrier",plan.groups[0].carrier,A.carrier);c("actual-final-admission",U.pin(I.received.admission_final_alias,plan.root_custody_admission));
 eq("root-admission",[A.status,A.admission,A.selected_available_provider_count],["PASS","ACCEPTED_ORIGINAL_GIT_CUSTODY",141]);eq("closed-acquisitions",A.closed_latches,{native_original_requests:1,native_parser_invocations:1,archive_requests:1,receiver_original_requests:1,state:"CLOSED_SPENT1"});
 eq("descriptor-modules",D.module_order,pair);eq("batch-modules",batch.module_order,pair);eq("case-received",C,JSON.parse(I.received.received_case));eq("original-partition",D.original_partition,C.original_partition);eq("original-run",D.original,C.original);
 eq("original139-object-context",C.expected_old_objects,Object.fromEntries(B.providers.map(x=>[x.module,{bytes:x.object.bytes,sha256:x.object.sha256}])));eq("historical-context",D.historical_context_provider_count,139);
 eq("members-receipts",[D.selected_member_count,D.original_stage_receipts,batch.selected_module_count,batch.full_endpoint_count,batch.original_stage_receipts],[17,6,2,4,6]);
 c("custody-ready",N.historical_root_custody_admission_confirmed===true&&S.received_task51_high_family_restoration_binding_pending===false&&S.origin_cache_snapshot_binding_pending===false);
 eq("pending141-cleared",S.pending141_dependencies,[]);eq("scope141",S.portable_provider_ready_count,141);eq("scope-descriptor",S.received_task51_high_family_descriptor,A.descriptor);
 eq("installer-caps",plan.limits,{max_object_bytes:2733016,max_metadata_bytes:1048576,max_total_bytes:16777216});
 for(const r of N.providers.slice(139)){const m=r.module,ss=A.carrier.members[m+"/source"],ob=A.carrier.members[m+"/object"];
 eq(m+"/source",[r.source.bytes,r.source.sha256,r.source.received_commit,r.source.received_path,r.source.received_git_blob],[ss.bytes,ss.sha256,ss.commit,ss.path,ss.git_blob]);eq(m+"/object",r.object,ob);eq(m+"/imports",r.imports,A.providers[m].imports);eq(m+"/descriptor",r.descriptor_origin,A.descriptor);eq(m+"/kind",[r.accepted_key,r.acceptance_kind,r.restoration,r.accepted_proof_replay_allowed],[null,"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT","received_task51_high_family",false]);}
 const old=Object.fromEntries(P.old_modules.map(x=>[x.module,x]));for(const r of N.providers)eq("seven-field-projection/"+r.module,old[r.module],Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]])));
 const all=[...N.providers,...S.targets],by=Object.fromEntries(all.map(x=>[x.module,x])),pos=Object.fromEntries(P.project_order.map((m,i)=>[m,i]));
 eq("graph-counts",[P.old_module_count,P.new_module_count,P.new_endpoint_count,P.new_native_stages,P.project_order.length,Object.values(P.project_edges).reduce((n,a)=>n+a.length,0)],[141,6,15,18,147,287]);eq("graph-members",Object.keys(P.project_edges).sort(),Object.keys(by).sort());
 for(const r of all){const deps=r.imports.filter(d=>by[d]);eq("graph-edges/"+r.module,P.project_edges[r.module],deps);c("graph-order/"+r.module,deps.every(d=>pos[d]<pos[r.module]));}
 return Q;
}
module.exports={checkData};
