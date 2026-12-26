export function verifyMemberBudget(b) {
 const counts=b.groups.map(g=>g.paths.length),p=b.groups.flatMap(g=>g.paths);
 if(JSON.stringify(counts)!=="[29,1,11,81,15,16,32]"||p.length!==185||new Set(p).size!==185)throw Error("SOURCE_MEMBER_COUNTS");
 if(!p.includes("artifact-bindings.json")||p.includes("accepted-targets.json"))throw Error("PARTIAL_COHORT");
 if(b.additional_original_groups.length!==4||!b.additional_original_groups.every(g=>g.selected_member_count===17&&g.evidence_paths.length===20))throw Error("ORIGINAL_EVIDENCE");
 const carrier=p.map(x=>"members/"+x).concat(b.transport_extra_paths);
 if(b.transport_extra_paths.length!==14||carrier.length!==199||new Set(carrier).size!==199||carrier.length>=300)throw Error("CARRIER_COMPARE_BOUND");
 if(JSON.stringify(b.chunks.map(c=>c.bytes))!=="[2097152,2097152,2097152,979029]"||b.chunks.reduce((n,c)=>n+c.bytes,0)!==7270485)throw Error("CHUNK_LAYOUT");
 if(b.actual_original_member_count!==null||b.original_artifact_acquisitions.total!==0)throw Error("PREMATURE_CUSTODY");
 return {status:"SOURCE_BOUND_PASS_ARTIFACT_UNREAD",members:185,manifest_pins:184,carrier_paths:199,compare_limit:300,network_calls:0,native_calls:0};
}
