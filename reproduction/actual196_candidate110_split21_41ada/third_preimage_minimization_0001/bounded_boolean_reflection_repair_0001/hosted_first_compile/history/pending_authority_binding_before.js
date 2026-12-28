function bindThirdBoundedBooleanReflectionAuthorities(pending,expectedFields,peer,root,peerPublication,rootPublication,H){
 const c=JSON.parse(JSON.stringify(pending)),p=peer.data,r=root.data;
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const need=(condition,message)=>{if(!condition)throw Error(message);};
 need(peer.raw!==root.raw&&peer.pin.sha256!==root.pin.sha256,"Two distinct genuine current authorities required");
 for(const [role,a]of [["peer",peer],["Root",root]])need(eq(H.pinText(a.raw),a.pin),role+" exact raw identity");
 need(typeof p.schema==="string"&&typeof r.schema==="string"&&typeof p.status==="string"&&typeof r.status==="string","Current authority schema/status absent");
 for(const[k,v]of Object.entries(expectedFields)){
  need(Object.prototype.hasOwnProperty.call(p,k)&&eq(p[k],v),"Peer current typed field "+k);
  need(Object.prototype.hasOwnProperty.call(r,k)&&eq(r[k],v),"Root current typed field "+k);
 }
 need(p.reviewed_commit===c.source_commit&&r.reviewed_commit===c.source_commit,"Exact source-preparation subject");
 need(p.source_only===true&&r.source_only===true&&p.compiled===false&&r.compiled===false,"Source-only uncompiled authorities");
 need(p.full_kernel_acceptance===false&&r.full_kernel_acceptance===false,"No inferred kernel acceptance");
 const sourcePin=x=>({bytes:x.source_bytes,sha256:x.source_sha256,git_blob:x.source_git_blob});
 need(eq(sourcePin(p),c.source)&&eq(sourcePin(r),c.source),"Current authority flat source identities");
 need(eq(p.resources,r.resources)&&p.resources.compile_seconds===600&&p.resources.same_object_kernel_seconds===600&&p.resources.fresh_axiom_audit_seconds===60,"Exact retained resource selectors");
 need(r.independent_source_API?.publication?.commit===peerPublication.commit,"Root must bind the exact independent peer publication");
 const bound=r.independent_source_API.records?.["independent_source_API_review.json"];
 need(bound&&bound.bytes===peer.pin.bytes&&bound.sha256===peer.pin.sha256&&bound.git_blob===peer.pin.git_blob,"Root must bind actual peer body");
 c.status="CURRENT_BOUNDED_BOOLEAN_REFLECTION_SOURCE_API_AND_CORE13_BOUND_INERT";
 c.source_API_commit=peerPublication.commit;c.source_API=peer.pin;
 c.Root_source_API_commit=rootPublication.commit;c.Root_source_API_tree=rootPublication.tree;c.Root_source_API=root.pin;
 c.source_API_schema=p.schema;c.source_API_status=p.status;c.Root_source_API_schema=r.schema;c.Root_source_API_status=r.status;
 c.current_source_API_fields=expectedFields;c.expected_source_API_fields=expectedFields;c.source_API_packet_checks=Object.keys(expectedFields).length;
 c.source_API_pending_roles=[];c.source_proof_status="BOUNDED_BOOLEAN_REFLECTION_SOURCE_API_REVIEWED_UNCOMPILED";
 c.source_API_reviewer=p.reviewer;c.Root_source_fields_key=null;
 c.Root_budget={commit:rootPublication.commit,path:rootPublication.prefix+"/Root_source_API_adoption.json",record:root.pin,
  selector:"resources",policy:r.resources,role:"Current genuine Root source/API adoption binds unchanged limits; activation remains separately reserved by Root.",actual_activation:false};
 return c;
}
return bindThirdBoundedBooleanReflectionAuthorities;