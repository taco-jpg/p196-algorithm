function checkNative62AtomicAppend(x,H){
 const checks=[],ck=(id,b)=>checks.push({id,ok:!!b}),eq=(id,a,b)=>ck(id,H.equal(a,b)),clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),same=(id,a,b)=>eq(id,p(a),p(b));
 const D=x.inverse.object,C=x.chain.object,M=x.manifest.object,O=x.observation.object,oldC=x.prior.chain.object,oldM=x.prior.manifest.object,oldO=x.prior.observation.object;
 const pairs={ancestry:[x.prior.chain,x.chain],manifest:[x.prior.manifest,x.manifest],observation:[x.prior.observation,x.observation]};
 eq("inverse.three_documents",D.operations.map(r=>r.label),["ancestry","manifest","observation"]);
 for(const r of D.operations){
  const [before,after]=pairs[r.label];same("inverse.parent."+r.label,r.before,before.pin);same("inverse.successor."+r.label,r.after,after.pin);
  const f=clone(before.object),rev=clone(after.object);
  for(const [i,v]of r.fields.entries()){ck("inverse.before_presence."+r.label+"."+i,Object.hasOwn(before.object,v.key)===Object.hasOwn(v,"before"));if(Object.hasOwn(v,"before"))eq("inverse.before_value."+r.label+"."+i,f[v.key],v.before);eq("inverse.after_value."+r.label+"."+i,after.object[v.key],v.after);f[v.key]=clone(v.after);}
  for(const v of [...r.fields].reverse())if(Object.hasOwn(v,"before"))rev[v.key]=clone(v.before);else delete rev[v.key];
  eq("inverse.whole_forward."+r.label,j(f),after.raw);eq("inverse.whole_reverse."+r.label,j(rev),before.raw);
 }
 same("inverse.prior",D.prior_root_data_inverse,x.prior.data.pin);same("inverse.peer",D.independent_control_peer,x.closedPeer);same("inverse.controller",D.controller_unchanged,x.prior.controller.pin);same("inverse.selection",D.source_selection_unchanged,x.selection);eq("inverse.no_compilation",D.compiler_invocations,0);
 eq("chain.old624_literal",C.records.slice(6),oldC.records);eq("chain.counts",[C.records.length,C.prefix_record_count,C.suffix_record_count,C.full_record_count],[630,630,119,749]);ck("chain.bounds",C.prefix_record_count<=640&&C.suffix_record_count<=128&&C.full_record_count<=768);
 same("chain.prior",C.prior_native62_root_stage_ancestry,x.prior.chain.pin);eq("chain.preserved_count",C.preserved_native62_root_stage_prefix_count,624);eq("chain.head",C.checkpoint_parent,C.records[0].commit);
 const allowed=["checkpoint_parent","records","prefix_record_count","full_record_count"];
 for(const k of Object.keys(oldC))if(!allowed.includes(k))eq("chain.inherited_field."+k,C[k],oldC[k]);
 eq("chain.capture",C.native62_atomic_stage_capture,{head:C.checkpoint_parent,new_metadata_requests:6,metadata_retries:0,history_collection_requests:0,history_collection_retries:0,all_prior_records_preserved:true,live_equivalence_claimed:false});
 for(let i=0;i<6;i++){const r=C.records[i],m=x.metadata[i];same("metadata.pin."+i,m.pin,r.metadata_pin);eq("metadata.commit."+i,m.object.sha,r.commit);eq("metadata.tree."+i,m.object.tree.sha,r.tree);eq("metadata.parents."+i,m.object.parents.map(p=>p.sha),r.parents);eq("metadata.url."+i,m.object.url,r.authenticated_url);eq("metadata.repo."+i,r.authenticated_url,"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+r.commit);ck("metadata.next_link."+i,r.parents.includes(C.records[i+1].commit));}
 eq("manifest.only_head",{...M,inspected_head:oldM.inspected_head},oldM);eq("manifest.head",M.inspected_head,C.checkpoint_parent);
 const changed=["manifest_sha256","evidence_ancestry_pin","capture_retrieval_qualification","preparation"];
 for(const k of Object.keys(oldO))if(!changed.includes(k))eq("observation.inherited."+k,O[k],oldO[k]);
 eq("observation.manifest_sha",O.manifest_sha256,x.manifest.pin.sha256);same("observation.chain",O.evidence_ancestry_pin,x.chain.pin);same("observation.controller",O.controller,x.prior.controller.pin);
 eq("observation.preparation_other_fields",{...O.preparation,manifest:oldO.preparation.manifest},oldO.preparation);same("observation.preparation_manifest",O.preparation.manifest,x.manifest.pin);
 return {schema:"P196_NATIVE62_ATOMIC_APPEND_INDEPENDENT_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(x=>!x.ok),source_control_invocations:0,ref_mutations:0};
}
