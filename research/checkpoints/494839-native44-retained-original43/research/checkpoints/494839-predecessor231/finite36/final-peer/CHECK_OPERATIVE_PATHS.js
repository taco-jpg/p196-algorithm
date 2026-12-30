function extraBoundaryChecks(B,H,T){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=B.docs.final_inputs.value,p=B.handoff.owned_prefix,ex={};
 const fields={"controller.py":"controller","tests.py":"tests","RESTORATION.json":"restoration","OFFICIAL_AUTHENTICATION_BASIS.json":"official_success_authentication_basis","RECENT_ORIGINALS_API.json":"recent_originals_api","CORE97_ADDITIONAL_ORIGINALS_API.json":"additional_originals_api","FINITE97_CURRENT_ORIGINALS_API.json":"finite97_current_originals_api","FORWARD_PROVENANCE_BINDING.json":"forward_official_provenance_binding","FORWARD_PROVENANCE_REVIEW.json":"forward_official_provenance_review"};
 ex[p+"/gate/INPUTS.json"]=B.docs.final_inputs.pin;for(const[f,k]of Object.entries(fields))ex[p+"/gate/"+f]=c[k];
 for(const k of["late_metadata_bindings","recent_metadata_bindings","additional_metadata_bindings","finite97_current_metadata_bindings"])for(const[f,pin]of Object.entries(c[k]))ex[p+"/gate/"+f]=pin;
 for(const s of c.source_packet.current_sources)ex[p+"/"+s.stored_source]=s.source;ex[B.handoff.workflow]=B.docs.final_workflow.pin;
 ck("derived91",Object.keys(ex).length===91);ck("no-duplicates",new Set(B.inventory.rows.map(r=>r.path)).size===91);
 for(const r of B.inventory.rows)ck("cfg-path:"+r.path,eq(ex[r.path],r.pin));
 const cp=B.plans.stage.ancestor_boundaries.find(a=>a.path==="research/checkpoints").before.tree.find(e=>e.path===p.split("/").at(-1));
 ck("base-owned-linked",cp?.sha===B.evidence.base_owned.sha&&cp.type==="tree");ck("fixture-baseline",eq(B.root_review.baseline,B.docs.base_inputs.value.tests));
 const readbacks=[];for(const r of B.readback_specs){const e=T.lookup(B.evidence.trees,r.tree,r.path),d=B.readback_docs[r.doc];ck(r.name+":tree-leaf",e?.sha===d.pin.git_blob&&e.size===d.pin.bytes);ck(r.name+":complete-text",eq(H.pin(d.text),d.pin));readbacks.push({...r,pin:d.pin,status:"ACTUAL_TREE_LEAF_AND_COMPLETE_IMMUTABLE_BLOB_READBACK"});}
 return{checks,readbacks};
}
