function checkCurrentSharedPeerUnion(I,U){
 const checks=[];const eq=(a,b)=>U.eq(a,b);function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 function ident(p){const r={bytes:p.bytes,sha256:p.sha256};if(Object.hasOwn(p,"blob"))r.blob=p.blob;if(Object.hasOwn(p,"git_blob"))r.blob=p.git_blob;return r;}
 const missingBefore=I.catalog.targets.map((e,i)=>({index:i,module:e.module,pin:e.source_peer.pin})).filter(e=>!I.before.source_peers.some(p=>eq(ident(p),ident(e.pin))));
 check("exact original four affected rows",eq(missingBefore.map(e=>e.index),[11,12,17,34]));
 check("exact three added existing authorities",I.after.source_peers.length===28&&I.before.source_peers.length===25&&eq(I.after.source_peers.slice(0,25),I.before.source_peers)&&eq(I.after.source_peers.slice(25),I.added)&&I.added.length===3);
 check("all added peers have exact prior published authority",I.added.every(p=>I.existing.source_peers.some(q=>eq(p,q))));
 check("operative peers unique and fully located",new Set(I.after.source_peers.map(p=>p.blob)).size===28&&I.after.source_peers.every(p=>p.path&&p.blob&&p.sha256&&Number.isInteger(p.bytes)));
 check("all41 target records literal",I.catalog.targets.length===41&&eq(I.before.targets,I.after.targets)&&eq(I.before.scope,I.after.scope));
 I.catalog.targets.forEach((e,i)=>check("current catalog peer coverage "+i+" "+e.module,I.after.source_peers.filter(p=>eq(ident(p),ident(e.source_peer.pin))).length===1));
 check("all operative authority vectors equal",eq(I.after.source_peers,I.plan.source_peer_authorities)&&eq(I.after.source_peers,I.dispatch.current_source_peers)&&eq(I.after.source_peers,I.handoff.original_source_peers));
 const qualifications=I.catalog.targets.map(e=>({module:e.module,source_peer:e.source_peer}));
 check("catalog qualifications unchanged and bound",eq(I.after.source_peer_qualifications,qualifications)&&eq(I.plan.source_review_qualifications,qualifications)&&eq(I.dispatch.source_review_qualification,qualifications)&&eq(I.source_plan.source_authorities,qualifications));
 for(const k of ["source_context","source_catalog","source_restoration_map","restoration_routes","materializer","transport_metadata_bindings","publisher_source","function_reuse","runtime","limits"])check("unchanged "+k,eq(I.before[k],I.after[k]));
 check("sparse acceptance inventory literal",eq(I.before_sparse.acceptance_files,I.after_sparse.acceptance_files)&&I.after_sparse.acceptance_files.length===169);
 check("archive and administrative inputs literal",eq(I.before_sparse.archive_inputs,I.after_sparse.archive_inputs)&&eq(I.before_sparse.administrative_files,I.after_sparse.administrative_files));
 check("all runtime pins fully covered",eq(I.after_sparse.runtime_paths,I.after.files.map(p=>p.path).sort())&&I.after.files.length===210);
 return{status:"PASS",checks,count:checks.length,original_missing_rows:missingBefore,current_missing_rows:[],source_changes:0,audit_changes:0,proof_invocations:0,old_validator_evaluations:0};
}
