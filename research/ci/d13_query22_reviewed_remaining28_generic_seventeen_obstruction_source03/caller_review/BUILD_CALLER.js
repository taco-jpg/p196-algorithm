function buildRemaining28Source03Caller(before,input){
 const clone=x=>JSON.parse(JSON.stringify(x)), same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=clone(before), cfg=input.config, controls=input.controls;
 if(c.status!=="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT")throw Error("Baseline operative status");
 if(c.target_order.length!==28||Object.values(c.targets).reduce((s,t)=>s+t.endpoints.length,0)!==41)throw Error("Baseline selection");
 c.branch=cfg.branch;c.parent_commit=cfg.parent;
 c.restoration_helper=clone(controls.wrapper);c.publication_helper=clone(controls.publication_helper);c.controller_sha256=controls.gate.sha256;
 c.targets=clone(input.targets);c.files=clone(input.staged.files);
 c.selected_hosted_dual_copy=clone(input.dual);c.selected_hosted_adjacent_copy=clone(input.adjacent);
 c.scope="Exactly 28 targets and 41 imported endpoint audits in the unchanged prior order. The first target uses reviewed GenericSeventeenObstruction SOURCE03; the other 27 source/audit/import/endpoint records remain literal. Restore the admitted 426 selected context copy-only. The preceding SOURCE02 attempt is permanently CLOSED1/0/0 with zero credit and adds no accepted copy group. Strict resource limits and all accepted proof records remain unchanged.";
 const additions=[];
 for(const row of input.public_rows){
  if(!row.path||!row.blob||!row.sha256||!Number.isInteger(row.bytes))throw Error("Incomplete public row");
  if(c.public_files[row.path]){const p=c.public_files[row.path];if(p.sha256!==row.sha256||p.bytes!==row.bytes||(p.blob&&p.blob!==row.blob))throw Error("Public collision "+row.path);}
  else{c.public_files[row.path]={blob:row.blob,sha256:row.sha256,bytes:row.bytes};additions.push(row.path);}
 }
 c.query22_reviewed_remaining28_generic_seventeen_obstruction_source03_preparation=clone(input.preparation);
 if(Object.keys(c.files).length!==1060||Object.keys(c.modules).length!==426||c.accepted_after322_groups.length!==39)throw Error("Current map counts");
 if(!same(before.modules,c.modules)||!same(before.accepted_after322_groups,c.accepted_after322_groups)||!same(before.accepted_context,c.accepted_context))throw Error("Accepted records changed");
 if(!same(before.target_order,c.target_order)||before.original_source_commit!==c.original_source_commit)throw Error("Order or original identity changed");
 for(const n of c.target_order.slice(1))if(!same(before.targets[n],c.targets[n]))throw Error("Later target changed "+n);
 for(const [path,row]of Object.entries(before.public_files))if(!same(row,c.public_files[path]))throw Error("Historical public row changed "+path);
 const diff=Object.keys(c.files).filter(k=>!same(before.files[k],c.files[k]));
 if(diff.length!==1||diff[0]!==c.targets[c.target_order[0]].source)throw Error("Source-only file map delta");
 if(c.files[c.targets[c.target_order[0]].source].sha256!==input.targets[c.target_order[0]].source_sha256)throw Error("Flat staged map");
 return{caller:c,added_public_paths:additions,checks:{old_public_rows:Object.keys(before.public_files).length,current_public_rows:Object.keys(c.public_files).length,accepted_modules:426,accepted_files:1032,new_sources:28,staged_files:1060,copy_groups:39,audits:41,source_changes:1,new_copy_groups:0,new_original_requests:0}};
}
