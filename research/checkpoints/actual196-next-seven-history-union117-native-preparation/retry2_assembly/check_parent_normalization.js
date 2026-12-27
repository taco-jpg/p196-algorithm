function checkParentNormalization(I,H){
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),R=I.record,fields=["status","source_commit","activation_base","root_control_review","independent_control_review"],pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 ck("actual parent authority",R.actual_parent.commit===I.delta.approved_integration_parent);
 ck("whole actual parent scope",eq(H(I.parent_scope),pin(R.actual_parent)));
 ck("whole prepared scope",eq(H(I.baseline_scope),pin(R.prepared_scope)));
 ck("whole current scope",eq(H(I.current_scope),pin(R.current_scope)));
 ck("exact five allowed fields",eq(R.allowed_fields,fields));
 const a=JSON.parse(I.parent_scope),b=JSON.parse(I.baseline_scope),keys=[...new Set([...Object.keys(a),...Object.keys(b)])];
 ck("only five actual differences",eq(keys.filter(k=>!eq(a[k],b[k])),fields));
 ck("five single-field frames",R.patches.length===5&&eq(R.patches.map(p=>p.path),fields.map(k=>[k])));
 let forward=JSON.parse(I.parent_scope);for(const p of R.patches)applyJsonPatch(forward,p);ck("whole normalization forward",JSON.stringify(forward,null,2)+"\n"===I.baseline_scope);
 let inverse=JSON.parse(I.baseline_scope);for(const p of [...R.patches].reverse())applyJsonPatch(inverse,p,true);ck("whole normalization inverse",JSON.stringify(inverse,null,2)+"\n"===I.parent_scope);
 ck("prepared scope inactive",b.status==="PREPARED_INACTIVE"&&fields.slice(1).every(k=>b[k]===null));
 const d=I.delta.files.find(x=>x.path==="scope.json");ck("declared scope pair bound",d.kind==="json"&&eq(d.before,H(I.baseline_scope))&&eq(d.after,H(I.current_scope)));
 for(const p of d.patches)applyJsonPatch(forward,p);ck("whole composed parent to current",JSON.stringify(forward,null,2)+"\n"===I.current_scope);
 for(const p of [...d.patches].reverse())applyJsonPatch(forward,p,true);for(const p of [...R.patches].reverse())applyJsonPatch(forward,p,true);ck("whole composed current to parent",JSON.stringify(forward,null,2)+"\n"===I.parent_scope);
 ck("normalization targets literal",eq(a.targets,b.targets));
 return {schema:"p196-native117-actual-parent-normalization-checks-v1",source_core:R.source_core,passed:checks.length,failed:0,checks,freeze_fields_changed:5,executable_changes:0,qualification:"Complete actual-parent normalization and its composition with the declared W11 scope delta. The executable source core is unchanged."};
}