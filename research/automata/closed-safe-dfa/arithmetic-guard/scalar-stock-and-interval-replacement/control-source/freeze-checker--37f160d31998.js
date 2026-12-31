function checkGuard19Freeze(input,H){
 const rows=[],eq=(name,actual,expected=true)=>rows.push({name,pass:H.equal(actual,expected),actual,expected});
 const v=JSON.parse(input.inverse),a=JSON.parse(input.frozen.authority),t=JSON.parse(input.template),oldT=JSON.parse(input.old_template);
 eq("exact five fields",v.field_count,5);eq("three components",v.changes.map(c=>c.component),["authority","controller","workflow"]);
 eq("field cardinality",v.changes.reduce((n,c)=>n+c.fields.length,0),5);
 for(const c of v.changes){
   const old=input.old[c.component],fresh=input.frozen[c.component];
   eq(c.component+" before identity",H.textPin(old),c.before);eq(c.component+" after identity",H.textPin(fresh),c.after);
   let f=old;for(const [j,p] of c.fields.entries()){eq(c.component+" old occurrence "+j,f.split(p.old).length-1,1);f=f.replace(p.old,p.new);}
   eq(c.component+" forward whole",f,fresh);
   let r=fresh;for(let j=c.fields.length-1;j>=0;j--){const p=c.fields[j];eq(c.component+" new occurrence "+j,r.split(p.new).length-1,1);r=r.replace(p.new,p.old);}
   eq(c.component+" reverse whole",r,old);
 }
 const beforeA=JSON.parse(input.old.authority);
 eq("authority only two fields",{...a,status:beforeA.status,execution_authorized:beforeA.execution_authorized},beforeA);
 eq("frozen authority status",a.status,"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");eq("frozen authority authorization",a.execution_authorized,true);
 eq("frozen workflow controller",JSON.parse(input.frozen.workflow.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]),H.textPin(input.frozen.controller));
 eq("frozen controller authority",JSON.parse(input.frozen.controller.match(/^AUTHORITY_PIN=(.+)$/m)[1]),H.textPin(input.frozen.authority));
 eq("controller status",input.frozen.controller.includes('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'));
 for(const k of ["authority","controller","workflow"])eq("template "+k,t[k],H.textPin(input.frozen[k]));
 eq("template only three links",{...t,authority:oldT.authority,controller:oldT.controller,workflow:oldT.workflow},oldT);
 eq("template inert",t.status,"DISABLED_TEMPLATE_NOT_AN_ACTIVATION");eq("template no stage",t.stage_commit,null);
 eq("manifest unchanged",a.manifest,v.unchanged.manifest);eq("selection unchanged",a.selection,v.unchanged.selection);eq("counts unchanged",a.counts,v.unchanged.counts);
 eq("whole source order unchanged",v.unchanged.source_order.map(r=>r.source.git_blob),a.source_ids);
 eq("fixed five",a.source_ids.length,5);eq("full source bytes",a.counts.source_bytes,68704);eq("full types",a.counts.new_public_types,74);eq("source audits",a.counts.total_source_ordered_axioms,52);
 return {schema:"P196_GUARD19_BOUNDED_FREEZE_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass).length,checks:rows,source_or_controller_execution:0,original_endpoint_requests:0};
}