function checkFreeze(x,H){
 const checks=[];const add=(name,ok)=>checks.push({name,ok:!!ok});
 const inv=JSON.parse(x.inverse),inter=JSON.parse(x.interface),base=JSON.parse(x.authorityBefore),cur=JSON.parse(x.authorityAfter);
 add("schema exact",inv.schema==="P196_ROOT_NATIVE67_EXACT_FREEZE_INVERSE_V2");
 for(const [name,raw,pin]of[["controller before",x.controllerBefore,inv.controller_before],["controller after",x.controllerAfter,inv.controller_after],["authority before",x.authorityBefore,inv.authority_before],["authority after",x.authorityAfter,inv.authority_after]])add(name+" full UTF8 identity",H.equal(H.textPin(raw),pin));
 add("bound author controller",inv.controller_before.git_blob==="280b05611ddac753469236eab0312527b59d4855");
 add("bound current frozen controller",inv.controller_after.git_blob==="a07d01a79b629f4d34f9bc6ee0aa34ee72e6c44c");
 add("bound complete prior peer",inv.independent_peer==="2531014d15b62a4479ba0b67e67c796af29b078f");
 add("two authority fields only",inv.authority_fields.length===2);
 add("exact declared authority field changes",H.equal(inv.authority_fields,inter.root_freeze.authority_fields));
 let a=JSON.parse(x.authorityBefore);
 for(const [i,op]of inv.authority_fields.entries()){add("authority field "+i+" singleton path",op.path.length===1);add("authority old field "+i,H.equal(a[op.path[0]],op.old));a[op.path[0]]=op.new;}
 add("authority forward complete values",H.equal(a,cur));
 add("authority forward complete bytes",JSON.stringify(a,null,2)+"\n"===x.authorityAfter);
 for(const [i,op]of [...inv.authority_fields].reverse().entries()){add("authority reverse new field "+i,H.equal(a[op.path[0]],op.new));a[op.path[0]]=op.old;}
 add("authority reverse complete bytes",JSON.stringify(a,null,2)+"\n"===x.authorityBefore);
 add("exact authority keys preserved",H.equal(Object.keys(base),Object.keys(cur)));
 add("two controller assignments only",inv.controller_operations.length===2);
 let s=x.controllerBefore;
 for(const [i,op]of inv.controller_operations.entries()){add("forward slice "+i,s.slice(op.offset_utf16,op.offset_utf16+op.old.length)===op.old);add("old assignment unique "+i,s.split(op.old).length===2);add("new assignment namespace "+i,op.new.startsWith(inter.root_freeze.controller_assignments[i].name+"="));s=s.slice(0,op.offset_utf16)+op.new+s.slice(op.offset_utf16+op.old.length);}
 add("controller forward complete bytes",s===x.controllerAfter);
 for(const [i,op]of [...inv.controller_operations].reverse().entries()){add("reverse slice "+i,s.slice(op.offset_utf16,op.offset_utf16+op.new.length)===op.new);s=s.slice(0,op.offset_utf16)+op.old+s.slice(op.offset_utf16+op.new.length);}
 add("controller reverse complete bytes",s===x.controllerBefore);
 const values={};for(const op of inv.controller_operations){const m=op.new.match(/^(\w+)=json.loads\((.*)\)$/);add("parse literal freeze assignment "+op.offset_utf16,!!m);if(m)values[m[1]]=JSON.parse(JSON.parse(m[2]));}
 add("frozen status exact",values.NATIVE67_PLAN_STATUS===inter.root_freeze.controller_assignments[0].new);
 add("frozen authority complete pin",H.equal(values.NATIVE67_AUTHORITY_PIN,inv.authority_after));
 add("authority root authorization explicit",cur.root_authorized_current_execution===true);
 add("authority status exact",cur.status==="ROOT_COORDINATED_FROZEN_CURRENT_MAIN_AUTHORITY");
 const root=JSON.parse(x.rootReview);add("root review whole pin",H.equal(H.textPin(x.rootReview),inv.root_hydration_review));add("root review current interface",root.interface.git_blob===H.textPin(x.interface).git_blob);add("root review current author controller",H.equal(root.controller,inv.controller_before));add("root review findings zero",root.findings===0&&root.checks.every(t=>t.ok));
 add("no invocation in root freeze",inv.source_invocations===0);
 add("inverse all other bytes literal",inv.all_other_bytes_literal===true&&inv.reverse_exact===true);
 return{schema:"P196_NATIVE67_ROOT_FREEZE_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(q=>!q.ok),checks,method:"Static text/JSON/hash and exact forward/reverse application only; no controller, guard, workflow, source, compiler or provider invocation."};
}
