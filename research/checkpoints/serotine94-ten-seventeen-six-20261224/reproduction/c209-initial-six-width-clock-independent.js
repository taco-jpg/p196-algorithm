function checkClockSource(c,source,audit,currentOriginal,endpointRecords,u){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);};
 const id=(s,p)=>u.git(s)===p.blob&&u.bytes(s)===p.bytes&&u.sha256(s)===p.sha256;
 check("complete source identity",id(source,c.source));
 check("complete audit identity",id(audit,c.audit));
 check("complete accepted Foundation identity",id(c.original_dependency.complete_text,c.original_dependency));
 check("one literal original import",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 check("audit imports new module",same([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[c.public_interface.module]));
 const ep=endpointRecords(c.public_interface.module,source,audit);
 check("one public endpoint and full5",ep.length===1&&ep[0].explicit_inputs===5);
 check("complete literal public header",ep[0].complete_source_header===c.public_interface.complete_header);
 check("complete ordered application",same(ep[0].ordered_inputs,["t","u","v","canU","canV"]));
 check("literal original source tuple",same(currentOriginal.source,c.original_dependency.current_original_record.source));
 check("literal original object tuple",same(currentOriginal.object,c.original_dependency.current_original_record.object));
 check("literal original import tuple",same(currentOriginal.direct_imports,c.original_dependency.current_original_record.direct_imports));
 for(const p of c.called_public_interfaces)check("accepted public API "+p.qualified,c.original_dependency.complete_text.includes(p.complete_header+" := by"));
 check("source construction from empty baseline",c.construction.source_operation.before===""&&c.construction.source_operation.after===source);
 check("audit construction from empty baseline",c.construction.audit_operation.before===""&&c.construction.audit_operation.after===audit);
 check("strict options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
 const operative=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no proof escape or native evaluation",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(operative)));
 check("no selected control or native action",c.native.status==="NOT_RUN"&&c.actions.refs===0&&c.actions.native_runs===0&&c.actions.original_endpoint_requests===0);
 check("no accepted proof reproof",c.construction.accepted_numeric_supplier_reproof===false&&c.construction.old_physical_witness_reproof===false);
 return {checks,check_count:checks.length,all_checks_pass:true,public_interfaces:ep,findings:[]};
}