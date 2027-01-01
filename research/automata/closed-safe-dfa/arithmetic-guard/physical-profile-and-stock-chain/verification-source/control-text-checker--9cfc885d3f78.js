function checkGuard27ControlText(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 for(const [name,w]of Object.entries(I)){eq("Whole text identity "+name,H.textPin(w.raw),pin(w.pin));ok("Complete text readback "+name,w.readback===true);}
 for(const name of ["controller","validate"]){
   const V=JSON.parse(I[name+"_inverse"].raw);
   eq(name+" complete before identity",H.textPin(V.before_text),V.before);
   eq(name+" complete after identity",H.textPin(V.after_text),V.after);
   eq(name+" exact current",V.after_text,I[name].raw);
   if(name==="controller")eq("Whole executed parent controller",V.before_text,I.parent_controller.raw);
   else ok("Validation exact executed parent span",I.parent_controller.raw.includes(V.before_text));
   eq(name+" operation count",V.operations.length,name==="controller"?13:39);
   let text=V.before_text;
   for(let n=0;n<V.operations.length;n++){const x=V.operations[n];eq(name+" forward region "+n,text.slice(x.before_start_utf16,x.before_start_utf16+x.old_text.length),x.old_text);text=text.slice(0,x.before_start_utf16)+x.new_text+text.slice(x.before_start_utf16+x.old_text.length);}
   eq(name+" whole forward",text,V.after_text);
   for(let n=V.operations.length-1;n>=0;n--){const x=V.operations[n];eq(name+" reverse region "+n,text.slice(x.before_start_utf16,x.before_start_utf16+x.new_text.length),x.new_text);text=text.slice(0,x.before_start_utf16)+x.old_text+text.slice(x.before_start_utf16+x.new_text.length);}
   eq(name+" whole reverse",text,V.before_text);eq(name+" no execution",V.execution,0);
 }
 const current=I.controller.raw,prior=I.parent_controller.raw,J=JSON.parse(I.interface.raw),M=JSON.parse(I.manifest.raw),A=JSON.parse(I.authority.raw);
 const declarations=s=>{
  const marks=[...s.matchAll(/^(?:def ([A-Za-z_]\w*)\(|class ([A-Za-z_]\w*)[(:]|if __name__==)/gm)].map(m=>({name:m[1]||m[2]||"__main__",start:m.index}));
  return Object.fromEntries(marks.map((m,i)=>[m.name,s.slice(m.start,i+1<marks.length?marks[i+1].start:s.length).trimEnd()+"\n"]));
 };
 const old=declarations(prior),now=declarations(current);
 for(const name of J.immutable_functions){ok("Immutable function exists "+name,typeof old[name]==="string"&&typeof now[name]==="string");eq("Literal immutable function "+name,now[name],old[name]);}
 eq("Immutable function count",J.immutable_functions.length,23);
 eq("SafeRedirect literal",now.SafeRedirect,old.SafeRedirect);
 eq("Whole failure tail literal",now.__main__,old.__main__);
 eq("Only one added top-level helper",Object.keys(now).filter(n=>!(n in old)),["restore_adopted_guard26"]);
 eq("No removed top-level declaration",Object.keys(old).filter(n=>!(n in now)),[]);
 for(const name of ["helper","main","validate","finalizer"]){ok("Whole reviewed component embedded "+name,current.includes(I[name].raw));eq("Whole reviewed component unique "+name,current.split(I[name].raw).length-1,1);}
 const constant=(text,name)=>{const line=text.split("\n").find(x=>x.startsWith(name+"="));return JSON.parse(line.slice(name.length+1));};
 eq("Controller current task",constant(current,"TASK"),"root494839-original-guard27");
 eq("Controller remains disabled",constant(current,"PLAN_STATUS"),"DISABLED_AWAITING_ROOT_FREEZE");
 eq("Controller manifest pin",constant(current,"MANIFEST_PIN"),pin(I.manifest.pin));
 eq("Controller authority pin",constant(current,"AUTHORITY_PIN"),pin(I.authority.pin));
 eq("Official SDK imports unchanged",current.match(/^OFFICIAL_SDK_MODULES=.*$/m)?.[0],prior.match(/^OFFICIAL_SDK_MODULES=.*$/m)?.[0]);
 eq("Source consumed-before-entry routine literal",now.invoke_original_guard,old.invoke_original_guard);
 eq("Imported type gate literal",now.import_type_audit,old.import_type_audit);
 eq("Readiness/install gate literal",now.install_fresh_object,old.install_fresh_object);
 eq("Prior carrier emission gate literal",now.emit_cloud_files,old.emit_cloud_files);
 for(const [field,key]of [["controller","controller"],["authority","authority"],["manifest","manifest"],["selection","selection"],["workflow","workflow"],["template","template"]])eq("Interface primary "+field,J.primary[field],pin(I[key].pin));
 eq("Interface exact executed parent",J.parent.controller,pin(I.parent_controller.pin));
 eq("Interface exact parent manifest",J.parent.manifest,pin(I.parent_manifest.pin));
 eq("Interface full current counts",J.counts,M.counts);
 eq("Disabled authority status",A.status,"DISABLED_AWAITING_ROOT_FREEZE");eq("Disabled authority authorization",A.execution_authorized,false);
 const template=JSON.parse(I.template.raw);eq("Disabled template pending stage",template.stage_commit??null,null);
 const allowedChanges=["validate_inputs","finalize_prior_cloud_inventory","main"];
 eq("Only declared old functions changed",Object.keys(old).filter(n=>n!=="__main__"&&now[n]!==old[n]).sort(),allowedChanges.sort());
 const DV=JSON.parse(I.data_inverse.raw),rawByLabel={manifest:I.manifest.raw,selection:I.selection.raw,authority:I.authority.raw,source_bundle:I.source_bundle.raw,public_types:I.public_types.raw,dependency_graph:I.graph.raw,consumption_context:I.context.raw,guard27_owner_overlay:I.owner.raw,guard27_intake:I.intake.raw};
 eq("Nine complete data inverse entries",DV.entries.length,9);
 for(const entry of DV.entries){
   const currentText=rawByLabel[entry.label];ok("Data inverse known current "+entry.label,typeof currentText==="string");
   eq("Data inverse current identity "+entry.label,H.textPin(currentText),entry.current);
   let text=currentText;
   for(let n=entry.operations.length-1;n>=0;n--){const x=entry.operations[n];eq("Data reverse region "+entry.label+"/"+n,text.slice(x.before_start_utf16,x.before_start_utf16+x.new_text.length),x.new_text);text=text.slice(0,x.before_start_utf16)+x.old_text+text.slice(x.before_start_utf16+x.new_text.length);}
   if(entry.parent)eq("Data inverse parent complete identity "+entry.label,H.textPin(text),entry.parent);else eq("Data whole addition before empty "+entry.label,text,"");
   for(let n=0;n<entry.operations.length;n++){const x=entry.operations[n];eq("Data forward region "+entry.label+"/"+n,text.slice(x.before_start_utf16,x.before_start_utf16+x.old_text.length),x.old_text);text=text.slice(0,x.before_start_utf16)+x.new_text+text.slice(x.before_start_utf16+x.old_text.length);}
   eq("Data whole forward equality "+entry.label,text,currentText);
 }
 return {schema:"P196_GUARD27_WHOLE_CONTROL_TEXT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),execution:{controller:0,source:0,provider:0,type:0,endpoint:0,ref:0}};
}
