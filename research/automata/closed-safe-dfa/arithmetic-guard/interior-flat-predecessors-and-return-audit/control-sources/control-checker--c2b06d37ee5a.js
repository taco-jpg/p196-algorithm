function guard15ControlChecks(x,H){
 const checks=[];function eq(label,a,b){checks.push({label,ok:H.equal(a,b)});}function yes(label,v){checks.push({label,ok:v===true});}
 const block=(raw,kind,name)=>{const m=new RegExp("^"+kind+" "+name+"\\b","m").exec(raw);if(!m)throw Error("Missing "+name);const rest=raw.slice(m.index),n=/\n(?=(?:def |class |if __name__))/.exec(rest);return(n?rest.slice(0,n.index):rest).replace(/\s+$/,"")+"\n";};
 const beforeNames=[...x.before.matchAll(/^def (\w+)\(/gm)].map(z=>z[1]),afterNames=[...x.after.matchAll(/^def (\w+)\(/gm)].map(z=>z[1]);
 eq("function counts",[beforeNames.length,afterNames.length],[36,38]);
 for(const name of beforeNames.filter(z=>!["activation_guard","validate_inputs","main"].includes(z)))eq("literal old function:"+name,block(x.before,"def",name),block(x.after,"def",name));
 eq("literal redirect class",block(x.before,"class","SafeRedirect"),block(x.after,"class","SafeRedirect"));
 eq("current restoration component",block(x.after,"def","restore_original_guard14_passes"),x.restore);
 eq("held restoration component",block(x.after,"def","restore_original_guard14_quarantine"),x.held);
 eq("current main component",block(x.after,"def","main"),x.main);
 eq("current validation component",block(x.after,"def","validate_inputs"),x.validate);
 const oldValidate=block(x.before,"def","validate_inputs"),start='    history=json.loads(get_blob(m["historical_dependency_authority"]))',stop='    require(a["prior_imported_type_audit_reexecutions"]';
 const historical=oldValidate.slice(oldValidate.indexOf(start),oldValidate.indexOf(stop));
 yes("historical Guard1-13 validation literal",x.validate.includes(historical));
 function inverse(label,inv){
  eq(label+":before identity",H.textPin(inv.before),inv.before_pin);
  eq(label+":after identity",H.textPin(inv.after),inv.after_pin);
  let raw=inv.before;for(const op of inv.edits){eq(label+":forward region "+op.before_start_utf16,raw.slice(op.before_start_utf16,op.before_start_utf16+op.before.length),op.before);raw=raw.slice(0,op.before_start_utf16)+op.after+raw.slice(op.before_start_utf16+op.before.length);}
  eq(label+":whole forward",raw,inv.after);
  raw=inv.after;for(const op of [...inv.edits].reverse()){eq(label+":reverse region "+op.after_start_utf16,raw.slice(op.after_start_utf16,op.after_start_utf16+op.after.length),op.after);raw=raw.slice(0,op.after_start_utf16)+op.before+raw.slice(op.after_start_utf16+op.after.length);}
  eq(label+":whole reverse",raw,inv.before);
 }
 inverse("controller",x.controllerInverse);inverse("workflow",x.workflowInverse);
 for(const d of x.dataInverses)inverse("data "+d.role,d);
 eq("exact disabled status",x.after.match(/^PLAN_STATUS=(.*)$/m)[1],'"DISABLED_AWAITING_ROOT_FREEZE"');
 eq("manifest binding",JSON.parse(x.after.match(/^MANIFEST_PIN=(.*)$/m)[1]),x.interface.manifest);
 eq("authority binding",JSON.parse(x.after.match(/^AUTHORITY_PIN=(.*)$/m)[1]),x.interface.authority);
 eq("workflow controller binding",JSON.parse(x.workflow.match(/^\s*CONTROLLER_PIN=(.*)$/m)[1]),x.interface.controller);
 eq("controller identity",H.textPin(x.after),x.interface.controller);
 eq("workflow identity",H.textPin(x.workflow),x.interface.workflow);
 eq("activation template status",x.template.status,"DISABLED_TEMPLATE_NOT_ACTIVATED");
 for(const k of ["task","controller","authority","manifest","selection","workflow"])eq("template "+k,x.template[k],x.interface[k]);
 yes("fresh origin",x.main.includes('"origin":"ORIGINAL_GUARD15_SOURCE_BUILD"'));
 yes("same-object origin",x.main.includes('"origin":"ORIGINAL_GUARD14_SAME_OBJECT_AUDITED_GUARD15"'));
 const p=x.main.indexOf('quarantine=restore_original_guard14_quarantine'),t=x.main.indexOf('audit=import_type_audit'),r=x.main.indexOf('ready[quarantine["module"]]'),loop=x.main.indexOf('for index,target in enumerate');
 yes("audit precedes ready and new sources",p>=0&&p<t&&t<r&&r<loop);
 yes("held proof never invoked",!x.held.includes("invoke_original_guard(")&&!x.held.includes("import_type_audit("));
 yes("failed held audit removes imported object",x.main.includes('else:\n        quarantined_path.unlink()'));
 yes("held audit qualifies whole gate",x.main.includes('return 0 if qualification["ready"] and'));
 yes("source origin13-14 absent in new main",!/"origin":"ORIGINAL_GUARD(?:13|14)_SOURCE_BUILD"/.test(x.main));
 yes("same object checked after audit",x.main.includes('check(quarantined_path.read_bytes(),quarantine["object"],"Same original object after corrected audit")'));
 yes("53 qualified object exact total",x.main.includes('len(ready)==len(restored)==53')&&x.main.includes('==42191024'));
 yes("whole failed original qualification preserved",x.held.includes('"original_qualified_receipt":q')&&x.main.includes('"historical_qualification_overwritten":False'));
 const finalBefore=x.before.slice(x.before.indexOf('if __name__=="__main__":')),finalAfter=x.after.slice(x.after.indexOf('if __name__=="__main__":'));
 eq("literal exception and evidence footer",finalBefore,finalAfter);
 eq("five Root freeze assignments",x.interface.root_freeze.exact_assignment_count,5);
 eq("source scope",[x.interface.counts.new_guard_sources,x.interface.counts.source_bytes,x.interface.counts.new_guard_ordered_axioms,x.interface.counts.new_public_types],[4,36742,31,40]);
 eq("held type-only scope",[x.interface.counts.quarantined_original_objects,x.interface.counts.quarantined_public_types,x.interface.counts.quarantined_ordered_audits,x.interface.counts.quarantined_proof_source_recompilations],[1,10,8,0]);
 return {comparisons:checks.length,findings:checks.filter(z=>!z.ok),checks};
}