function buildPreviousNineStrong(input){
 const {H,U}=new Function(input.engine+input.parser+"return{H,U};")(),ns=input.old.metadata.namespace;
 const oldSource=input.old.source,oldAudit=input.old.audit,sourceEnd="\nend "+ns+"\n",auditEnd="\nend P196.Direct196Nongrowth.GrowingPreviousNineOneBackInletImportedAudit\n";
 if(!oldSource.endsWith(sourceEnd)||!oldAudit.endsWith(auditEnd))throw Error("Exact original endings missing");
 const addition="\n"+input.scalar+"\n"+input.header+input.body;
 const source=oldSource.slice(0,-sourceEnd.length)+addition+sourceEnd;
 const name="previous_nine_zero_low_one_back_impossible",sig=U.signature(source,name);
 if(sig.names.length!==14)throw Error("Stronger arity");
 const auditAddition="\n"+sig.header.replace("theorem "+name,"theorem audited_"+name)+" := by\n  exact "+ns+"."+name+" "+sig.names.join(" ")+"\n\n#print axioms "+ns+"."+name+"\n";
 const audit=oldAudit.slice(0,-auditEnd.length)+auditAddition+auditEnd;
 if(source.slice(0,-sourceEnd.length-addition.length)+sourceEnd!==oldSource||audit.slice(0,-auditEnd.length-auditAddition.length)+auditEnd!==oldAudit)throw Error("Full predecessor inverse failed");
 const publics=[...input.old.metadata.publics,{name,arity:14,header:sig.header,names:sig.names,returnType:sig.returnType}];
 return{source,audit,metadata:{...input.old.metadata,schema:"p196-previous-nine-one-back-strong-source-binding-v1",source:H.textPin(source),audit:H.textPin(audit),publics,old_source:H.textPin(oldSource),old_audit:H.textPin(oldAudit),old_reproduction:input.oldReproduction,old_independent:input.oldIndependent,source_append_only:true,audit_append_only:true,original_full14_statement_and_proof_unchanged:true,added_public_arity:14,total_public_arguments:28,premise_changes:0,new_stronger_conclusion:"False",native:0},inverse:{source_append:addition,audit_append:auditAddition,source_end:sourceEnd,audit_end:auditEnd,old_source:H.textPin(oldSource),old_audit:H.textPin(oldAudit)}};
}