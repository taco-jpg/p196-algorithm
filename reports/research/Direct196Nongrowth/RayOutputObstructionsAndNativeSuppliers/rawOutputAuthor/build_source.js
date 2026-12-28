const I=typeof input==="string"?JSON.parse(input):input;
const {H,U}=new Function(I.prelude+"return {H,U};")();
const pre=I.imports.map(x=>"import "+x).join("\n")+"\n\n"+
"/-! SOURCE_ONLY_UNCOMPILED. Raw SAME-row output inlets for the retained zero and one-back obstructions. No future guard, actual196 wrapper, or new ray induction is introduced. -/\n"+
"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+I.module+"\n\n";
const source=pre+I.helpers.join("\n")+"\n"+I.scalars.join("\n")+"\n"+I.publics.map(p=>p.header+" := by\n"+p.body+"\n#print axioms "+I.module+"."+p.name+"\n").join("\n")+"\nend "+I.module+"\n";
const publics=I.publics.map(p=>{const s=U.signature(source,p.name);if(s.names.length!==p.expected_arity)throw Error("arity "+p.name);return{name:p.name,arity:s.names.length,header:s.header,names:s.names,result:s.returnType};});
const audit="import "+I.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+I.module+"ImportedAudit\n\n"+I.publics.map((p,i)=>p.header.replace("theorem "+p.name,"theorem audited_"+p.name)+" := by\n  exact "+I.module+"."+p.name+" "+publics[i].names.join(" ")+"\n\n#print axioms "+I.module+"."+p.name+"\n").join("\n")+"\nend "+I.module+"ImportedAudit\n";
const metadata=U.json({schema:"previous-nine-output-endpoints-v1",status:I.status,module:I.module,source:H.textPin(source),audit:H.textPin(audit),publics,full_arities:publics.map(x=>x.arity),source_queries:2,audit_queries:2,dependencies:I.dependencies,actual_wrapper:false,new_ray_induction:false,native:0});
return{source,audit,metadata};
