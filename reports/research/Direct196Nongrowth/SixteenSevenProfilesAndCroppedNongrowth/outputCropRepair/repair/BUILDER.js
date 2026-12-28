function buildUcropNamespaceRepair(I){
 const {H,U}=new Function(I.utilities+";return{H,U};")();
 const old=I.original.source.raw,audit=I.original.audit.raw;
 const pin=s=>H.textPin(s),same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 for(const[k,v]of Object.entries(I.original))if(!same(pin(v.raw),v.pin))throw Error("Input identity "+k);
 if(old.split(I.edit.old).length!==2)throw Error("Original edit multiplicity");
 const at=old.indexOf(I.edit.old),source=old.slice(0,at)+I.edit.replacement+old.slice(at+I.edit.old.length);
 if(source.split(I.edit.replacement).length!==2)throw Error("New edit multiplicity");
 const inverse=source.replace(I.edit.replacement,I.edit.old);
 if(inverse!==old)throw Error("Whole inverse mismatch");
 const name="corrected_residual_output_transport",publicTail=s=>s.slice(s.indexOf("theorem "+name));
 if(publicTail(source)!==publicTail(old))throw Error("Public full7 declaration changed");
 const f=I.original.foundation.raw,sig=U.signature(f,"admissible_next");
 if(sig.names.join(",")!=="q,L,ha"||sig.returnType.replace(/\s/g,"")!=="Admissible(nextWidthqL)(nextColumnsqL)")throw Error("Provider type mismatch");
 if(!f.slice(0,sig.start).includes("namespace NormalizationBridge"))throw Error("Provider namespace absent");
 const ledger={schema:"p196-ucrop-namespace-repair-delta-v1",original:pin(old),selected:pin(source),unchanged_audit:pin(audit),edits:[{utf16_offset:at,old:I.edit.old,replacement:I.edit.replacement}],forward_exact:true,inverse_exact:true,public_full7_literal:true,public_body_literal:true,private_header_literal:true,all_other_source_bytes_literal:true,core_literal:true,audit_literal:true,provider:{namespace:"NormalizationBridge",name:"admissible_next",arity:3,arguments:["(Crop p r)","M","hCrop"],result:"Admissible (nextWidth (Crop p r) M) (nextColumns (Crop p r) M)"},qualification:"Namespace qualification only; no native failure or mathematical counterexample. Original236 author comparison not rerun.",native:0};
 return{source,audit,ledger,checks:10,original_source_unchanged:true};
}
