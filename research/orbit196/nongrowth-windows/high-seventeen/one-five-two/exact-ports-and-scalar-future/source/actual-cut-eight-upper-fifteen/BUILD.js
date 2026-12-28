function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(p.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("Nonunique Pal occurrence");
const header=p.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Additive SAME-witness cut8 F16zero upper-fifteen attachment. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+header+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
const d=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");
if(d.names.length!==24)throw Error("Original24");
const metadata=JSON.stringify({schema:"p196-cut8-sixteen-zero-upper-fifteen-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),dependencies:{parent:I.parent.source.pin,supplier:I.supplier.source.pin},native:0},null,2)+"\n";
const ledger=JSON.stringify({schema:"p196-cut8-sixteen-zero-upper-fifteen-actual24-ledger-v1",status:I.status,domain:d.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],extra:I.extra,paths:I.paths,supplier_arity:7,supplier_conditional_arguments:["hPal","hF8","hF9","hF10","hF11","hF12","hF13","hRBack","hSZero","hF14","hF15","hF16"],derived_room:"Same matchedStop8 and retained2stop<U give17≤U. Existing canonical current width bound and L=N+4 give3≤t.",derived_f10:"Retained matched31 consequence at the same stop gives F10=18 without a new caller.",new_actual_premises:[],new_future_guards:[],full_parent_retained:true,retained_zero_branch:true,retained_m8_phases:true,rejected198_imported:false,authority:{parent:I.parent.authority,supplier:I.supplier.authority},native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,ledger}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}