function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(p.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("nonunique palindrome node");
const header=p.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const imports=[I.parent.module,I.older.module,I.future.module,I.canonical.module,I.frame.module,I.return.module,I.small.module,"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"];
const source=imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Exact SAME-row fifteen/twelve continuation, preserving the complete actual24 parent. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+I.literal_helpers+"\n\n"+header+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const fq=I.module+"."+I.endpoint,oldfq=I.parent.module+"."+I.parent.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(fq).replace(I.auditOldPal,I.auditNewPal);
const d=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");if(d.names.length!==24)throw Error("arity24");
const metadata=JSON.stringify({schema:"p196-high17-fifteen-twelve-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),dependencies:{parent:I.parent.source.pin,older:I.older.source.pin,future:I.future.source.pin,canonical:I.canonical.source.pin,frame:I.frame.source.pin,return:I.return.source.pin,small:I.small.source.pin},native:0},null,2)+"\n";
const ledger=JSON.stringify({schema:"p196-same-caller-ledger-v1",status:I.status,original_domain:d.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],extra:I.extra,parent_inverse:{source_old:pin(I.sourceOldPal),source_new:pin(I.sourceNewPal),audit_old:pin(I.auditOldPal),audit_new:pin(I.auditNewPal)},supplier_paths:{high:I.high_frame_path,third:I.third_path,nine:I.nine_path,seven:I.seven_path},scope:I.scope,native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,ledger}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}