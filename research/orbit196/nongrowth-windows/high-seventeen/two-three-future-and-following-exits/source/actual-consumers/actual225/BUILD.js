function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,compact};")();
const pin=raw=>{const bytes=H.utf8(raw);return{git_blob:H.gitBlob(bytes),bytes:bytes.length,sha256:H.sha256(bytes)};};
for(const entry of [I.parent.source,I.parent.audit,I.point.source,I.point.audit,I.frame.source,I.all_guards.source,I.foundation,I.double,I.following.source,I.eight.source,I.width_donor.source]){
 const actual=pin(entry.raw); for(const key of ["git_blob","bytes","sha256"]) if(actual[key]!==entry.pin[key]) throw Error("Input pin mismatch "+key);
}
const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(old.names.length!==24)throw Error("Parent24 domain");
if(old.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("Nonunique whole Pal result");
const header=old.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. The SAME one-five-two/eight branch has reflected F18=F19=0 and F19<=9. The original24 domain, complete parent, canonical rows and matchedStop are retained. Width room is derived internally. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+header+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
const current=P.decl(source,"theorem "+I.endpoint),example=P.decl(audit,"example");
if(current.domain!==old.domain)throw Error("Original24 changed");
const oldPal=P.prop(I.sourceOldPal),newPal=P.prop(I.sourceNewPal);
if(newPal.kind!=="arrow"||newPal.right.kind!=="and"||P.compact(newPal.right.left.raw)!==P.compact(oldPal.right.raw))throw Error("Whole old Pal result not retained");
const oldAudit=P.decl(I.parent.audit.raw,"example");
if(P.compact(example.result.replace(I.auditNewPal,I.auditOldPal))!==P.compact(oldAudit.result))throw Error("Audit inverse");
const metadata={schema:"p196-following-zero-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:current.names,domain:current.domain,complete_type:"∀ "+current.domain+", "+current.result,expanded_audit_type:example.result}],source:pin(source),audit:pin(audit),dependencies:{parent:I.parent.source.pin,point:I.point.source.pin,frame:I.frame.source.pin,all_guards:I.all_guards.source.pin},native:0};
const ledger={schema:"p196-following-zero-actual24-ledger-v1",status:I.status,original24_domain:current.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],guards:I.guards,new_result:I.extra,projection_paths:I.paths,application:I.application,parent_whole:true,authority:{parent:I.parent.authority,point:I.point.authority,eight:I.eight.authority,following:I.following.authority,frame:I.frame.authority,all_guards:I.all_guards.authority},native:0};
const inverse={schema:"p196-following-zero-actual24-inverse-v1",parent_source:I.parent.source.pin,parent_audit:I.parent.audit.pin,source:pin(source),audit:pin(audit),source_old_pal:I.sourceOldPal,source_new_pal:I.sourceNewPal,audit_old_pal:I.auditOldPal,audit_new_pal:I.auditNewPal,proof:pin(I.proof),literal_width_block:pin(I.copied_width),new_original24_premises:[],native:0};
return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",inverse:JSON.stringify(inverse,null,2)+"\n"}).map(([key,raw])=>[key,{raw,pin:pin(raw)}]));
}