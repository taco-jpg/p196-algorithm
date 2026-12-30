function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
for(const x of[I.parent.source,I.parent.audit,I.supplier.source,I.supplier.audit,I.supplier.admission]){const p=pin(x.raw);for(const k of["git_blob","bytes","sha256"])if(p[k]!==x.pin[k])throw Error("input identity");}
const d=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(d.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("unique parent implication");
const header=d.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Preserve the complete parent and SAME canonical witnesses and matchedStop. Under the retained future palindrome, the admitted exact-clock width theorem gives 27<=N with no extra caller hypothesis. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+header+" := "+I.proof+"\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
const n=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");
if(n.names.length!==24)throw Error("arity");
const metadata={schema:"p196-pre-palindrome-width27-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:n.names,domain:n.domain,complete_type:"∀ "+n.domain+", "+n.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),parent:I.parent.source.pin,supplier:I.supplier.source.pin,admission:I.supplier.admission.pin,native:0};
const ledger={schema:"p196-pre-palindrome-width27-actual24-ledger-v1",module:I.module,endpoint:I.endpoint,original24:n.names,sameWitnesses:["j","k","m","w","J","K","N","Q","matchedStop"],parentWholeRetained:true,application:{endpoint:I.supplier.namespace+"."+I.supplier.endpoint,arity:5,arguments:["t","N","m","hm","hPal"],canonicalTime:"t-8",palindromeTime:"t+7",result:"27≤N"},newCallerPremises:[],newTimeOrFirstHitPremise:false,parentAuthority:I.parent.authority,supplierAuthority:I.supplier.authority,adapterNative:0};
const inverse={schema:"p196-pre-palindrome-width27-actual24-inverse-v1",parentSource:I.parent.source.pin,parentAudit:I.parent.audit.pin,source:pin(source),audit:pin(audit),palChange:{sourceOld:I.sourceOldPal,sourceNew:I.sourceNewPal,auditOld:I.auditOldPal,auditNew:I.auditNewPal},proof:I.proof};
return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",inverse:JSON.stringify(inverse,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
