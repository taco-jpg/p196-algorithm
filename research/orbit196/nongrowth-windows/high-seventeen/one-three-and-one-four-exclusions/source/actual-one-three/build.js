function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(p.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("nonunique palindrome node");
const header=p.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=["import "+I.parent.module,"import "+I.matched.module,"import "+I.canonical.module,"import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","",
"/-! SOURCE_ONLY_UNCOMPILED. Whole actual24 parent retained. SAME high17 frame has internal15≤N. On F11one/F12three, existing older29 and canonical7 exclusions leave F13thirteen/fourteen. Whole actual24 history remains. -/",I.settings,"namespace "+I.module,"",I.literal_helpers,"",header+" := "+I.proof,"","#print axioms "+I.endpoint,"end "+I.module,""].join("\n");
const fq=I.module+"."+I.endpoint,oldfq=I.parent.module+"."+I.parent.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(fq).replace(I.auditOldPal,I.auditNewPal);
const d=P.decl(source,"theorem "+I.endpoint),ad=P.decl(audit,"example");
if(d.names.length!==24)throw Error("arity24");
const metadata=JSON.stringify({schema:"p196-actual-high17-one-three-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arguments:d.names,arity:24,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:ad.result}],source:pin(source),audit:pin(audit),parent:I.parent.source.pin,matched:I.matched.source.pin,canonical:I.canonical.source.pin,native:0},null,2)+"\n";
const ledger=JSON.stringify({schema:"p196-same-caller-ledger-v1",status:I.status,original_domain:d.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],extra:I.extra,parent_inverse:{source_old:pin(I.sourceOldPal),source_new:pin(I.sourceNewPal),audit_old:pin(I.auditOldPal),audit_new:pin(I.auditNewPal)},scope:I.scope,all_suppliers_source_only:true,native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,ledger}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}