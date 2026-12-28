function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
for(const x of[I.parent.source,I.parent.audit,I.upstream.source,I.upstream.audit,I.downstream.source,I.downstream.audit,I.downstream.peer,I.downstream.report,I.futureDonor.source,I.frame.source,I.allGuards.source,I.foundation,I.double]){
 const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])if(q[k]!==x.pin[k])throw Error("complete input identity "+x.pin.git_blob);
}
const d=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(d.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("unique retained implication");
const header=d.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Preserve the complete original24 parent and SAME witnesses and matchedStop. The retained matched M18 phase and four-row F18 corridor feed the exact new upstream and downstream suppliers. Exclude F18three using the SAME current S18 guard, without a new caller, guard, width or phase assumption. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+I.helpers+header+" := "+I.proof+"\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
const n=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");
if(n.names.length!==24)throw Error("original24 domain");
const metadata={schema:"p196-seven-no-three-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:n.names,domain:n.domain,complete_type:"∀ "+n.domain+", "+n.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),dependencies:{parent:I.parent.source.pin,upstream:I.upstream.source.pin,upstreamAudit:I.upstream.audit.pin,downstream:I.downstream.source.pin,downstreamAudit:I.downstream.audit.pin,frame:I.frame.source.pin,allGuards:I.allGuards.source.pin},native:0};
const ledger={schema:"p196-seven-no-three-actual24-ledger-v1",module:I.module,endpoint:I.endpoint,original24:n.names,sameWitnesses:["j","k","m","w","J","K","N","Q","matchedStop"],extra:I.extra,paths:I.paths,applications:I.applications,remainingRows:I.rows,totalNewArguments:86,room:"Accepted27<=N already retained",newCallerPremises:[],newGuardPremises:[],wholeParent:true,bothM18Phases:true,unassignedM19AndNextReflectedBits:"unchanged",authorities:{parent:I.parent.authority,upstream:I.upstream.authority,downstream:I.downstream.authority,frame:I.frame.authority,allGuards:I.allGuards.authority},native:0};
const inverse={schema:"p196-seven-no-three-actual24-inverse-v1",parentSource:I.parent.source.pin,parentAudit:I.parent.audit.pin,source:pin(source),audit:pin(audit),palChange:{sourceOld:I.sourceOldPal,sourceNew:I.sourceNewPal,auditOld:I.auditOldPal,auditNew:I.auditNewPal},proof:I.proof,literalHelpers:I.helpers,literalCanonicalFrame:I.canonicalFrame,futureDonor:I.futureDonor.source.pin,literalFutureSetup:I.futureSetup,literalNo18Ports:I.no18Ports,literalQPorts:I.qPorts,literalGuards:I.guardsBlock};
return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",inverse:JSON.stringify(inverse,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
