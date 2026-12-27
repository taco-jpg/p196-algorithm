function build(I){
 const H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
 if(old.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("nonunique retained node");
 const header=old.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
 const source=["import "+I.parent.module,"import "+I.actual7.module,"import "+I.ports.module,"",
 "/-! SOURCE_ONLY_UNCOMPILED. The whole original24 current parent and SAME rows/matchedStop remain. At existing cut8/F8=10 under the future palindrome, exact forward actual7 and matched31 results exclude F9=8 and reduce the F9=7 arm to F10=0 or18. No new actual premise or finite-corridor witness is introduced. -/",
 I.settings,"namespace "+I.module,"",I.literal_helpers,header+" := "+I.proof,"","#print axioms "+I.endpoint,"end "+I.module,""].join("\n");
 const oldFq=I.parent.module+"."+I.parent.endpoint,newFq=I.module+"."+I.endpoint;
 const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldFq).join(newFq).replace(I.auditOldPal,I.auditNewPal);
 const d=P.decl(source,"theorem "+I.endpoint),ad=P.decl(audit,"example");
 const metadata={schema:"p196-actual-small-ninth-exclusion-endpoints-v1",status:I.status,module:I.module,source:pin(source),audit:pin(audit),endpoints:[{name:I.endpoint,fully_qualified_name:newFq,arity:d.names.length,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:ad.result}],parent:I.parent.source.pin,dependencies:{actual7:I.actual7.source.pin,ports31:I.ports.source.pin},native:0};
 const ledger={schema:"p196-actual-small-ninth-exclusion-ledger-v1",same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],domain:d.domain,guards:["r6","D5=14","third C prefix","M1=11","W group3","F5=6","future Pal(t+7)","matchedStop=8","F8=10"],new_result:I.extra,eight_projection:I.eight_projection,caller_maps:{actual7:["t","U","f","derived3<=t","hf","derived9<=U","first8 from old first6 and SAME nine interval"],ports31:"Exact saved entry fragment; SAME current canonical M/K/J/C/B/F maps, K9=5 and matched M9 supplied by parent."},new_witness:false,finite_corridor_used:false,full_parent_inverse:{source_old:pin(I.sourceOldPal),source_current:pin(I.sourceNewPal),audit_old:pin(I.auditOldPal),audit_current:pin(I.auditNewPal)},qualifications:I.qualifications};
 const note="The complete previous actual24 theorem remains the first result. The new SAME-cut implication joins the existing full31 following ports with the canonical full7 guard result: F9=8 would force both F10=9 and F10!=9; F9=7 has the preserved large18 branch or the small<=3 branch, now forced0. No generic arithmetic or canonical transport theorem is reproved. Source-only.\n";
 const raws={source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",note};
 return Object.fromEntries(Object.entries(raws).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
return build;