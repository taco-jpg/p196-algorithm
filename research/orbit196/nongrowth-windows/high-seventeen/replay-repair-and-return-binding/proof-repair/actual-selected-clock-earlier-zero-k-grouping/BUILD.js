function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,outer,compact};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const changes={};const output={};
 for(const key of ["source","audit"]){
  const raw=I.r0[key].raw,old=I.oldPal[key],bad=I.malformedPal[key];
  const at=old.indexOf("→");if(at<0)throw Error("missing first implication");
  const prefix=old.slice(0,at+1),parent=old.slice(at+1).trim();
  const corrected=prefix+" (("+parent+") ∧ ("+I.extra+"))";
  if(raw.split(bad).length!==2)throw Error("nonunique original target "+key);
  const result=raw.replace(bad,corrected);
  if(result.replace(corrected,bad)!==raw)throw Error("exact inverse "+key);
  const tree=P.prop(corrected),previous=P.prop(old);
  if(tree.kind!=="arrow"||tree.right.kind!=="and")throw Error("corrected result shape "+key);
  if(P.compact(P.outer(tree.right.left.raw))!==P.compact(P.outer(previous.right.raw)))throw Error("whole parent grouping "+key);
  if(P.compact(P.outer(tree.right.right.raw))!==P.compact(P.outer(I.extra)))throw Error("appendix grouping "+key);
  output[key]=result;changes[key]={old:bad,new:corrected,r0:pin(raw),r1:pin(result),exactForward:true,exactInverse:true};
 }
 const before=P.decl(I.r0.source.raw,"theorem "+I.endpoint),after=P.decl(output.source,"theorem "+I.endpoint);
 if(before.domain!==after.domain||before.body!==after.body||after.names.length!==24)throw Error("domain or proof changed");
 const oldParent=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
 if(after.domain!==oldParent.domain)throw Error("original24 domain changed");
 output.metadata=JSON.stringify({schema:I.schema,status:I.status,module:I.module,endpoint:I.endpoint,arity:24,source:pin(output.source),audit:pin(output.audit),parent:I.parent.source.pin,r0Source:I.r0.source.pin,r0Audit:I.r0.audit.pin,r0AuthorReport:I.r0.authorReport,independentFailure:I.failure,diagnosis:I.diagnosis.pin,sourceBodyUnchanged:true,domainUnchanged:true,mathematicalClausesUnchanged:true,zeroKConditionalUnchanged:true,native:0,qualification:I.qualification},null,2)+"\n";
 output.delta=JSON.stringify({schema:"actual34-parent-grouping-forward-inverse-v1",changes,proofBodyUnchanged:before.body===after.body,domainUnchanged:before.domain===after.domain,originalBuilder:I.r0.builder,originalInput:I.r0.input,originalComplete:I.r0.complete,reviewFailure:I.failure,native:0},null,2)+"\n";
 output.ledger=I.r0.ledger.raw;
 return Object.fromEntries(Object.entries(output).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}