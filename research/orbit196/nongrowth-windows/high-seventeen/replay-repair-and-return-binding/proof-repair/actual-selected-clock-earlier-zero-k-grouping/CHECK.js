function verify(A){
 const I=A.build_input,O=A.outputs;
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,outer,compact};")();
 const checks=[],insertions={};
 const check=(name,ok)=>{if(!ok)throw Error(name);checks.push(name);};
 const exactPin=(name,v)=>{const b=H.utf8(v.raw);check(name+" bytes",b.length===v.pin.bytes);check(name+" SHA256",H.sha256(b)===v.pin.sha256);check(name+" Git",H.gitBlob(b)===v.pin.git_blob);};
 for(const key of ["source","audit"]){exactPin("original "+key,I.r0[key]);exactPin("corrected "+key,O[key]);}
 for(const key of ["metadata","delta","ledger"])exactPin("corrected "+key,O[key]);
 const delta=JSON.parse(O.delta.raw);
 for(const key of ["source","audit"]){
  const a=I.r0[key].raw,b=O[key].raw,c=delta.changes[key];
  check(key+" original target unique",a.split(c.old).length===2);
  check(key+" corrected target unique",b.split(c.new).length===2);
  check(key+" entire forward delta",a.replace(c.old,c.new)===b);
  check(key+" entire inverse delta",b.replace(c.new,c.old)===a);
  check(key+" all non-grouping bytes literal",a.replace(/[()]/g,"")===b.replace(/[()]/g,""));
  check(key+" exactly two new ASCII bytes",H.utf8(b).length===H.utf8(a).length+2);
  const ops=[];let x=0,y=0;while(x<a.length&&y<b.length){if(a[x]===b[y]){x++;y++;}else{ops.push({originalOffset:x,insert:b[y]});y++;}}
  while(y<b.length){ops.push({originalOffset:x,insert:b[y]});y++;}
  check(key+" original text is exact subsequence",x===a.length);
  check(key+" one opening and closing parenthesis only",ops.length===2&&ops[0].insert==="("&&ops[1].insert===")");
  insertions[key]=ops;
  const parent=P.prop(I.oldPal[key]),bad=P.prop(c.old),fixed=P.prop(c.new);
  check(key+" parent implication",parent.kind==="arrow");
  check(key+" corrected implication",fixed.kind==="arrow");
  check(key+" antecedent identical",P.compact(parent.left.raw)===P.compact(fixed.left.raw));
  check(key+" corrected pair explicit",fixed.right.kind==="and");
  check(key+" full parent occupies first projection",P.compact(P.outer(fixed.right.left.raw))===P.compact(P.outer(parent.right.raw)));
  check(key+" appended34 occupies second projection",P.compact(P.outer(fixed.right.right.raw))===P.compact(P.outer(I.extra)));
  check(key+" original failure reproduced structurally",P.compact(P.outer(bad.right.left.raw))!==P.compact(P.outer(parent.right.raw)));
  check(key+" original second association retained as history",bad.right.kind==="and"&&bad.right.right.kind==="and");
 }
 const before=P.decl(I.r0.source.raw,"theorem "+I.endpoint),after=P.decl(O.source.raw,"theorem "+I.endpoint),parent=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
 check("original24 arity",after.names.length===24);
 check("original24 caller names",JSON.stringify(after.names)===JSON.stringify(before.names)&&JSON.stringify(after.names)===JSON.stringify(parent.names));
 check("all caller types literal",after.domain===before.domain&&after.domain===parent.domain);
 check("complete proof body literal",after.body===before.body);
 check("parent proof term preserved",after.body.includes("have hWholeExisting := hCut hPal"));
 check("parent pair constructor preserved",after.body.includes("refine ⟨hWholeExisting,?_⟩"));
 check("conditional zero K unchanged",I.extra.includes("(backCarry kk (N+1) 23=0 →"));
 check("entire result-side appendix unchanged",O.source.raw.includes(I.extra)&&O.audit.raw.includes(I.extra));
 check("all original source helpers literal",O.source.raw.slice(0,after.start)===I.r0.source.raw.slice(0,before.start));
 check("source axiom query literal",O.source.raw.includes("#print axioms "+I.endpoint));
 check("audit axiom queries literal",(O.audit.raw.match(/#print axioms[^\n]*/g)||[]).join("\n")===(I.r0.audit.raw.match(/#print axioms[^\n]*/g)||[]).join("\n"));
 check("complete argument ledger literal",O.ledger.raw===I.r0.ledger.raw);
 const md=JSON.parse(O.metadata.raw);
 check("original failure bound",md.independentFailure.git_blob===I.failure.git_blob&&md.independentFailure.passCredit===false);
 check("original source lineage bound",md.r0Source.git_blob===I.r0.source.pin.git_blob&&md.r0Audit.git_blob===I.r0.audit.pin.git_blob);
 check("no supplier or native action",md.native===0&&md.sourceBodyUnchanged===true&&md.zeroKConditionalUnchanged===true);
 return{schema:"actual34-parent-grouping-repair-author-report-v1",status:"PASS_EXACT_GROUPING_DELTA_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checked:checks,source:O.source.pin,audit:O.audit.pin,r0Source:I.r0.source.pin,r0Audit:I.r0.audit.pin,independentFailure:I.failure,diagnosis:I.diagnosis.pin,exactInsertions:insertions,wholeOriginal24:true,wholeParentFirst:true,appended34Second:true,proofBodyUnchanged:true,sourceBuilds:1,authorComparisons:1,sourceGroupingCorrections:1,auditGroupingCorrections:1,otherSourceChanges:0,supplierReplay:0,native:0,qualification:I.qualification};
}