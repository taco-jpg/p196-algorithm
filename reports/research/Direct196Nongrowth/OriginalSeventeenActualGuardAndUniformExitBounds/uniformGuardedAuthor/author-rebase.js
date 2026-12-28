function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact};")(),checks=[],bindings=[];
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings};throw e;}checks.push({name,pass:true});}
 function exact(name,a){const b=H.utf8(a.raw),p={git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};for(const k of Object.keys(p))check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact(k,v);
 exact("previous guarded source",A.previousSource);exact("previous guarded audit",A.previousAudit);
 exact("selected parent source",I.parentSource);exact("selected parent audit",I.parentAudit);exact("parent repair complete",I.parentComplete);
 exact("previous455 report",A.previousReport);exact("parent50 report",A.parentReport);
 const D=A.rebase,E=JSON.parse(O.edits.raw);
 check("exact parent rebase forward",A.previousSource.raw.split(D.before).length===2&&A.previousSource.raw.replace(D.before,D.after)===O.source.raw);
 check("exact parent rebase inverse",O.source.raw.split(D.after).length===2&&O.source.raw.replace(D.after,D.before)===A.previousSource.raw);
 check("full audit unchanged",O.audit.raw===A.previousAudit.raw);
 check("whole selected parent forward",I.parentSource.raw.slice(0,-E.sourceFinalOld.length)+E.sourceFinalNew===O.source.raw);
 check("whole selected parent inverse",O.source.raw.slice(0,-E.sourceFinalNew.length)+E.sourceFinalOld===I.parentSource.raw);
 check("whole selected parent audit retained",I.parentAudit.raw+E.auditSuffix===O.audit.raw);
 check("no Nat.find import gap remains in selected source",!/\bNat\.find(?:_spec|_min')?\b/.test(O.source.raw));
 for(const e of I.endpoints){const a=P.decl(A.previousSource.raw,"theorem "+e.name),b=P.decl(O.source.raw,"theorem "+e.name);check(e.name+" header literal",a.header===b.header);check(e.name+" body literal",a.body===b.body);check(e.name+" ordered callers",b.names.join(",")===e.arguments.join(","));bindings.push({name:e.name,arity:b.names.length,header:b.header});}
 check("point13 literal",O.source.raw.includes(I.pieces.step)&&A.previousSource.raw.includes(I.pieces.step));
 check("definitions literal",O.source.raw.includes(I.pieces.definitions)&&A.previousSource.raw.includes(I.pieces.definitions));
 const old=JSON.parse(A.previousReport.raw),parent=JSON.parse(A.parentReport.raw);
 check("prior455 exact selected source",old.checks===455&&old.typedBindings===293&&old.certificates.length===32&&old.source.git_blob===A.previousSource.pin.git_blob);
 check("parent50 exact selected source",parent.checks===50&&parent.source.git_blob===I.parentSource.pin.git_blob);
 check("same current source public types and same audit",D.allPublicTypesUnchanged===true&&D.unchangedAudit.git_blob===O.audit.pin.git_blob);
 check("no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 return{schema:"guarded-uniform-parent-rebase-author-v1",status:"PASS_EXACT_PARENT_REBASE_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,bindings,results:checks,reusedAuthor455:A.previousReport.pin,parentRepairAuthor50:A.parentReport.pin,currentRebaseComparisons:1,priorComparisonsReplayed:0,nativeInvocations:0,qualification:I.qualification};
}