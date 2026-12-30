function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),checks=[];
function ok(name,v,detail){if(!v)throw Error("FAILED "+name);checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const h=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-"+n+"-"+k,h[k]===x.pin[k]);}
vp("Foundation",I.foundation);for(const[k,x]of Object.entries(O))vp(k,x);
const namespaceScopes=[],declared={},lines=I.foundation.raw.split("\n");
for(const line of lines){
let m;if((m=/^namespace\s+([A-Za-z0-9_.]+)/.exec(line)))namespaceScopes.push({kind:"namespace",name:m[1]});
else if((m=/^section(?:\s+([A-Za-z0-9_.]+))?\s*$/.exec(line)))namespaceScopes.push({kind:"section",name:m[1]||""});
else if(/^end(?:\s+[A-Za-z0-9_.]+)?\s*$/.test(line))namespaceScopes.pop();
else if((m=/^(?:(?:noncomputable|protected)\s+)*(?:def|theorem|lemma|abbrev)\s+([A-Za-z0-9_']+)/.exec(line))){const ns=namespaceScopes.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");(declared[m[1]]??=[]).push(ns);}
}
for(const[n,ns]of Object.entries({carry:"DecimalDigits",carry_bounded:"DecimalDigits",column_equation:"DecimalDigits",output_bounded:"DecimalDigits",backCarry:"DecimalZeroGap",backOutput:"DecimalZeroGap",back_column_equation:"DecimalZeroGap",Admissible:"FoldedDecimal"}))ok("accepted-namespace-"+n,(declared[n]||[]).includes(ns),{expected:ns,found:declared[n]});
ok("replacement-opens-all-three",I.oldLine==="open FoldedDecimal\n"&&I.newLine==="open DecimalDigits FoldedDecimal DecimalZeroGap\n");
const records=[];let argumentsTotal=0;
for(const m of I.modules){
for(const k of["source","audit","metadata"])vp("old-"+m.key+"-"+k,m[k]);
const s=O[m.key+"_source"],a=O[m.key+"_audit"],meta=JSON.parse(O[m.key+"_metadata"].raw);
ok("source-one-line-exact-"+m.key,s.raw===m.source.raw.replace(I.oldLine,I.newLine));
ok("audit-one-line-exact-"+m.key,a.raw===m.audit.raw.replace(I.oldLine,I.newLine));
ok("source-inverse-"+m.key,s.raw.replace(I.newLine,I.oldLine)===m.source.raw);
ok("audit-inverse-"+m.key,a.raw.replace(I.newLine,I.oldLine)===m.audit.raw);
ok("source-single-replacement-"+m.key,m.source.raw.split(I.oldLine).length===2&&s.raw.split(I.newLine).length===2);
ok("audit-single-replacement-"+m.key,m.audit.raw.split(I.oldLine).length===2&&a.raw.split(I.newLine).length===2);
ok("metadata-original-preserved-"+m.key,meta.namespace_repair.old_source.git_blob===m.source.pin.git_blob&&meta.namespace_repair.old_audit.git_blob===m.audit.pin.git_blob);
ok("metadata-selected-pins-"+m.key,meta.source.git_blob===s.pin.git_blob&&meta.audit.git_blob===a.pin.git_blob);
for(const e of m.endpoints){const d=P.decl(s.raw,"theorem "+e.name),old=P.decl(m.source.raw,"theorem "+e.name),fq=m.module+"."+e.name;
ok("public-arity-"+e.name,d.names.length===e.arity);
ok("public-header-literal-"+e.name,d.header===old.header);
ok("public-proof-literal-"+e.name,d.body===old.body);
ok("full-audit-application-"+e.name,a.raw.includes("exact "+fq+" "+d.names.join(" ")+"\n"));
ok("both-axiom-queries-"+e.name,s.raw.includes("#print axioms "+e.name)&&a.raw.includes("#print axioms "+fq));
argumentsTotal+=e.arity;records.push({module:m.module,name:e.name,arity:e.arity,oldSource:m.source.pin,source:s.pin,audit:a.pin});
}
ok("no-source-holes-"+m.key,!/\b(sorry|admit|axiom)\b/.test(s.raw));
ok("no-audit-holes-"+m.key,!/\b(sorry|admit|axiom)\b/.test(a.raw));
}
ok("five-modules-six-endpoints125-args",I.modules.length===5&&records.length===6&&argumentsTotal===125);
const delta=JSON.parse(O.delta.raw);ok("complete-five-module-delta",delta.deltas.length===5&&delta.deltas.every(x=>x.operation.find===I.oldLine&&x.operation.replace===I.newLine));
ok("source-only-no-math-replay",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.old_suite_replay===0&&I.math_change===false);
const findings=["Five source/audit pairs have exactly one changed open command apiece.","Accepted Foundation places carry and column arithmetic in DecimalDigits and reflected arithmetic in DecimalZeroGap.","All six complete public headers and proof bodies are byte-identical to their frozen originals.","All125 audit arguments and all source/audit axiom queries are retained.","All private bodies are literal by the complete source inverse; no arithmetic proof is replayed.","Original sources, audits, metadata and complete reproduction identities remain in the recovery input.","Upper21 selects repaired Small17 by the same unchanged import/module name; all selected artifact identities are listed in the repair delta.","D4 full29/11 has the same visibility repair; its author245 scope remains a separate historical result.","Actual24 sources already open the relevant namespaces and are not edited by this repair.","No Lean/native execution or admission is inferred; pending independent reviews may bind this exact delta."];
return{schema:"p196-five-module-namespace-repair-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,endpoints:records,audit_arguments:argumentsTotal,delta:O.delta.pin,sourceChanges:"one open line per module",proofChanges:0,native:0,old_suite_replay:0};
}