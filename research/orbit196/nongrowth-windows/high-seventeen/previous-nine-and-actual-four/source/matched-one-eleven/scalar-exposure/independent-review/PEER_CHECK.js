function review(I) {
 const {H,U}=new Function(I.utilities+";return {H,U};")();
 const checks=[], findings=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Object.assign(new Error(name),{checks});};
 const eq=(name,a,b)=>check(name,a===b,{actual:a,expected:b});
 const bare=(s,n)=>U.decl(s,n).trimEnd()+"\n";
 const names=["v","b","bn","n","h","o","hv","hb","hbn","hBackLow","_hBackHigh","hGrow","hColumn","hOutput"];
 const types=["Nat","Nat","Nat","Nat","Nat","Nat","v≤18","b≤1","bn≤1","10*b≤v+bn","v+bn≤10*b+9","11+10*n=v+1+b","o+10*n=v+h","o≤9"];
 const fqn="P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar.one_eleven_scalar";
 const result="h=0 ∧ v=9 ∧ n=0 ∧ b=1 ∧ bn=1";
 for(const [k,f] of Object.entries(I.files)){
  const p=H.textPin(f.raw);
  for(const key of ["bytes","sha256","git_blob"])eq("exact "+k+" "+key,p[key],f.pin[key]);
 }
 const s=I.files.source.raw,a=I.files.audit.raw,d=I.files.donor.raw,F=I.files.foundation.raw;
 const delta=JSON.parse(I.files.delta.raw),manifest=JSON.parse(I.files.authorManifest.raw);
 const sd=bare(s,"one_eleven_scalar"),dd=bare(d,"one_eleven_scalar");
 eq("sole declaration source",JSON.stringify([...s.matchAll(/^(?:(private) )?(theorem|def|axiom|opaque|instance)\b.*$/gm)].map(x=>x[0])),JSON.stringify(["theorem one_eleven_scalar (v b bn n h o : Nat)"]));
 eq("private donor exact deletion",sd,dd.replace(/^private /,""));
 eq("declaration exact inverse","private "+sd,dd);
 eq("saved old declaration",delta.oldDeclaration,dd);
 eq("saved new declaration",delta.newDeclaration,sd);
 eq("delta donor immutable",delta.donorMutation,false);
 for(const key of ["bytes","sha256","git_blob"]){
  eq("delta donor "+key,H.textPin(d)[key],delta.donor[key]);
  eq("delta source "+key,H.textPin(s)[key],delta.source[key]);
  eq("delta audit "+key,H.textPin(a)[key],delta.audit[key]);
 }
 const S=U.signature(s,"one_eleven_scalar"),D=U.signature(d,"one_eleven_scalar");
 eq("full14 ordered names",JSON.stringify(S.names),JSON.stringify(names));
 eq("public14 arity",S.names.length,14);
 eq("complete donor type unchanged",S.source_type,D.source_type);
 eq("complete donor proof unchanged",sd.slice(sd.indexOf(":=")),dd.slice(dd.indexOf(":=")));
 eq("complete result",S.returnType,result);
 const bind=sig=>sig.groups.flatMap(g=>{const z=g.slice(1,-1),j=z.indexOf(":");return z.slice(0,j).trim().split(/\s+/).map(name=>({name,type:z.slice(j+1).trim()}));});
 const bs=bind(S);
 for(let i=0;i<14;i++){eq("binder "+(i+1)+" name",bs[i].name,names[i]);eq("binder "+(i+1)+" type",bs[i].type,types[i]);}
 check("h remains unrestricted Nat",bs.find(x=>x.name==="h").type==="Nat"&&!S.groups.some(g=>/\bh≤1\b/.test(g)));
 eq("audit example count",[...a.matchAll(/^example\b/gm)].length,1);
 const A=U.signature(a.replace(/^example\b/m,"theorem audit_application"),"audit_application");
 eq("audit complete type",A.source_type,S.source_type);
 eq("audit full14 order",JSON.stringify(A.names),JSON.stringify(names));
 const applied=a.match(/^  exact (.+)$/m)?.[1];
 eq("audit fully applied call",applied,fqn+" "+names.join(" "));
 const ab=bind(A);
 for(let i=0;i<14;i++)eq("audit operand "+(i+1)+" type",ab[i].type,bs[i].type);
 eq("source import cone",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1])),JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 eq("audit import cone",JSON.stringify([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1])),JSON.stringify(["P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar"]));
 eq("Foundation sole Std import",JSON.stringify([...F.matchAll(/^import (.+)$/gm)].map(m=>m[1])),JSON.stringify(["Std"]));
 eq("source namespace",s.match(/^namespace (.+)$/m)?.[1],"P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar");
 eq("source end",s.trimEnd().split("\n").at(-1),"end P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar");
 eq("source axiom query",JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1])),JSON.stringify(["one_eleven_scalar"]));
 eq("audit qualified axiom query",JSON.stringify([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1])),JSON.stringify([fqn]));
 eq("source options",JSON.stringify([...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1])),JSON.stringify(["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 eq("audit autoImplicit",a.includes("set_option autoImplicit false"),true);
 for(const [label,raw] of [["source",s],["audit",a]])check(label+" no holes/unsafe axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw));
 const proof=sd.slice(sd.indexOf(":= by")+5);
 const allowed=new Set(["have","hn","n","by","omega","hvLower","v","hvUpper","exact","h","b","bn"]);
 const proofIdentifiers=[...new Set(proof.match(/[A-Za-z_][A-Za-z0-9_']*/g)||[])];
 check("proof has only Nat/local tactics",proofIdentifiers.every(x=>allowed.has(x)),proofIdentifiers);
 check("source-only label retained",s.includes("SOURCE_ONLY_UNCOMPILED"));
 eq("manifest selected source",manifest.source.git_blob,I.files.source.pin.git_blob);
 eq("manifest selected audit",manifest.audit.git_blob,I.files.audit.pin.git_blob);
 eq("donor reused source binding",I.reused_authorities.donor.source,I.files.donor.pin.git_blob);
 findings.push(
  "The entire scalar declaration is byte-identical to the donor after deleting only the leading private marker; the inverse restores the donor declaration exactly.",
  "All fourteen ordered binders retain their literal types: six Nat variables and eight hypotheses, including unrestricted h and the retained back upper bound.",
  "The result retains all five correlated conclusions h=0, v=9, n=0, b=1, bn=1.",
  "The complete proof body is reused literally; no old scalar implication, enumeration, classifier, author comparison or donor proof was executed.",
  "The imported audit reproduces the complete type and applies all fourteen arguments in the exact order; both source and imported audit include the expected axiom query.",
  "The new module imports only the exact Foundation module, whose direct import is Std; it does not depend on the donor physical module or actual consumer.",
  "The donor's opened decimal namespaces are unnecessary in the exposed Nat-only declaration; its proof uses local bindings and omega.",
  "The donor full9 peer receipt is reused only for that exact source; its native or compiler status is not transferred to this new public module.",
  "This is an independent source/API transport comparison, not Lean compilation, axiom execution or native acceptance.",
  "Direct386 retains ownership of the original U15 consumer; this review adds no consumer or new mathematical claim."
 );
 return {schema:"p196-one-eleven-scalar-independent-report-v1",status:"PASS",reviewer:387,
  source:H.textPin(s),audit:H.textPin(a),donor:H.textPin(d),checks:checks.length,findings:findings.length,
  check_details:checks,finding_details:findings,public_arity:14,typed_audit_operands:14,
  successful_comparisons:1,failed_comparisons:0,source_edits:0,audit_edits:0,
  scalar_proof_replays:0,old_suite_replays:0,native_invocations:0,qualified_status:"SOURCE_ONLY_UNCOMPILED"};
}
