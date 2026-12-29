function reviewBinderSuccessor(F,H){
 const out=[];const eq=(name,a,b)=>out.push({name,pass:JSON.stringify(a)===JSON.stringify(b)});const yes=(name,x)=>out.push({name,pass:!!x});
 const B=JSON.parse(F.correction),D=JSON.parse(F.delta),A=JSON.parse(F.author),before=F.before,after=F.after;
 eq("final source whole pin",H.fingerprint(after),B.after);eq("initial refactor whole pin",H.fingerprint(before),B.before);
 eq("final source fixed identity",H.fingerprint(after).git_blob_sha1,"a1e97249ff152636b73c38f67d574e0e5677bf2e");
 eq("private-name byte increment",H.fingerprint(after).bytes-H.fingerprint(before).bytes,2);
 eq("private-name correction count",B.replacements.length,2);
 let x=before;
 for(let i=0;i<B.replacements.length;i++){const r=B.replacements[i];eq("private-name forward "+i+" unique",x.split(r.before).length,2);x=x.replace(r.before,r.after);}
 eq("private-name full forward",x,after);
 for(let i=B.replacements.length-1;i>=0;i--){const r=B.replacements[i];eq("private-name inverse "+i+" unique",x.split(r.after).length,2);x=x.replace(r.after,r.before);}
 eq("private-name full inverse",x,before);
 eq("composed source inverse to original231",x.replace(D.inserted_private_helpers,"").replace(D.complete_affected_current,D.complete_affected_original),F.original);
 function spans(t){const ms=[...t.matchAll(/^(private\s+)?(theorem|def|lemma|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[3],t.slice(m.index,ms[i+1]?.index??t.length)]));}
 const bs=spans(before),as=spans(after);eq("all declaration names and order",Object.keys(as),Object.keys(bs));eq("total declarations including helpers",Object.keys(as).length,33);
 const helperNames=Object.keys(bs).filter(n=>n.startsWith("small_four_repair_"));eq("retained new helper count",helperNames.length,15);
 for(const n of helperNames){const b=bs[n],a=as[n];eq("helper proof body unchanged "+n,a.slice(a.indexOf(":= by")),b.slice(b.indexOf(":= by")));if(!["small_four_repair_nonhead","small_four_repair_not_upper"].includes(n))eq("unaffected helper complete "+n,a,b);}
 for(const n of ["same_small_pair_low010_finite_high_exit","same_small_four_low011_finite_support","same_small_low110_four_finite_high_exit"])eq("full public declaration unchanged in binder successor "+n,as[n],bs[n]);
 eq("source ordered queries unchanged",after.match(/^#(?:check|print axioms).*$/gm),before.match(/^#(?:check|print axioms).*$/gm));
 eq("full audit fixed pin",H.fingerprint(F.audit).git_blob_sha1,"65c19c0485990942bab6c94a4d57dda036647a63");
 eq("final handoff source",A.source,B.after);eq("final handoff audit",A.audit,H.fingerprint(F.audit));
 eq("public arities retained",A.expected_full_arities,[18,18,17]);eq("source outputs retained",A.source_outputs,6);eq("audit outputs retained",A.audit_outputs,6);
 eq("source native still absent",A.native,null);eq("no measured lint failure",B.measured_lint_failure,false);
 yes("nonhead exact name correction",as.small_four_repair_nonhead.includes("(_bit : carry P (W-i)≤1)"));
 yes("not_upper exact name correction",as.small_four_repair_not_upper.includes("(_choices : small=2 ∨ small=3)"));
 return {schema:"p196-independent-231repair01-private-binder-successor-checks-v1",checks:out,count:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass)};
}
