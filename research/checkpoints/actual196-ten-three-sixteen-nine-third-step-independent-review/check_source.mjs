export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:Boolean(ok)}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=JSON.parse(T.api),F=JSON.parse(T.frames),S=T.source,U=T.audit;
 for(const[k,v]of Object.entries(T))c("complete-input:"+k,eq(H(v),I.pins[k]));
 c("actual-source-identity",I.source_actual.sha===I.source_commit&&I.source_actual.parents.length===1&&I.source_actual.parents[0].sha===F.baseline.commit);
 c("source-audit-api-bindings",A.source_origin_commit===I.source_commit&&A.audit_origin_commit===I.source_commit&&eq(H(S),A.source_pin)&&eq(H(U),A.audit_pin));
 c("previous-source-audit-bindings",eq(H(T.previousSource),F.baseline.source)&&eq(H(T.previousAudit),F.baseline.audit));
 c("two-foundation-imports",eq(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 c("no-proof-holes-or-new-axioms",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/m.test(S));
 function frames(before,after,list,kind){let f=before;for(const x of list){c(kind+":forward-single:"+x.id,f.split(x.before).length===2);f=f.replace(x.before,x.after);}c(kind+":whole-forward",f===after);let b=after;for(const x of [...list].reverse()){c(kind+":inverse-single:"+x.id,b.split(x.after).length===2);b=b.replace(x.after,x.before);}c(kind+":whole-inverse",b===before);}
 frames(T.previousSource,S,F.source_frames,"source");frames(T.previousAudit,U,F.audit_frames,"audit");
 function blocks(t){const m=[...t.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)],o={};for(let i=0;i<m.length;i++){let b=t.slice(m[i].index,m[i+1]?.index??t.indexOf("\nend ",m[i].index));const j=b.indexOf("\n/--");if(j>=0)b=b.slice(0,j);o[m[i][1]]=b.trimEnd();}return o;}
 const old=blocks(T.previousSource),cur=blocks(S);c("sixteen-retained-declarations",Object.keys(old).length===16);for(const n of Object.keys(old))c("literal-inherited:"+n,old[n]===cur[n]);
 c("exact-three-new-declarations",eq(Object.keys(cur).filter(k=>!old[k]),I.new_names));
 const ex=[...U.matchAll(/^example([\s\S]*?):=\s*by\s+exact\s+([A-Za-z0-9_.]+)([\s\S]*?)(?=^example|^#print|^end)/gm)];
 c("four-whole-imported-callers",ex.length===4&&S.match(/^theorem /gm)?.length===4);
 for(const e of I.endpoints){const n=e.split(".").pop(),i=S.indexOf("theorem "+n)+8+n.length,r=S.slice(i,S.indexOf(":=",i)),q=ex.find(x=>x[2]===e);
 c(n+":full-source-type",r===A.raw_public_types[e]&&r.trim()===A.full_public_types[e]);
 c(n+":full-imported-type",q&&q[1]===r&&q[1]===A.raw_expanded_types[e]&&q[1].trim()===A.full_expanded_types[e]);
 c(n+":complete-caller",q&&eq(q[3].trim().split(/\s+/),A.argument_order[e])&&A.argument_order[e].length===A.explicit_argument_counts[e]);
 c(n+":both-axiom-audits",S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));
 c(n+":same-actual-clock-width",r.includes("Canonical (orbit 196 k) d W")&&r.includes("(hW : 5 ≤ W)"));}
 const P=cur[I.new_names[0]],L=cur[I.new_names[1]],F3=cur[I.new_names[2]];
 c("new-profile-retains-binary-j",P.includes("(hj : j ≤ 1)")&&P.includes("[1,5,9,5+2*j]")&&P.includes("[0,0,0,0,1-j]"));
 c("growth-case-retains-both-second-options",P.includes("p 1 = 8 ∨ p 1 = 17")&&P.includes("rcases hp1Cases with hp1 | hp1"));
 c("growth-eight-branch-fourth-contradiction",P.includes("carry p (L-2) = 1 ∧ p 2 = 9")&&P.includes("carry p (L-3) = 1")&&P.includes("p 3%10 < 10"));
 c("growth-seventeen-branch-third-bound",P.includes("(17+carry p (L-2))%10 ≤ 8"));
 c("lift-exact-predecessor-width",L.includes("actual_predecessor k W d hkpos hcanon hW")&&L.includes("simpa only [nextWidth,if_pos hng] using hnext")&&L.includes("p,hcanP,ha,hng,hnext,hjoin,hpre,hlow,hhigh"));
 c("composition-uses-same-q-and-j",F3.includes("(k-2) W j q hcanQ hW hj")&&F3.includes("p,q,r,j,hj")&&F3.includes("hjoinR,hpreR,hlowR,hhighR"));
 c("composition-exact-clock-normalization",F3.includes("Canonical (orbit 196 (k-3)) r W")&&F3.includes("simpa only [Nat.sub_sub,Nat.reduceAdd] using hcanRRaw"));
 return {schema:"p196-ten-three-sixteen-nine-third-step-genuine-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,native_acceptance:false};
}
