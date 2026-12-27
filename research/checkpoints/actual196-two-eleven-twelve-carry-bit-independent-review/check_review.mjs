export function check(I,T,H) {
 const checks=[], add=(id,ok)=>checks.push({id,pass:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(t,p)=>{const q=H(t);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
 const declarations=t=>[...t.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)].map((m,i,a)=>{
  const end=a[i+1]?.index??t.length,body=t.slice(m.index,end);
  return {name:m[1],body,header:body.slice(0,body.indexOf(":="))};
 });
 add("current-source-three-pins",pin(T.source,I.source));
 add("original-audit-three-pins",pin(T.audit,I.audit));
 add("baseline-three-pins",pin(T.before,I.baseline));
 add("prior-review-three-pins",pin(T.priorReview,I.priorReview));
 add("one-unique-old-frame",T.before.split(I.frame.before).length===2);
 add("one-unique-new-frame",T.source.split(I.frame.after).length===2);
 add("exact-forward-replacement",T.before.replace(I.frame.before,I.frame.after)===T.source);
 add("exact-reverse-replacement",T.source.replace(I.frame.after,I.frame.before)===T.before);
 add("delta-366-bytes",H(T.source).bytes-H(T.before).bytes===366);
 const oldD=declarations(T.before),newD=declarations(T.source);
 add("all-33-declarations",oldD.length===33&&newD.length===33);
 add("all-33-statement-headers-literal",eq(oldD.map(d=>d.header),newD.map(d=>d.header)));
 const changed=newD.filter((d,i)=>d.body!==oldD[i].body);
 add("only-private-actual-two-eleven-twelve-changed",changed.length===1&&changed[0].name==="actual_two_eleven_twelve_impossible");
 add("32-other-declarations-literal",newD.filter((d,i)=>d.body===oldD[i].body).length===32);
 add("imports-literal",eq(T.source.match(/^import .+$/gm),T.before.match(/^import .+$/gm)));
 add("no-proof-holes-or-axiom-introduction",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|sorryAx)\b/m.test(T.source));
 add("native-decide-absent",! /\bnative_decide\b/.test(T.source));
 const api=JSON.parse(T.api),previous=JSON.parse(T.priorReview);
 add("actual-source-origin",api.source_origin_commit===I.source.commit);
 add("original-audit-origin",api.audit_origin_commit===I.audit.commit&&api.audit_origin_path===I.audit.path);
 add("all-four-map-keys",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>eq(Object.keys(api[k]).sort(),I.endpoints.slice().sort())));
 add("prior-review-pass",previous.checks_failed===0&&previous.blockers.length===0);
 const sourceDecl=declarations(T.source);
 for(const e of I.endpoints){
  const name=e.split(".").pop(),d=sourceDecl.find(x=>x.name===name);
  const start=d.body.indexOf(name)+name.length,raw=d.body.slice(start,d.body.indexOf(":="));
  const examples=[...T.audit.matchAll(/^example([\s\S]*?):=\s*([A-Za-z0-9_.]+)([\s\S]*?)(?=^example|^#print|^end)/gm)];
  const match=examples.find(x=>x[2]===e);
  add(name+":raw-source-api",raw===api.raw_public_types[e]);
  add(name+":trimmed-source-api",raw.trim()===api.full_public_types[e]);
  add(name+":raw-imported-api",!!match&&match[1]===api.raw_expanded_types[e]);
  add(name+":trimmed-imported-api",!!match&&match[1].trim()===api.full_expanded_types[e]);
  add(name+":complete-source-imported-equality",!!match&&raw===match[1]);
  add(name+":all-four-maps-prior-literal",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>api[k][e]===previous[k][e]));
  const args=match?match[3].trim().split(/\s+/):[];
  add(name+":caller-nine",args.length===9&&eq(args,api.argument_order[e])&&api.explicit_argument_counts[e]===9);
  add(name+":source-axiom-command",T.source.includes("#print axioms "+name)&&T.source.includes("namespace "+I.module));
  add(name+":audit-axiom-command",T.audit.includes("#print axioms "+e));
 }
 add("zero-carry-remainder-bound-explicit",I.frame.after.includes("Nat.mod_lt (columnSum p L 1 + 1) (by decide : 0 < 10)"));
 add("zero-carry-case-split",I.frame.after.includes("by_cases hz : carry (columnSum p L) (L-1) = 0"));
 add("high-carry-one-before-arithmetic",I.frame.after.includes("rw [hhigh1] at he1 hh1"));
 add("no-nested-quotient-substitution",!I.frame.after.includes("rw [hh1] at he1"));
 add("source-actual-sole-retired-parent",eq(I.sourceActual.parents.map(x=>x.sha),[I.parent]));
 add("author-status-uncompiled",JSON.parse(T.repair).native_acceptance===false);
 return {schema:"p196-independent-carry-bit-repair-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,source_only:true,native_acceptance:false};
}
