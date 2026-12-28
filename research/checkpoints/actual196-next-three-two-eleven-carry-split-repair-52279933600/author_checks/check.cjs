"use strict";
function check(I,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),D=JSON.parse(I.current["SOURCE_DELTA.json"]),A=JSON.parse(I.current["API_BINDINGS.json"]);
 C("actual-core",I.source_actual.sha===I.source_core&&I.source_actual.tree.sha===I.bindings.source_tree);
 C("exact3-14-scope",A.modules.length===3&&A.modules.reduce((n,m)=>n+m.endpoints.length,0)===14);
 C("current-repair-no-acceptance",I.bindings.native_acceptance===false&&I.failure.accepted===0&&I.failure.parser_checks_failed===0);
 C("measured-failed-first-only",I.failure.partition.failed.length===1&&I.failure.partition.unattempted.length===2&&I.failure.partition.failed[0]===A.modules[0].module);
 C("patch-header-preserved",D.before.slice(0,D.before.indexOf(":= by"))===D.after.slice(0,D.after.indexOf(":= by")));
 C("exact-case-split-proof",D.after===D.before.replace("  constructor <;> omega\n","  have haCases : a = 0 ∨ a = 1 := by omega\n  rcases haCases with rfl | rfl\n  all_goals constructor <;> omega\n"));
 for(const[n,s]of Object.entries(I.current)){const r=I.whole_read.find(x=>x.path===I.prefix+"/"+n);C("whole-current-file:"+n,r&&pin(H(s),r));}
 for(let i=0;i<A.modules.length;i++){const m=A.modules[i],o=I.originals[i],b=I.bindings.modules[i],s=I.current[m.source_after.path.slice(I.prefix.length+1)],a=I.current[m.audit_local_path.slice(I.prefix.length+1)];
 C(m.module+":original-source-whole",pin(H(o.source.content),m.source_before)&&H(o.source.content).git_blob===o.source.sha);C(m.module+":original-audit-whole",pin(H(o.audit.content),m.audit_origin)&&H(o.audit.content).git_blob===o.audit.sha);
 C(m.module+":sole-old-body",o.source.content.split(D.before).length===2);C(m.module+":sole-new-body",s.split(D.after).length===2);
 C(m.module+":complete-forward",o.source.content.replace(D.before,D.after)===s);C(m.module+":complete-inverse",s.replace(D.after,D.before)===o.source.content);
 C(m.module+":audit-byte-literal",a===o.audit.content);C(m.module+":actual-source-pin",pin(H(s),b.source)&&b.source.commit===I.source_core&&b.source.path===m.source_after.path);
 C(m.module+":actual-audit-origin",eq(b.audit,m.audit_origin)&&pin(H(a),b.current_audit_copy));
 C(m.module+":import-list",eq(s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),m.imports));
 const pubs=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...a.matchAll(/^example\b/gm)];
 C(m.module+":exact-public-names",eq(pubs.map(p=>m.module+"."+p[1]),m.endpoints));C(m.module+":exact-audit-count",examples.length===m.endpoints.length&&b.explicit_imported_types===m.endpoints.length);
 const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}};
 for(let j=0;j<pubs.length;j++){const e=m.endpoints[j],p=pubs[j],q=examples[j],rp=s.slice(p.index+p[0].length,s.indexOf(":=",p.index)),ra=a.slice(q.index+q[0].length,a.indexOf(":=",q.index));maps.raw_public_types[e]=rp;maps.raw_expanded_types[e]=ra;maps.full_public_types[e]=rp.trim();maps.full_expanded_types[e]=ra.trim();C(e+":full-type-match",rp.trim()===ra.trim());C(e+":exact-callers",b.explicit_argument_counts[e]===b.argument_order[e].length&&eq(b.argument_order[e],m.public_api.argument_order[e]));}
 for(const key of Object.keys(maps)){C(m.module+":"+key+"-original-api",eq(maps[key],m.public_api[key]));C(m.module+":"+key+"-current-binding",eq(maps[key],b[key]));}
 C(m.module+":no-new-proof-escape",!/\b(?:sorry|admit|axiom)\b/.test(D.after));
 }
 const failed=checks.filter(c=>!c.pass);return{schema:"p196-three-source-carry-repair-author-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Focused exact proof-frame and complete source/API preservation checks. No prior scalar census, original parser, Lean stage, accepted object or archived original was replayed."};
}
module.exports={check};
