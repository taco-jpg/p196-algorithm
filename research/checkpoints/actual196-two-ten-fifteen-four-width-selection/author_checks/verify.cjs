"use strict";
function checkWidthSelection(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(s,p)=>eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const s=T["core:sources/TwoTenFifteenFourWidthSelection.lean.txt"],a=T["core:sources/ImportedAudit.lean.txt"],parent=T.parent,api=JSON.parse(T["binding:API_BINDINGS.json"]),b=JSON.parse(T["binding:ACTUAL_SOURCE_BINDING.json"]),deps=JSON.parse(T["core:DEPENDENCIES.json"]).dependencies;
 for(const r of E.references)C("whole reference "+r.id,pin(T[r.id],r.pin));
 C("actual source identity",E.core_metadata.sha===E.core&&E.core_metadata.tree.sha===E.tree&&E.source_path.chain[0].sha===E.tree&&E.source_path.leaf.sha===H(s).git_blob&&E.source_path.leaf.size===H(s).bytes);
 C("actual audit identity",E.audit_path.chain[0].sha===E.tree&&E.audit_path.leaf.sha===H(a).git_blob&&E.audit_path.leaf.size===H(a).bytes);
 C("exact bound source and audit",api.source_origin===E.core&&api.audit_origin===E.core&&b.reviewed_commit===E.core&&b.reviewed_tree===E.tree&&pin(s,api.source)&&pin(a,api.audit)&&eq(api.source,b.source)&&eq(api.audit,b.audit));
 const names=["actual196_two_ten_fifteen_four_width_selection","actual196_two_ten_fifteen_four_width_ne_nine"],eps=names.map(n=>E.module+"."+n),raws=names.map(n=>{const i=s.indexOf("theorem "+n)+("theorem "+n).length;return s.slice(i,s.indexOf(":=",i));}),audits=[...a.matchAll(/^example([\s\S]*?):= by\n  exact ([^\n]+)$/gm)],args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 C("exact two endpoint identities",eq(api.endpoints,eps)&&api.explicit_imported_types===2&&audits.length===2);
 C("raw2098 and225 bytes",eq(raws.map(x=>H(x).bytes),[2098,225]));
 for(let i=0;i<2;i++){const e=eps[i];C("whole raw audit equality "+e,audits[i][1]===raws[i]);for(const k of ["raw_public_types","raw_expanded_types"])C("full raw map "+k+" "+e,api[k][e]===raws[i]&&b[k][e]===raws[i]);for(const k of ["full_public_types","full_expanded_types"])C("full trimmed map "+k+" "+e,api[k][e]===raws[i].trim()&&b[k][e]===raws[i].trim());C("all nine original callers "+e,eq(api.argument_order[e],args)&&api.explicit_argument_counts[e]===9&&audits[i][2]===e+" "+args.join(" "));}
 const pn="actual196_two_ten_fifteen_four_fourth_selection",pi=parent.indexOf("theorem "+pn)+("theorem "+pn).length,pr=parent.slice(pi,parent.indexOf(":=",pi));
 C("whole1956-byte parent type exact prefix",H(pr).bytes===1956&&raws[0].startsWith(pr));
 const tuple=t=>{const i=t.indexOf("  exact ⟨hk10,hW8,p,q,L,a,b,c,t");return t.slice(i+9,t.indexOf("⟩",i)).split(",").map(x=>x.trim());},pt=tuple(parent),nt=tuple(s);
 C("all original tuple fields same order and names",pt.length>30&&eq(nt.slice(0,pt.length),pt)&&eq(nt.slice(pt.length),["hA","hB","hLne8","hWne9","hW8case"]));
 C("new exact five appended restrictions",raws[0].slice(pr.length)==="∧\n        (a = 0 → 9 ≤ L) ∧\n        (b = 0 → 11 ≤ L ∧ 19 ≤ k) ∧\n        L ≠ 8 ∧ W ≠ 9 ∧ (W = 8 → a = 1 ∧ b = 1) ");
 const imports=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);C("exact four direct imports",imports.length===4&&eq(imports,api.imports)&&a.startsWith("import "+E.module+"\n"));
 for(const d of deps.filter(x=>x.id!=="c1")){const ar=JSON.parse(T["dependency:"+d.id]);C("complete consumed dependency "+d.id,ar.raw_public_types[d.endpoint]===d.raw&&eq(ar.argument_order[d.endpoint],args));}
 C("a0 width projection uses SAME actual q",s.includes("TenFourTwelveEighteenReturnFrontier.actual196_ten_four_twelve_eighteen_four_predecessors\n      ((k-1)-1) L q hcanQ")&&s.includes("have hb1 : b = 1 := hselectb ha0"));
 C("b0 actual clock17 gives original19",s.includes("have hkQ : 17 ≤ (k-1)-1 := hfront.2.1")&&s.includes("exact ⟨hfront.1,by omega⟩")&&s.includes("have hB : b = 0 → 11 ≤ L ∧ 19 ≤ k"));
 C("L8 remaining branch uses same actual q",s.includes("TenThirteenTwelveEighteenFifthBound.actual196_ten_thirteen_twelve_eighteen_width_ne_eight\n      ((k-1)-1) L q hcanQ")&&s.includes("hq.1 hq.2.1 hq.2.2.1 hq.2.2.2) hL8"));
 C("caller width guards unchanged",raws.every(x=>x.includes("(hW : 5 ≤ W)")&&x.includes("Canonical (orbit 196 k) d W"))&&s.split("(Nat.le_trans (by decide : 5 ≤ 7) hL7)").length-1===3);
 const prints=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);C("two source and imported axiom commands",eq(prints(s),eps)&&eq(prints(a),eps));
 C("no placeholder custom axiom or evaluator bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 C("no premature acceptance",api.native_acceptance===false&&b.native_acceptance===false&&api.status==="SOURCE_ONLY_UNCOMPILED"&&deps.every(d=>d.verification.includes("pending")));
 C("no old proof or diagnostic rerun",Object.values(E.operations).every(x=>x===0));
 return {passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkWidthSelection};
