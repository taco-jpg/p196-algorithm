"use strict";
function checkSibling(T,E,H){
 const checks=[],C=(name,pass,detail)=>checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(s,p)=>eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const s=T["core:sources/TenThirteenTwelveEighteenFifthBound.lean.txt"],a=T["core:sources/ImportedAudit.lean.txt"],api=JSON.parse(T["binding:API_BINDINGS.json"]),b=JSON.parse(T["binding:ACTUAL_SOURCE_BINDING.json"]),u=JSON.parse(T["core:UTILITY_REUSE.json"]);
 for(const r of E.references)C("complete reference "+r.id,pin(T[r.id],r.pin));
 C("actual sole source parent",E.core==="ecc517bf7b4b990d960f6ee1f10dbb03d7db499d"&&E.core_metadata.sha===E.core&&E.core_metadata.tree.sha===E.tree&&eq(E.core_metadata.parents.map(x=>x.sha),["95cc36235b572e5fdd1c34c349b001309132d026"]));
 C("actual source leaf pin",E.source_path.chain[0].sha===E.tree&&E.source_path.leaf.sha===H(s).git_blob&&E.source_path.leaf.size===H(s).bytes);
 C("actual audit leaf pin",E.audit_path.chain[0].sha===E.tree&&E.audit_path.leaf.sha===H(a).git_blob&&E.audit_path.leaf.size===H(a).bytes);
 C("bound core source and audit",b.reviewed_commit===E.core&&b.reviewed_tree===E.tree&&api.source_origin===E.core&&api.audit_origin===E.core&&pin(s,api.source)&&pin(a,api.audit)&&eq(api.source,b.source)&&eq(api.audit,b.audit));
 const names=["admissible_ten_thirteen_twelve_eighteen_fifth_le_seventeen","actual196_ten_thirteen_twelve_eighteen_fifth_le_seventeen","actual196_ten_thirteen_twelve_eighteen_width_ne_eight"],ends=names.map(n=>E.module+"."+n),expectedCalls=[["p","L","ha","hL","h0","h1","h2","h3"],["k","W","d","hcanon","hW","h0","h1","h2","h3"],["k","W","d","hcanon","hW","h0","h1","h2","h3"]],raws=names.map(n=>{const start=s.indexOf("theorem "+n)+("theorem "+n).length;return s.slice(start,s.indexOf(":=",start));});
 const audits=[...a.matchAll(/^example([\s\S]*?):= by\n  exact ([^\n]+)$/gm)];
 C("exact three endpoint identities",eq(api.endpoints,ends)&&api.explicit_imported_types===3&&audits.length===3);
 C("all raw type sizes",eq(raws.map(x=>H(x).bytes),[229,242,227]));
 for(let i=0;i<3;i++){const e=ends[i],raw=raws[i];C("source audit full raw equality "+e,raw===audits[i][1]);for(const k of ["raw_public_types","raw_expanded_types"])C("complete raw map "+k+" "+e,api[k][e]===raw&&b[k][e]===raw);for(const k of ["full_public_types","full_expanded_types"])C("complete trimmed map "+k+" "+e,api[k][e]===raw.trim()&&b[k][e]===raw.trim());C("explicit unchanged callers "+e,eq(api.argument_order[e],expectedCalls[i])&&api.explicit_argument_counts[e]===expectedCalls[i].length&&audits[i][2]===e+" "+expectedCalls[i].join(" "));}
 C("exact2 foundational imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&eq(api.imports,[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))&&a.startsWith("import "+E.module+"\n"));
 const prints=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);C("all three source and audit axiom commands",eq(prints(s),ends)&&eq(prints(a),ends));
 const stripped=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");C("no placeholders custom axioms unsafe or native_decide",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(stripped));
 C("exact12 disclosed reused helpers",u.donors.length===12);
 for(const d of u.donors){const text=T[d.source_commit==="b30f67d84b8745f0c375d73d4712bcfabd19094e"?"donor:b30f":"donor:upper867"].slice(d.start_character,d.end_character);C("literal donor "+d.name,pin(text,d.pin)&&s.split(text).length-1===1);}
 C("physical fifth caller retains length5",raws[0].includes("(hL : 5 ≤ L)")&&raws[0].trim().endsWith("nextColumns p L 4 ≤ 17"));
 C("actual guards remain original width5",raws[1].includes("(hW : 5 ≤ W)")&&raws[2].includes("(hW : 5 ≤ W)")&&raws[1].includes("Canonical (orbit 196 k) d W")&&raws[2].includes("Canonical (orbit 196 k) d W"));
 C("same incoming carry row0to4 retained",s.includes("ng_cell p L 4 0 1 (nextColumns p L 4)")&&s.includes("ng_zero_one_twelve")&&s.includes("ng_one_zero_eighteen"));
 C("actual transport derives same L=W first",s.includes("have hLW : L = W := by\n    simpa only [nextWidth,if_pos hng] using hnext\n  subst L")&&s.includes("((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)")&&s.includes("rw [hjoin 4 (by omega)] at hbound"));
 C("actual8 excluded only through canonical reflection",raws[2].trim().endsWith("W ≠ 8")&&s.includes("using ha.2.2.2.1 3 (by omega)")&&s.includes("rw [← hs,h3] at hbound")&&s.includes("(by decide : ¬ (18 ≤ 17)) hbound"));
 C("explicit native pending qualification",api.native_acceptance===false&&b.native_acceptance===false&&api.status==="SOURCE_ONLY_UNCOMPILED"&&s.includes("SOURCE_ONLY_UNCOMPILED"));
 C("no prior diagnostic or proof replay",Object.values(E.operations).every(x=>x===0));
 return {passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkSibling};
