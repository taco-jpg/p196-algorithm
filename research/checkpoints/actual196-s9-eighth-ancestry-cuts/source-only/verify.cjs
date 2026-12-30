module.exports=function(x,H){
 const checks=[],failures=[],add=(name,ok)=>{const r={name,ok:!!ok};checks.push(r);if(!ok)failures.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,code=w=>w.reduce((n,a)=>19*n+a,1);
 const clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const{source,audit,api,seven_forest,eight_scope,closure}=x;
 add("whole actual source",pin(H(source),api.source));add("whole full imported audit",pin(H(audit),api.audit));
 add("whole C supplier",pin(H(x.supplier.body),x.supplier.pin)&&x.supplier.pin.git_blob==="8be5c26ff05be46785bc39a9dc7c78b422e75599");
 add("original prefix inverse",pin(H(x.original_inverse_source.body),x.original_inverse_source.pin)&&x.original_inverse_source.pin.git_blob==="c9ba79545ec486297946c418014190f1e6f3a1f0");
 add("original checked-row semantics",pin(H(x.original_certificate_source.body),x.original_certificate_source.pin)&&x.original_certificate_source.pin.git_blob==="ad2f0d745b82ac796e7008894254f753ee396817");
 add("no proof placeholders custom axioms unsafe native_decide",[source,audit].every(s=>!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(clean(s)))));
 const cut=source.indexOf("end TerminalSeven"),s7=source.slice(0,cut),s8=source.slice(cut);
 function nodes(s){return[...s.matchAll(/\(\.node (\d+) \[([^\]]*)\] (\d+)/g)].map(m=>({code:Number(m[1]),word:m[2].split(",").map(Number),rank:Number(m[3])}));}
 const a7=nodes(s7),a8=nodes(s8),map7=new Map(seven_forest.nodes.map(n=>[n.index,n])),map8=new Map(eight_scope.nodes.map(n=>[n.word.join(","),n])),old=new Map(x.old_c_nodes.map(n=>[n.index,n])),cache=new Map(x.seven_cache_rows.map(n=>[n.index,n.row]));
 add("exact64 seven and345 eight rows",a7.length===64&&a8.length===345&&new Set(a7.map(n=>n.code)).size===64&&new Set(a8.map(n=>n.code)).size===345);
 for(const n of a7){const row=seven_forest.nodes.find(r=>eq(r.word,n.word));add("exact seven node "+n.code,!!row&&row.rank===n.rank&&code(n.word)===n.code);}
 for(const n of a8){const row=map8.get(n.word.join(","));add("exact eight node "+n.code,!!row&&row.rank8===n.rank&&code(n.word)===n.code);}
 let new7=0,reuse7=0;for(const n of seven_forest.nodes){const c=cache.get(n.index);add("cached seven row unchanged "+n.index,c&&c[0]===n.code&&c[1]===n.rank+3&&eq(c[2],n.ng)&&eq(c[3],n.g));if(n.reuse){reuse7++;const b=old.get(n.index);add("old C seven row reused "+n.index,!!b&&eq(b.word,n.word)&&b.rank<=7);}else{new7++;add("all cached seven predecessors decrease "+n.index,[...n.ng,...n.g].every(i=>map7.has(i)&&map7.get(i).rank<n.rank));}}
 add("exact59 fresh five borrowed seven rows",new7===59&&reuse7===5);
 add("whole inherited seven adapter retained",source.includes(x.seven_adapter)&&source.includes(x.seven_image)&&x.seven_adapter.includes("8 oldRank (by omega)"));
 add("all seven rows nonreflective",seven_forest.nodes.every(n=>n.word.length===7&&(n.word[0]!==n.word[6]||n.word[1]!==n.word[5]||n.word[2]!==n.word[4])));
 add("all eight rows nonreflective",eight_scope.nodes.every(n=>n.word.length===8&&n.word.some((a,i)=>a!==n.word[7-i])));
 const original=eval("("+x.inverse_explorer+")");let fresh8=0,term8=0,entries=0;
 for(const n of eight_scope.nodes){if(n.status==="existing_seven_rank"){term8++;const c=old.get(n.index7),t=map7.get(n.index7);add("old/new seven terminal "+n.key,(c&&eq(c.word,n.word.slice(0,7))&&c.rank<=7)||(t&&eq(t.word,n.word.slice(0,7))&&t.rank<=3));}else{fresh8++;const r=original(n.word);entries+=r.preds.length;add("complete original eight inverse rank "+n.key,r.preds.every(w=>map8.has(w.join(","))&&map8.get(w.join(",")).rank8<n.rank8));}}
 add("exact52 fresh293 terminal8 rows",fresh8===52&&term8===293&&entries===353);
 add("full original8 checker used",s8.includes("checkRow certificate prefixPredecessors p r=true")&&s8.includes("actual_mem_prefixPredecessors q K 8 ad (by decide) room"));
 add("source width9 and predecessor width8 respected",s8.includes("have room : 8≤K := by omega")&&s8.includes("have wide : 9≤K := by")&&s8.includes("by_cases boundary : K=8")&&s8.includes("q 3≠q 4"));
 add("SAME canonical predecessor and all-column map retained",s8.includes("previous_columns k W d clock can")&&s8.includes("image_eight q (columnSum d W) K W (by omega) join")&&s8.includes("exact ih s (by omega) (k-1) K e wide earlier selected"));
 add("all twelve roots rank bounded",x.roots.length===12&&x.roots.every(w=>map8.has(w.join(","))&&map8.get(w.join(",")).rank8<=7));
 for(const e of api.endpoints){const m="theorem "+e.name,j=source.indexOf(m),r=source.slice(j+m.length,source.indexOf(" := by",j));add("complete155byte public type",r===e.raw_type&&pin(H(r),e.raw_type_pin)&&H(r).bytes===155);add("all six imported callers",audit.includes("example"+r+" := by\n  exact "+e.qualified_name+" "+e.explicit_callers.join(" ")));add("public axioms printed",source.includes("#print axioms "+e.name)&&audit.includes("#print axioms "+e.qualified_name));}
 const intf=api.private_imported_interfaces[0];add("complete203byte imported private interface",H(intf.raw_type).bytes===203&&pin(H(intf.raw_type),intf.raw_type_pin)&&x.supplier.body.includes("private theorem "+intf.name+intf.raw_type+" := by")&&audit.includes(intf.raw_type.replaceAll("lookup certificate","lookup auditEighthC[certificate]")));
 const records=[...closure.accepted_providers,...closure.pending_dependencies],modules=new Set(records.map(r=>r.module));
 add("106accepted2pending exact closure",closure.accepted_provider_count===106&&closure.pending_dependency_count===2&&modules.size===108&&closure.graph.nodes.length===108);
 add("closure has no holes",records.every(r=>(r.imports||[]).every(im=>!im.startsWith("P196.")||modules.has(im)))&&closure.graph.holes.length===0);
 add("source-only native0",x.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0&&closure.native_invocations===0&&x.original_eight_rows.seven_inverse_regenerations===0);
 return{status:failures.length?"AUTHOR_PREPARATION_FAIL":"AUTHOR_PREPARATION_PASS_SOURCE_ONLY",passed:checks.length-failures.length,failed:failures.length,checks,failures,scope:{roots:12,fresh7:new7,reused7:reuse7,fresh8,terminal8:term8,original8_predecessor_entries:entries},native_invocations:0,seven_inverse_regenerations:0};
};