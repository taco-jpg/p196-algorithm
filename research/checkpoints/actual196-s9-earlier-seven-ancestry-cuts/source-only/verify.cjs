module.exports=function(x,H){
 const checks=[],failures=[],add=(name,ok)=>{const r={name,ok:!!ok};checks.push(r);if(!ok)failures.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const{source,audit,api,closure,forest,cache,original_adapter,prior_certificate_codes,prior_zero_forest_indices,suppliers}=x;
 const clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 add("whole source",pin(H(source),api.source));add("whole audit",pin(H(audit),api.audit));
 add("no placeholders custom axioms native_decide unsafe or unavailable by_contra",[source,audit].every(s=>!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(clean(s))));
 add("exact direct imports",eq(source.split("\n").filter(s=>s.startsWith("import P196.")).map(s=>s.slice(7)),closure.direct_imports));
 for(const e of api.endpoints){const mark="theorem "+e.name,i=source.indexOf(mark),raw=source.slice(i+mark.length,source.indexOf(" := by",i));add("complete public type",raw===e.raw_type&&pin(H(raw),e.raw_type_pin)&&H(raw).bytes===161);add("all six public callers",e.explicit_callers.length===6&&audit.includes("example"+raw+" := by\n  exact "+e.qualified_name+" "+e.explicit_callers.join(" ")));add("printed public axioms",source.includes("#print axioms "+e.name)&&audit.includes("#print axioms "+e.qualified_name));}
 for(const d of api.definitions){add("complete public roots definition",source.includes(d.declaration)&&pin(H(d.declaration),d.declaration_pin)&&pin(H(d.body),d.body_pin));add("literal roots audit",audit.includes("deadEarlierSevenWords =\n"+d.body+" := by\n  rfl"));}
 for(const s of suppliers)add("whole accepted supplier "+s.module,pin(H(s.body),s.pin));
 const cm=new Map(cache.rows.map(r=>[r.index,r.row])),fm=new Map(forest.nodes.map(r=>[r.index,r])),oldCodes=new Set(prior_certificate_codes),oldIndices=new Set(prior_zero_forest_indices),tree=new Map();
 for(const m of source.matchAll(/\.node (\d+) (\[[0-9,]+\]) (\d+)/g)){if(tree.has(Number(m[1])))throw Error("duplicate node");tree.set(Number(m[1]),{word:JSON.parse(m[2]),rank:Number(m[3])});}
 const uncode=c=>{const w=[];while(c>1){w.push(c%19);c=Math.floor(c/19);}return w.reverse();};
 let ng=0,g=0,leaves=0,maxrank=0;
 for(const n of forest.nodes){const r=cm.get(n.index),t=tree.get(n.code);ng+=n.ng.length;g+=n.g.length;if(!n.ng.length&&!n.g.length)leaves++;maxrank=Math.max(maxrank,n.rank);
 add("retained complete row "+n.index,!!r&&r[0]===n.code&&r[1]===n.rank+3&&eq(r[2],n.ng)&&eq(r[3],n.g)&&eq(uncode(r[0]),n.word)&&!!t&&eq(t.word,n.word)&&t.rank===n.rank&&n.word.length===7&&n.word.some((d,i)=>i<3&&d!==n.word[6-i])&&[...n.ng,...n.g].every(i=>fm.has(i)&&fm.get(i).rank<n.rank)&&!oldCodes.has(n.code)&&!oldIndices.has(n.index));
 }
 add("exact new forest statistics",tree.size===308&&forest.nodes.length===308&&forest.roots.length===75&&ng===242&&g===0&&leaves===78&&maxrank===4&&eq(forest.statistics,{nodes:308,roots:75,ng:242,g:0,leaves:78,maxrank:4}));
 const roots=JSON.parse(api.definitions[0].body.trim());add("all75 exact roots",eq(roots,forest.roots.map(i=>fm.get(i).word))&&forest.roots.every(i=>fm.get(i).rank<=4));
 add("original full predecessor kernel row checks",source.includes("CheckedRows certificate prefixPredecessors")&&source.includes("checkRow certificate prefixPredecessors p r=true")&&(source.slice(source.indexOf("private theorem certificate_rows"),source.indexOf("private theorem certificate_shape")).match(/\(by decide\)/g)||[]).length===308);
 add("literal original actual seven-column adapter",source.includes(original_adapter));
 add("actual predecessor uses complete checker",source.includes("checkedRows_closed certificate_rows hit member")&&source.includes("actual_mem_prefixPredecessors q K 7 ad"));
 add("width seven symmetry boundary preserved",source.includes("by_cases boundary : K=7")&&source.includes("change q 0≠q 6 ∨ q 1≠q 5 ∨ q 2≠q 4 at notSymmetric"));
 add("rank initial bound4 then induction5",source.includes("∀ p ∈ deadEarlierSevenWords, checkInitial certificate 4 p=true")&&source.includes("actual_bounded_rank_impossible 5 r"));
 const map=new Map(closure.accepted_providers.map(r=>[r.module,r])),nodes=new Set(),edges=[],active=new Set(),done=new Set(),holes=[],cycles=[];
 function walk(n){if(["Lean","Std"].includes(n))return;if(active.has(n)){cycles.push(n);return;}if(done.has(n))return;nodes.add(n);const r=map.get(n);if(!r){holes.push(n);return;}active.add(n);for(const m of r.imports??[])if(!["Lean","Std"].includes(m)){edges.push([n,m]);walk(m);}active.delete(n);done.add(n);}
 closure.direct_imports.forEach(walk);
 add("exact106 accepted zero pending DAG",closure.accepted_providers.length===106&&closure.pending_dependencies.length===0&&nodes.size===106&&edges.length===170&&!holes.length&&!cycles.length&&eq([...nodes].sort(),closure.graph.nodes.slice().sort())&&eq(edges.map(e=>e.join("|")).sort(),closure.graph.edges.map(e=>e.join("|")).sort()));
 add("no native host ref action or provider replay",api.native_invocations===0&&closure.native_invocations===0&&closure.accepted_provider_replays===0&&closure.host_probes===0&&closure.ref_mutations===0);
 return{schema:"root95-s9-earlier-seven-cuts-source-checks-v1",status:failures.length?"SOURCE_CHECK_FAILURE":"SOURCE_CHECKS_PASS_NOT_NATIVE",checks,failures,check_count:checks.length,failure_count:failures.length,native_invocations:0,inverse_regenerations:0};
};