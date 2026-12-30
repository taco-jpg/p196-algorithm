module.exports = function(x,H,inverse){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob),clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const{source,audit,api,closure,forest,original_closure,original_interfaces,adapter,old_adapter}=x;
 add("whole source",pin(H(source),api.source));add("whole audit",pin(H(audit),api.audit));
 add("no forbidden proof placeholders/custom axioms",![source,audit].some(s=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(clean(s))));
 add("two original accepted imports",eq(source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7)),closure.direct_imports));
 const e=api.endpoints[0],mark="theorem "+e.short_name,start=source.indexOf(mark),end=source.indexOf(" := by",start),raw=source.slice(start+mark.length,end);
 add("complete154-byte public type",raw===e.raw_type&&pin(H(raw),e.raw_type_pin)&&H(raw).bytes===154);
 add("all6 explicit original callers",e.explicit_callers.length===6&&audit.includes("example"+raw+" := by\n  exact "+e.name+" "+e.explicit_callers.join(" ")));
 add("full imported axiom query",audit.includes("#print axioms "+e.name));
 add("full twelve-root definition and imported equation",source.includes(api.definition.declaration)&&pin(H(api.definition.declaration),api.definition.pin)&&audit.includes("example : deadSevenWords=["+forest.roots.map(w=>"["+w.join(",")+"]").join(",")+"] := by\n  rfl")&&eq(api.definition.words,forest.roots));
 const at=source.indexOf("private def certificate : RankTree :="),fin=source.indexOf("private theorem certificate_rows",at),text=source.slice(at+"private def certificate : RankTree :=".length,fin);
 const tokens=text.match(/\.node|\.empty|[0-9]+|[\[\]()]/g);let pos=0;
 function expect(t){if(tokens[pos++]!==t)throw Error("Lean certificate syntax "+t+" at"+(pos-1));}
 function parse(){if(tokens[pos]===".empty"){pos++;return null;}expect("(");expect(".node");const pivot=Number(tokens[pos++]);expect("[");const word=[];while(tokens[pos]!=="]")word.push(Number(tokens[pos++]));expect("]");const rank=Number(tokens[pos++]),left=parse(),right=parse();expect(")");return{pivot,word,rank,left,right};}
 const tree=parse();add("whole literal Lean tree parsed",pos===tokens.length);
 const code=w=>w.reduce((a,d)=>19*a+d,1),nodes=[];
 function visit(t){if(!t)return;visit(t.left);nodes.push(t);visit(t.right);}visit(tree);
 function lookup(w){let t=tree,k=code(w);while(t){if(k<t.pivot)t=t.left;else if(t.pivot<k)t=t.right;else return eq(t.word,w)?t.rank:null;}return null;}
 add("1490 distinct exact word pivots",nodes.length===1490&&new Set(nodes.map(n=>n.word.join(","))).size===1490&&nodes.every(n=>n.pivot===code(n.word)));
 add("all1490 original7-wide nonsymmetric shapes",nodes.every(n=>n.word.length===7&&n.word.every(d=>Number.isInteger(d)&&0<=d&&d<=18)&&(n.word[0]!==n.word[6]||n.word[1]!==n.word[5]||n.word[2]!==n.word[4])));
 const saved=new Map(forest.nodes.map(n=>[n.word.join(","),n]));let ng=0,g=0,leaves=0;
 for(const n of nodes){const inv=inverse(n.word),r=saved.get(n.word.join(","));ng+=inv.nongrowing.length;g+=inv.growing.length;if(!inv.all.length)leaves++;
 add("complete original inverse row "+n.word.join(","),!!r&&r.rank===n.rank&&eq(inv.nongrowing,r.nongrowing)&&eq(inv.growing,r.growing)&&inv.all.every(w=>{const k=lookup(w);return k!==null&&k<n.rank;}));}
 add("entire accepted-checker row proof shape",source.slice(fin,source.indexOf("private theorem certificate_shape",fin)).match(/\(by decide\)/g)?.length===1490);
 add("all12 initial roots with rank<=11",forest.roots.length===12&&forest.roots.every(w=>{const r=lookup(w);return r!==null&&r<=11;})&&source.includes("checkInitial certificate 11 p=true")&&source.includes("actual_bounded_rank_impossible 12 r"));
 add("complete exact forest statistics",ng===1311&&g===366&&leaves===437&&Math.max(...nodes.map(n=>n.rank))===11,{nodes:nodes.length,nongrowing:ng,growing:g,leaves,max_rank:11});
 let adapted=old_adapter.replace(/\b6\b/g,"__LENGTH__").replace(/\b7\b/g,"8").replaceAll("__LENGTH__","7").replaceAll("image_six","image_seven");
 for(const[from,to]of x.adapter_edits){if(!adapted.includes(from))throw Error("missing exact adapter edit");adapted=adapted.replace(from,to);}
 add("literal credited dimension adaptation",adapted===adapter&&source.includes(adapter)&&pin(H(old_adapter),api.adapter.old_pin)&&pin(H(adapter),api.adapter.new_pin));
 add("SAME width7 boundary rejects all three reflected pairs",adapter.includes("have room : 7≤K")&&adapter.includes("have wide : 8≤K")&&adapter.includes("by_cases boundary : K=7")&&adapter.includes("change q 0=q 6 at first")&&adapter.includes("change q 1=q 5 at second")&&adapter.includes("change q 2=q 4 at third")&&adapter.includes("exact ih s (by omega) (k-1) K e wide earlier selected"));
 add("seven complete original APIs retained",eq(api.complete_imported_interfaces,original_interfaces)&&api.complete_imported_interfaces.length===7);
 const known=new Map(original_closure.map(r=>[r.module,r])),map=new Map(closure.providers.map(r=>[r.module,r]));
 add("106 unchanged accepted source/object providers",map.size===106&&closure.providers.every(r=>{const o=known.get(r.module);return o&&pin(r.source,o.source)&&pin(r.object,o.object)&&eq(r.imports,o.imports);}));
 const seen=new Set(),active=new Set(),holes=[],cycles=[];function dfs(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const i of r.imports)if(i!=="Std"&&i!=="Lean")dfs(i);active.delete(m);seen.add(m);}closure.direct_imports.forEach(dfs);
 add("complete reachable closure; zero pending proof imports",seen.size===106&&!holes.length&&!cycles.length&&closure.pending_dependency_count===0,{nodes:seen.size,holes,cycles});
 return{schema:"root95-s9-seven-exclusion-author-preparation-v1",status:failures.length?"SOURCE_API_OBJECTION":"SOURCE_ONLY_UNCOMPILED_PREPARATION_PASS",passed:checks.filter(r=>r.ok).length,failed:failures.length,checks,failures,forest:{nodes:nodes.length,nongrowing:ng,growing:g,leaves,max_rank:11,roots:forest.roots},source:H(source),audit:H(audit),native_invocations:0,accepted_provider_replays:0,host_probes:0,p196_resolved:false};
};
