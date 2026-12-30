module.exports=function(x,H){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const{source,audit,api,closure,forest,full_forest,cached_path,cache_text,suppliers}=x, cache=JSON.parse(cache_text);
 const strip=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 add("whole source",pin(H(source),api.source));add("whole audit",pin(H(audit),api.audit));
 add("no forbidden proof placeholders or custom axioms",![source,audit].some(s=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(strip(s))));
 add("one exact pending direct import",eq(source.split("\n").filter(s=>s.startsWith("import P196.")).map(s=>s.slice(7)),closure.direct_imports));
 for(const [i,e]of api.endpoints.entries()){
  const mark="theorem "+e.name,start=source.indexOf(mark),end=source.indexOf(" := by",start),raw=source.slice(start+mark.length,end);
  add("whole public type "+e.name,raw===e.raw_type&&pin(H(raw),e.raw_type_pin)&&H(raw).bytes===[158,176,399][i]);
  add("whole caller list "+e.name,e.explicit_callers.length===[6,6,16][i]&&audit.includes("example"+raw+" := by\n  exact "+e.qualified_name+" "+e.explicit_callers.join(" ")));
  add("axiom print "+e.name,source.includes("#print axioms "+e.name)&&audit.includes("#print axioms "+e.qualified_name));
 }
 const byModule=new Map(suppliers.map(s=>[s.module,s]));
 for(const d of api.definitions){
  const s=d.module===api.module?source:byModule.get(d.module)?.body;
  add("full definition "+d.qualified_name,!!s&&d.declaration.slice(4).split(String.fromCharCode(10)).join(" ").split(" ")[0]===d.name&&s.includes(d.declaration)&&pin(H(d.declaration),d.declaration_pin)&&pin(H(d.body),d.body_pin));
  const expected="example"+(d.parameters?" "+d.parameters:"")+" :\n    "+d.application+" "+(d.kind==="DATA"?"=":"↔")+"\n"+d.body+" := by\n  rfl";
  add("full definition audit "+d.qualified_name,audit.includes(expected));
 }
 for(const s of suppliers)add("supplier identity "+s.module,pin(H(s.body),s.pin));
 add("original inverse cache identity",H(cache_text).git_blob==="7799da94f33dfd03aa901a542ea2f9e663e37406");
 const code=w=>w.reduce((n,d)=>19*n+d,1), map=new Map(forest.nodes.map(n=>[n.index,n])), old=suppliers.find(s=>s.module.endsWith(".S9SelectedSevenAncestryExclusions")).body;
 const oldRows=new Map([...old.matchAll(/\.node (\d+) \[([^\]]*)\] (\d+)/g)].map(m=>[Number(m[1]),{word:m[2].split(",").map(Number),rank:Number(m[3])}]));
 add("exact reuse tree cardinality",forest.nodes.length===336&&forest.nodes.filter(n=>n.reuse).length===41&&forest.nodes.filter(n=>!n.reuse).length===295);
 add("complete original side forest",full_forest.nodes.length===649&&full_forest.roots.length===47&&full_forest.statistics.ng===558&&full_forest.statistics.g===69&&full_forest.statistics.leaves===207&&full_forest.statistics.maxrank===7);
 const fullMap=new Map(full_forest.nodes.map(n=>[n.index,n]));
 for(const n of forest.nodes){
  const c=cache[n.index],o=oldRows.get(n.code);
  let ok=!!c&&code(n.word)===n.code&&c[0]===n.code&&c[1]===n.rank+3&&eq(c[2],n.ng)&&eq(c[3],n.g);
  if(n.reuse)ok=ok&&!!o&&eq(o.word,n.word)&&o.rank<=11;
  else ok=ok&&[...n.ng,...n.g].every(i=>map.has(i)&&map.get(i).rank<n.rank);
  ok=ok&&source.includes("(.node "+n.code+" ["+n.word.join(",")+"] "+n.rank+"\n");
  add("cached certificate row "+n.index,ok,{mode:n.reuse?"REUSE_OLD_CERTIFICATE":"NEW_ORIGINAL_INVERSE_ROW"});
 }
 add("all full side-forest rows remain original cache",full_forest.nodes.every(n=>{const c=cache[n.index];return c&&c[0]===n.code&&c[1]===n.rank+3&&eq(c[2],n.ng)&&eq(c[3],n.g)&&[...n.ng,...n.g].every(i=>fullMap.has(i)&&fullMap.get(i).rank<n.rank);}));
 add("no width-seven symmetric node",forest.nodes.every(n=>n.word.length===7&&(n.word[0]!==n.word[6]||n.word[1]!==n.word[5]||n.word[2]!==n.word[4])));
 add("all47 roots retained",eq(forest.roots,full_forest.roots)&&forest.roots.every(i=>map.has(i)&&map.get(i).rank<=7));
 const proof=source.slice(source.indexOf("private theorem certificate_rows"),source.indexOf("private theorem certificate_shape"));
 add("41 direct old-certificate base decisions",(proof.match(/Or.inl \(by decide\)/g)||[]).length===41);
 add("295 fresh original checker decisions",(proof.match(/Or.inr \(by decide\)/g)||[]).length===295);
 add("old entire rank interface retained",audit.includes("example"+api.inherited_rank_interface.full_type_with_bound+" := by\n  exact oldSeven[actual_bounded_rank_impossible] bound"));
 add("old rank reused, not reproved",source.includes("lookup_all certificate_rows hit")&&source.includes("exact oldSeven[actual_bounded_rank_impossible]\n        12 oldRank")&&source.includes("checkRow_sound fresh member"));
 const roots=new Set(forest.roots), chain=cached_path.chain, expectedIndices=[19,59,108,263,1129],expectedLive=[[59],[108],[263],[1129],[2121,2124]];
 for(let i=0;i<chain.length;i++){
  const c=chain[i],row=cache[c.index],all=[...row[2],...row[3]],live=all.filter(j=>!roots.has(j));
  add("complete cached ancestry transition "+i,c.index===expectedIndices[i]&&eq(live,expectedLive[i])&&c.children.every(ch=>all.includes(ch.i)));
 }
 add("five exact current and earlier maps retained",(source.match(/have [jzqrv]Step : SameSevenStep/g)||[]).length===5&&source.includes("∀ i, i<W → nextColumns (columnSum earlier K) K i=columnSum current W i"));
 add("canonical clock at every edge",source.includes("Canonical (orbit 196 (k-1)) earlier K")&&(source.match(/simpa only \[Nat.sub_sub\] using/g)||[]).length===4&&source.includes("(k-4-1) M v (by omega) vCan"));
 add("both final branches retained",source.includes("[[15,0,15,10,8,12,18],[15,0,15,10,17,12,18]]")&&source.includes("8+9*h"));
 add("odd-center and reflected-pair boundaries",source.includes("change z 6+z 6=9 at zSix")&&source.includes("rw [index,vFive,vSix] at reflected"));
 add("SAME original F attachment",source.includes("have fCanFlat : Canonical (orbit 196 (k-2)) f K")&&source.includes("(k-2) K f frontierRoom fCanFlat seven")&&source.includes("keptHistory,keptSelection,keptZero"));
 add("attached strengthened widths and clock",source.includes("15≤K ∧ 14≤L ∧ 13≤M ∧ 6≤k")&&source.includes("16≤W ∧ 8≤k ∧ ZeroAncestry (k-2) K f"));
 const allRows=[...closure.accepted_providers,...closure.pending_dependencies],by=new Map(allRows.map(r=>[r.module,r])),nodes=new Set(),edges=[],holes=[],active=new Set(),done=new Set(),cycles=[];
 function walk(n){if(["Lean","Std"].includes(n))return;if(active.has(n)){cycles.push(n);return;}if(done.has(n))return;nodes.add(n);const r=by.get(n);if(!r){holes.push(n);return;}active.add(n);for(const m of r.imports??[])if(!["Lean","Std"].includes(m)){edges.push([n,m]);walk(m);}active.delete(n);done.add(n);}
 closure.direct_imports.forEach(walk);
 add("exact full dependency graph",closure.accepted_providers.length===107&&closure.pending_dependencies.length===4&&nodes.size===111&&edges.length===180&&!holes.length&&!cycles.length&&eq([...nodes].sort(),closure.graph.nodes.slice().sort())&&eq(edges.map(e=>e.join("|")).sort(),closure.graph.edges.map(e=>e.join("|")).sort()));
 add("all pending statuses explicit",closure.pending_dependencies.every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&!r.object&&r.native_status==="NOT_RUN"));
 add("no native execution or provider replay inferred",api.native_invocations===0&&closure.native_invocations===0&&closure.accepted_provider_replays===0&&closure.host_probes===0&&closure.ref_mutations===0);
 return {schema:"root95-s9-zero-branch-source-checks-v1",status:failures.length?"SOURCE_CHECK_FAILURE":"SOURCE_CHECKS_PASS_NOT_NATIVE",checks,failures,check_count:checks.length,failure_count:failures.length,native_invocations:0};
};
