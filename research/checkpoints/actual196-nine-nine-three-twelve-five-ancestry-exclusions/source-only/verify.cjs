module.exports = function(x,H,inverse){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob),clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const{source,audit,api,closure,forests,trees,old_adapter,six_adapter,original_closure,original_interfaces,adapter_edits}=x;
 add("whole source identity",pin(H(source),api.source));add("whole audit identity",pin(H(audit),api.audit));
 add("no prohibited proof placeholders/custom axioms",![source,audit].some(s=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(clean(s))));
 add("same two accepted imports",eq(source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7)),closure.direct_imports));
 add("literal credited five-prefix adapter",source.includes(old_adapter)&&pin(H(old_adapter),api.credited_five_adapter.adapter_pin));
 let adapted=old_adapter.replace(/\b5\b/g,"__LENGTH__").replace(/\b6\b/g,"7").replace(/__LENGTH__/g,"6").replaceAll("image_five","image_six");
 for(const[a,b]of adapter_edits){if(!adapted.includes(a))throw Error("missing declared adaptation");adapted=adapted.replace(a,b);}
 add("six-prefix adapter exact declared shape expansion",adapted===six_adapter&&source.includes(six_adapter)&&pin(H(six_adapter),api.six_adapter));
 add("six-prefix SAME boundary includes all three mirrored pairs",six_adapter.includes("have room : 6≤K")&&six_adapter.includes("have wide : 7≤K")&&six_adapter.includes("by_cases boundary : K=6")&&six_adapter.includes("change q 0=q 5 at first")&&six_adapter.includes("change q 1=q 4 at second")&&six_adapter.includes("change q 2=q 3 at third")&&six_adapter.includes("exact ih s (by omega) (k-1) K e wide earlier selected"));
 for(const d of api.definitions){const short=d.name.split(".").pop();add("whole root definition "+short,source.includes(d.declaration)&&pin(H(d.declaration),d.pin));add("expanded audit root definition "+short,audit.includes("example : "+short+" =\n"+d.body+" := by\n  rfl"));}
 for(const e of api.endpoints){const mark="theorem "+e.short_name,start=source.indexOf(mark),end=source.indexOf(" := by",start),raw=source.slice(start+mark.length,end);add("complete type "+e.short_name,raw===e.raw_type&&pin(H(raw),e.raw_type_pin),{callers:e.explicit_callers});add("literal imported application "+e.short_name,audit.includes("example"+raw+" := by\n  exact "+e.name+" "+e.explicit_callers.join(" ")));add("complete imported axiom query "+e.short_name,audit.includes("#print axioms "+e.name));}
 const code=w=>w.reduce((a,d)=>19*a+d,1),total=[];
 for(let ix=0;ix<forests.length;ix++){
  const f=forests[ix],t=trees[ix],sorted=f.nodes.slice().sort((a,b)=>code(a.word)-code(b.word));
  function mk(xs){if(!xs.length)return null;const i=Math.floor(xs.length/2),a=xs[i];return{pivot:code(a.word),word:a.word,rank:a.rank,left:mk(xs.slice(0,i)),right:mk(xs.slice(i+1))};}
  const tree=mk(sorted);function lookup(w){const c=code(w);let n=tree;while(n){if(c<n.pivot)n=n.left;else if(n.pivot<c)n=n.right;else return eq(n.word,w)?n.rank:null;}return null;}
  function tt(xs,d=1){if(!xs.length)return".empty";const i=Math.floor(xs.length/2),a=xs[i],pad="  ".repeat(d);return`(.node ${code(a.word)} [${a.word.join(",")}] ${a.rank}\n${pad}${tt(xs.slice(0,i),d+1)}\n${pad}${tt(xs.slice(i+1),d+1)})`;}
  function cp(xs){if(!xs.length)return"True.intro";const i=Math.floor(xs.length/2);return`⟨${cp(xs.slice(0,i))}, (by decide), ${cp(xs.slice(i+1))}⟩`;}
  const ns=f.n===5?"Five":"Six",body=source.slice(source.indexOf("namespace "+ns+"\n"),source.indexOf("end "+ns+"\n"));
  add(ns+" complete exact balanced tree",t.tree===tt(sorted)&&body.includes("private def certificate : RankTree :=\n  "+t.tree));
  add(ns+" every row separately checked by original decide",t.checked===cp(sorted)&&body.includes("  exact "+t.checked));
  add(ns+" unique complete nodes",f.nodes.length===(f.n===5?27:20)&&new Set(f.nodes.map(a=>a.word.join(","))).size===f.nodes.length);
  const edges=[];
  for(const node of f.nodes){const v=inverse(node.word),ok=eq(v.nongrowing,node.nongrowing)&&eq(v.growing,node.growing)&&v.all.every(w=>lookup(w)!==null&&lookup(w)<node.rank);add(ns+" complete inverse "+node.word.join(","),ok,{rank:node.rank,nongrowing:v.nongrowing.length,growing:v.growing.length});for(const w of v.all)edges.push({from:node.word,to:w,rank:node.rank,previous:lookup(w)});}
  add(ns+" nonsymmetry restores own width",f.nodes.every(n=>n.word.length===f.n&&n.word.some((a,i)=>a!==n.word[f.n-1-i])));
  add(ns+" all initial roots bounded by3",f.roots.every(r=>lookup(r.word)===r.rank&&r.rank<=3)&&body.includes("checkInitial certificate 3 p=true"));
  add(ns+" rank induction not time bounded",body.includes("actual_bounded_rank_impossible 4 r (by omega) k W d hW can hit")&&!api.endpoints[ix].raw_type.includes("(hk"));
  add(ns+" exact graph statistics",edges.length===(f.n===5?18:20)&&f.nodes.every(r=>r.growing.length===0)&&f.nodes.filter(r=>!r.nongrowing.length&&!r.growing.length).length===(f.n===5?9:4));
  total.push({n:f.n,nodes:f.nodes.length,edges:edges.length,roots:f.roots,leaves:f.nodes.filter(r=>!r.nongrowing.length&&!r.growing.length).length});
 }
 add("no unrestricted fifth12 exclusion",!forests[0].roots.some(r=>eq(r.word,[13,5,6,18,12]))&&eq(forests[1].roots.map(r=>r.word[5]),[1,3,6,10,12,15]));
 add("complete original supplier interfaces reused",eq(api.complete_imported_interfaces,original_interfaces));
 const known=new Map(original_closure.map(r=>[r.module,r])),map=new Map(closure.providers.map(r=>[r.module,r])),holes=[],cycles=[],active=new Set(),seen=new Set();
 add("106 original accepted source/object/import identities",map.size===106&&closure.providers.every(r=>{const a=known.get(r.module);return a&&pin(r.source,a.source)&&pin(r.object,a.object)&&eq(r.imports,a.imports);}));
 function dfs(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const d of r.imports)if(d!=="Std"&&d!=="Lean")dfs(d);active.delete(m);seen.add(m);}
 closure.direct_imports.forEach(dfs);
 add("exact reachable accepted closure, no pending imports",seen.size===106&&!holes.length&&!cycles.length&&closure.pending_dependency_count===0,{nodes:seen.size,holes,cycles});
 return{schema:"root95-h-s-common-exclusions-preparation-v1",status:failures.length?"SOURCE_API_OBJECTION":"SOURCE_ONLY_UNCOMPILED_PREPARATION_PASS",passed:checks.filter(r=>r.ok).length,failed:failures.length,checks,failures,forests:total,source:H(source),audit:H(audit),accepted_provider_replays:0,native_invocations:0,host_probes:0,p196_resolved:false};
};
