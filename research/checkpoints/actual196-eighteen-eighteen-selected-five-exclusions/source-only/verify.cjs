module.exports = function(x,H,inverse){
 const checks=[],failures=[],check=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob);
 const {source,audit,api,closure,forest,original_closure,old_adapter,tree}=x;
 check("whole source",pin(H(source),api.source));check("whole audit",pin(H(audit),api.audit));
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no placeholders or custom axioms",![source,audit].some(s=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(clean(s))));
 const imports=source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7));
 check("unchanged two accepted direct imports",eq(imports,closure.direct_imports));
 check("literal previously reviewed actual rank adapter",source.includes(old_adapter)&&pin(H(old_adapter),api.credited_literal_bridge.adapter_pin));
 check("whole dead-root definition",source.includes(api.definition.declaration)&&pin(H(api.definition.declaration),api.definition.pin));
 check("expanded root audit",audit.includes("example : deadWords =\n"+api.definition.body+" := by\n  rfl"));
 for(const a of api.endpoints){
  const mark="theorem "+a.short_name,start=source.indexOf(mark),end=source.indexOf(" := by",start),raw=source.slice(start+mark.length,end);
  check("full type "+a.short_name,raw===a.raw_type&&pin(H(raw),a.raw_type_pin),{callers:a.explicit_callers});
  check("full imported caller "+a.short_name,audit.includes("example"+raw+" := by\n  exact "+a.name+" "+a.explicit_callers.join(" ")));
  check("full imported axiom query "+a.short_name,audit.includes("#print axioms "+a.name));
 }
 const code=w=>w.reduce((a,d)=>19*a+d,1),sorted=forest.nodes.slice().sort((a,b)=>code(a.word)-code(b.word));
 function mk(xs){if(!xs.length)return null;const m=Math.floor(xs.length/2),r=xs[m];return{pivot:code(r.word),word:r.word,rank:r.rank,left:mk(xs.slice(0,m)),right:mk(xs.slice(m+1))};}
 const t=mk(sorted);
 function lookup(w){const k=code(w);let n=t;while(n){if(k<n.pivot)n=n.left;else if(n.pivot<k)n=n.right;else return eq(w,n.word)?n.rank:null;}return null;}
 function tt(xs,d=1){if(!xs.length)return".empty";const m=Math.floor(xs.length/2),r=xs[m],pad="  ".repeat(d);return`(.node ${code(r.word)} [${r.word.join(",")}] ${r.rank}\n${pad}${tt(xs.slice(0,m),d+1)}\n${pad}${tt(xs.slice(m+1),d+1)})`;}
 function cp(xs){if(!xs.length)return"True.intro";const m=Math.floor(xs.length/2);return`⟨${cp(xs.slice(0,m))}, (by decide), ${cp(xs.slice(m+1))}⟩`;}
 check("complete balanced tree literal",tree.tree===tt(sorted)&&source.includes("private def certificate : RankTree :=\n  "+tt(sorted)));
 check("every tree row has its separate original-checker decide term",tree.checked===cp(sorted)&&source.includes("  exact "+cp(sorted)));
 check("thirty unique tree nodes",forest.nodes.length===30&&new Set(forest.nodes.map(n=>n.word.join(","))).size===30);
 const edges=[];
 for(const n of forest.nodes){
  const v=inverse(n.word),ok=eq(v.nongrowing,n.nongrowing)&&eq(v.growing,n.growing)&&v.all.every(w=>lookup(w)!==null&&lookup(w)<n.rank);
  check("full predecessor row "+n.word.join(","),ok,{rank:n.rank,nongrowing:v.nongrowing.length,growing:v.growing.length});
  for(const q of v.all)edges.push({target:n.word,source:q,rank:n.rank,earlier_rank:lookup(q)});
 }
 check("all shape guards certify actual width-five rejection",forest.nodes.every(n=>n.word.length===5&&(n.word[0]!==n.word[4]||n.word[1]!==n.word[3])));
 check("five initial roots all rank four",forest.roots.length===5&&forest.roots.every(w=>lookup(w)===4));
 check("original closed rows total27 nongrowing zero growing",edges.length===27&&forest.nodes.every(n=>n.growing.length===0));
 check("rank bound five is not a clock assumption",source.includes("actual_bounded_rank_impossible 5 r (by omega) k W d hW can hit")&&!api.endpoints[0].raw_type.includes("(hk"));
 const bits=[];
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){const word=[18,18,7+9*a,4+9*b,3+9*c],dead=forest.roots.some(w=>eq(w,word)),survives=a===b&&a+c<=1;bits.push({a,b,c,word,dead,survives});}
 check("all eight bit alternatives classified exactly",bits.every(r=>r.dead!==r.survives)&&bits.filter(r=>r.survives).length===3);
 check("new bit contract has no sixth-cell or H-current premise",api.endpoints[1].explicit_callers.length===12&&!api.endpoints[1].raw_type.includes("carry")&&!api.endpoints[1].raw_type.includes("n="));
 const km=new Map(original_closure.map(r=>[r.module,r])),changed=[],missing=[];
 for(const r of closure.providers){const old=km.get(r.module);if(!old)missing.push(r.module);else if(!pin(r.source,old.source)||!pin(r.object,old.object)||!eq(r.imports,old.imports))changed.push(r.module);}
 check("all106 original accepted provider pairs unchanged",closure.providers.length===106&&!changed.length&&!missing.length,{changed,missing});
 const map=new Map(closure.providers.map(r=>[r.module,r])),seen=new Set(),active=new Set(),holes=[],cycles=[];
 function visit(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const q of r.imports)if(q!=="Std"&&!q.startsWith("Lean"))visit(q);active.delete(m);seen.add(m);}
 imports.forEach(visit);check("exact106 graph without pending targets",seen.size===106&&!holes.length&&!cycles.length&&closure.pending_dependency_count===0,{seen:seen.size,holes,cycles});
 return{schema:"root95-r-five-exclusion-author-preparation-v1",status:failures.length?"PREPARATION_FAILURE":"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.ok).length,failed:failures.length,checks,failures,source:H(source),audit:H(audit),edges,bits,native_invocations:0,independent_review:false,accepted_proof_replays:0,p196_resolved:false};
};
