module.exports = function(x,H){
 const observations=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};observations.push(r);if(!ok)failures.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob);
 const{source,audit,api,deps,parentH,parentR,knownAccepted}=x;
 for(const[n,s,k]of[["source",source,api.source],["audit",audit,api.audit],["H parent",parentH,api.parents[0].source],["R parent",parentR,api.parents[1].source]])add("whole "+n,pin(H(s),k));
 const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("no proof holes/custom axioms",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(stripped));
 function raw(s,n){const m="theorem "+n,i=s.indexOf(m);return s.slice(i+m.length,s.indexOf(" := by",i));}
 for(const a of api.endpoints){
  add("complete public type "+a.short_name,raw(source,a.short_name)===a.raw_type&&pin(H(a.raw_type),a.raw_type_pin));
  add("complete audit "+a.short_name,audit.includes("example"+a.raw_type+" := by\n  exact "+a.name+" "+a.explicit_callers.join(" "))&&audit.includes("#print axioms "+a.name),{callers:a.explicit_callers});
 }
 for(const d of api.definitions)add("complete new predicate "+d.short_name,source.includes(d.declaration)&&pin(H(d.declaration),d.pin)&&audit.includes(d.short_name+" "+d.args+" ↔\n"+d.body+" := by\n  rfl"));
 for(const d of api.inherited_definitions)add("complete inherited predicate "+d.short_name,parentH.includes(d.declaration)&&pin(H(d.declaration),d.pin)&&audit.includes(d.short_name+" "+d.args+" ↔\n"+d.body+" := by\n  rfl"));
 for(const a of api.imported_interfaces)add("complete imported interface "+a.short_name,raw(a.name.includes("EighteenEighteenSelectedFiveExclusions")?parentR:parentH,a.short_name)===a.raw_type&&pin(H(a.raw_type),a.raw_type_pin));
 add("no predecessor reselection",!/(canonical_exists|previous_columns|prefixPredecessors)/.test(stripped));
 add("same actual R time/width/word supplied",source.includes("(k-1-1) L a b c f (by omega) ha hb hc oldest source"));
 add("full34-field witness destructured correctly twice",(source.match(/_firstWord,_firstLows,_firstHighs,_firstSixth,_firstReverse,_firstTen,/g)||[]).length===2&&(source.match(/source,_secondLows,_secondHighs,_secondSixth,_secondTen⟩/g)||[]).length===2);
 add("original selected witness/cut/refinement retained",source.includes("⟨e,K,n,f,L,a,b,c,m,h,cut,selected,bits.1,bits.2,?_⟩"));
 add("old generic and selected projections audited",audit.includes("(h : RestrictedTwoGrowingHistory k W d) : TwoGrowingHistory k W d")&&audit.includes("(h : RestrictedSelectedTwoGrowingHistory k W d) : SelectedTwoGrowingHistory k W d"));
 add("actual callers retain6/7 original inputs",api.endpoints[3].explicit_callers.join(",")==="k,W,d,hW,can,word"&&api.endpoints[4].explicit_callers.join(",")==="k,W,d,hW,can,word,cut");
 const bits=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)if(a===b&&a+c<=1)bits.push([a,b,c]);
 add("exact bit survivors",eq(bits,[[0,0,0],[0,0,1],[1,1,0]]));add("n0 inherited c1 forces a0/b0",bits.filter(v=>v[2]===1).every(v=>v[0]===0&&v[1]===0));
 add("sixth word conditional on retained n0",api.definitions[1].body.includes("(n=0 → a=0 ∧ b=0 ∧\n      wordPrefix (columnSum f L) 6=[18,18,7,4,12,9])")&&api.definitions[1].body.includes("SelectedSixthRefinement W d e K n f L c m"));
 const known=new Map(knownAccepted.map(r=>[r.module,r]));
 add("114 unchanged accepted identities",deps.accepted.length===114&&deps.accepted.every(r=>{const k=known.get(r.module);return k&&pin(k.source,r.source)&&pin(k.object,r.object)&&eq(k.imports,r.imports);}));
 add("two pending dependencies have no accepted object",deps.pending.length===2&&deps.pending.every(r=>r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED"));
 const map=new Map([...deps.accepted,...deps.pending].map(r=>[r.module,r])),seen=new Set(),active=new Set(),holes=[],cycles=[];
 function dfs(m){if(seen.has(m))return;if(active.has(m)){cycles.push(m);return;}const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const n of r.imports)if(n!=="Std"&&!n.startsWith("Lean"))dfs(n);active.delete(m);seen.add(m);}deps.direct_imports.forEach(dfs);
 add("exact116-node import graph",seen.size===116&&!holes.length&&!cycles.length,{reachable:seen.size,holes,cycles});
 return{schema:"root95-h-bit-refinement-preparation-v1",status:failures.length?"PREPARATION_FAILURE":"SOURCE_ONLY_UNCOMPILED",passed:observations.filter(x=>x.ok).length,failed:failures.length,observations,failures,source:H(source),audit:H(audit),bits,native_invocations:0,independent_review:false,p196_resolved:false};
};
