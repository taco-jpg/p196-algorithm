module.exports = function(x,H,inverse){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob),clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const{source,audit,api,dependencies:dep,closure}=x;
 add("whole source identity",pin(H(source),api.source));add("whole imported audit identity",pin(H(audit),api.audit));
 add("no forbidden proof placeholders/custom axioms",![source,audit].some(s=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(clean(s))));
 add("three exact project imports",eq(source.split("\n").filter(s=>s.startsWith("import ")&&s!=="import Lean").map(s=>s.slice(7)),dep.direct_imports));
 for(const [i,e] of api.endpoints.entries()){
  const mark="theorem "+e.name,j=source.indexOf(mark),end=source.indexOf(" := by",j),raw=source.slice(j+mark.length,end);
  add("complete public type "+e.name,raw===e.raw_type&&pin(H(raw),e.raw_type_pin)&&H(raw).bytes===[173,297][i]);
  add("complete caller list "+e.name,e.explicit_callers.length===[6,14][i]&&audit.includes("example"+raw+" := by\n  exact "+e.qualified_name+" "+e.explicit_callers.join(" ")));
  add("literal imported axiom query "+e.name,audit.includes("#print axioms "+e.qualified_name));
 }
 for(const d of api.definitions){
  add("complete predicate "+d.name,source.includes(d.declaration)&&pin(H(d.declaration),d.declaration_pin)&&pin(H(d.body),d.body_pin));
  add("complete predicate imported audit "+d.name,audit.includes("example "+d.parameters+" :\n    "+d.application+" ↔\n"+d.body+" := by\n  rfl"));
 }
 for(const [name,body] of Object.entries(x.original_s14_helpers))
  add("credited literal generic helper "+name,source.includes(body.replaceAll("sFourteenUpper[","sNineUpper[")));
 for(const s of Object.values(dep.full_supplier_sources))add("whole supplier "+s.module,pin(H(s.body),s.pin));
 for(const a of dep.complete_imported_interfaces){
  const supplier=Object.values(dep.full_supplier_sources).find(s=>s.module===a.defining_module);
  add("complete imported API "+a.name,!!supplier&&supplier.body.includes(a.complete_header)&&pin(H(a.complete_header),a.header_pin));
 }
 const dead5=new Set([[4,14,11,5,12],[2,4,15,17,5],[13,5,6,9,3],[13,5,15,18,3],[13,5,15,18,12],[13,14,6,18,3],[13,14,6,18,12],[13,14,15,18,3],[13,14,15,18,12]].map(r=>r.join(",")));
 const dead6=new Set([1,3,6,10,12,15].map(u=>[13,5,6,18,12,u].join(",")));
 const root=[9,9,3,12,5,9],T=b=>[4,9,11,15,12,4+5*b],F=(a,b,c)=>[13,5+9*a,6,18-9*a,3,1+5*b+9*c];
 for(const r of x.original_cache.rows)add("literal saved inverse row "+r.key,eq(inverse(r.key.split(",").map(Number)),{nongrowing:r.nongrowing,growing:r.growing,all:r.all}));
 const invRoot=inverse(root).all;
 add("complete first selection",invRoot.every(r=>[0,1].some(b=>eq(r,T(b)))||dead5.has(r.slice(0,5).join(","))));
 const projected=[];for(let b=0;b<2;b++)for(const r of inverse(T(b)).all){
  const live=[0,1].some(a=>[0,1].some(c=>eq(r,F(a,b,c))));
  projected.push({b,source:r,covered:live||dead5.has(r.slice(0,5).join(","))||dead6.has(r.join(",")),live});
 }
 add("all43 original second-inverse rows covered",projected.length===43&&projected.every(r=>r.covered)&&eq(projected,x.projection_rows));
 add("all8 selected frontier families retained",projected.filter(r=>r.live).length===8);
 function ports(q,end){const low=[0];for(const a of q)low.push(Math.floor((a+low.at(-1))/10));const high=Array(q.length+1);high[q.length]=end;for(let i=q.length-1;i>=0;i--)high[i]=Math.floor((q[i]+high[i+1])/10);return{low,high};}
 for(let h=0;h<2;h++){const r=ports(root,h);add("current S physical carry vector h="+h,eq(r.low,[0,0,0,0,1,0,0])&&eq(r.high,[0,0,0,1,0,h,h]));}
 for(let b=0;b<2;b++){
  const q=T(b),r=ports(q,0),out=q.map((u,i)=>(u+r.low[i])%10+(u+r.high[i+1])%10);
  add("SAME T inverse carries and output b="+b,eq(r.low,[0,0,0,1,1,1,b])&&eq(r.high,[0,1,1,1,1,0,0])&&eq(out,root));
 }
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let n=0;n<2;n++){
  const q=F(a,b,c),r=ports(q,n),out=q.map((u,i)=>(u+r.low[i])%10+(i===0?1:(q[i-1]+r.high[i])%10));
  add("SAME F growing vectors a,b,c,n="+[a,b,c,n].join(","),eq(r.low,[0,1,a,0,1-a,0,c])&&eq(r.high,[1,a,0,1-a,0,c,n])&&eq(out,T(b)));
 }
 const selectedT=(b,t)=>(b===0&&4<=t&&t<=7)||(b===1&&((4<=t&&t<=6)||t===9));
 const selectedF=(b,c,u)=>(b===0&&((3<=u&&u<=6)||(12<=u&&u<=15)))||(b===1&&(u===0||u===3||u===12||(c===1&&u===9)));
 const ts=[],fs=[],bad=[];
 for(let b=0;b<2;b++)for(let t=0;t<19;t++)for(let upper=0;upper<2;upper++){
  const s=(t+b)%10+(t+upper)%10;if(Math.floor((t+upper)/10)===0&&9<=s&&s<=14){ts.push({b,s,t,upper});if(!selectedT(b,t))bad.push({b,s,t,upper});}
 }
 for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let n=0;n<2;n++)for(let u=0;u<19;u++)for(let t=0;t<19;t++)for(let upper=0;upper<2;upper++)
  if(n===Math.floor((u+upper)/10)&&t+10*Math.floor((u+c)/10)===u+1+5*b+n&&selectedT(b,t)){fs.push({b,c,n,u,t,upper});if(!selectedF(b,c,u))bad.push({b,c,n,u,t,upper});}
 add("two finite scalar implications with original reverse carries",!bad.length&&eq(ts,x.scalar_preparation.t_cases)&&eq(fs,x.scalar_preparation.frontier_cases),{t_cases:ts.length,frontier_cases:fs.length});
 const center=[];for(let b=0;b<2;b++)for(let c=0;c<2;c++){const u=1+5*b+9*c,n=c,t=u+1+5*b+n-10*Math.floor((u+c)/10);center.push({b,c,u,n,t});}
 add("width13 shared-center contradiction",center.every(r=>r.t===2+10*r.b&&!selectedT(r.b,r.t)),{center});
 const originalRows=[...x.original_accepted_comparison.base106,x.original_accepted_comparison.upper];
 const known=new Map(originalRows.map(r=>[r.module,r])),accepted=new Map(closure.accepted_providers.map(r=>[r.module,r]));
 add("107 exact original accepted identities",accepted.size===107&&closure.accepted_providers.every(r=>{const old=known.get(r.module);return old&&pin(r.source,old.source)&&pin(r.object,old.object)&&eq(r.imports,old.imports);}));
 const pending=closure.pending_dependencies;
 add("one explicitly pending shared-cut source",pending.length===1&&pending[0].module===dep.full_supplier_sources.SharedCuts.module&&pin(pending[0].source,H(x.shared_cuts.source))&&pending[0].object===null);
 const map=new Map([...closure.accepted_providers,...pending].map(r=>[r.module,r])),seen=new Set(),active=new Set(),holes=[],cycles=[];
 function dfs(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const i of r.imports)if(i!=="Std"&&i!=="Lean")dfs(i);active.delete(m);seen.add(m);}
 closure.direct_imports.forEach(dfs);
 add("complete108-node reachable dependency closure",seen.size===108&&!holes.length&&!cycles.length&&eq(closure.direct_imports,dep.direct_imports),{nodes:seen.size,holes,cycles});
 const refiner=source.slice(source.indexOf("theorem same_witness_selected_seventh"));
 add("supplied witness is returned unchanged",refiner.includes("have kept := history")&&refiner.includes("exact ⟨kept,wide,sourceWide,sLower,small,tCases,fCases⟩")&&!refiner.includes("actual_six_predecessor")&&!refiner.includes("selected_t_step")&&!refiner.includes("selected_frontier_step"));
 add("two SAME complete maps consumed for seventh emissions",refiner.includes("tJoin 6 (by omega)")&&refiner.includes("fJoin 6 (by omega)")&&refiner.includes("fAd.2.2.2.1 5")&&refiner.includes("rw [carryIndex,fLow6] at nEq"));
 add("original physical upper and bound remain explicit callers",api.endpoints[1].raw_type.includes("(upper : DecimalDigits.carry (columnSum d W) (W-6)=1)")&&api.endpoints[1].raw_type.includes("(small : columnSum d W 6≤14)"));
 add("zero native/host/ref actions",x.scope.native_invocations===0&&x.scope.host_probes===0&&x.scope.ref_mutations===0);
 return {schema:"root95-s9-incoming-author-preparation-v1",status:failures.length?"SOURCE_API_OBJECTION":"SOURCE_ONLY_UNCOMPILED_PREPARATION_PASS",passed:checks.filter(r=>r.ok).length,failed:failures.length,checks,failures,source:H(source),audit:H(audit),accepted_provider_count:107,pending_dependency_count:1,native_invocations:0,host_probes:0,accepted_provider_replays:0,p196_resolved:false};
};
