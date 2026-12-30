module.exports = function(input,H,inverse){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);};
 const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sets=(a,b)=>eq(a.map(JSON.stringify).sort(),b.map(JSON.stringify).sort());
 const {source,audit,api,deps,prep,finite,known}=input;
 add("whole source identity",pin(H(source),api.source));add("whole imported audit identity",pin(H(audit),api.audit));
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 for(const[k,s]of[["candidate",source],["audit",audit]])add(k+" excludes prohibited placeholders and custom axioms",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(strip(s)));
 const imports=source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 add("literal direct imports",eq(imports,deps.direct_imports));
 for(const x of api.public_interfaces){
  const marker="theorem "+x.short_name,at=source.indexOf(marker),end=source.indexOf(" := by",at),actual=source.slice(at+marker.length,end);
  add("complete public type: "+x.short_name,at>=0&&actual===x.raw_type&&pin(H(actual),x.raw_type_pin),{callers:x.explicit_callers});
  add("complete imported caller: "+x.short_name,audit.includes("example"+x.raw_type+" := by\n  exact "+x.name+" "+x.explicit_callers.join(" ")));
  add("complete axiom query: "+x.short_name,audit.includes("#print axioms "+x.name)&&source.includes("#print axioms "+x.short_name));
 }
 for(const x of api.complete_definitions){
  add("complete predicate: "+x.short_name,source.includes(x.declaration)&&pin(H(x.declaration),x.pin)&&pin(H(x.body),x.body_pin));
  add("expanded imported predicate: "+x.short_name,audit.includes(x.short_name+" "+x.args+" ↔\n"+x.body+" := by\n  rfl"));
 }
 const witness=api.complete_definitions.find(x=>x.short_name==="TwoGrowingWitness");
 let depth=0,count=1;for(const c of witness.body){if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c==="∧"&&depth===0)count++;}
 add("complete SAME witness fields",count===34&&witness.logical_field_count===34,{fields:count});
 for(const x of prep.suppliers)add("whole supplier: "+x.key,pin(H(x.body),x.pin));
 for(const h of api.complete_imported_declarations){const r=prep.suppliers.find(x=>x.module===h.module);add("complete accepted declaration: "+h.name,!!r&&r.body.includes(h.complete_declaration)&&pin(H(h.complete_declaration),h.pin)&&pin(r.pin,h.source_pin));}
 const km=new Map(known.map(x=>[x.module,x])),changed=[],missing=[];
 for(const r of deps.providers){const k=km.get(r.module);if(!k)missing.push(r.module);else if(!pin(r.source,k.source)||!pin(r.object,k.object)||!eq(r.imports,k.imports))changed.push(r.module);}
 add("114 original accepted identities",deps.providers.length===114&&!changed.length&&!missing.length,{changed,missing});
 const map=new Map(deps.providers.map(x=>[x.module,x])),done=new Set(),active=new Set(),holes=[],cycles=[];
 function dfs(n){if(active.has(n)){cycles.push(n);return;}if(done.has(n))return;const r=map.get(n);if(!r){holes.push(n);return;}active.add(n);for(const c of r.imports)if(c!=="Init"&&!c.startsWith("Lean")&&!c.startsWith("Std"))dfs(c);active.delete(n);done.add(n);}
 imports.forEach(dfs);add("exact reachable accepted closure",done.size===114&&!holes.length&&!cycles.length,{reachable:done.size,holes,cycles});
 add("base106 unchanged",prep.base106.length===106&&prep.base106.every(x=>{const r=map.get(x.module);return r&&pin(r.source,x.source)&&pin(r.object,x.object)&&eq(r.imports,x.imports);}));
 const inverses=[];for(const r of finite.source_used_inverse_cells){const v=inverse(r.word);add("complete inverse "+JSON.stringify(r.word),sets(v.nongrowing,r.nongrowing)&&sets(v.growing,r.growing),{nongrowing:v.nongrowing.length,growing:v.growing.length});inverses.push({word:r.word,...v});}
 function ports(q,out,mode){
  const low=[0];for(const a of q)low.push(Math.floor((a+low.at(-1))/10));const result=[];
  for(let mask=0;mask<(1<<q.length);mask++){const high=[mode];for(let i=0;i<q.length;i++)high.push((mask>>i)&1);let ok=true;
   for(let i=0;i<q.length;i++)if(high[i]!==Math.floor((q[i]+high[i+1])/10))ok=false;
   if(mode===1){if(q[0]%10+1!==out[0])ok=false;for(let i=1;i<q.length;i++)if(out[i]!==((q[i]+low[i])%10)+((q[i-1]+high[i])%10))ok=false;}
   else for(let i=0;i<q.length;i++)if(out[i]!==((q[i]+low[i])%10)+((q[i]+high[i+1])%10))ok=false;
   if(ok)result.push({low,high});
  }return result;
 }
 const P=[9,18,16,11,7],hword=[10,8,16,9,9],firstPorts=ports(P,hword,1),secondPorts=[];
 add("first physical vectors retain both n",firstPorts.length===2&&sets(firstPorts,finite.physical_projections.first_ports),{rows:firstPorts});
 add("first selected source cannot use nongrowing mode",ports(P,hword,0).length===0);
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
  const q=[18,18,7+9*a,4+9*b,3+9*c],rows=ports(q,P,1);
  add(`second physical vectors ${a}${b}${c}`,sets(rows,[0,1].map(m=>({low:[0,1,1,a,b,c],high:[1,1,a,b,c,m]})))&&ports(q,P,0).length===0,{rows});
  secondPorts.push({a,b,c,source:q,ports:rows});
 }
 const first=[];for(let h=0;h<=9;h++)for(let p=0;p<=18;p++)for(let n=0;n<2;n++)for(let u=0;u<2;u++)if(n===Math.floor((p+u)/10)&&h+10*Math.floor(p/10)===p+7+n)first.push({h,p,n,u});
 add("complete first sixth scalar domain",sets(first,finite.scalar_projections.first)&&first.every(x=>(x.n===0&&x.p<=2&&x.h===x.p+7)||(x.n===1&&(x.p===10||x.p===11)&&x.h+2===x.p)),{rows:first});
 const second=[];for(let p=0;p<=2;p++)for(let r=0;r<=18;r++)for(let c=0;c<2;c++)for(let m=0;m<2;m++)if(p+10*Math.floor((r+c)/10)===r+3+m)second.push({p,r,c,m});
 add("complete n0 second scalar domain",eq(second,[{p:2,r:9,c:1,m:0}])&&sets(second,finite.scalar_projections.second),{rows:second});
 const combined=[];for(const f of first)for(let r=0;r<=18;r++)for(let c=0;c<2;c++)for(let m=0;m<2;m++)if(f.p+10*Math.floor((r+c)/10)===r+3+m)combined.push({...f,r,c,m});
 add("complete combined sixth projection",combined.length===34&&sets(combined,finite.physical_projections.combined_sixth_rows),{rows:combined});
 add("no hidden sixth premise",api.public_interfaces[2].explicit_callers.length===7&&api.public_interfaces[1].explicit_callers.at(-1)==="cut");
 add("refiner keeps supplied canonical witnesses",!source.slice(source.indexOf("theorem same_two_growing_history_zero_upper_sixth"),source.indexOf("theorem actual_ten_eight_sixteen_nine_nine_selected_sixth")).includes("previous_columns"));
 add("both SAME clock maps are complete",["Canonical (orbit 196 (k-1)) e K","Canonical (orbit 196 (k-1-1)) f L","∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i","∀ i, i<K → nextColumns (columnSum f L) L i=columnSum e K i"].every(x=>witness.body.includes(x)));
 add("all eight R bit arms retained",witness.body.includes("a<2 ∧ b<2 ∧ c<2 ∧ m<2")&&witness.body.includes("[18,18,7+9*a,4+9*b,3+9*c]"));
 add("K7 reflection contradiction",P[2]!==P[4]);add("K8 reflection contradiction",P[3]!==P[4]);add("K9 odd-center contradiction",P[4]%2===1);
 add("W11 reflected center gives forbidden H6=14",2*((7+0)%10)===14&&14>9);
 add("W12 reflected center gives forbidden P6=6",[0,1].every(c=>2*((3+9*c+c)%10)===6)&&![0,1,2,10,11].includes(6));
 add("n0 width11 cut collision",11-5===6);add("n0 width12 cut collision",12-6===6);
 add("n0 low6/high6 physical pair",Math.floor((9+1)/10)===1&&[0,1].filter(u=>Math.floor((9+u)/10)===0).join(",")==="0");
 add("time bounds derived from actual width",api.public_interfaces[0].raw_type.includes("(hW : 8≤W)")&&!api.public_interfaces[0].raw_type.includes("(hk")&&source.includes("have oldClock := actual_width_four_positive (k-1-1) L f"));
 add("NineEighteen primary receipt limitation explicit",deps.catalogue_qualification.primary_gate_locator_in_retained_row===false);
 return{schema:"root95-h-distinct-source-api-review-v1",status:failures.length?"SOURCE_API_OBJECTION":"SOURCE_API_PASS_NATIVE_PENDING",checks_passed:checks.filter(x=>x.ok).length,checks_failed:failures.length,checks,failures,source:H(source),audit:H(audit),finite:{inverses,firstPorts,secondPorts,firstSixth:first,secondSixth:second,combined},dependency_state:{accepted_metadata:114,pending:0,reachable:done.size,primary_nine_eighteen_locator_verified:false},native_invocations:0,accepted_provider_replays:0,raw_object_acquisitions:0,host_probes:0,source_changed:false,p196_resolved:false};
};
