module.exports = function(x,H){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const a={name,ok:!!ok,...detail};checks.push(a);if(!ok)failures.push(a);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob);
 const auditPin=(a,b)=>a.bytes===b.bytes&&(a.git_blob??a.blob)===(b.git_blob??b.blob)&&(b.sha256===undefined||a.sha256===b.sha256);
 const {source,audit,api,closure,sourceMap,knownAccepted,knownPending,directParents}=x;
 add("whole source",pin(H(source),api.source));add("whole audit",pin(H(audit),api.audit));
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 for(const[k,s]of[["source",source],["audit",audit]])add(k+" no forbidden proof placeholders/custom axioms",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(strip(s)));
 add("four exact direct imports",eq(source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7)),closure.direct_imports));
 for(const e of api.endpoints){
  const mark="theorem "+e.short_name,at=source.indexOf(mark),end=source.indexOf(" := by",at),raw=source.slice(at+mark.length,end);
  add("full public type "+e.short_name,raw===e.raw_type&&pin(H(raw),e.raw_type_pin),{callers:e.caller_order});
  add("complete literal imported caller "+e.short_name,audit.includes("example"+raw+" := by\n  exact "+e.short_name+" "+e.caller_order.join(" ")));
  add("complete axiom query "+e.short_name,audit.includes("#print axioms "+e.short_name));
 }
 for(const d of api.complete_definitions){
  add("full defining source "+d.name,sourceMap[d.namespace].includes(d.declaration)&&pin(H(d.declaration),d.pin));
  add("full expanded imported predicate "+d.name,audit.includes(d.short_name+" "+d.args+" ↔\n("+d.body+") := Iff.rfl"));
 }
 for(const e of api.complete_used_parent_interfaces)add("full used parent type "+e.name,sourceMap[e.module].includes(e.declaration)&&pin(H(e.raw_type),e.raw_type_pin),{callers:e.caller_order});
 for(const r of directParents)add("direct parent original source "+r.module,pin(H(sourceMap[r.module]),r.source));
 const ret=api.parent_body_retention,defs=api.complete_definitions;
 const newM=defs.find(x=>x.short_name==="SelectedFiveGrowingAttachedHistory"),oldM=defs.find(x=>x.short_name==="SelectedFiveGrowingFifthRestrictedHistory");
 add("entire FifthBit body exact before the sole additive condition",oldM.body===ret.fifth_parent_body&&newM.body===oldM.body+ret.fifth_appended_conjunction);
 const newR=defs.find(x=>x.short_name==="AttachedSelectedAZeroCOneHistory"),oldR=defs.find(x=>x.short_name==="SelectedAZeroCOneHistory");
 let forward=oldR.body,reverse=newR.body;
 for(const ins of ret.fork_insertions){add("unique existing branch attachment: "+ins.old.trim(),forward.split(ins.old).length===2&&reverse.split(ins.replacement).length===2);forward=forward.replace(ins.old,ins.replacement);reverse=reverse.replace(ins.replacement,ins.old);}
 add("R body exactly recovered in both directions",forward===newR.body&&reverse===oldR.body&&ret.fork_parent_body===oldR.body);
 add("same original R witness at k-1 with derived width guard",source.includes("(k-1) K e (Nat.le_trans (by decide : 6≤9) sourceRoom) earlier selectedWord"));
 add("same H witness at k-4 with original own width8",source.includes("(k-4) L h hRoom hcan hWord cut"));
 add("same B witness at k-3 with derived own width6",source.includes("(k-3) L b (Nat.le_trans (by decide : 6≤8) bRoom) bcan bWord"));
 add("H cut extracted from retained physical high vector",source.includes("congrArg (fun xs : List Nat => xs.getD 5 0) hHigh")&&source.includes("change DecimalDigits.carry (columnSum h L) (L-5)=0 at cut"));
 add("both branch records copied before destructuring",source.includes("have retainedFourth := fourth")&&source.includes("have retainedThird := third"));
 add("whole fourth/third records returned unchanged",source.includes("Or.inl ⟨middle,h,L,third,retainedFourth,hcan,attached⟩")&&source.includes("Or.inr ⟨b,L,n,nBit,retainedThird,nEqual,bcan,attached⟩"));
 add("no explicit predecessor reselection in attachment",!/(previous_columns|canonical_exists)/.test(strip(source)));
 add("H incoming n never equated with outer M1 n",!source.includes("n=0")||source.includes("(s=1 → c=0 → n=0)"));
 const selected=[];let bZero=0;
 for(let s=0;s<2;s++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let n=0;n<2;n++){
  const old=(s!==1||b===0)&&(a!==1||b===0)&&(b!==1||c===1)&&(s!==1||b<=c)&&(s!==1||c!==0||n===0);
  if(!old)continue;if(b===0)bZero++;else selected.push({s,a,b,c,n,word:[14,18,2+9*a,8+9*b,5+4*s+9*c]});
 }
 add("all retained b1 bit assignments select exact R",selected.length===2&&selected.every(r=>r.s===0&&r.a===0&&r.c===1&&eq(r.word,[14,18,2,17,14])),{selected,b_zero_assignments_retained:bZero});
 add("both outer n values remain in b1 arm",eq(selected.map(r=>r.n),[0,1]));
 const ak=new Map(knownAccepted.map(r=>[r.module,r])),pk=new Map(knownPending.map(r=>[r.module,r])),ac=[],pc=[];
 for(const r of closure.accepted_providers){const k=ak.get(r.module);if(!k||!pin(k.source,r.source)||!pin(k.object,r.object)||!eq(k.imports,r.imports))ac.push(r.module);}
 for(const r of closure.pending_providers){const k=pk.get(r.module);if(!k||!pin(k.source,r.source)||!auditPin(k.audit,r.audit)||!eq(k.imports,r.imports))pc.push(r.module);}
 add("117 exact inherited accepted identities",closure.accepted_providers.length===117&&!ac.length,{changes:ac});
 add("12 exact inherited pending source/audit/import identities",closure.pending_providers.length===12&&!pc.length,{changes:pc});
 add("pending status not relabeled accepted",closure.pending_providers.every(r=>/PENDING|UNCOMPILED/.test(r.status)&&!r.object));
 const map=new Map([...closure.accepted_providers,...closure.pending_providers].map(r=>[r.module,r])),seen=new Set(),active=new Set(),holes=[],cycles=[],edges=[];
 function dfs(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const n of r.imports){edges.push([m,n]);if(n!=="Lean"&&n!=="Std")dfs(n);}active.delete(m);seen.add(m);}
 closure.direct_imports.forEach(dfs);add("exact129-node 210-edge graph",seen.size===129&&edges.length===210&&!holes.length&&!cycles.length,{nodes:seen.size,edges:edges.length,holes,cycles});
 add("later H/R refinement not silently imported",!closure.pending_providers.some(r=>/EighteenEighteenSelectedFiveExclusions|TenEightSixteenNineNineBitRefinement/.test(r.module)));
 return{schema:"root95-m1-attached-distinct-review-v1",status:failures.length?"SOURCE_API_OBJECTION":"SOURCE_API_PASS_NATIVE_PENDING",passed:checks.filter(x=>x.ok).length,failed:failures.length,checks,failures,source:H(source),audit:H(audit),scalar_bit_assignments:selected,omitted_secondary_audit_hashes:closure.pending_providers.filter(r=>r.audit.sha256===undefined).map(r=>({module:r.module,original_complete_pin:pk.get(r.module).audit})),native_invocations:0,accepted_provider_replays:0,raw_object_acquisitions:0,host_probes:0,p196_resolved:false};
};
