function reviewActualIncomingMetadata(input,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,ck=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);};
 const text=input.source.text,api=input.api.records,finite=new Map(input.finiteDeclarations.map(r=>[r.name,r]));
 ck("42-complete-APIs",api.length===42);
 for(const r of api){const src=input.sourceMap[r.source.git_blob];ck("api-source:"+r.name,!!src&&pe(src.pin,r.source));ck("api-full-declaration:"+r.name,src.text.includes(r.full));ck("api-full-pin:"+r.name,pe(H.pin(r.full),r.full_pin));ck("api-type-pin:"+r.name,pe(H.pin(r.type),r.type_pin));ck("api-body-pin:"+r.name,r.body===null?r.body_pin===null:pe(H.pin(r.body),r.body_pin));if(finite.has(r.name)&&r.module.startsWith("P196.W20ScalarT240.Terminal21TenOneSixNineCut"))ck("closed-finite-api:"+r.name,r.full===finite.get(r.name).full);}
 const macro=input.api.retained_macro;
 ck("macro-complete",input.macro.text.includes(macro.full)&&pe(H.pin(macro.full),macro.pin)&&pe(input.macro.pin,macro.source));
 ck("macro-exact-private-target",pe(input.privateCrop.pin,macro.exact_private_target_source));
 ck("macro-presence-guard",macro.full.includes("unless (← Lean.getEnv).contains name do")&&macro.full.includes("return Lean.mkConst name"));
 ck("actual-head-complete",text.includes("  have actualHead (s k : Nat) (hs : s≤45) (hk0 : 0<k) (hk : k≤width)\n      (ports : headDomain (b+s)=headDomain s) :\n      headDigit ((Q s).take k)∈headDomain s := by\n    unfold headDigit\n    rw [crop s k 0 hs hk hk0]\n    have original := caps_head_domain width rows hc (b+s) (base_phase_lt240 b s hb hs)\n    change (Q s).getD 0 0∈headDomain (b+s) at original\n    rw [ports] at original\n    exact original"));
 ck("same-Q",text.includes("let Q (s : Nat) := rows.getD (b+s) []"));
 const ds=input.subjectDeclarations,body=ds[2].body;
 for(const [name,projection,value] of [["V","p.1",10],["K","p.2.1",1],["x","p.2.2.1",6],["y","p.2.2.2",9]])ck("actual-tuple-projection:"+name,body.includes("have h"+name+" : "+name+"="+value+" := congrArg (fun p : Nat × Nat × Nat × Nat => "+projection+") bad"));
 ck("exact-source21-supplier",body.includes("Terminal20TwelveForwardPrefix.caps_phase20_low_twelve_forward_tenth\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21"));
 ck("source21-conjunct",body.includes("have prefix21 : (Q 21).take 10=[9,5,13,6,8,7,9,13,12,V] := prior.2.2.1\n  rw [hV] at prefix21"));
 ck("full-preimage-call",body.includes("Terminal21TenOneSixNinePreimageActual.caps_phase21_ten_one_six_nine_preimage\n    width rows hc b hb hw12 prefix21 hK hx hy"));
 ck("derived27-full-call",body.includes("(Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21).1"));
 ck("final-composition",body.endsWith("exact caps_phase21_ten_one_six_nine_seed_impossible\n    width rows hc b hb hw12 unique.1 unique.2.1 prefix27 h36"));
 ck("two-exact-prints",eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ds.slice(1).map(d=>d.name)));
 const g=input.graph,all=[...g.original_records,...g.source_records],map=new Map(all.map(r=>[r.module,r])),seen=new Set(),active=new Set(),top=new Map(g.topological_order.map((m,i)=>[m,i]));
 function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;ck("no-cycle:"+m,!active.has(m));const r=map.get(m);ck("resolved:"+m,!!r);active.add(m);for(const n of r.imports)visit(n);active.delete(m);seen.add(m);}
 visit(g.root);ck("complete131-node-closure",seen.size===131&&map.size===131&&top.size===131);ck("graph90-originals41-sources",g.original_records.length===90&&g.source_records.length===41);
 for(const r of all)for(const d of r.imports.filter(n=>n.startsWith("P196.")))ck("topological:"+r.module+":"+d,top.get(d)<top.get(r.module));
 const pool=new Map(input.basisRows.map(r=>[r.module,r])),old=new Map(input.closedGeneric.new_sources.map(r=>[r.module,r]));
 for(const r of g.original_records){ck("original-record:"+r.module,eq(r.record,pool.get(r.module)));ck("original-imports:"+r.module,eq(r.imports,input.basisImports[r.module]));}
 for(const r of g.source_records){const src=input.sourceMap[r.source.git_blob];if(src){ck("graph-source-pin:"+r.module,pe(src.pin,r.source));ck("graph-source-imports:"+r.module,eq([...src.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),r.imports));}else{const x=old.get(r.module);ck("closed-generic-source:"+r.module,!!x&&pe(x.source,r.source));ck("closed-generic-imports:"+r.module,eq(x.imports,r.imports));}}
 for(const r of api){const row=map.get(r.module);ck("api-module-resolved:"+r.name,!!row);ck("api-module-attribution:"+r.name,(row.source?.sha256||row.record?.source?.sha256||row.record?.source_sha256)===r.source.sha256);}
 for(const f of input.packetFiles){const r=input.sourceMap[f.git_blob];ck("full-packet-leaf:"+f.path,!!r&&pe(r.pin,f)&&pe(H.pin(r.text),f));}
 ck("23-author-files",input.packetFiles.length===23);ck("not-invoked",input.status.status==="NOT_INVOKED"&&input.status.subject_invocations===0&&input.status.object===null&&!input.status.native_acceptance);
 ck("assembly-no-execution",input.assembly.model_calls===0&&input.assembly.selector_calls===0&&input.assembly.subject_invocations===0);
 return{checks,complete_called_API:api,retained_accessor:macro,complete_graph:g};
}
