function compareCacheTraceRepairSource(oldSource,newSource,edgeSource,prefixSource,oldInventory,newInventory,resource,oldPlan,H){
 const records=[],C=(id,pass,detail)=>records.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const spans=s=>{const a=[...s.matchAll(/^(?:(private)\s+)?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_'.]+)/gm)];return a.map((m,i)=>({name:m[3],kind:m[2],private:!!m[1],index:m.index,text:s.slice(m.index,a[i+1]?.index??s.length)}));};
 const old=spans(oldSource),neu=spans(newSource),changed=new Set(["checked_return_id","checked_edge_cache_call"]);
 C("same 31 declaration headers",old.length===31&&neu.length===31&&JSON.stringify(old.map(x=>[x.name,x.kind,x.private]))===JSON.stringify(neu.map(x=>[x.name,x.kind,x.private])));
 const statements=[];
 for(let i=0;i<old.length;i++){
  const a=old[i],b=neu[i];
  if(a.kind==="theorem"){const at=a.text.indexOf(":="),bt=b.text.indexOf(":=");C("unchanged theorem statement "+a.name,at>=0&&bt>=0&&a.text.slice(0,at)===b.text.slice(0,bt));if(!a.private)statements.push({name:a.name,full_type:a.text.slice(0,at).trimEnd(),...H.pinText(a.text.slice(0,at))});}
  if(!changed.has(a.name))C("unchanged declaration bytes "+a.name,a.text===b.text);
 }
 C("exactly two changed declaration bodies",JSON.stringify(old.filter((x,i)=>x.text!==neu[i].text).map(x=>x.name))===JSON.stringify([...changed]));
 C("all 21 data declarations unchanged",old.filter(x=>x.kind!=="theorem").length===21&&old.filter(x=>x.kind!=="theorem").every(a=>a.text===neu.find(b=>b.name===a.name).text));
 C("four public statements retained",statements.length===4);
 C("one unchanged direct import",JSON.stringify(oldSource.match(/^import .*$/gm))===JSON.stringify(newSource.match(/^import .*$/gm))&&newSource.match(/^import .*$/gm).length===1);
 C("namespace and elaboration options unchanged",JSON.stringify(oldSource.match(/^(namespace |end |set_option ).*$/gm))===JSON.stringify(newSource.match(/^(namespace |end |set_option ).*$/gm)));
 C("four unchanged axiom query lines",JSON.stringify(oldSource.match(/^#print axioms .*$/gm))===JSON.stringify(newSource.match(/^#print axioms .*$/gm))&&newSource.match(/^#print axioms .*$/gm).length===4);
 C("no source proof escape introduced",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b/.test(newSource));
 C("first repair reduces exact cached condition before exact",newSource.includes("    simp only [returnedId, if_pos hcached]\n    exact h"));
 C("original broad unfolding at failed site removed",!newSource.includes("    simpa only [returnedId, if_pos hcached, acceptanceId, Request.key,\n      wordKey] using h"));
 C("second repair proves local projection by reflexivity",newSource.includes("      have hmarkedProjection :\n          forgetValues (markedCache cache event.edge) =\n            markEdge (forgetValues cache) event.edge := rfl\n      simp only [hprojection, hmarkedProjection]"));
 C("local projection is not a new theorem premise",!statements.some(x=>x.full_type.includes("hmarkedProjection")));
 C("accepted request key equation exact",edgeSource.includes("def Request.key (w : Request) : List Nat × Option Nat :=\n  wordKey w.reversedLetters w.slot"));
 C("accepted acceptance ID equation exact",edgeSource.includes("def acceptanceId (pool : PhysicalKey → Nat) (w : Request) : Nat :=\n  pool (.accept (letters w.reversedLetters) (nativeCenter w.slot))"));
 C("accepted word key equation exact",prefixSource.includes("def wordKey (rev : List (Fin 19)) (slot : Fin 11) :\n    List Nat × Option Nat :=\n  (letters rev, nativeCenter slot)"));
 C("accepted abstract mark equation exact",edgeSource.includes("def markEdge (cache : Cache) (e : Edge) : Cache :=\n  { cache with implications := e.key :: cache.implications }"));
 C("numeric mark and projection definitions unchanged",neu.find(x=>x.name==="markedCache").text===old.find(x=>x.name==="markedCache").text&&neu.find(x=>x.name==="forgetValues").text===old.find(x=>x.name==="forgetValues").text);
 C("all 34 exact accepted inventory rows unchanged",oldInventory.modules.length===34&&newInventory.modules.length===34&&JSON.stringify(newInventory.modules)===JSON.stringify(oldInventory.modules));
 for(const m of oldInventory.modules)C("same full imported pair "+m.module,JSON.stringify(newInventory.modules.find(x=>x.module===m.module))===JSON.stringify(m));
 C("only target source inventory pin changes",newInventory.source_sha256===H.pinText(newSource).sha256&&newInventory.source_bytes===H.pinText(newSource).bytes&&newInventory.accepted_dependency_modules===34&&newInventory.required_dependency_modules===34&&newInventory.prospective_total_module_closure===35);
 C("same direct import inventory",JSON.stringify(newInventory.direct_p196_imports)===JSON.stringify(oldInventory.direct_p196_imports));
 for(const [key,oldkey]of [["timeout_seconds","first_timeout_seconds"],["address_space_limit_bytes","address_space_limit_bytes"],["lean_threads","lean_threads"],["stack_kib","stack_kib"],["warnings_fatal","warnings_fatal"]])C("unchanged reviewed resource "+key,resource[key]===oldPlan[oldkey]);
 C("source preparation does not authorize a run",resource.execution_authorized===false&&resource.future_compile_receipt===null&&resource.future_object===null&&resource.compile_calls===0&&resource.proof_calls===0);
 return{schema:"p196-native-acceptance-cache-trace-elaboration-repair1-new-source-comparisons-v1",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,all_checks_pass:records.every(x=>x.pass),records,declaration_count:31,data_declarations_unchanged:21,theorem_statements_unchanged:10,unchanged_declaration_blocks:29,public_endpoint_count:4,public_statements:statements,changed_bodies:[...changed],subject_compiler_calls:0,proof_calls:0,old_validator_replays:0,source_status:"UNCOMPILED",actual_resource_benefit:null};
}
