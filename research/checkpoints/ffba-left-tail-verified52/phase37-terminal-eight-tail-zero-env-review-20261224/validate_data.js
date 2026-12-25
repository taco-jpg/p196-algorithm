function validateTailZero(files,core,sha256,utf8) {
 const checks=[],at=n=>files.find(f=>f.path===n);function check(name,v){checks.push({name,passed:!!v});if(!v)throw new Error(name);}
 check("10 unique exact paths",files.length===10&&new Set(files.map(f=>f.path)).size===10);
 for(const f of files){check(f.path+" exact bytes",utf8(f.text).length===f.bytes&&f.bytes===f.tree_size);check(f.path+" exact SHA256",sha256(f.text)===f.sha256);}
 const m=JSON.parse(at("manifest.json").text),registry=JSON.parse(at("endpoint_registry.json").text),reg=registry.PhaseThirtySevenTailZero,source=at("RootEightPhaseThirtySevenTailZero.lean"),accepted=new Map(core.pairs.map(p=>[p.module,p]));
 check("source pin",source.sha256===m.source_sha256&&source.bytes===m.source_bytes);
 check("accepted context439",m.accepted_context===439&&core.pairs.length===439);
 check("source-only outside30",m.outside_completion30===true&&m.status==="SOURCE_COMPLETE_INDEPENDENT_REVIEW_AND_OWN_GATES_PENDING"&&!accepted.has(m.module));
 check("exact imports",JSON.stringify([...source.text.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]))===JSON.stringify(m.imports));
 check("registry exact group",Object.keys(registry).length===1&&Object.keys(registry)[0]==="PhaseThirtySevenTailZero");
 check("registry module",JSON.stringify(reg.modules)===JSON.stringify([m.module]));
 check("registry endpoint order",JSON.stringify(reg.endpoints)===JSON.stringify(m.endpoints));
 for(const endpoint of m.endpoints){const name=endpoint.split(".").at(-1);check(endpoint+" declaration",source.text.includes("theorem "+name+"\n"));check(endpoint+" print",source.text.includes("#print axioms "+name+"\n"));check(endpoint+" owner",reg.endpoint_modules[endpoint]===m.module);}
 check("Accounting namespace",source.text.includes("N76UniformCapAccounting"));
 check("explicit source options",source.text.includes("set_option autoImplicit false")&&source.text.includes("set_option Elab.async false"));
 check("no unsafe or placeholder proofs",!/\b(sorry|admit|unsafe|native_decide)\b/.test(source.text)&&!/^axiom\s|#eval|run_tac/m.test(source.text));
 for(const s of [...m.direct_accepted_tuples,...m.support_tuples]){
  const p=accepted.get(s.module),f=at("dependencies/"+s.module.split(".").at(-1)+".lean.txt");
  check(s.module+" accepted tuple",p&&p.source_sha256===s.source_sha256&&p.object_sha256===s.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(s.imports));
  check(s.module+" source snapshot",f&&f.sha256===s.source_sha256);
 }
 const domain=at("dependencies/DomainData.lean.txt").text;
 function existingLiteral(name){const start=domain.indexOf("private def "+name+" : List (List Nat) := ")+("private def "+name+" : List (List Nat) := ").length,end=domain.indexOf("\n]\n",start);if(start<20||end<start)throw new Error("Missing literal "+name);return JSON.parse(domain.slice(start,end+2));}
 const f38=existingLiteral("forward0")[38],b38=existingLiteral("backward0")[38],row=f38.filter(x=>b38.includes(x));
 check("existing accepted literal D38=[8]",JSON.stringify(row)==="[8]");
 check("actual trace full consumed17 equation",at("dependencies/RootEightPhaseThirtyEightPhysical.lean.txt").text.includes("[8+exitCarry (Q 37) 1]=17::Q 38)"));
 check("full tail conclusion retained",source.text.includes("W=N152CarrySeparation.NeutralRunInverse.aligned T 0 0++[8]"));
 return {schema:"p196-phase37-tail-zero-independent-data-checks/v1",status:"PASS_CLOUD_SOURCE_BINDINGS_AND_API_SHAPES",check_count:checks.length,checks,existing_literal_row38:{forward:f38,backward:b38,admissible:row,scope:"Read the single already accepted literal index38; no domain generation, propagation or numerical census."},calls:{native:0,compiler:0,checker:0,numeric_query:0,intake:0,object_read:0,accepted_replay:0}};
}
