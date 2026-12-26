function checkOriginalPool(X,H){
 const checks=[],ok=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 const C=x=>Array.isArray(x)?x.map(C):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,C(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b)),bytes=s=>unescape(encodeURIComponent(s)).length;
 const {manifest:m,commit:c,source:s,request:q,inventory:v,base,endpoint:e,contract:k,api,report,raws}=X;
 ok("exact source commit",c.sha==="77ee8d5a5da482b5d5ec58fd8c99d77c4d7580af");
 ok("one parent",c.parents.length===1&&c.parents[0].sha==="c3f97088dea0d1ce8c940561c39e76b869dc8f1a");
 ok("40 paths",m.file_count===40&&m.files.length===39&&c.files.length===40&&new Set(m.files.map(x=>x.path)).size===39);
 for(const f of m.files){ok("git "+f.path,c.files.some(g=>g.filename===m.prefix+"/"+f.path&&g.sha===f.git_blob));if(typeof raws[f.path]==="string"){ok("hash "+f.path,H(raws[f.path])===f.sha256);ok("size "+f.path,bytes(raws[f.path])===f.bytes);}}
 ok("manifest identity",c.files.some(f=>f.filename===m.prefix+"/source_manifest.json"&&f.sha==="be3db064dfd5e88a12169edd9054001ad512fb75"));
 ok("source7758",bytes(s)===7758&&H(s)==="ba68556396cafdc1f32da8734ca113b3ccb386b75e1b2e79623cc5bc77aa8599");
 ok("request source",q.source.sha256===H(s)&&q.source.bytes===bytes(s));
 ok("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
 const imports=s.split("\n").filter(t=>t.startsWith("import ")).flatMap(t=>t.slice(7).trim().split(/\s+/));
 ok("direct imports",eq(imports,v.direct_p196_imports));
 ok("module",q.module===v.module&&q.module===e.module&&q.module===k.module);
 ok("declaration counts",(s.match(/^theorem /gm)||[]).length===2&&(s.match(/^(?:noncomputable )?def /gm)||[]).length===4&&(s.match(/^#print axioms /gm)||[]).length===2);
 const ns="Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool.OriginalAssignment";
 ok("namespace",s.includes("namespace "+ns+"\n")&&s.includes("end "+ns+"\n"));
 for(const t of e.endpoints){const a=s.indexOf("theorem "+t.name+" "),b=s.indexOf(" := by",a);ok("statement "+t.name,a>=0&&b>a&&s.slice(a,b).trim()===t.full_type);ok("qualification "+t.name,t.qualified_name===ns+"."+t.name);ok("audit "+t.name,s.includes("#print axioms "+t.name+"\n"));}
 ok("two endpoints",eq(e.qualified_endpoints,k.endpoint_names)&&e.endpoint_count===2&&q.endpoint_count===2);
 const by=new Map(v.modules.map(x=>[x.module,x]));ok("86 plus3",base.modules.length===86&&v.modules.length===89&&by.size===89);
 for(const r of base.modules)ok("retained "+r.module,eq(r,by.get(r.module)));
 const seen=new Set(),todo=[...imports];while(todo.length){const n=todo.pop();if(seen.has(n))continue;ok("node "+n,by.has(n));seen.add(n);for(const dep of by.get(n).direct_p196_imports){ok("edge "+n+" -> "+dep,by.has(dep));todo.push(dep);}}
 ok("exact closure",seen.size===89&&!by.has(v.module)&&v.prospective_import_module_count===89&&v.prospective_total_module_closure===90);
 ok("87 available",v.modules.filter(r=>typeof r.object==="string"&&r.object_sha256&&r.object_bytes>0).length===87&&v.available_accepted_source_object_pairs===87);
 ok("88 source-bound",v.accepted_source_bound_import_modules===88);
 const rules="P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules",sem="P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics",pool="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge";
 ok("pending exact",eq(v.pending_import_modules,[pool])&&eq(v.pending_new_original_objects,[pool])&&eq(v.missing_original_object_carriers,[rules]));
 for(const f of ["object_git_blob","object_sha256","object_bytes"]){ok("Rules absent "+f,by.get(rules)[f]===null);ok("Pool absent "+f,by.get(pool)[f]===null);}
 ok("Pool no acceptance",by.get(pool).actual_strict_acceptance===null&&by.get(pool).actual_full_acceptance===null);
 ok("accepted report",report.status==="passed"&&report.phases.build.status==="passed"&&report.phases.kernel_replay.status==="passed"&&report.phases.kernel_replay.incomplete_count===0&&report.toolchain==="leanprover/lean4:v4.19.0");
 for(const n of [rules,sem]){ok("accepted source "+n,report.source_modules_sha256[n]===by.get(n).source_sha256);ok("accepted key "+n,report.phases.kernel_replay.accepted_module_keys[n]===by.get(n).accepted_module_key);}
 for(const rec of api.exact_parent_source_records){const f=m.files.find(x=>x.git_blob===rec.source.git_blob&&typeof raws[x.path]==="string");ok("API available "+rec.symbol,!!f);const raw=raws[f.path];ok("API declaration "+rec.symbol,raw.includes(rec.snippet));ok("API snippet "+rec.symbol,H(rec.snippet)===rec.snippet_sha256);ok("API source "+rec.symbol,H(raw)===rec.source.sha256&&bytes(raw)===rec.source.bytes);}
 ok("source only",q.source_only===true&&q.execution_authorized===false&&k.source_only===true&&k.execution_authorized===false);
 for(const obj of [q,k])for(const f of ["compile_calls","checker_calls","proof_calls"])ok("zero "+f,obj[f]===0);
 for(const f of ["actual_object","actual_compile_receipt","actual_official_receipt"])ok("target absent "+f,k[f]===null);
 ok("canonical fixedpoint",s.includes("liftRc, index.property, decide_eq_true_eq"));
 ok("same original assignment",s.includes("NativeCNF.truthAssignment (NativeCNF.Meaning M (liftRc rc) x) ∘ label"));
 ok("same label exact coverage",s.includes("(hcoverage : cnf.relabel label = rules.map NativeCNF.Rule.clause)"));
 ok("explicit quotient support only",s.includes("(hcuts : CutSupport M rc)")&&!s.includes("CutSupport M (liftRc rc)"));
 ok("bounded step transport",s.includes("((booleanOfDFA_step M a letter.val letter.isLt).symm.trans hequal)"));
 return {status:"PASS_METADATA_AND_SOURCE_BOUNDARY",count:checks.length,checks,source_only:true,compiler_calls:0,checker_calls:0,proof_calls:0};
}
