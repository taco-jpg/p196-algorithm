function(H,nums,x){
 const clone=v=>JSON.parse(JSON.stringify(v)); const checks=[];function C(name,v){checks.push({name,pass:!!v});if(!v)throw Error(name);}
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const f=x.packet.files,p=JSON.parse(f["target_plan.provisional.json"]),binding=JSON.parse(f["BINDING.json"]),cl=JSON.parse(f["accepted367_closure.json"]),core=JSON.parse(f["core700.json"]),cat=JSON.parse(f["provider_catalog.json"]);
 C("46 full current files45 nonself bindings",Object.keys(f).length===46&&binding.files.length===45&&new Set(binding.files.map(r=>r.path)).size===45);
 for(const r of binding.files){const id=H.id(f[r.path]);C("current complete identity "+r.path,eq(id,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
 function apply(s,hs,inverse){const a=s.split("\n");for(const h of [...hs].sort((a,b)=>(inverse?b.new_start:b.old_start)-(inverse?a.new_start:a.old_start))){const i=inverse?h.new_start:h.old_start,prior=inverse?h.after:h.before,next=inverse?h.before:h.after;C("whole exact hunk "+i,eq(a.slice(i,i+prior.length),prior));a.splice(i,prior.length,...next);}return a.join("\n");}
 for(const n of ["652","653"]){const prior=n==="652"?x.old652:x.old653,ds=JSON.parse(f["review/COMPLETE_EXECUTABLE_DELTAS_FROM"+n+".json"]);C("four complete deltas from"+n,ds.length===4);for(const d of ds){C("actual"+n+" complete previous "+d.file,d.complete_before===prior[d.file]);C("current complete template "+d.file,d.complete_after===f["templates/"+d.file]);C("exact forward"+n+"/"+d.file,apply(d.complete_before,d.hunks,false)===d.complete_after);C("exact inverse"+n+"/"+d.file,apply(d.complete_after,d.hunks,true)===d.complete_before);C("before identity"+n+"/"+d.file,eq(H.id(d.complete_before),d.before));C("after identity"+n+"/"+d.file,eq(H.id(d.complete_after),d.after));}}
 const fun=JSON.parse(f["review/COMPLETE_FUNCTION_BEFORE_AFTER.json"]);let literal=0;const changed=[];
 for(const r of fun){C("complete652 function "+r.file+"/"+r.name,x.old652[r.file].includes(r.complete_before)&&eq(H.id(r.complete_before),r.before));C("complete654 function "+r.file+"/"+r.name,f["templates/"+r.file].includes(r.complete_after)&&eq(H.id(r.complete_after),r.after));C("literal function status "+r.name,r.literal===(r.complete_before===r.complete_after));if(r.literal)literal++;else changed.push(r.file+"/"+r.name);}
 C("29 functions22 inherited bodies",fun.length===29&&literal===22&&new Set(fun.map(r=>r.file+"/"+r.name)).size===29);
 C("exact seven changed functions",eq(changed.slice().sort(),["run_new_targets.py/verify_providers","run_new_targets.py/validate_authority","run_new_targets.py/run","run_new_targets.py/main","restore_runtime36.py/restore","restore_runtime36.py/main","validate_static.py/main"].sort()));
 let numericCount=0;const edits=[],allowed=new Set(["695>700","362>367","30>29","195>189","1297076255>1307091228","2222041710>2238807778","297440013>304191108","724>734"]);
 for(const name of ["run_new_targets.py","restore_runtime36.py","validate_static.py"]){const before=x.old652[name],after=f["templates/"+name],a=nums(before),b=nums(after);C("numeric cardinality "+name,a.length===b.length);C("all top-level functions represented "+name,(after.match(/^def /gm)||[]).length===fun.filter(r=>r.file===name).length);numericCount+=a.length;for(let i=0;i<a.length;i++)if(a[i].token!==b[i].token){C("specific numeric substitution "+name+"/"+i,allowed.has(a[i].token+">"+b[i].token));edits.push({file:name,index:i,before:a[i],after:b[i]});}}
 C("128 numeric literals24 intended changes",numericCount===128&&edits.length===24);
 const run=f["templates/run_new_targets.py"],restore=f["templates/restore_runtime36.py"],wf=f["templates/workflow.template.yml.txt"];
 C("all3 CRC32 widths unchanged",(run.match(/crc32"\]\s*<\s*2\*\*32/g)||[]).length===2&&(restore.match(/crc32"\]\s*<\s*2\*\*32/g)||[]).length===1&&!(run+restore).includes("2**29"));
 C("full exact accepted closure equality",run.includes('require(reachable == emitted, "Selected367 is not the exact29-target accepted closure")'));
 C("zero extra provider records",run.includes('len(set(origins) - selected) == 0'));
 C("734 staged proof files304191108 bytes",run.includes("len(actual_staged) == 734")&&run.includes('selected_bytes == plan["provider_catalog"]["selected_bytes"] == 304191108'));
 C("fixed29 completion189 audit guards",run.includes('== 29 and\n                sum(len(r["axioms"]) for r in report["completed_targets"]) == 189')&&run.includes("PASS_29_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"));
 C("full unchanged fixed resources",eq(p.resources,x.oldPlan.resources));
 const rt=clone(p.runtime),oldrt=clone(x.oldPlan.runtime);delete rt.transport;delete oldrt.transport;C("complete unchanged runtime except saved transport",eq(rt,oldrt));
 const builder=clone(p.builder),oldbuilder=clone(x.oldPlan.builder);delete builder.invocation_count;delete builder.invocation_scope;delete oldbuilder.invocation_count;delete oldbuilder.invocation_scope;C("complete unchanged trusted builder",eq(builder,oldbuilder)&&p.builder.invocation_count===29);
 C("single original654 dedicated branch",wf.includes("ci/ffba-middle-fifteen-native654-20261223")&&wf.includes("github.run_attempt == 1")&&!wf.includes("workflow_dispatch")&&!wf.includes("p196_native653_"));
 C("sole current original652 consumer",wf.includes('copy_original652_selected367.py')&&wf.includes('--copy652-work')&&!wf.includes('--copy651-work')&&!wf.includes('selected362-byte-provider'));
 C("current700 raw exact",f["core700.json"]===x.coreText);
 C("complete367 closure exact",f["accepted367_closure.json"]===x.closureText);
 C("frozen167 whole state exact",f["root_authority/ROOT167_STATE.json"]===x.rootStateText);
 C("frozen167 commit and tree",p.base_authority.commit==="a3d7ee182ca54c6ef5d8b27ea3a24de597065c76"&&p.base_authority.tree==="f7713735dd9cde2de166fa91392d2d6f7514570f");
 const scope=JSON.parse(f["root_authority/ROOT_SCOPE.json"]); for(const k of ["authority","targets","bodies","audits","source_bytes","order","first_repair","second_repair"])C("root mathematical scope "+k,eq(scope[k],x.rootScope[k])); C("updated scope provider and no rebuild semantics",scope.selected_accepted_pairs===367&&scope.provider_pairs===367&&eq(scope.unused_provider_modules,[])&&eq(scope.accepted_modules_recompiled,[])&&eq(scope.removed_success_ordinals,[696,697,698,699,700])&&scope.Root_only_activation===true);
 const currentRecords=JSON.parse(f["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"]).targets; C("whole current target records equal plan",eq(currentRecords,p.targets));
 const select=t=>({module:t.module,source_git_blob:t.source_git_blob,source_sha256:t.source_sha256,source_bytes:t.source_bytes,direct_imports:t.direct_imports,expected_audits:t.expected_audits,theorem_body_count:t.theorem_body_count,autoImplicit_false:t.autoImplicit_false,max_heartbeats:t.max_heartbeats});
 C("29 exact source theorem audit records",eq(p.targets.map(select),x.rootRecords.map(select)));
 C("345b189a788947bytes",p.targets.length===29&&p.targets.reduce((s,t)=>s+t.theorem_body_count,0)===345&&p.targets.reduce((s,t)=>s+t.expected_audits.length,0)===189&&p.targets.reduce((s,t)=>s+t.source_bytes,0)===788947);
 C("first two corrected sources",p.targets.slice(0,2).every(t=>eq(H.id(f[t.source_file]),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})));
 C("Copy367 Root3091 report unchanged",f["adopted_peers/Copy367_Root3091_report.json"]===x.providerPeer);
 C("Prefix Root97 report unchanged",f["adopted_peers/PrefixFilters_Root97_report.json"]===x.prefixPeer);
 C("TenTen Tail137 report complete",eq(JSON.parse(f["adopted_peers/TenTen_Tail137_report.json"]),x.tenPeer));
 const auth=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}])),provided=cat.providers.original652,tuple=r=>({module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256});
 C("authority700 provider367 zero unused",core.accepted_count===700&&auth.size===700&&provided.length===367&&cat.union_pairs===367&&cat.selected_pairs===367&&cat.excluded_superset_modules.length===0);
 const emitted=new Set();for(const r of cl.pairs){C("selected current tuple "+r.module,auth.has(r.module)&&eq(r,auth.get(r.module)));C("selected topological "+r.module,r.imports.every(m=>!m.startsWith("P196.")||emitted.has(m)));emitted.add(r.module);}
 for(const r of provided){C("provider current tuple "+r.module,auth.has(r.module)&&eq(tuple(r),tuple(auth.get(r.module)))&&r.ordinal===auth.get(r.module).ordinal);C("provider source and object "+r.module,r.source.sha256===r.source_sha256&&r.object.sha256===r.object_sha256);}
 C("provider exact367 selected set",eq([...emitted].sort(),provided.map(r=>r.module).sort()));
 C("provider exact proof bytes",provided.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===304191108);
 const seen=new Set(),reached=new Set();function visit(m){if(!m.startsWith("P196.")||reached.has(m))return;C("accepted dependency "+m,auth.has(m));reached.add(m);for(const n of auth.get(m).imports)visit(n);}
 for(const t of p.targets){C("distinct unaccepted target "+t.module,!auth.has(t.module)&&!seen.has(t.module));for(const m of t.direct_imports)if(!seen.has(m))visit(m);seen.add(t.module);}
 C("exact29 accepted import union367",eq([...reached].sort(),[...emitted].sort()));
 const pin=JSON.parse(f["provider_inputs/original652.json"]),pf=x.providerMap.files;
 C("52 complete provider runtime inputs",pin.files.length===52&&new Set(pin.files.map(r=>r.path)).size===52);
 for(const r of pin.files){const id=H.id(pf[r.path]);C("provider input complete "+r.path,id.bytes===r.bytes&&id.sha256===r.sha256);}
 C("reviewed Copy367 script bytes",H.id(pf["copy_original652_selected367.py"]).sha256===p.providers[0].script_sha256&&p.providers[0].script_sha256==="5c8c54a2f8a5b4fb2dd3ef3f42e515010abe7abeb490c212ce127d160ec568a3");
 C("plan input manifest pin",H.id(f["provider_inputs/original652.json"]).sha256===p.providers[0].input_manifest_sha256);
 C("no native approval claimed",p.current_control_logic_review.final_native_approval===false);
 return {status:"PASS_COMPLETE_NATIVE654_PROVISIONAL_SOURCE_SCOPE_REVIEW_FINAL_BINDINGS_PENDING",checks,counts:{files:46,functions:29,literal_functions:22,changed_functions:7,numeric_tokens:numericCount,numeric_changes:edits.length,targets:29,bodies:345,audits:189,source_bytes:788947,accepted:700,provider_pairs:367,unused:0,provider_runtime_inputs:52},numeric_changes:edits,changed_functions:changed};
}
