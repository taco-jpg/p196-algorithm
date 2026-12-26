function verifyIndependentZeroTail(d,H){
 const f=d.files,j=p=>JSON.parse(f[p]),pins=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json"),out=[];
 const ck=(id,passed)=>out.push({id,passed:!!passed}),stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x,same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const rows=d.packet.tree.filter(x=>x.type==="blob"),actual=Object.fromEntries(rows.map(x=>[x.path,x])),declared=Object.fromEntries(j("BODY_BINDINGS.json").files.map(x=>[x.path,x]));
 ck("actual_candidate",d.commit.sha==="cb1751426cc193f7603024ddb904b21aed231be5"&&d.commit.tree.sha==="99b92dec24fce8d1693bcf5604209423245f77c7"&&same(d.commit.parents.map(x=>x.sha),["9ec03067649e5073c4e3742df43bbb266d045694"]));
 ck("actual_packet",d.packet.sha==="3cd1a49a86c2fd0f3ed54c32770d152b57a22e79"&&!d.packet.truncated&&rows.length===1933&&new Set(rows.map(x=>x.path)).size===1933);
 ck("actual_packet_path",d.checkpoints.tree.find(x=>x.path==="f86-eight18-zero-tail-native-20261225").sha===d.packet.sha);
 ck("actual_root_path",d.root.tree.find(x=>x.path==="research").sha===d.research.sha&&d.research.tree.find(x=>x.path==="checkpoints").sha===d.checkpoints.sha&&[d.root,d.research,d.checkpoints].every(x=>x.truncated===false));
 for(const [p,v]of Object.entries(d.bindings)){const r=actual[p];ck("whole:"+p,!!r&&r.sha===v.git_blob_sha1&&r.mode===v.mode&&r.size===v.bytes&&d.metadata[p].sha===v.git_blob_sha1);}
 for(const r of rows){const h=d.bindings[r.path]||declared[r.path];ck("tree:"+r.path,!!h&&r.mode==="100644"&&r.sha===h.git_blob_sha1&&r.size===h.bytes);if(r.path!=="gate_pins.json")ck("pin:"+r.path,!!h&&pins.files[r.path]===h.sha256);}
 ck("pins_path_set",same(Object.keys(pins.files).sort(),rows.map(x=>x.path).filter(x=>x!=="gate_pins.json").sort()));
 ck("disabled",pins.enabled===false&&j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
 ck("scope",same(pins.new_scope,{accepted_inputs:46,new_modules:1,new_endpoints:1,native_stages:3})&&same(req.approved_scope,pins.new_scope));
 ck("limits",same(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ck("review_descriptor",same(Object.keys(pins.control_review).sort(),["file","sha256"]));
 for(const g of j("IMMUTABLE_GRAFTS.json").grafts)ck("graft:"+g.prefix,d.packet.tree.find(x=>x.type==="tree"&&x.path===g.prefix)?.sha===g.tree&&rows.filter(x=>x.path.startsWith(g.prefix+"/")).length===g.files);
 const base=j("original45/gate_pins.json"),review=j("original45/INDEPENDENT_CONTROL_REVIEW.json");
 ck("actual_genuine_baseline",review.status==="PASS_EIGHT18_QFIVESIX45_SOURCE_CONTROL_REVIEW_INACTIVE"&&d.bindings["original45/INDEPENDENT_CONTROL_REVIEW.json"].sha256==="96f9b44d5802490e0b0ee6a2d999d475c508a1e1e3e8888118bd95f29a31a375"&&base.enabled===true);
 ck("baseline_all_immutable_approvals",same(review.approved_immutable_input_sha256,Object.fromEntries(Object.entries(base.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 for(const r of j("BASELINE45_PRESERVATION.json").files){const a=actual["original45/"+r.original_path];ck("original45:"+r.original_path,a?.sha===r.git_blob_sha1&&a?.mode===r.mode&&a?.size===r.bytes&&(r.original_path==="gate_pins.json"?d.bindings["original45/gate_pins.json"].sha256:base.files[r.original_path])===r.sha256);}
 function apply(s,groups,reverse){for(const g of reverse?[...groups].reverse():groups){const a=reverse?g.after:g.before,b=reverse?g.before:g.after,offsets=g.offsets_before.map((p,i)=>reverse?p+i*(g.after.length-g.before.length):p);for(let i=offsets.length-1;i>=0;i--){if(s.slice(offsets[i],offsets[i]+a.length)!==a)throw Error("inverse "+g.label);s=s.slice(0,offsets[i])+b+s.slice(offsets[i]+a.length);}}return s;}
 for(const [p,k,n]of [["run_gate.py","CONTROLLER_DELTA.json",21],["WORKFLOW.yml","WORKFLOW_DELTA.json",13]]){const ds=j(k);ck("delta_count:"+p,ds.groups.length===n);ck("forward:"+p,apply(f["original45/"+p],ds.groups,false)===f[p]);ck("inverse:"+p,apply(f[p],ds.groups,true)===f["original45/"+p]);}
 const config=j("CONFIG_DELTA.json"),clean=o=>Object.fromEntries(Object.entries(o).filter(([k])=>k!=="files"));let forward=clean(base),back=clean(pins);
 for(const g of config.groups){ck("configuration_before:"+g.field,Object.hasOwn(forward,g.field)===g.before_present&&(!g.before_present||same(forward[g.field],g.before)));if(g.after_present)forward[g.field]=g.after;else delete forward[g.field];}
 for(const g of [...config.groups].reverse()){if(g.before_present)back[g.field]=g.before;else delete back[g.field];}
 ck("configuration_inverse",config.groups.length===28&&same(forward,clean(pins))&&same(back,clean(base)));
 const c=f["run_gate.py"],w=f["WORKFLOW.yml"],native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
 ck("native3921_exact_unchanged",native(c)===native(f["original45/run_gate.py"])&&H.fingerprint(native(c)).bytes===3921&&H.fingerprint(native(c)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ck("strict_native_flags",native(c).includes('"-DautoImplicit=false"')&&native(c).includes('"-DwarningAsError=true"')&&native(c).includes('"-DElab.async=false"'));
 ck("no_prior_native_entry",!c.includes("baseline.main(")&&!c.includes("baseline.preflight(")&&c.includes("baseline.validate_reviewed_baseline45(prior, prior_pins)"));
 for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"])ck("unchanged_helper:"+p,f[p]===f["original45/"+p]);
 for(const [p,h]of Object.entries(req.approved_code_sha256))ck("all_13_code:"+p,pins.files[p]===h);
 ck("code_count",Object.keys(req.approved_code_sha256).length===13);
 ck("workflow_permissions_route",w.includes("permissions:\n  contents: read\n  actions: read")&&w.includes("cancel-in-progress: false")&&w.includes("github.run_attempt == 1")&&w.includes("timeout-minutes: 90"));
 ck("only_new_scope_launches",pins.targets.length===1&&pins.targets[0].endpoints.length===1&&c.includes('record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3')&&native(c).includes('raise RuntimeError("Actual stage failure: " + label)'));
 const manifest=j("accepted_imports.json"),old=j("original45/accepted_imports.json"),admission=j("current_source/authority/QFIVESIX_ROOT_ACCEPTANCE.json"),component=j("QFIVE_ACCEPTED_COMPONENT.json"),r=manifest.imports[45];
 ck("original45_literal_preservation",same(manifest.imports.slice(0,45),old.imports)&&same(manifest.providers,old.providers));
 ck("exact46_admission",manifest.imports.length===46&&same(r,component.row)&&same(r,j("current_source/CURRENT_DEPENDENCY_ADMISSION.json").current_accepted));
 ck("root_accepted_original",d.bindings["current_source/authority/QFIVESIX_ROOT_ACCEPTANCE.json"].sha256==="77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab"&&admission.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_TYPE_AUDIT");
 ck("binary_exact_prior_custody",actual["accepted_qfive/OuterElevenTenEightEighteenQFiveSixSupport.olean"].sha==="69f92e742c35c25eabf05f4afa63feaeb1097420"&&actual["accepted_qfive/OuterElevenTenEightEighteenQFiveSixSupport.olean"].size===611352&&r.object.sha256==="5f4bb432d64628c38422335e53b6305c11f4b264c28bc98f59b251ee25a41210");
 ck("no_invented_full_archive",admission.original.artifact_calls_spent===0&&admission.original.full_original_zip_custody===false&&admission.trace_sha256===null&&admission.canonical_replay_key===null);
 const target=pins.targets[0],src=f[target.source_file],aud=f[target.audit_file],sr=j("current_source/INDEPENDENT_SOURCE_REVIEW.json"),pub=j("current_source/PUBLIC_TYPES.json");
 const st=src.split("theorem "+target.endpoints[0].split(".").at(-1))[1].split(" := by")[0],at=aud.split("\nexample")[1].split(" :=")[0];
 ck("genuine_source_review",sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit==="f4f12b94ce941472a744f712eb0c30eb6929dfd1"&&d.bindings["current_source/INDEPENDENT_SOURCE_REVIEW.json"].sha256==="33cf957c0a3e33c385a8190a6c7ba52d49f367a7c466fd25686ec7e62308b5c4");
 ck("complete_types",st===sr.complete_source_type&&st===pub.complete_source_type&&at===sr.complete_literal_audit_type&&at===pub.complete_literal_audit_type);
 ck("17_14_five",sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&sr.new_universal_premises===0);
 ck("audit_valid_explicit_binders",aud.includes("\nexample\n")&&!aud.includes("\nexample :")&&!/\bintro\s+t\s+ht\s+d\s+L/.test(aud)&&aud.includes("set_option autoImplicit false")&&aud.includes("  exact "+target.endpoints[0]));
 ck("no_holes",!/^\s*(axiom|constant)\b/m.test(src)&&! /\b(sorry|admit|native_decide)\b/.test(src));
 ck("conditional_original_trigger",same(sr.conditional_tail.trigger,[9,5,9,0])&&same(sr.retained_support,{original33:true,refined31:true,deleted_rows:[],no_realization_claim:true}));
 const graph=j("EXACT_SOURCE_CLOSURE.json").graph,visited=new Set(),active=new Set();function visit(n){if(n==="Std")return;if(!graph[n]||active.has(n))throw Error("invalid graph");if(visited.has(n))return;active.add(n);graph[n].forEach(visit);active.delete(n);visited.add(n);}visit(target.module);
 ck("complete47_graph",Object.keys(graph).length===47&&visited.size===47&&Object.values(graph).flat().filter(n=>n!=="Std").length===83&&Object.values(graph).flat().filter(n=>n==="Std").length===5);
 for(const row of manifest.imports)ck("accepted_graph:"+row.module,same(graph[row.module],row.imports));
 ck("cache_readonly_exact_source_object",w.includes("os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o444")&&w.includes("matches[0][0] == 45")&&w.includes(JSON.stringify({source:admission.source,object:admission.object})));
 ck("actual_source_review_all_pass",sr.static_verification.check_count===3039&&sr.static_verification.failed.length===0&&sr.current_findings.length===0);
 return{schema:1,status:out.every(x=>x.passed)?"PASS_INDEPENDENT_CURRENT_CONTROL_DATA":"FAILED",check_count:out.length,failed:out.filter(x=>!x.passed),checks:out,execution:{controller:0,helper:0,AST:0,Lean:0,model:0,provider_original:0,refs:0}};
}