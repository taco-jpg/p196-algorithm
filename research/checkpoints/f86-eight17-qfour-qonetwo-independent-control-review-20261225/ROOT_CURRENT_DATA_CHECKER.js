function verifyRootQFourQOneTwoCurrent(d) {
 const checks=[];const check=(label,v)=>checks.push({check:label,passed:!!v});
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const cur=new Map(d.current.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 const complete=new Map(d.bindings.map(r=>[r.path,r]));
 const reuse=new Map(d.reused.map(r=>[r.path,r]));
 const declared=new Map(d.manifest.files.map(r=>[r.path,r]));
 const old=new Map(d.baseline.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 check("actual current packet exact",d.current.sha==="6315fd0a58083c0cdc64e0d238f4fd35fed06502"&&d.current.truncated===false&&cur.size===1644);
 check("actual prior1448 packet exact",d.baseline.sha==="9e6a8b8c78f0ea5375a0b5dedea347c0cbe22dcc"&&d.baseline.truncated===false&&old.size===1448);
 check("actual original packet tree retained",d.current.tree.find(r=>r.path==="original44")?.sha===d.baseline.sha);
 check("actual117 source packet exact",d.current.tree.find(r=>r.path==="source_qone")?.sha==="5c36aa36d1d140e197d10deab34caa221b448971");
 check("actual42 nested QFour exact",d.current.tree.find(r=>r.path==="source_qone/prior/qfour")?.sha==="91dba16a0a5e727d699b997e257d3e9b35eecb39");
 check("exact immutable input census",Object.keys(d.pins.files).length===1643&&Object.keys(d.pins.files).filter(p=>p!=="INDEPENDENT_CONTROL_REVIEW.json").length===1642);
 check("every current code and authored body whole",d.current_paths.length===79&&d.current_paths.every(p=>complete.has(p)&&typeof d.bodies[p]==="string"));
 for(const [path,row] of cur) {
   const spec=complete.get(path)||declared.get(path)||reuse.get(path);
   check("actual current whole identity "+path,!!spec&&row.sha===spec.git_blob_sha1&&row.size===spec.bytes&&row.mode===spec.mode);
   if(path!=="gate_pins.json")check("operative current SHA256 "+path,!!spec&&spec.sha256===d.pins.files[path]);
   check("safe actual current path "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(s=>!s||s==="."||s===".."||s.toUpperCase()==="TRANSFER_PRIVATE.JSON"));
 }
 for(const [path,row] of old) {
   const copied=cur.get("original44/"+path),r=reuse.get("original44/"+path);
   check("actual old body preservation "+path,!!copied&&copied.sha===row.sha&&copied.size===row.size&&copied.mode===row.mode);
   check("original1448 reused SHA256 bound "+path,!!r&&r.sha256===(path==="gate_pins.json"?complete.get("original44/gate_pins.json").sha256:d.oldpins.files[path]));
 }
 check("complete current and body maps agree",eq(d.manifest.files,d.bodymap.files)&&d.manifest.file_count===1644&&d.bodymap.file_count===1644);
 const early=new Map(d.early.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 const added=[],changed=[],deleted=[];
 for(const [p,r] of cur){const o=early.get(p);if(!o)added.push(p);else if(o.sha!==r.sha||o.mode!==r.mode||o.size!==r.size)changed.push(p);}
 for(const p of early.keys())if(!cur.has(p))deleted.push(p);
 check("actual packet exactly56 additions4 changes0deletions",added.length===56&&changed.length===4&&deleted.length===0);
 check("exact four changed historical preparation descriptors",eq(changed.sort(),["ACTUAL_NATIVE_CLAIM.json","AUTHORING_HISTORY.json","PREPARATION_STATUS.json","README.md"].sort()));
 check("old snapshots retained for each change",changed.every(p=>cur.get("history/early_f1_pending/"+p)?.sha===early.get(p).sha));
 for(const [p,h] of Object.entries(d.requirements.required_review_fields.approved_code_sha256))check("whole current code authority "+p,complete.get(p)?.sha256===h&&d.pins.files[p]===h);
 check("whole workflow authority",complete.get("WORKFLOW.yml")?.sha256===d.requirements.required_review_fields.approved_workflow_sha256);
 check("whole accepted handoff authority",complete.get("ACCEPTED46_HANDOFF.json")?.sha256===d.requirements.required_review_fields.approved_input_handoff_sha256);
 for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])check("byte exact unchanged operative helper "+p,d.bodies[p]===d.bodies["original44/"+p]);
 const code=d.bodies["run_gate.py"],native=s=>s.slice(s.indexOf("        def stage(target, stage_name, command, new_object=None):"),s.indexOf('        need(len(record["targets"])'));
 check("byte exact original native stage loop",native(code)===native(d.bodies["original44/run_gate.py"]));
 check("current original admission whole",complete.get("admission20_19/ROOT_NATIVE_ACCEPTANCE.json")?.git_blob_sha1==="4809ef08ecf8e990605f9b6fdff6f102daa75e36");
 const original=JSON.parse(d.bodies["original44/accepted_imports.json"]),current=JSON.parse(d.bodies["accepted_imports.json"]);
 for(let i=0;i<44;i++)check("exact original record "+i,eq(original.imports[i],current.imports[i]));
 check("two original admitted providers only",current.imports.length===46&&current.imports.slice(44).every(r=>r.original_acceptance.root_acceptance.commit==="0385ccfc0d7de8c101306c54748412cab1cf71bc"&&r.object.commit==="62c49116b2f76c4120491452e11aa569da8417c6"));
 const req=d.requirements;
 check("unchanged default constraints",eq(d.pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864})&&eq(d.pins.limits,req.limits));
 check("current disabled and exactly2targets",d.pins.enabled===false&&d.pins.targets.length===2&&eq(d.pins.new_scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
 check("live task current fence2",d.lease.taskId==="p196-r64-eight17-qfour-qonetwo-native-46-2-2"&&d.lease.fence===2&&d.lease.status==="active");
 check("no original source/model runs in current review",d.review_execution.native===0&&d.review_execution.model===0&&d.review_execution.original_endpoint===0);
 const failures=checks.filter(c=>!c.passed);
 return {schema:1,status:failures.length?"FAILED":"PASS_CURRENT_DATA_CONTROL_SUPPLEMENT",check_count:checks.length,failed_count:failures.length,checks,actual_delta:{added,changed,deleted},current_complete_bodies:d.bindings.length,prior_read_reuse_explicit:true};
}
