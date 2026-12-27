function checkFive104Runtime(I,O,H) {
 const rows=[],models=[],stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),ok=(name,pass)=>rows.push({name,pass:!!pass}),pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const files=O.files,c=files["prepare_five_union104_gate.py"],reader=files["git_origin_cache.py"],wf=files["research-serotine95-five-composition-union104.yml.txt"];
 const scope=JSON.parse(files["scope.json"]),project=JSON.parse(files["PROJECT_CLOSURE.json"]),types=JSON.parse(files["FULL_TYPE_INVENTORY.json"]),schema=JSON.parse(files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);
 const u91=JSON.parse(files["PROVIDER_UNION.json"]),u94=JSON.parse(files["PROVIDER_UNION94.json"]),u98=JSON.parse(files["PROVIDER_UNION98.json"]),u104=JSON.parse(files["PROVIDER_UNION104.json"]);
 const p4=JSON.parse(files["EXTRA_EXISTING_GIT4_PLAN.json"]),p6=JSON.parse(files["EXTRA_RECEIVED_GIT6_PLAN.json"]),manifest=JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]),binding=JSON.parse(files["ORIGIN_CACHE_BINDING.json"]),contract=JSON.parse(files["CONTROL_REVIEW_CONTRACT.json"]);
 const names=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints);
 ok("fixed5 full8 stages15 providers104 files208 DAG109",eq([names.length,endpoints.length,scope.new_native_stages,scope.old_module_count,u104.source_object_files,project.project_order.length],[5,8,15,104,208,109]));
 ok("prepared identity guards",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ok("unbound review identity is honest",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&contract.current_approval===false);
 ok("fixed reviewed schemas",eq(schema.allowed,["p196-independent-source-api-review-v1"])&&eq(Object.keys(schema.per_module).sort(),[...names].sort()));
 ok("target descriptor exact",H(stable(scope.targets)).sha256===O.target_descriptor_sha256&&contract.target_descriptor_sha256===O.target_descriptor_sha256);
 ok("baseline91 literal in94",eq(u94.providers.slice(0,91),u91.providers));
 ok("baseline94 literal in98",eq(u98.providers.slice(0,94),u94.providers));
 ok("baseline94 literal in104",eq(u104.providers.slice(0,94),u94.providers));
 const by104=new Map(u104.providers.map(r=>[r.module,r])),by98=new Map(u98.providers.map(r=>[r.module,r]));
 ok("every intermediate98 row literal in104",u98.providers.every(r=>eq(r,by104.get(r.module))));
 ok("selected5 not accepted104",names.every(m=>!by104.has(m)));
 ok("174 and SevenSix excluded",!u104.order.some(m=>/\.(TenSeventeenFourIncomingProfile|SevenSixElevenAffineIncomingProfile)$/.test(m)));
 ok("104 unique accepted modules",by104.size===104&&eq(u104.order,u104.providers.map(r=>r.module)));
 ok("exact historical4 modules",eq(u98.order.slice(94),p4.module_order)&&p4.module_order.length===4);
 ok("exact received6 modules",p6.module_order.length===6&&new Set(p6.module_order).size===6&&eq([...by104.keys()].filter(m=>!by98.has(m)).sort(),[...p6.module_order].sort()));
 ok("ready plans exact boundaries",eq([p4.provider_count_before,p4.provider_count_after,p6.provider_count_before,p6.provider_count_after],[94,98,98,104]));
 ok("three received group member counts",eq(p6.groups.map(g=>g.selected_member_count),[24,10,17]));
 for(const [file,expected]of Object.entries(I.literal_base_file_pins))ok("literal baseline "+file,eq(H(files[file]),expected));
 for(const [role,file]of Object.entries(O.roles))ok("current role "+role,eq(contract.roles[role],{path:I.prefix+"/"+file,...H(files[file])}));
 ok("exact34 roles",Object.keys(O.roles).length===34&&Object.keys(contract.roles).length===34);
 for(const [name,p]of Object.entries(O.input_pins))ok("embedded input pin "+name,eq(H(files[name]),p));
 ok("current controls file inventory",O.control_files.every(n=>n==="AUTHOR_CHECKS.json"||typeof files[n]==="string")&&new Set(O.control_files).size===O.control_files.length);
 ok("current executable inventory",O.executable_input_files.every(n=>typeof files[n]==="string")&&new Set(O.executable_input_files).size===O.executable_input_files.length);
 for(const b of O.function_bindings)ok("whole callable "+b.name,b.changed?["load_scope","bind_control_review","preflight","prepare","NativeGate"].includes(b.name):eq(b.before,b.after));
 ok("exact5 changed and23 literal blocks",O.function_bindings.filter(x=>x.changed).length===5&&O.function_bindings.filter(x=>!x.changed).length===23);
 for(const b of O.method_bindings)ok("NativeGate method "+b.name,b.changed?["__init__","execute"].includes(b.name):eq(b.before,b.after));
 ok("strict stage literal",O.method_bindings.find(x=>x.name==="stage").literal_unchanged===true);
 ok("reader methods literal",reader.slice(reader.indexOf("\ndef "))===I.baseline_reader.slice(I.baseline_reader.indexOf("\ndef ")));
 ok("derived current manifest prefix retained",reader.includes('CACHE_PREFIX.rsplit("/", 1)[0] + "/"'));
 ok("strict flags retained",c.includes('"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"'));
 ok("resource constants retained",c.match(/^CAP=.+$/m)?.[0]===I.baseline_controller.match(/^CAP=.+$/m)?.[0]&&c.match(/^BUDGET=.+$/m)?.[0]===I.baseline_controller.match(/^BUDGET=.+$/m)?.[0]);
 ok("workflow readonly and shallow",wf.includes("contents: read")&&wf.includes("actions: read")&&wf.includes("fetch-depth: 2")&&!wf.includes("workflow_dispatch"));
 for(const line of ["ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200",'KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','LEAN_NUM_THREADS: "1"'])ok("workflow invariant "+line,wf.includes(line));
 ok("workflow strict execution limit",wf.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 ok("all added installer syntax inputs",["restore_existing_git4.py","restore_received_git6.py","validate_received_originals.py"].every(n=>wf.includes(I.prefix+"/"+n)));
 const old94Start=I.baseline_controller.indexOf("def prepare():"),old94End=I.baseline_controller.indexOf("    provider=provider_module()",old94Start);
 let literal94=I.baseline_controller.slice(old94Start,old94End).replaceAll("set(EXPECTED_OLD_MODULES)","set(EXPECTED_PREVIOUS_MODULES)");
 ok("entire original94 preparation segment preserved",c.includes(literal94));
 ok("base94 to4 to98 to6 to104 ordering",c.indexOf("existing4_module.restore(")>c.indexOf('assert len(old)==94')&&c.indexOf("received6_module.restore(")>c.indexOf('assert len(old)==98')&&c.indexOf('assert len(old)==104')>c.indexOf("received6_module.restore("));
 ok("native consumes all4 restoration results",c.includes("for result in (restored_result,extra_result,existing_git4_result,received_git6_result):"));
 const seen=new Set();
 for(const row of project.old_modules.concat(project.new_modules)){
  const deps=row.imports.filter(m=>m.startsWith("P196."));
  ok("DAG direct imports "+row.module,eq(project.project_edges[row.module],deps)&&deps.every(m=>seen.has(m))&&!seen.has(row.module));seen.add(row.module);
 }
 ok("exact project order",eq(project.project_order,u104.order.concat(names))&&seen.size===109);
 ok("exact complete project provider rows",eq(project.old_modules,u104.providers.map(row=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,row[k]])))));
 const entries=new Map(manifest.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 ok("254 unique cache reads",entries.size===254&&manifest.entries.length===254);
 ok("31 original commits27 opaque",Object.keys(manifest.original_api_commits).length===31&&manifest.entries.filter(e=>e.content_kind==="opaque_binary").length===27);
 ok("current binding actual DATA",binding.snapshot_commit===I.actual_data_core.sha&&binding.snapshot_tree===I.actual_data_core.tree.sha&&binding.cache_prefix===I.prefix+"/origin-cache");
 ok("actual manifest identity",eq(pin(binding.manifest_origin),H(files["GIT_ORIGIN_CACHE_MANIFEST.json"]))&&binding.manifest_origin.commit===I.actual_data_core.sha);
 for(const e of manifest.entries){
  let tree=manifest.original_api_commits[e.original_commit].tree.sha,pass=tree===e.original_root_tree;
  const seg=e.original_path.split("/");
  pass=pass&&seg.length===e.original_path_chain.length;
  e.original_path_chain.forEach((r,i)=>{pass=pass&&r.parent_tree_sha===tree&&r.path===seg[i];if(i+1<seg.length)pass=pass&&r.type==="tree"&&r.mode==="040000";else pass=pass&&r.type==="blob"&&r.mode==="100644"&&r.sha===e.expected.git_blob_sha1&&r.size===e.expected.bytes;tree=r.sha;});
  pass=pass&&e.cache_path===I.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path;
  ok("exact cached original path "+e.original_commit+":"+e.original_path,pass);
 }
 const aliasOK=(entry,wanted)=>{const values=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(entry,k)).map(k=>entry[k]);return values.length>0&&values.every(v=>v===wanted);};
 for(const t of scope.targets){
  const relative=p=>p.slice(I.prefix.length+1),src=files[relative(t.source_path)],aud=files[relative(t.audit_path)],review=JSON.parse(files[t.original_source_review.local_file]);
  ok(t.module+" exact imports",eq(src.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),t.imports));
  ok(t.module+" audit single module import",eq(aud.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),[t.module]));
  ok(t.module+" current genuine status",review.schema===t.source_review_schema&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.blockers.length===0&&review.checks_failed===0);
  ok(t.module+" genuine module and source origin",review.module===t.module&&review.reviewed_commit===t.source_origin_commit&&eq(review.endpoints,t.endpoints));
  const rp=t.original_source_review;
  ok(t.module+" genuine exact full body",eq(H(files[rp.local_file]),pin(rp)));
  for(const role of ["source","audit"]){
   const body=role==="source"?src:aud,entry=review[role],o={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},cached=entries.get(t[role+"_origin_commit"]+":"+t[role+"_origin_path"]);
   ok(t.module+" "+role+" complete pin",eq(H(body),o)&&entry.bytes===o.bytes&&entry.sha256===o.sha256&&aliasOK(entry,o.git_blob));
   ok(t.module+" "+role+" original authority",entry.commit===t[role+"_origin_commit"]&&entry.path===t[role+"_origin_path"]);
   ok(t.module+" "+role+" actual cache mapping",cached&&cached.expected.bytes===o.bytes&&cached.expected.sha256===o.sha256&&cached.expected.git_blob_sha1===o.git_blob);
  }
  ok(t.module+" genuine cache mapping",entries.get(rp.commit+":"+rp.path)?.expected.git_blob_sha1===rp.git_blob);
  const pub={};for(const m of src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const end=src.indexOf(":=",m.index+m[0].length);pub[t.module+"."+m[1]]=src.slice(m.index+m[0].length,end).trim();}
  const examples=[...aud.matchAll(/^example\b/gm)],expanded={};for(let i=0;i<examples.length;i++){const m=examples[i],end=aud.indexOf(":=",m.index+m[0].length);expanded[t.endpoints[i]]=aud.slice(m.index+m[0].length,end).trim();}
  const inv=types.modules.find(x=>x.module===t.module);
  ok(t.module+" full source public type equality",eq(pub,review.full_public_types)&&eq(pub,inv.full_public_types));
  ok(t.module+" full expanded audit equality",eq(expanded,review.full_expanded_types)&&eq(expanded,inv.full_expanded_types)&&eq(pub,expanded));
  ok(t.module+" all public endpoint vector",eq(Object.keys(pub),t.endpoints)&&examples.length===t.explicit_imported_types&&examples.length===t.endpoints.length);
  const commands=[...src.matchAll(/^#print axioms (.+)$/gm)],start=src.indexOf("namespace "+t.module+"\n"),end=src.lastIndexOf("end "+t.module);
  const resolved=commands.map(m=>t.endpoints.includes(m[1])?m[1]:(/^[A-Za-z_][A-Za-z0-9_]*$/.test(m[1])&&m.index>start&&m.index<end?t.module+"."+m[1]:null));
  ok(t.module+" exact source print resolution",eq(resolved,t.endpoints)&&eq(commands.map(m=>m[1]),t.source_axiom_commands));
  ok(t.module+" exact full audit prints",eq([...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
 }
 const digest="a".repeat(40),other="b".repeat(40),cases=[
  ["git_blob only",{git_blob:digest},true],["git_blob_sha1 only",{git_blob_sha1:digest},true],
  ["both consistent",{git_blob:digest,git_blob_sha1:digest},true],["missing",{},false],
  ["first inconsistent",{git_blob:other,git_blob_sha1:digest},false],["second inconsistent",{git_blob:digest,git_blob_sha1:other},false],
  ["null declared",{git_blob:digest,git_blob_sha1:null},false],["both wrong",{git_blob:other,git_blob_sha1:other},false]
 ];
 for(const [name,obj,expected]of cases){const observed=aliasOK(obj,digest);models.push({name:"alias "+name,expected,observed});ok("boundary alias "+name,observed===expected);}
 const prep=I.prefix+"/",prefixOK=p=>p.startsWith(prep),prefixCases=[
  [I.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json",true],[I.prefix+"/nested/GIT_ORIGIN_CACHE_MANIFEST.json",true],
  ["research/checkpoints/actual196-six-source-union94-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
  ["research/checkpoints/actual196-eight-exterior-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
  [I.prefix+"-sibling/GIT_ORIGIN_CACHE_MANIFEST.json",false],[I.prefix+"x/GIT_ORIGIN_CACHE_MANIFEST.json",false],[I.prefix,false]
 ];
 for(const [path,expected]of prefixCases){const observed=prefixOK(path);models.push({name:"manifest-prefix",path,expected,observed});ok("boundary prefix "+path,observed===expected);}
 ok("no stale executable preparation literals",!reader.includes("actual196-eight-exterior-native-preparation")&&!reader.includes("actual196-six-source-union94-native-preparation")&&!wf.includes("actual196-six-source-union94-native-preparation"));
 ok("strict alias frame in complete source",c.includes('aliases=[entry[key] for key in ("git_blob","git_blob_sha1") if key in entry]')&&c.includes('assert aliases and all(value==target[role+"_git_blob"] for value in aliases)'));
 ok("no source or provider repair",I.files["FULL_TYPE_INVENTORY.json"]===files["FULL_TYPE_INVENTORY.json"]&&scope.target_sources_unchanged);
 return {schema:"p196-five104-runtime-author-source-checks-v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",
   passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,checks:rows,boundary_models:models,
   qualification:"Current pure JavaScript source/API/data inspection. No Python execution, native stage, original acquisition, saved-terminal parsing, opaque payload read or accepted proof replay."};
}
