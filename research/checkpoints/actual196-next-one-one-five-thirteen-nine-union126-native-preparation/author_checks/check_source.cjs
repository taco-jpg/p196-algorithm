"use strict";
function checkTask42(texts,hash){
 const hashMemo=new Map();const H=text=>{if(!hashMemo.has(text))hashMemo.set(text,hash(text));return hashMemo.get(text);};
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const raw=k=>{if(typeof texts[k]!=="string")throw Error("Missing complete ordinary input "+k);return texts[k];};
 const cur=n=>raw("current:"+n),json=n=>JSON.parse(cur(n));
 const sorted=v=>Array.isArray(v)?v.map(sorted):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
 const pair=v=>({bytes:v.bytes,sha256:v.sha256});
 const canon=v=>JSON.stringify(sorted(v)).replace(/[^\x00-\x7f]/g,x=>"\\u"+x.charCodeAt(0).toString(16).padStart(4,"0"));
 const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const code=cur("prepare_next_history_gate.py"),base=raw("baseline:controller"),scope=json("scope.json"),contract=json("CONTROL_REVIEW_CONTRACT.json"),target=scope.targets[0];
 const pins=JSON.parse(code.slice(code.indexOf("INPUT_PINS=")+11,code.indexOf("\nCONTROL_PATHS=")));
 ck("fixed native target and counts",scope.targets.length===1&&scope.new_module_count===1&&scope.new_endpoint_count===8&&scope.new_native_stages===3&&scope.old_module_count===126&&scope.provider_union_count===126);
 ck("exact Task42 module",target.module==="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"&&target.endpoints.length===8);
 ck("unarmed five freeze fields",["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null)&&scope.status!=="FROZEN");
 ck("actual received readiness",scope.portable_provider_ready_count===126&&scope.pending126_dependencies.length===0&&scope.received_task19_task26_restoration_binding_pending===false&&scope.origin_cache_snapshot_binding_pending===false);
 ck("Task33 outside subset",scope.task33_selected_or_imported===false&&scope.current_retained_pool===127);
 ck("strict target descriptor",H(canon(scope.targets)).sha256===code.match(/^TARGET_DESCRIPTOR_SHA="([^"]+)"/m)[1]&&contract.target_descriptor_sha256===H(canon(scope.targets)).sha256);
 ck("74 actual input pins",Object.keys(pins).length===74);
 for(const [name,pin]of Object.entries(pins))ck("input "+name,pinEq(H(cur(name)),pin));
 const bpins=JSON.parse(base.slice(base.indexOf("INPUT_PINS=")+11,base.indexOf("\nCONTROL_PATHS=")));
 const permitted=new Set(["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json"]);
 for(const [name,pin]of Object.entries(bpins))if(!permitted.has(name))ck("literal inherited input "+name,pinEq(pin,pins[name]));
 const delta=json("PROGRAM_DELTA.json");
 for(const p of delta.pairs){
  let x=raw("baseline:"+p.file),before=x;
  ck("program baseline pin "+p.file,pinEq(H(x),p.before));
  for(let i=0;i<p.frames.length;i++){const f=p.frames[i],n=x.split(f.before).length-1;ck("forward "+p.file+" "+i,n===f.count);if(n===f.count)x=x.split(f.before).join(f.after);}
  ck("whole forward "+p.file,x===cur(p.file)&&pinEq(H(x),p.after));
  for(let i=p.frames.length-1;i>=0;i--){const f=p.frames[i],n=x.split(f.after).length-1;ck("inverse "+p.file+" "+i,n===f.count);if(n===f.count)x=x.split(f.after).join(f.before);}
  ck("whole inverse "+p.file,x===before);
 }
 function blocks(s,methods=false){const re=methods?/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm:/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm;const m=[...s.matchAll(re)];return Object.fromEntries(m.map((v,i)=>[v[1],s.slice(v.index,m[i+1]?.index||s.length)]));}
 const cb=blocks(code),bb=blocks(base),cm=blocks(cb.NativeGate,true),bm=blocks(bb.NativeGate,true),fb=json("FUNCTION_BINDINGS.json");
 ck("28 callable keys",eq(Object.keys(cb),Object.keys(bb))&&Object.keys(cb).length===28);
 for(const k of Object.keys(cb))ck("callable binding "+k,pinEq(H(cb[k]),fb.top_level[k].current)&&pinEq(H(bb[k]),fb.top_level[k].baseline)&&fb.top_level[k].literal===(cb[k]===bb[k]));
 ck("23 callable bodies literal",Object.keys(cb).filter(k=>cb[k]===bb[k]).length===23);
 ck("seven native methods",eq(Object.keys(cm),Object.keys(bm))&&Object.keys(cm).length===7);
 for(const k of Object.keys(cm))ck("native method binding "+k,pinEq(H(cm[k]),fb.native_methods[k].current)&&fb.native_methods[k].literal===(cm[k]===bm[k]));
 ck("five native methods literal",Object.keys(cm).filter(k=>cm[k]===bm[k]).length===5);
 ck("strict stage5290 literal",cm.stage===bm.stage&&H(cm.stage).bytes===5290&&H(cm.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 for(const line of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','ALLOWED={"propext","Classical.choice","Quot.sound"}'])ck("strict resource "+line,base.includes(line)&&code.includes(line));
 const endOld='    assert len(old)==124 and len(old)*2==248 and set(old)==set(EXPECTED_OLD_MODULES)\n';
 const oldPrefix=bb.prepare.slice(0,bb.prepare.indexOf(endOld)+endOld.length);
 const beforeAppend=cb.prepare.slice(0,cb.prepare.indexOf('    old124_snapshot=canonical_json(old)')).replaceAll("EXPECTED_UNION124_MODULES","EXPECTED_OLD_MODULES");
 ck("entire old124 restoration prefix",beforeAppend===oldPrefix);
 ck("old123 input boundary literal",code.includes('restoration123={"status":"VERIFIED","provider_count":123,"source_object_files":246,'));
 ck("old124 input boundary literal",code.includes('restoration124={"status":"VERIFIED","provider_count":124,"source_object_files":248,'));
 ck("new126 output boundary",code.includes('assert len(old)==126 and len(old)*2==252 and set(old)==set(EXPECTED_OLD_MODULES)'));
 ck("old124 snapshot exact after append",code.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION124_MODULES})==old124_snapshot'));
 ck("final126 dependency gate",code.includes('assert len(dependencies)==126 and set(dependencies)==set(EXPECTED_OLD_MODULES)')&&cm.__init__.includes('self.bound["old_module_count"]==self.bound["provider_union_count"]==126'));
 ck("single target final native counts",cm.execute.includes('len(self.receipts)==3 and len(self.accepted)==1')&&cm.execute.includes('"endpoint_count":8,"explicit_imported_types":8')&&cm.execute.includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3')&&cm.execute.includes('"old_source_object_files_unchanged":252'));
 const u=json("PROVIDER_UNION126.json"),u124=json("PROVIDER_UNION124.json"),project=json("PROJECT_CLOSURE.json");
 ck("126 union size and order",u.provider_count===126&&u.source_object_files===252&&u.providers.length===126&&eq(u.order,u.providers.map(r=>r.module)));
 ck("literal prior124 rows",eq(u.providers.slice(0,124),u124.providers)&&eq(u.order.slice(0,124),u124.order));
 ck("root custody admitted",u.root_custody_admission_confirmed===true);
 const cols=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 for(let i=0;i<126;i++)ck("exact seven-field projection "+i,eq(project.old_modules[i],Object.fromEntries(cols.map(k=>[k,u.providers[i][k]]))));
 ck("current target graph row",eq(project.new_modules,[{module:target.module,imports:target.imports,endpoints:target.endpoints}]));
 ck("127 ordered graph nodes",eq(project.project_order,u.order.concat(target.module))&&project.project_order.length===127);
 const seen=new Set();let edges=0;for(const n of [...project.old_modules,...project.new_modules]){const deps=n.imports.filter(d=>d.startsWith("P196."));ck("P196 adjacency "+n.module,eq(project.project_edges[n.module],deps));ck("topology "+n.module,deps.every(d=>seen.has(d)));edges+=deps.length;seen.add(n.module);}
 ck("244 exact dependency edges",edges===244&&Object.keys(project.project_edges).length===127);
 ck("Task33 absent from context",!u.order.some(n=>n.endsWith(".OneSixFourteenEightReturnObstruction"))&&!target.imports.some(n=>n.endsWith(".OneSixFourteenEightReturnObstruction")));
 const inv=json("FULL_TYPE_INVENTORY.json"),sch=json("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),rev=JSON.parse(raw("source:genuine")),src=raw("source:source"),aud=raw("source:audit");
 ck("current schema adapter equality",sch.schema==="p196-next-one-source-review-schema-allowlist-v1"&&code.includes('"'+sch.schema+'"')&&cur("source_review_contract.py").includes('"'+sch.schema+'"'));
 ck("current contract schema equality",contract.required_report_schema==="p196-next-one-one-five-thirteen-nine-control-review-v1"&&code.includes('"'+contract.required_report_schema+'"'));
 ck("contract fixed counts",contract.new_module_count===1&&contract.new_endpoint_count===8&&contract.old_module_count===126&&contract.new_native_stages===3&&Object.keys(contract.roles).length===77);
 for(const [role,p]of Object.entries(contract.roles)){const name=p.path.split("/").slice(3).join("/");ck("role pin "+role,pinEq(H(cur(name)),p));}
 ck("source proof authority",target.source_origin_commit==="e239adf758721315335a28fc16ca5633f7fb4cae"&&pinEq(H(src),{bytes:target.source_bytes,sha256:target.source_sha256,git_blob:target.source_git_blob}));
 ck("original audit authority",target.audit_origin_commit==="8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f"&&pinEq(H(aud),{bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:target.audit_git_blob}));
 ck("genuine status and exact endpoint set",rev.status==="SOURCE_API_PASS_NATIVE_PENDING"&&rev.native_acceptance===false&&rev.checks_failed===0&&rev.blockers.length===0&&eq(rev.endpoints,target.endpoints)&&rev.reviewed_commit===target.source_origin_commit);
 for(const role of ["source","audit"]){for(const k of role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"])if(k in rev)ck("strict genuine alias "+k,rev[k]===target[role+"_origin_commit"]);ck("genuine "+role+" path",rev[role].path===target[role+"_origin_path"]&&rev[role].commit===target[role+"_origin_commit"]);ck("genuine "+role+" pins",pinEq(rev[role],H(role==="source"?src:aud)));}
 ck("genuine numeric imported8",Number.isInteger(rev.explicit_imported_types)&&rev.explicit_imported_types===8);
 const pub=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...aud.matchAll(/^example\b/gm)];
 ck("exact source and audit8",pub.length===8&&ex.length===8&&inv.new_module_count===1&&inv.new_endpoint_count===8&&inv.modules.length===1);
 for(let i=0;i<8;i++){const e=target.endpoints[i],pr=src.slice(pub[i].index+pub[i][0].length,src.indexOf(":=",pub[i].index+pub[i][0].length)),er=aud.slice(ex[i].index+ex[i][0].length,aud.indexOf(":=",ex[i].index+ex[i][0].length));
  ck("public endpoint "+i,target.module+"."+pub[i][1]===e);
  ck("full public map "+i,rev.full_public_types[e]===pr.trim()&&inv.modules[0].full_public_types[e]===pr.trim());
  ck("full imported map "+i,rev.full_expanded_types[e]===er.trim()&&inv.modules[0].full_expanded_types[e]===er.trim()&&pr.trim()===er.trim());
  ck("raw public map "+i,rev.raw_public_types[e]===pr);ck("raw audit map "+i,rev.raw_expanded_types[e]===er);
  const needle="exact "+e+" ",st=aud.indexOf(needle,ex[i].index),call=st<0?[]:aud.slice(st+needle.length).split("\n")[0].trim().split(/\s+/);
  ck("full caller vector "+i,eq(call,target.argument_order[e])&&call.length===target.explicit_argument_counts[e]&&rev.explicit_argument_counts[e]===call.length);
 }
 const sprints=[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),aprints=[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("both complete compile/audit axiom command sets",eq(sprints,target.source_axiom_commands)&&eq(aprints,target.audit_axiom_commands)&&aprints.length===8);
 const plan=json("EXTRA_RECEIVED_TASK19_TASK26_PLAN.json"),kase=json("received-task19-task26-groups/run-52289908648/CASE.json"),desc=JSON.parse(raw("received:descriptor")),batch=JSON.parse(raw("received:batch")),transport=json("TASK19_TASK26_TRANSPORT_EXCEPTION.json");
 ck("ready append plan and schema",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.schema==="p196-next1-received-task19-task26-restoration-plan-v1"&&code.includes('"'+plan.schema+'"')&&cur("restore_received_task19_task26.py").includes('"'+plan.schema+'"'));
 ck("append boundary124+2=126",plan.provider_count_before===124&&plan.provider_count_after===126&&plan.extra_provider_count===2&&plan.source_object_files_before===248&&plan.source_object_files_added===4&&plan.source_object_files_after===252);
 ck("complete current plan pins",pinEq(plan.base_union_pin,H(cur("PROVIDER_UNION124.json")))&&pinEq(plan.complete_union_pin,H(cur("PROVIDER_UNION126.json")))&&pinEq(plan.validator_pin,H(cur("validate_received_originals.py"))));
 ck("one current group2/17/6",plan.groups.length===1&&plan.groups[0].selected_member_count===17&&desc.module_order.length===2&&desc.original_stage_receipts===6);
 ck("full CASE authority",pinEq(H(cur("received-task19-task26-groups/run-52289908648/CASE.json")),desc.case_origin)&&eq(desc.case_origin,plan.groups[0].case_origin)&&eq(desc.original,kase.original)&&eq(desc.original_partition,kase.original_partition));
 ck("strict original outcome retained",eq(kase.original_partition.accepted,plan.module_order)&&eq(kase.original_partition.failed,[target.module])&&kase.original_partition.unattempted.length===0);
 ck("descriptor identity and full provider order",desc.schema==="p196-verified-original-modules-receiving-v2"&&desc.status==="VERIFIED"&&eq(desc.module_order,plan.module_order)&&eq(desc.module_order,kase.providers.map(p=>p.module))&&eq(desc.carrier,plan.groups[0].carrier));
 ck("actual admitted descriptor pin",pinEq(H(raw("received:descriptor")),plan.groups[0].descriptor_origin)&&eq(scope.received_task19_task26_descriptor,plan.groups[0].descriptor_origin));
 ck("actual receiver source and run",desc.receiver.reviewed_source_commit==="04b0d6cd9dc2746272772bcf128c976ad66ed8b6"&&desc.receiver.run_id===52297686314&&eq(desc.receiver,plan.groups[0].receiver_identity));
 ck("actual batch2/6/17",batch.status==="VERIFIED"&&batch.selected_module_count===2&&batch.full_endpoint_count===6&&batch.original_stage_receipts===6&&batch.selected_member_count===17&&eq(batch.module_order,plan.module_order)&&eq(batch.groups[0].descriptor_origin,plan.groups[0].descriptor_origin));
 ck("explicit combined2 transport",desc.prior_archive_tool_requests===1&&desc.receiver_archive_requests===1&&desc.combined_archive_transfers===2&&batch.combined_archive_transfers===2&&transport.combined_archive_transfer_limit===2);
 ck("closed original/parser channels",transport.original_terminal_latch===transport.saved_parser_latch&&transport.saved_parser_latch==="CLOSED_SPENT1");
 ck("transport exception pin and origin",pinEq(H(cur("TASK19_TASK26_TRANSPORT_EXCEPTION.json")),plan.transport_exception_pin)&&eq(plan.transport_exception_origin,desc.transport_exception_origin)&&eq(desc.prior_archive_tool_acquisition,transport.prior_archive_tool_acquisition)&&eq(desc.original,transport.original));
 const context=JSON.parse(raw("member:dependency_context")),artifact=JSON.parse(raw("member:artifact_bindings"));
 ck("exact historical124 context",context.old_module_count===124&&context.provider_union_count===124&&context.source_object_files===248&&Object.keys(context.dependencies).length===124&&H(raw("member:dependency_context")).sha256===kase.dependency_context_sha256);
 for(const row of u124.providers)ck("original historical object/source "+row.module,eq(context.dependencies[row.module].object,pair(row.object))&&eq(context.dependencies[row.module].source,pair(row.source))&&eq(kase.expected_old_objects[row.module],pair(row.object)));
 const available=new Map(u124.providers.map(r=>[r.module,r]));
 for(const [i,p]of kase.providers.entries()){
  const row=u.providers[124+i],members=row.member_origins,rec=JSON.parse(raw("member:"+p.module+"/accepted_record"));
  ck("received provider identity "+i,row.module===p.module&&row.restoration==="received_task19_task26"&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.accepted_key===null);
  ck("exact original accepted record "+i,eq(rec,p.accepted_record)&&eq(desc.accepted_records[i],p.accepted_record)&&rec.status==="STANDALONE_ACCEPTED_MODULE"&&eq(rec.endpoints,p.endpoints));
  ck("provider source/object exact "+i,eq(pair(row.source),pair(p.source))&&row.source.git_blob===p.source.git_blob&&eq(pair(row.object),p.object)&&eq(desc.providers[p.module].source,pair(p.source))&&eq(desc.providers[p.module].object,p.object));
  ck("received pair origins "+i,row.source.received_commit===desc.carrier.commit&&row.object.commit===desc.carrier.commit&&row.source.received_git_blob===members.source.git_blob&&row.object.git_blob===members.object.git_blob);
  ck("accepted source/audit body "+i,pinEq(H(raw("member:"+p.module+"/source")),members.source)&&pinEq(H(raw("member:"+p.module+"/audit")),members.audit));
  ck("full original type custody "+i,eq(desc.full_public_types[p.module],p.full_type));
  ck("same ordered direct imports "+i,eq(row.imports,p.imports)&&eq(desc.providers[p.module].imports,p.imports)&&p.imports.every(dep=>available.has(dep)));
  for(const dep of p.imports)ck("same direct pair "+i+" "+dep,eq(p.direct_dependency_pins[dep],{source:pair(available.get(dep).source),object:pair(available.get(dep).object)}));
  for(const phase of ["compile","replay","audit"]){const role=phase+"_receipt",rawReceipt=raw("member:"+p.module+"/"+role),sr=JSON.parse(rawReceipt),origin=members[role],saved=p.saved_stage_records.find(r=>r.kind===phase),receipt=rec.stage_receipts.find(x=>x.name.endsWith("-"+phase));
   ck("complete receipt pin "+i+" "+phase,pinEq(H(rawReceipt),origin)&&H(rawReceipt).sha256===receipt.sha256&&receipt.status==="PASS");
   ck("complete saved receipt "+i+" "+phase,eq(sr,saved)&&sr.status==="PASS");
  }
  ck("no sorry axioms accepted "+i,Object.values(rec.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&Object.keys(rec.observed_axioms).length===p.endpoints.length);
  available.set(p.module,row);
 }
 const receivedEntries=Object.entries(desc.carrier.members);
 ck("17 member names",receivedEntries.length===17&&new Set(receivedEntries.map(([,v])=>v.original_member)).size===17);
 for(const [role,o]of receivedEntries){ck("member role path "+role,o.commit===desc.carrier.commit&&o.path===kase.output_prefix+"/members/"+o.original_member);ck("original bundle binding "+role,role==="artifact_bindings"?!(o.original_member in artifact.files):eq(artifact.files[o.original_member],pair(o)));}
 ck("measured aggregate",plan.measured_selected_and_descriptor_bytes===H(raw("received:descriptor")).bytes+receivedEntries.reduce((n,[,o])=>n+o.bytes,0)&&plan.measured_selected_and_descriptor_bytes<=plan.limits.max_total_bytes);
 ck("fixed restorer caps",eq(plan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 const rest=cur("restore_received_task19_task26.py"),donor=cur("restore_received_task32.py"),rd=json("RESTORATION_DELTA.json"),rb=blocks(rest),db=blocks(donor);
 ck("whole restorer donor/current",rd.complete_donor===donor&&rd.complete_current===rest&&rd.old_donor_file_modified===false);
 for(const k of rd.utility_functions_literal)ck("literal restorer utility "+k,rb[k]===db[k]);
 ck("restorer module set fixed",rest.includes('MODULES = ("'+plan.module_order.join('", "')+'",)'));
 for(const [name,expected]of Object.entries({PLAN_PIN:H(cur("EXTRA_RECEIVED_TASK19_TASK26_PLAN.json")),BASE_UNION_PIN:H(cur("PROVIDER_UNION124.json")),COMPLETE_UNION_PIN:H(cur("PROVIDER_UNION126.json")),VALIDATOR_PIN:H(cur("validate_received_originals.py"))}))ck("restorer constant "+name,eq(JSON.parse(rest.match(new RegExp("^"+name+" = (.+)$","m"))[1]),expected));
 ck("literal validator14690",H(cur("validate_received_originals.py")).bytes===14690&&H(cur("validate_received_originals.py")).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 const cache=json("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=JSON.parse(raw("baseline:manifest")),binding=json("ORIGIN_CACHE_BINDING.json"),tree=json("ACTUAL_CACHE_TREE.json"),reader=cur("git_origin_cache.py");
 ck("reader actual binding schema/status",binding.schema==="p196-git-origin-cache-binding-v1"&&binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&reader.includes('"'+binding.schema+'"')&&reader.includes('"'+binding.status+'"'));
 ck("current cache517/115/48",cache.entries.length===517&&Object.keys(cache.original_api_commits).length===115&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===48&&reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 517, 115, 48"));
 ck("cache prefix current",reader.includes('CACHE_PREFIX = "'+binding.cache_prefix+'"')&&binding.cache_prefix===cache.cache_prefix&&binding.cache_prefix.endsWith("/origin-cache"));
 ck("cache manifest pin",pinEq(H(cur("GIT_ORIGIN_CACHE_MANIFEST.json")),binding.manifest_origin)&&binding.manifest_origin.commit===binding.snapshot_commit&&binding.snapshot_actual_metadata.sha===binding.snapshot_commit&&binding.snapshot_actual_metadata.tree.sha===binding.snapshot_tree);
 const leaves=new Map(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));ck("actual cache tree517",tree.sha===binding.snapshot_cache_tree&&leaves.size===517&&!tree.truncated);
 for(let i=0;i<496;i++){const e=cache.entries[i],o=oldCache.entries[i];ck("literal inherited cache "+i,eq({...e,cache_path:o.cache_path},o));}
 for(const [sha,meta]of Object.entries(oldCache.original_api_commits))ck("literal inherited origin "+sha,eq(cache.original_api_commits[sha],meta));
 for(const e of cache.entries){const l=leaves.get(e.original_commit+"/"+e.original_path);ck("actual current cache leaf "+e.original_commit+"/"+e.original_path,!!l&&l.mode==="100644"&&l.type==="blob"&&l.sha===e.expected.git_blob_sha1&&l.size===e.expected.bytes&&e.cache_path===cache.cache_prefix+"/"+e.original_commit+"/"+e.original_path);}
 ck("new entries19 ordinary2 opaque",cache.entries.slice(496).filter(e=>e.content_kind==="utf8").length===19&&cache.entries.slice(496).filter(e=>e.content_kind==="opaque_binary").length===2);
 for(const e of cache.entries.slice(496)){let tr=cache.original_api_commits[e.original_commit].tree.sha;let ok=e.original_root_tree===tr&&e.original_path_chain.length===e.original_path.split("/").length;for(let i=0;i<e.original_path_chain.length;i++){const x=e.original_path_chain[i];ok&&=x.parent_tree_sha===tr&&x.path===e.original_path.split("/")[i];if(i+1<e.original_path_chain.length){ok&&=x.type==="tree"&&x.mode==="040000";tr=x.sha;}else ok&&=x.type==="blob"&&x.mode==="100644"&&x.sha===e.expected.git_blob_sha1&&x.size===e.expected.bytes;}ck("new original path "+e.original_path,ok);}
 ck("current no opaque reads",binding.opaque_payloads_read_during_preparation===0&&cache.entries.slice(496).filter(e=>e.content_kind==="opaque_binary").every(e=>e.snapshot_author_payload_reads===0));
 const workflow=cur("research-serotine95-next-history.yml.txt"),prefix=code.match(/^SOURCE_PACKET="([^"]+)"/m)[1];
 ck("workflow all current invocations",!workflow.includes("actual196-next-three-nongrowing-return-chain-native-preparation")&&workflow.includes(prefix+"/restore_received_task19_task26.py")&&workflow.includes(prefix+"/prepare_next_history_gate.py"));
 ck("old objects import-only",!scope.targets.some(t=>plan.module_order.includes(t.module))&&scope.old_builds===0&&scope.old_replays===0&&scope.receiver_original_requests_in_this_gate===0);
 return {schema:"p196-task42-only-source-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0};
}
module.exports={check:checkTask42};
