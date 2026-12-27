"use strict";
function checkFiveRuntime(input,g,sourceInput,H,R){
 const f=g.files,checks=[],ok=(name,test)=>{checks.push({name,passed:!!test});if(!test)throw Error(name);};
 const J=n=>JSON.parse(f[n]),scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),
 base=input.baseline,cn="prepare_five_union93_gate.py",wn="research-serotine95-five-exterior-union93.yml.txt",
 c=f[cn],w=f[wn],prefix=input.prefix;
 const selected=["FourteenThreeNineIncomingProfile","FourteenTwelveEighteenIncomingProfile","SevenSixNineIncomingProfile","EightThirteenFiveIncomingProfile","EightThirteenFiveExteriorSelectedGrowth"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 ok("fixed FIVE order",R.same(scope.targets.map(t=>t.module),selected));
 ok("full5 and15 stages",scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15);
 ok("unchanged provider93 and old6/111",scope.old_module_count===93&&scope.provider_union_count===93&&scope.legacy_module_count===6&&scope.legacy_graft_count===111);
 ok("inactive scope",scope.status==="PREPARED_INACTIVE");
 for(const n of ["source_commit","activation_base","root_control_review","independent_control_review"])ok("unfrozen "+n,scope[n]===null);
 ok("owned branch preserved",scope.activation_branch===JSON.parse(base.scope).activation_branch);
 ok("actual completed retirement",input.retirement.sha==="f8ac0c32ca2881306cddde512a300860a71b674c");
 ok("actual repaired source",input.source_repair.commit==="8cdb3b2e7c83a1af4ce06647e95ac1a825d817bd"&&input.source_repair.delta_bytes===2);
 ok("actual source genuine",input.source_repair.genuine_report==="63b906390ec575ff72c1b0bc6c6b76513a2765b3"&&input.source_repair.genuine_final==="080c3e7673e533cc58636793841fd1344175c9c3");
 ok("descriptor exact",g.descriptor===H(R.stable(scope.targets)).sha256&&contract.target_descriptor_sha256===g.descriptor);
 const ff=(name,start)=>{let s=start;for(const x of g.frames.filter(x=>x.file===name)){ok("unique forward "+x.id,s.split(x.before).length===2);s=R.once(s,x.before,x.after);}return s;};
 ok("whole controller forward",ff(cn,base.controller)===c);
 ok("whole workflow forward",ff(wn,base.workflow)===w);
 for(const [n,current,old]of [[cn,c,base.controller],[wn,w,base.workflow]]){let s=current;
  for(const x of g.frames.filter(x=>x.file===n).slice().reverse()){ok("unique inverse "+x.id,s.split(x.after).length===2);s=R.once(s,x.after,x.before);}
  ok("whole inverse "+n,s===old);
 }
 const before=R.blocks(base.controller),after=R.blocks(c),names=after.list.map(x=>x.name);
 ok("same complete callable inventory",R.same(names,before.list.map(x=>x.name)));
 const changed=after.list.filter(x=>x.body!==before.list.find(y=>y.name===x.name).body).map(x=>x.name);
 ok("only four changed callables",R.same(changed,["load_scope","bind_control_review","preflight","NativeGate"]));
 for(const b of after.list)if(!changed.includes(b.name))ok("unchanged whole callable "+b.name,b.body===before.list.find(x=>x.name===b.name).body);
 const body=(list,name)=>list.find(x=>x.name===name).body;
 let ng=body(before.list,"NativeGate");
 for(const [a,b]of [
 ['len(self.receipts)==24 and len(self.accepted)==8','len(self.receipts)==15 and len(self.accepted)==5'],
 ['"modules":self.accepted,"endpoint_count":8,"explicit_imported_types":8,','"modules":self.accepted,"endpoint_count":5,"explicit_imported_types":5,'],
 ['"strict_compilations":8,"official_same_object_replays":8,"native_processes":24,','"strict_compilations":5,"official_same_object_replays":5,"native_processes":15,']
 ])ng=R.once(ng,a,b);
 ok("all strict stage bytes and guards unchanged",ng===body(after.list,"NativeGate"));
 ok("full prepare and provider93 processing unchanged",body(before.list,"prepare")===body(after.list,"prepare"));
 const frames=J("CONTROL_DELTA.json");
 ok("published exact forward inverse frames",R.same(frames.frames,g.frames)&&R.same(frames.reader_frames,input.reader_frames));
 ok("18 controller workflow frames",g.frames.length===18&&g.frames.filter(x=>x.file===cn).length===13);

 const immutable=["original_provider.py","restore_original_members.py","restore_union91.py","restore_existing_git2.py","PROVIDER_UNION.json","PROVIDER_UNION93.json","EXTRA_PROVIDER_RESTORATION_PLAN.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","CARRIER85_MANIFEST.json","CARRIER85_INVENTORY.json","CARRIER85_NATIVE_ACCEPTANCES.json","RECEIVING_BINDING.json","RECEIVED_1912.json","RECEIVER_EXPECTED_PLAN.json","NATIVE_1912_EXPECTED.json","minimal-dependency-closure.json","original92_SHA256SUMS.json","original-foundation-acceptance.json"];
 for(const n of immutable)ok("exact accepted restoration input "+n,f[n]===sourceInput.baseline.support[n]);
 const union=J("PROVIDER_UNION93.json"),baseUnion=J("PROVIDER_UNION.json"),project=J("PROJECT_CLOSURE.json");
 ok("base91 retained",baseUnion.provider_count===91);
 ok("complete93 provider rows",union.provider_count===93&&Object.keys(union.providers).length===93);
 ok("98 DAG nodes",project.project_order.length===98&&project.old_modules.length===93&&project.new_modules.length===5);
 ok("no accepted target selected",!JSON.parse(base.scope).targets.slice(0,3).some(x=>selected.includes(x.module)));
 ok("no newly accepted EIGHT provider added",!JSON.parse(base.scope).targets.slice(0,3).some(x=>union.providers.some(p=>p.module===x.module)));
 ok("internal selected8135 dependency ordered",scope.targets[4].imports.includes(scope.targets[3].module));
 for(const [role,p]of Object.entries(contract.roles)){const n=p.path.slice(prefix.length+1);ok("current role "+role,p.path.startsWith(prefix+"/")&&typeof f[n]==="string"&&R.same(H(f[n]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 ok("24 complete current roles",Object.keys(contract.roles).length===24);
 ok("current approval not invented",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&contract.current_approval===false&&contract.current_root_control===null&&contract.current_independent_control===null);
 ok("two current independent controls required",R.same(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true);
 ok("review exact schema",contract.required_report_schema==="p196-five-exterior-union93-control-review-v1"&&c.includes(contract.required_report_schema));
 ok("required original acceptance literals preserved",R.same(contract.required_literals,base.contract.required_literals));
 const schemas=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 ok("only two source schemas",R.same(schemas.allowed,["p196-independent-source-api-review-v1","p196-genuine-source-api-review-v1"]));
 for(let k=0;k<scope.targets.length;k++){const t=scope.targets[k],r=JSON.parse(f[t.original_source_review.local_file]);
  for(const kind of ["source","audit"]){const n=t[kind+"_path"].slice(prefix.length+1),p=H(f[n]);ok(kind+" complete immutable pin "+k,p.bytes===t[kind+"_bytes"]&&p.sha256===t[kind+"_sha256"]&&p.git_blob===t[kind+"_git_blob"]);}
  const p=H(f[t.original_source_review.local_file]),z=t.original_source_review;
  ok("full genuine immutable pin "+k,p.bytes===z.bytes&&p.sha256===z.sha256&&p.git_blob===z.git_blob);
  ok("exact per-target source-review schema "+k,schemas.per_module[t.module]===t.source_review_schema&&r.schema===t.source_review_schema&&schemas.allowed.includes(r.schema));
  ok("single literal full audit "+k,t.explicit_imported_types===1&&t.endpoints.length===1&&f[t.audit_path.slice(prefix.length+1)].includes(t.endpoints[0]));
 }
 const inputPins=JSON.parse(c.match(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS/)[1]);
 for(const [n,p]of Object.entries(inputPins)){const h=H(f[n]);ok("controller immutable input "+n,h.bytes===p.bytes&&h.sha256===p.sha256&&(!p.git_blob||h.git_blob===p.git_blob));}
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const m=c.match(new RegExp(name+"=\\[[\\s\\S]*?\\n\\]")),v=JSON.parse(m[0].slice(name.length+1));ok("unique complete "+name,new Set(v).size===v.length&&v.every(n=>typeof f[n]==="string"||n==="AUTHOR_CHECKS.json"));ok("five genuine files "+name,v.filter(n=>n.startsWith("reviews/")).length===5);}

 const cache=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=JSON.parse(sourceInput.baseline.cache_manifest),binding=J("ORIGIN_CACHE_BINDING.json");
 const address=e=>e.original_commit+"\n"+e.original_path,byAddress=new Map(cache.entries.map(e=>[address(e),e]));
 ok("exact200 unique cache addresses",cache.entries.length===200&&byAddress.size===200);
 ok("48 actual original records",Object.keys(cache.original_api_commits).length===48);
 ok("16 opaque members remain unread",cache.entries.filter(e=>e.content_kind==="opaque_binary").length===16);
 for(const e of oldCache.entries){const n=byAddress.get(address(e)),expected={...e,cache_path:prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path};ok("retained exact mapping "+address(e),R.same(n,expected));}
 const oldAddresses=new Set(oldCache.entries.map(address)),added=cache.entries.filter(e=>!oldAddresses.has(address(e)));
 ok("only three current source repair mappings",oldCache.entries.length===197&&added.length===3&&added.every(e=>["8cdb3b2e7c83a1af4ce06647e95ac1a825d817bd","63b906390ec575ff72c1b0bc6c6b76513a2765b3"].includes(e.original_commit)));
 ok("actual data snapshot externally bound",binding.snapshot_commit==="1c9ae13d38434de8392f238ac8e7f1f2f8008dc3"&&binding.snapshot_actual_metadata.sha===binding.snapshot_commit&&binding.snapshot_actual_metadata.tree.sha===binding.snapshot_tree);
 ok("data summary successor follows original source snapshot",R.same(binding.snapshot_actual_metadata.parents.map(p=>p.sha),["689fce65cce767e682f01b2673b6159d2915b62b"])&&binding.source_review_final==="080c3e7673e533cc58636793841fd1344175c9c3");
 ok("snapshot cache tree exact",binding.snapshot_cache_tree==="7d2262131e0eb550ecdd435ce636425764a53529");
 ok("manifest body externally pinned",R.same(H(f["GIT_ORIGIN_CACHE_MANIFEST.json"]),{bytes:binding.manifest_origin.bytes,sha256:binding.manifest_origin.sha256,git_blob:binding.manifest_origin.git_blob}));
 ok("snapshot path endpoints exact",binding.snapshot_cache_path_chain[0].tree===binding.snapshot_tree&&binding.snapshot_cache_path_chain.at(-1).sha===binding.snapshot_cache_tree);
 for(let k=1;k<binding.snapshot_cache_path_chain.length;k++)ok("snapshot tree link "+k,binding.snapshot_cache_path_chain[k].tree===binding.snapshot_cache_path_chain[k-1].sha);
 let reader=base.reader;for(const x of input.reader_frames)reader=R.once(reader,x.before,x.after);
 ok("only two reader globals changed",input.reader_frames.length===2&&reader===f["git_origin_cache.py"]);
 for(const x of input.reader_frames.slice().reverse())reader=R.once(reader,x.after,x.before);
 ok("reader whole inverse",reader===base.reader);
 ok("reader complete callable bodies exact",R.same(R.blocks(base.reader).list,R.blocks(f["git_origin_cache.py"]).list));
 ok("reader count constants200/48/16",f["git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 200, 48, 16"));
 let expectedWorkflow=base.workflow;
 for(const [a,b]of [
 ["name: Verify eight exterior modules against 93 restored accepted providers","name: Verify five exterior modules against 93 restored accepted providers"],
 ["group: p196-serotine95-eight-exterior-union93","group: p196-serotine95-five-exterior-union93"],
 ["name: Check eight reviewed modules, eight endpoints and 93 accepted providers","name: Check five reviewed modules, five endpoints and 93 accepted providers"],
 ["name: Eight strict compiles, official same-object replays and eight full-type imported audits","name: Five strict compiles, official same-object replays and five full-type imported audits"]
 ])expectedWorkflow=R.once(expectedWorkflow,a,b);
 expectedWorkflow=expectedWorkflow.replaceAll(base.source_prefix,prefix).replaceAll("prepare_eight_union93_gate.py",cn);
 ok("workflow resources permissions and branch exact",expectedWorkflow===w);
 ok("no active workflow emitted",Object.keys(f).every(n=>!n.startsWith(".github/workflows/")));
 const ready=J("READINESS.json");
 ok("current control and activation remain pending",ready.current_runtime_commit===null&&ready.current_root_control===null&&ready.current_independent_control===null&&ready.activation_base===null);
 ok("no native original payload or ref action",ready.native_executions===0&&ready.original_endpoint_requests===0&&ready.opaque_payload_reads===0&&ready.ref_mutations===0);
 return {schema:"p196-five-runtime-author-checks-v1",status:"PASS_STATIC_RUNTIME_BOUNDARIES_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,
  source_preparation_checks:215,source_preparation_counted_separately:true,new_modules:5,full_endpoints:5,new_stages:15,providers:93,source_object_files:186,
  exact_runtime_frames:g.frames.length,reader_frames:2,changed_controller_callables:changed,unchanged_controller_callables:g.unchanged,
  original_endpoint_requests:0,log_body_reads:0,opaque_payload_reads:0,python_or_lean_executions:0,native_executions:0,ref_mutations:0};
}
