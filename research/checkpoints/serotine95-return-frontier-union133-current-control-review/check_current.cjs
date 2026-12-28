"use strict";
function checkCurrent(input,H){
 const out=[],ok=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const body=n=>input.files[n], J=n=>JSON.parse(body(n)), P=input.prefix;
 const contract=J("bound:CONTROL_REVIEW_CONTRACT.json"), binding=J("bound:ACTUAL_SOURCE_BINDING.json"), old=J("baseline:CONTROL_REVIEW.json"), manifest=J("CORE_MANIFEST.json");
 ok("actual-current-source",input.core==="eeb7d60a4e71490993578d32ebf95154a8841953"&&input.core_meta.sha===input.core&&input.core_meta.tree.sha===input.core_tree);
 ok("actual-current-parent",input.core_meta.parents.length===1&&input.core_meta.parents[0].sha==="3f7aeaebf7ce4552d48c0667f7f38d3c70767c7a");
 ok("actual-preparation-tree",input.actual_preparation_path.leaf.sha===binding.source_preparation_tree);
 ok("binding-current-core",binding.source_commit===input.core&&binding.source_tree===input.core_tree&&binding.prefix===P);
 ok("current-contract",contract.reviewed_commit===input.core&&contract.required_report_schema==="p196-next-seven-return-frontier-control-review-v1"&&contract.controls_required.length===2&&contract.excluded_runtime_author_agent==="/root/verification_access");
 ok("historical-root-authority",old.reviewed_commit==="b6f003fd882dafd709f38e792815b65e7bc9beeb"&&old.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&old.checks_failed===0&&old.reviewer_agent==="/root");
 for(const [n,raw]of Object.entries(input.files))ok("whole-body:"+n,pin(H(raw),input.references[n]));
 for(const [n,p]of Object.entries(manifest.files)){const leaf=input.actual_leaves[n]?.leaf;ok("actual-current-leaf:"+n,!!leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);}
 ok("core-input-count",Object.keys(binding.input_pins).length===86&&binding.input_count===86&&binding.role_count===89);
 for(const [n,p]of Object.entries(binding.input_pins))ok("executable-input-pin:"+n,pin(p,manifest.files[n]));
 for(const [role,p]of Object.entries(contract.roles)){
  const n=p.path.slice(P.length+1), prior=old[role];
  ok("control-role:"+role,p.path===P+"/"+n&&pin(p,manifest.files[n])&&pin(p,binding.roles[role]));
  if(prior&&pin(prior,p))ok("inherited-role:"+role,prior.path.endsWith("/"+n));
  else ok("current-role-body:"+role,typeof body(n)==="string"&&pin(H(body(n)),p));
 }
 const programs=J("PROGRAM_DELTA.json");
 for(const pair of programs.pairs){
  let before=body("baseline:"+pair.baseline_path),after=body(pair.path),forward=before,inverse=after;
  ok("program-base:"+pair.path,pin(H(before),pair.baseline));
  for(let i=0;i<pair.frames.length;i++){const f=pair.frames[i],count=forward.split(f.before).length-1;ok("forward-frame:"+pair.path+":"+i,count===f.count);forward=forward.split(f.before).join(f.after);}
  ok("complete-forward:"+pair.path,forward===after&&pin(H(after),pair.current_pin));
  for(let i=pair.frames.length-1;i>=0;i--){const f=pair.frames[i],count=inverse.split(f.after).length-1;ok("inverse-frame:"+pair.path+":"+i,count===f.count);inverse=inverse.split(f.after).join(f.before);}
  ok("complete-inverse:"+pair.path,inverse===before);
 }
 const fb=J("FUNCTION_BINDINGS.json"),base=body("baseline:prepare_next_history_gate.py"),cur=body("prepare_next_history_gate.py");
 function block(s,label,method){const marker="\n"+label,at=s.indexOf(marker),start=s.startsWith(label)?0:at<0?-1:at+1;if(start<0)throw Error("Missing block "+label);const rest=s.slice(start+label.length);const rx=method?/\n(?:    def |def |class )/g:/\n(?:def |class )/g;const m=rx.exec(rest);const separator=method&&m&&!m[0].startsWith("\n    ")?0:1;return s.slice(start,m?start+label.length+m.index+separator:s.length);}
 for(const [kind,list]of [["block",fb.blocks],["method",fb.native_methods]])for(const f of list){const x=block(base,f.declaration,kind==="method"),y=block(cur,f.declaration,kind==="method");ok(kind+"-before:"+f.declaration,pin(H(x),f.before));ok(kind+"-after:"+f.declaration,pin(H(y),f.after));ok(kind+"-literal:"+f.declaration,(x===y)===f.literal);}
 ok("literal-stage",pin(H(block(cur,"    def stage(",true)),fb.complete_stage)&&block(cur,"    def stage(",true)===block(base,"    def stage(",true));
 ok("block-inheritance",fb.literal_blocks===23&&fb.total_blocks===28&&fb.literal_native_methods===5&&fb.total_native_methods===7);
 const meta=J("METADATA_DELTA.json");
 for(const p of meta.pairs){const before=JSON.stringify(p.before,null,2)+"\n",after=JSON.stringify(p.after,null,2)+"\n";ok("metadata-before:"+p.path,pin(H(before),p.before_pin));ok("metadata-after:"+p.path,after===body(p.path)&&pin(H(after),p.after_pin));const role=Object.keys(old).find(k=>old[k]&&typeof old[k]==="object"&&old[k].path?.endsWith("/"+p.path));ok("metadata-historical-authority:"+p.path,!!role&&pin(old[role],p.before_pin));}
 const scope=J("scope.json"),previous=J("baseline:scope.json"),inv=J("FULL_TYPE_INVENTORY.json");
 const expected=["ZeroArmHighSecondChainObstruction","OneFiveTwelveNineIncoming","TenThirteenEightReturnObstruction","TenThirteenSixteenReturnFrontier","TenThirteenSevenFourthSeventeenLowerBound","TenFourSixteenNineReturnFrontier","TenFourSixteenNineFiveExitSelection"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 ok("fixed-seven-order",same(scope.targets.map(t=>t.module),expected)&&same(inv.modules.map(t=>t.module),expected));
 ok("fixed-current-counts",scope.new_module_count===7&&scope.new_endpoint_count===16&&scope.new_native_stages===21&&scope.old_module_count===133&&scope.provider_union_count===133&&scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===16);
 ok("inactive-scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ok("source-author-excluded",contract.author_disclosure.includes("/root/verification_access")&&contract.distinct_reviewer_strings_required===true);
 ok("no-old-proof-processes",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0);
 const oldInv=meta.pairs.find(x=>x.path==="FULL_TYPE_INVENTORY.json").before;
 for(let i=0;i<7;i++){
  const t=scope.targets[i],short=t.module.split(".").pop(),a=J("source-api/"+short+"/API_BINDINGS.json"),g=J("source-reviews/"+short+"/COMBINED_REVIEW.json"),v=inv.modules[i],v0=oldInv.modules.find(x=>x.module===t.module);
  const src=body(t.source_path.slice(P.length+1)),audit=body(t.audit_path.slice(P.length+1)),pt=previous.targets.find(x=>x.module===t.module);
  ok("selected-source:"+short,pin(H(src),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  ok("selected-audit:"+short,pin(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  ok("source-genuine:"+short,g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&g.reviewed_commit===t.source_origin_commit&&g.source_origin===t.source_origin_commit&&typeof g.audit_origin==="string");
  ok("genuine-origin:"+short,pin(H(body("source-reviews/"+short+"/COMBINED_REVIEW.json")),t.original_source_review));
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ok("api-map:"+short+":"+k,same(v[k],a[k])&&same(v[k],g[k]));ok("literal-public-interface:"+short+":"+k,same(v[k],v0[k]));}
  ok("selected-imports:"+short,same(src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),t.imports));
  ok("source-audit-no-placeholders:"+short,!/\b(sorry|admit|axiom)\b/.test(src.replace(/--[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,""))&&!/\b(sorry|admit|axiom)\b/.test(audit.replace(/--[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));
  ok("unchanged-original-audit:"+short,t.audit_sha256===pt.audit_sha256&&t.audit_git_blob===pt.audit_git_blob);
  if(i>0)ok("unchanged-six-selected-sources:"+short,t.source_sha256===pt.source_sha256&&t.source_git_blob===pt.source_git_blob&&t.source_origin_commit===pt.source_origin_commit);
  else ok("measured-Task14-repair",t.source_origin_commit==="709d12001c07c661abdf2c8de66489ba1fd8daaa"&&t.original_source_review.commit==="faea681581de936cfc85cade3644642cbabc26fc"&&src.includes("have haCases : a = 0 ∨ a = 1 := by omega")&&src.includes("rcases hcCases with rfl | rfl <;> omega"));
  for(const ep of t.endpoints){const name=ep.split(".").pop(),start=src.indexOf("theorem "+name)+("theorem "+name).length,end=src.indexOf(":=",start);ok("whole-source-header:"+ep,src.slice(start,end)===v.raw_public_types[ep]);ok("whole-audit-header:"+ep,audit.includes("example"+v.raw_expanded_types[ep]+":="));ok("exact-caller-count:"+ep,v.argument_order[ep].length===v.explicit_argument_counts[ep]);ok("caller-applied:"+ep,audit.replace(/\s+/g," ").includes(ep+" "+v.argument_order[ep].join(" ")));}
 }
 const oldUnion=J("PROVIDER_UNION132.json"),union=J("PROVIDER_UNION133.json"),last=union.providers[132],admitted=input.admitted_provider;
 ok("literal132-provider-union",pin(H(body("PROVIDER_UNION132.json")),old.complete_provider_union));
 ok("133-only-one-append",union.providers.length===133&&union.provider_count===133&&same(union.providers.slice(0,132),oldUnion.providers)&&same(union.order,union.providers.map(x=>x.module)));
 ok("received-provider-import-only",last.module==="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"&&!expected.includes(last.module)&&last.accepted_proof_replay_allowed===false&&last.restoration==="received_zero_arm_incoming"&&last.accepted_key===null);
 ok("admission-provider-identity",last.module===admitted.module&&same(last.imports,admitted.imports)&&pin(last.source,admitted.source_origin)&&pin(last.object,admitted.object_origin)&&same(last.descriptor_origin,admitted.descriptor_origin));
 ok("actual-root-custody",union.root_custody_admission_confirmed===true&&scope.root_custody_admission_final==="22daacd25e2bfab3be809e9a74044ddb56905c51");
 const project=J("PROJECT_CLOSURE.json"),p0=meta.pairs.find(x=>x.path==="PROJECT_CLOSURE.json").before;
 ok("project-complete-graph-preserved",same(project.project_order,p0.project_order)&&same(project.project_edges,p0.project_edges)&&project.project_order.length===140);
 ok("project-physical-inventory-preserved",project.legacy_graft_count===111&&project.legacy_module_count===6&&same(project.legacy_modules,p0.legacy_modules));
 const fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 for(let i=0;i<133;i++){const row=union.providers[i],pr=project.old_modules[i];ok("project-old-projection:"+i,same(pr,Object.fromEntries(fields.map(k=>[k,row[k]]))));}
 const available=new Set(union.order);for(const t of scope.targets){ok("selected-dependency-closure:"+t.module,t.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x)));available.add(t.module);}
 const cm=J("GIT_ORIGIN_CACHE_MANIFEST.json"),bm=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),oldPrefix=J("INHERITANCE.json").baseline_prefix;
 ok("cache-current-counts",cm.entries.length===641&&Object.keys(cm.original_api_commits).length===164&&cm.scope.opaque_binary_entries===55);
 const by=new Map(cm.entries.map(x=>[x.original_commit+":"+x.original_path,x]));
 for(const e of bm.entries){const n=by.get(e.original_commit+":"+e.original_path),expectedEntry={...e,cache_path:e.cache_path.replace(oldPrefix,P)};ok("literal-cache-entry:"+e.original_commit+":"+e.original_path,!!n&&same(n,expectedEntry));}
 for(const [id,c]of Object.entries(bm.original_api_commits))ok("literal-origin-commit:"+id,same(c,cm.original_api_commits[id]));
 ok("cache-tree-actual",input.actual_cache_path.leaf.sha===J("ORIGIN_CACHE_BINDING.json").snapshot_cache_tree);
 const adds=meta.cache_delta.actual_additions,delta=input.actual_cache_delta;
 ok("cache-exact-additions",adds.length===14&&delta.length===14&&delta.every(d=>!d.before&&d.after));
 for(const e of adds){const n=by.get(e.original_commit+":"+e.original_path),relative=e.cache_path.slice((P+"/origin-cache/").length),d=delta.find(x=>x.path===relative);ok("new-cache-leaf:"+relative,!!d&&same(n,e)&&d.after.sha===e.expected.git_blob_sha1&&d.after.size===e.expected.bytes);}
 const group=J("EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json").groups[0],plan=J("EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json"),caseData=J("received-zero-arm-incoming-groups/run-52385031878/CASE.json"),descriptor=input.received_descriptor;
 ok("one-received-case",plan.groups.length===1&&plan.provider_count_before===132&&plan.provider_count_after===133&&plan.source_object_files_added===2&&group.selected_member_count===10&&caseData.providers.length===1);
 ok("actual-descriptor-custody",same(group.descriptor_origin,admitted.descriptor_origin)&&same(group.carrier,descriptor.carrier)&&same(group.receiver_identity,descriptor.receiver)&&same(group.original,descriptor.original));
 ok("same-original-historical-context",caseData.original_old_module_count===132&&caseData.dependency_context_sha256===descriptor.dependency_context_sha256&&same(Object.entries(caseData.expected_old_objects).sort(([a],[b])=>a.localeCompare(b)),Object.entries(descriptor.expected_old_objects).sort(([a],[b])=>a.localeCompare(b)))&&same(caseData.original_partition,descriptor.original_partition));
 ok("import-only-plan",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&plan.production_intake_performed_by_this_preparation===false);
 ok("fixed-receiver-object-cap",plan.limits.max_object_bytes===1370544&&plan.measured_largest_object_bytes===1370544);
 const wf=body("research-serotine95-next-history.yml.txt");
 ok("fixed-native-resources",wf.includes('LEAN_NUM_THREADS: "1"')&&wf.includes("ulimit -v 8388608")&&wf.includes("ulimit -t 1200")&&wf.includes("timeout --signal=TERM --kill-after=10s 1200")&&wf.includes('taskset -c "$R95_CPU"')&&wf.includes("timeout-minutes: 40"));
 ok("strict-stage-preserved",block(cur,"    def stage(",true)===block(base,"    def stage(",true)&&cur.includes('len(self.receipts)==21 and len(self.accepted)==7'));
 ok("accepted-zero-arm-never-targeted",same(scope.targets.map(x=>x.module),expected)&&cur.includes("assert module not in old and module not in EXPECTED_MODULES"));
 ok("current-controls-required",contract.current_approval===false&&contract.source_identity_binding_pending===false&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 return {schema:"p196-root95-current-seven-runtime-checks-v1",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length};
}
module.exports={checkCurrent};
