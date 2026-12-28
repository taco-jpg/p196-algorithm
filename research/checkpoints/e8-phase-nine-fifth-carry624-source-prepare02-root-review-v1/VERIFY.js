function verifyRootFifthPrepare02(I,texts,API,INV,M,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,pass,detail={})=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const get=k=>{const p=I.refs[k];ck("ordinary input "+k,typeof texts[p.git_blob]==="string"&&eq(G.textPin(texts[p.git_blob]),p));return texts[p.git_blob];};
 const js=k=>JSON.parse(get(k)),d=get("driver"),od=get("baseline_driver"),wf=get("workflow"),owf=get("baseline_workflow");
 const outer=js("outer"),oldOuter=js("baseline_outer"),plan=js("proof_plan"),oldPlan=js("baseline_proof_plan"),desc=js("descriptor"),packet=js("target_packet"),api=js("target_api"),peer=js("source_review"),custody=js("source_custody"),pc=js("source_checks"),sinv=js("target_inverse"),map=js("input_map"),req=js("input_dependencies"),src=get("target_source");
 for(const u of M.complete_unique_payloads)ck("full unique ordinary "+u.pin.git_blob,typeof texts[u.pin.git_blob]==="string"&&eq(G.textPin(texts[u.pin.git_blob]),u.pin));
 ck("complete manifest count",M.complete_unique_payloads.length===100&&M.unique_ordinary_payload_bytes===10356621&&M.complete_unique_payloads.reduce((n,u)=>n+u.pin.bytes,0)===10356621);
 function apply(t,groups,back){for(const g of back?[...groups].reverse():groups){const before=back?g.new_text:g.old_text,after=back?g.old_text:g.new_text,positions=back?g.new_offsets_utf16:g.old_offsets_utf16;ck("literal multiplicity "+g.label+" "+back,positions.length===g.count);for(const pos of [...positions].reverse()){ck("literal body "+g.label+" "+pos+" "+back,t.slice(pos,pos+before.length)===before);t=t.slice(0,pos)+after+t.slice(pos+before.length);}}return t;}
 for(const [kind,a,b] of [["driver",od,d],["workflow",owf,wf]]){ck("forward "+kind,apply(a,INV.text[kind].groups,false)===b);ck("reverse "+kind,apply(b,INV.text[kind].groups,true)===a);}
 ck("exact changes",INV.text.driver.groups.length===15&&INV.text.workflow.groups.length===8&&INV.text.workflow.groups.reduce((n,g)=>n+g.count,0)===76);
 const changed=[];for(const f of API.functions){ck("complete function before "+f.name,od.slice(f.before.start_utf16,f.before.end_utf16)===f.before.text&&eq(G.textPin(f.before.text),f.before.pin));ck("complete function after "+f.name,d.slice(f.after.start_utf16,f.after.end_utf16)===f.after.text&&eq(G.textPin(f.after.text),f.after.pin));ck("exact signature "+f.name,f.before.header===f.after.header);if(f.before.text!==f.after.text)changed.push(f.name);}
 ck("only two function bodies",API.functions.length===42&&eq(changed,["common","validate_primitive_plan"]));
 ck("common changes exact checkout literal",API.functions.find(f=>f.name==="common").before.text.replaceAll("e8-phase-nine-fifth-carry624-checkout","e8-phase-nine-fifth-carry62402-checkout")===API.functions.find(f=>f.name==="common").after.text);
 for(const key of ["helpers","artifacts","source","original_intake","accepted_input","limits"])ck("unchanged outer "+key,eq(outer[key],oldOuter[key]));
 for(const key of ["runtime","limits","source_restoration_policy"])ck("unchanged proof plan "+key,eq(plan[key],oldPlan[key]));
 ck("first source02 branch",outer.branch==="research/e8-phase-nine-fifth-carry624-source-prepare02"&&wf.includes("branches: ["+outer.branch+"]")&&wf.includes("refs/heads/"+outer.branch));
 ck("outer runner exact",outer.runner.sha256===I.refs.driver.sha256&&outer.runner.bytes===126084);
 ck("workflow outer digest",wf.includes(I.refs.outer.sha256)&&!wf.includes(I.refs.baseline_outer.sha256));
 ck("workflow inherited actions",eq([...wf.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]),[...owf.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1])));
 ck("fixed compiler checker",plan.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&plan.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 ck("proof CPU wall retained",plan.limits.proof_action_cpu_seconds===1200&&plan.limits.proof_action_wall_seconds===1210);
 const rows=outer.staging.source_control_bindings;ck("all eight restored providers",rows.length===8&&eq(rows,oldOuter.staging.source_control_bindings));
 for(const b of rows){const leaf=I.runtime_leaves[b.control_path];ck("runtime helper "+b.role,leaf&&leaf.type==="blob"&&typeof texts[leaf.sha]==="string"&&G.textPin(texts[leaf.sha]).sha256===b.sha256&&G.textPin(texts[leaf.sha]).bytes===b.bytes);}
 const hist=rows.find(x=>x.role==="mandatory_historical_after622"),cur=rows.find(x=>x.role==="current_carry624_input_and_future_result_intake");
 ck("current c6b42 retained",I.runtime_leaves[cur.control_path].sha==="c6b42d5dfd25c7e5918db7cbe5920ff422b264eb");
 ck("historical c458 retained",I.runtime_leaves[hist.control_path].sha==="c45838dcea434ff52728e78acfd5a5039999550d"&&hist.path==="research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py");
 const currentText=texts[I.runtime_leaves[cur.control_path].sha];
 ck("transitive historical file demanded",currentText.includes("intake_after_scalar_moving622_c458_history.py")&&currentText.includes(hist.sha256));
 ck("unmodified restoration installs providers",API.functions.find(f=>f.name==="restore").whole_unchanged===true&&API.functions.find(f=>f.name==="prepare").whole_unchanged===true);
 ck("packet bare pin keys",eq(Object.keys(packet.source).sort(),["bytes","git_blob","sha256"])&&eq(packet.source,I.refs.target_source)&&packet.source_path===desc.targets[0].path);
 ck("packet new exact schema",packet.schema==="p196.e8-fifth-predecessor-proof-repair02-source-packet.v1"&&packet.status==="AUTHOR_SOURCE_API_STATIC_CLOSED_UNCOMPILED");
 const fieldRows=[[packet.scope,{source_modules:1,public_endpoints:2,own_declarations:8,private_helpers:6,unchanged_headers:8,unchanged_public_types:2,source_change_regions:10,complete_accepted_records:104,original_records:102,accepted_tail_records:1,accepted_carry_records:1,full_input_records:624,accepted_supplier_source_files:13,complete_supplier_spans:53,input_union:false,separate_accepted_sixth_context_imported:false},"packet.scope"],[peer,{schema:"p196.e8-fifth-source02-spatial-genuine-review.v1",status:"PASS_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED",reviewer:"spatial_cap_search",source_corrections:0,metadata_corrections:0,own_declarations:8,unchanged_headers:8,public_endpoints:2,accepted_dependencies:104,pending_providers:0,new_accepted_modules:0,new_accepted_endpoints:0,compiled:false,new_native_acceptance:false,check_count:1250,failed_checks:0},"peer"],[custody,{schema:"p196.e8-fifth-source02-spatial-genuine-custody.v1",status:"FULL_GENUINE_SOURCE_REVIEW_CLOSED_PASS_UNCOMPILED",independent_checks:1250,failed:0,peer_payloads:6,author_payloads_verified:45,author_payload_bytes_verified:4917540,source_regions_verified:10,headers_preserved:8,public_types_preserved:2,accepted_records_preserved:104,supplier_sources:13,supplier_spans:53,source_corrections:0,metadata_corrections:0,compiler_invoked:false,new_acceptance:false,original_requests:0,opaque_reads:0,LOCAL_gets:0,ref_writes:0,accepted_proof_replay:0},"custody"]];
 for(const [obj,fields,label] of fieldRows)for(const [k,v]of Object.entries(fields))ck("runtime predicate "+label+"."+k,eq(obj[k],v));
 for(const k of ["source_freeze","source_bundle","source_preparation","native_result"])ck("future null "+k,packet.native[k]===null);
 ck("peer zero integer actions",Object.values(peer.actions).every(v=>Number.isInteger(v)&&v===0));
 ck("peer exact checks",pc.check_count===1250&&pc.checks.length===1250&&pc.passed===1250&&pc.checks.every(x=>x.pass===true)&&eq(pc.failed,[]));
 ck("same source bindings",eq(peer.source,packet.source)&&eq(peer.source,I.refs.target_source)&&eq(peer.source_packet,desc.source_packet)&&eq(peer.source_packet,I.refs.target_packet)&&eq(peer.source_api,desc.source_api)&&eq(peer.source_api,I.refs.target_api)&&eq(peer.source_inverse,desc.source_inverse)&&eq(peer.source_inverse,I.refs.target_inverse));
 ck("saved failure bound",eq(peer.exact_strict_log,packet.exact_strict_log)&&eq(peer.exact_strict_log,sinv.exact_strict_log)&&eq(peer.saved_original_raw,packet.saved_original_raw)&&eq(peer.saved_original_raw,sinv.failed_original_raw));
 ck("same complete public types",eq(peer.public_types,api.public_types)&&eq(peer.public_types,packet.public_types)&&eq(peer.public_types.map(x=>x.header),desc.targets[0].intended_types.map(x=>x.source_header)));
 for(const t of peer.public_types)ck("public statement unique "+t.name,src.split(t.header).length===2);
 ck("sole target source exact",desc.targets.length===1&&desc.targets[0].git_blob===I.refs.target_source.git_blob&&Object.keys(plan.modules).length===1&&plan.target_order[0]===desc.targets[0].module);
 ck("target has no forbidden tokens",!(/\b(sorry|admit|axiom|native_decide|implemented_by)\b/).test(src));
 ck("input is exactly Carry624",Object.keys(map).length===624&&eq(outer.accepted_input,{intake_receipt_sha256:I.refs.input_receipt.sha256,modules_sha256:I.refs.input_map.sha256,pairs:624,source_plan_sha256:I.refs.input_plan.sha256}));
 const visited=new Set();function visit(n){if(visited.has(n))return;ck("accepted supplier exists "+n,!!map[n]);visited.add(n);for(const q of map[n].imports)if(q.startsWith("P196."))visit(q);}
 for(const n of desc.targets[0].imports)visit(n);
 ck("full104 closure",visited.size===104&&eq([...visited].sort(),Object.keys(req.records).sort())&&eq([...visited].sort(),desc.targets[0].required_project_dependency_names));
 for(const n of visited)ck("full exact supplier record "+n,eq(req.records[n],map[n]));
 ck("pending targets absent",!map[desc.targets[0].module]&&desc.scope.pending_external_providers===undefined||!map[desc.targets[0].module]&&eq(desc.scope.pending_external_providers,[]));
 const original=js("original_localcolumns_plan");ck("original465 evidence count",original.evidence.length===465&&plan.evidence.length===486);
 for(let n=0;n<465;n++)ck("original complete evidence "+n,eq(original.evidence[n],plan.evidence[n]));
 ck("original21 support plus8",original.support_files.length===21&&plan.support_files.length===29);
 for(let n=0;n<21;n++)ck("original complete support "+n,eq(original.support_files[n],plan.support_files[n]));
 ck("source-freeze unknown",desc.actual_source_freeze===null&&desc.native_result===null);
 return {schema:"p196.e8.fifth-prep02-root-independent-checks.v1",status:"PASS",check_count:checks.length,checks,failed:[],accepted_math_repeated:false,compiler_invoked:false};
}