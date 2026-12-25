function validateRouteCompact(d,sha){
 let checks=0;const req=(v,m)=>{checks++;if(!v)throw Error(m)};
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const {mapping,raw,originalMembers,plan,expectedProtected,intake,readback}=d;
 const byPath=Object.fromEntries(mapping.map(r=>[r.path,r]));
 const parse=p=>JSON.parse(raw[byPath[p].git_blob]);
 for(const r of mapping){const o=originalMembers[r.original_member];req(o&&o.git_blob===r.git_blob&&o.sha256===r.sha256&&o.bytes===r.bytes,"original identity "+r.path);if(!r.path.endsWith(".olean")){req(typeof raw[r.git_blob]==="string","raw text "+r.path);req(eq(sha(raw[r.git_blob]),{sha256:r.sha256,bytes:r.bytes}),"raw hash "+r.path)}}
 const c=parse("evidence/ProfileRcRouteProjection/compile_receipt.json"),i=parse("evidence/ProfileRcRouteProjection/invocation.json"),o=parse("evidence/ProfileRcRouteProjection/official/receipt.json"),m=plan.modules[0],eps=m.endpoints.map(x=>m.namespace+"."+x);
 req(plan.modules.length===1&&plan.endpoint_count===4,"scope");
 req(c.status==="COMPILER_SUCCESS"&&c.returncode===0&&c.official_replay===false&&c.old_import_build===false,"original compile");
 req(c.source_sha256===m.source_sha256&&c.object_sha256===m.object_sha256&&c.object_bytes===52368,"compiled identity");
 req(c.harness_sha256===m.compile_harness_sha256&&c.virtual_memory_limit_bytes===8589934592&&c.timeout_seconds===60,"compile boundary");
 req(eq(c.protected_inputs_before,c.protected_inputs_after)&&Object.keys(c.protected_inputs_before).length===820&&c.protected_inputs_unchanged===true,"compile protection");
 req(o.status==="PASS"&&i.status==="PASS","official success");
 req(eq(o.before,o.after)&&eq(o.before,i.expected_closure)&&eq(o.before,plan.closures[m.name])&&Object.keys(o.before).length===80,"same object closure");
 req(Object.keys(plan.accepted_module_pins).length===79,"accepted count");
 for(const [k,v]of Object.entries(plan.accepted_module_pins))req(eq(v,o.before[k]),"accepted pair "+k);
 req(eq(i.protected_before,i.protected_after)&&eq(i.protected_before,expectedProtected)&&Object.keys(i.protected_before).length===1153,"all original protection keys");
 req(eq(o.endpoints,eps)&&eq(Object.keys(i.ordered_axiom_audit),eps)&&eq(readback.fresh_original_ordered_audits,i.ordered_axiom_audit),"ordered audits");
 const expectedAxioms=[[],["propext","Quot.sound"],["propext","Classical.choice","Quot.sound"],["propext","Quot.sound"]];
 req(eq(Object.values(i.ordered_axiom_audit),expectedAxioms),"axiom scope");
 req(o.steps.length===2&&o.steps[0].stage==="official_kernel_replay"&&o.steps[1].stage==="imported_axiom_audit"&&o.steps.every(x=>x.returncode===0),"original two stages");
 req(i.source_recompile===false&&i.accepted_import_replays===0&&i.official_replays===1&&i.fresh_endpoint_audits===4&&o.source_recompile===false,"no repeated proof");
 req(o.timeout_per_step===1200&&o.address_space_limit_bytes===8589934592&&o.compiler_sha256===plan.compiler_sha256&&o.checker_sha256===plan.checker_sha256,"runtime and limits");
 req(i.plan_sha256===d.planSha&&i.wrapper_sha256===d.wrapperSha&&i.helper_sha256===d.helperSha,"execution binding");
 req(i.official_receipt_sha256===byPath["evidence/ProfileRcRouteProjection/official/receipt.json"].sha256&&m.compile_receipt_sha256===byPath["evidence/ProfileRcRouteProjection/compile_receipt.json"].sha256,"raw receipt pins");
 req(o.steps[0].log_sha256===byPath["evidence/ProfileRcRouteProjection/official/official_kernel_replay.log"].sha256&&o.steps[1].log_sha256===byPath["evidence/ProfileRcRouteProjection/official/imported_axiom_audit.log"].sha256,"raw logs");
 req(intake.status==="PASS_ORIGINAL_OFFICIAL_ONE_MODULE_FOUR_ENDPOINTS_READBACK"&&readback.status===intake.status,"actual original intake");
 req(intake.original_run===51753985604&&intake.original_job===159993183059&&intake.original_source==="9b1d7073043adebf085ad9db8149a53cd938962b"&&intake.hosted_run===51755771038,"provider identity");
 req(intake.original_member_count===461&&intake.archive_downloads===1&&intake.archive_scans===1&&intake.proof_replays===0&&intake.compiler_calls===0&&intake.checker_calls===0,"single original intake");
 req(readback.accepted_dependencies===79&&readback.target_closure===80&&readback.original_protection_entries===1153&&readback.relative_plan_entries===995&&readback.absolute_import_entries===158,"readback counts");
 req(readback.full_original_protection_map_preserved===true&&readback.path_spellings_preserved===true&&readback.all_original_members_retained===true,"original preservation");
 req(readback.object_sha256===m.object_sha256&&readback.object_bytes===m.object_bytes&&readback.source_sha256===m.source_sha256,"readback target");
 return {schema:"p196-route-compact-metadata-assembly-check-v1",status:"PASS_COMPACT_ROUTE_METADATA_ASSEMBLY",checks,original_members:461,raw_original_json_reserialized:false,accepted_dependencies:79,target_closure:80,compile_protected_inputs:820,official_protected_keys:1153,ordered_audits:4,axiom_free_endpoints:1,archive_downloads:0,archive_scans:0,compiler_calls:0,checker_calls:0,proof_calls:0,control_calls:0,independent_primary_review:"ROOT_PENDING",P196:"UNRESOLVED"};
}
