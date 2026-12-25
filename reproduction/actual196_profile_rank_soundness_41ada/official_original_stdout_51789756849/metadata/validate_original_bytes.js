function validateRankMetadata(d,hosted,strict,cr,compiled,provider,H,U){
 const checks=[];const need=(v,l)=>{checks.push({label:l,pass:!!v});if(!v)throw Error(l);};
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b,l)=>need(JSON.stringify(norm(a))===JSON.stringify(norm(b)),l);
 const f=d.files,raw=r=>{need(typeof f[r]?.utf8==="string","required original "+r);need(H(f[r].utf8)===f[r].sha256&&U(f[r].utf8).length===f[r].bytes,"raw identity "+r);return f[r].utf8;},j=r=>JSON.parse(raw(r));
 const inv=j("official_invocation"),off=j("official_stage_receipt"),rep=j("official_execution_report"),act=j("actual_official_plan"),done=j("coordinator_completion");
 const closure=strict.closures.ProfileRankSoundness;
 need(d.records.length===25&&Object.keys(f).length===22,"25 roles 22 original bodies");eq(act,strict,"actual strict plan identical");need(H(raw("actual_official_plan"))===hosted.official_plan_sha256,"reviewed actual plan raw");
 eq([provider.run.id,provider.job.id,provider.run.run_attempt,provider.run.head_sha,provider.run.status,provider.run.conclusion,provider.job.conclusion],[51789756849,160108122760,1,"d4dfd7f8556f9987cbfd49f49746760b82b02075","completed","success","success"],"sole original provider");
 eq(provider.source.parents.map(x=>x.sha),["26e5354535a7f77f59249bfafbaa9a3c285eb7d7"],"reviewed source parent");
 need(Object.keys(closure).length===80&&Object.keys(strict.accepted_module_pins).length===79,"79 imports80closure");eq(closure,compiled.complete_closure,"same original compiled closure");
 for(const [m,p] of Object.entries(strict.accepted_module_pins))eq(closure[m],p,"accepted import "+m);
 eq(closure[hosted.module],{source:hosted.source_sha256,object:hosted.object_sha256},"same target pair");
 eq([cr.status,cr.returncode,cr.object_bytes,cr.object_sha256],["COMPILER_SUCCESS",0,92000,hosted.object_sha256],"original strict compile");
 eq(cr.protected_inputs_before,cr.protected_inputs_after,"original compile protections unchanged");need(Object.keys(cr.protected_inputs_before).length===820,"820 compile protections");
 eq([inv.status,inv.module,inv.plan_sha256,inv.wrapper_sha256,inv.helper_sha256],["PASS",hosted.module,hosted.official_plan_sha256,hosted.wrapper_sha256,hosted.helper_sha256],"original invocation pins");
 eq(inv.expected_closure,closure,"invocation closure");eq(inv.protected_before,inv.protected_after,"1102 actual inputs unchanged");
 eq([inv.source_recompile,inv.accepted_import_replays,inv.official_replays,inv.fresh_endpoint_audits],[false,0,1,3],"one replay3audits no accepted replay");
 need(inv.official_receipt_sha256===f.official_stage_receipt.sha256,"invocation raw receipt binding");
 eq([off.status,off.module,off.source_recompile,off.address_space_limit_bytes,off.timeout_per_step],["PASS",hosted.module,false,8589934592,1200],"official limits status");
 eq(off.before,closure,"closure before");eq(off.after,closure,"closure after");eq(off.endpoints,hosted.endpoints,"qualified endpoints");
 need(off.compiler_sha256===strict.compiler_sha256&&off.checker_sha256===strict.checker_sha256,"exact tools");
 eq(off.steps.map(x=>x.stage),["official_kernel_replay","imported_axiom_audit"],"two original stages");
 for(const [i,role] of ["official_kernel_log","imported_axiom_log"].entries()){const x=off.steps[i];need(Number.isInteger(x.returncode)&&x.returncode===0&&typeof x.seconds==="number"&&x.seconds>=0&&x.seconds<=1200,"actual successful stage "+role);need(x.log_sha256===f[role].sha256,"exact raw log "+role);}
 need(raw("official_kernel_log").trim()==="replaying "+hosted.module,"only new module replayed");
 need(raw("imported_axiom_source")==="import "+hosted.module+"\n"+hosted.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n","original fresh audit query");
 need(off.steps[1].command.at(-1)===f.imported_axiom_source.path&&off.steps[1].command.includes("-j1")&&off.steps[1].command.includes("-DwarningAsError=true"),"strict original audit command");
 const log=raw("imported_axiom_log"),re=/'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*/g;let pos=0,m;const audits=[];
 while((m=re.exec(log))){need(log.slice(pos,m.index).trim()==="","audit whitespace gap");const a=m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean);need(new Set(a).size===a.length&&a.every(x=>["propext","Quot.sound","Classical.choice"].includes(x)),"allowed unique axioms "+m[1]);audits.push([m[1],a]);pos=re.lastIndex;}
 need(log.slice(pos).trim()==="","audit no trailing text");eq(audits.map(x=>x[0]),hosted.endpoints,"three ordered raw audits");eq(inv.ordered_axiom_audit,Object.fromEntries(audits),"invocation audit equality");
 const expected={};for(const [p,x] of Object.entries(strict.files)){expected[p]=x.sha256;need(inv.protected_before[p]===x.sha256,"strict original pin "+p);}
 for(const [m,x] of Object.entries(strict.accepted_module_pins))for(const [ext,key] of [["lean","source"],["olean","object"]]){const p="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+m.replaceAll(".","/")+"."+ext;expected[p]=x[key];need(inv.protected_before[p]===x[key],"absolute import pin "+p);}
 eq(inv.protected_before,expected,"exact944relative158absolute union");need(Object.keys(expected).length===1102,"1102 full original keys");
 for(const [p,x] of Object.entries(cr.protected_inputs_before)){const rel=p.startsWith("/workspace/scratch/41adaf5a294f/")?p.slice(32):p;need(inv.protected_before[p]===x||inv.protected_before[rel]===x,"original compile input retained "+p);}
 eq([rep.status,rep.run_id,rep.source_commit,rep.run_attempt],["FULL_KERNEL_PASS_ONE_MODULE_THREE_ENDPOINTS",provider.run.id,provider.run.head_sha,1],"original hosted result");
 eq([rep.source_sha256,rep.object_sha256,rep.object_bytes,rep.original_compile_receipt_sha256],[hosted.source_sha256,hosted.object_sha256,92000,hosted.compile_receipt_sha256],"original report target");
 need(rep.official_receipt_sha256===f.official_stage_receipt.sha256&&rep.invocation_sha256===f.official_invocation.sha256,"original report raw links");eq(rep.complete_closure,closure,"report closure");eq(rep.fresh_ordered_audits,Object.fromEntries(audits),"report raw audits");
 eq([rep.module_count,rep.endpoint_count,rep.accepted_dependencies,rep.target_closure,rep.official_plan_files,rep.actual_official_protection_entries,rep.same_object_replays,rep.source_recompiles,rep.old_import_compiles,rep.old_proof_replays],[1,3,79,80,944,1102,1,0,0,0],"report actual scope counts");
 need(done.status===rep.status&&done.official_execution_report_sha256===f.official_execution_report.sha256&&done.official_receipt_sha256===f.official_stage_receipt.sha256&&done.invocation_sha256===f.official_invocation.sha256,"original completion exact");
 need(H(raw("original_runtime_ready"))===hosted.original_runtime_ready.sha256&&f.original_runtime_ready.bytes===3923,"original READY exact");
 return {schema:"p196-rank-original-official-metadata-validation-v1",status:"PASS_ORIGINAL_ONE_MODULE_THREE_ENDPOINTS",checks:checks.length,run_id:provider.run.id,job_id:provider.job.id,source_commit:provider.run.head_sha,module:hosted.module,module_count:1,endpoint_count:3,accepted_imports:79,complete_closure:80,official_protected_keys:1102,original_compile_keys:820,ordered_axioms:audits,official_receipt_sha256:f.official_stage_receipt.sha256,official_invocation_sha256:f.official_invocation.sha256,official_report_sha256:f.official_execution_report.sha256,actual_stage_seconds:off.steps.map(x=>({stage:x.stage,seconds:x.seconds})),new_proof_calls:0,new_archive_calls:0,original_log_fetches:1,original_log_decodes:1,P196:"UNRESOLVED",check_records:checks};
}
