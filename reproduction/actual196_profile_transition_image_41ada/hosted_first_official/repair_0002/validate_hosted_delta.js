function validateImageSchemaRecovery(x,H){
 const checks=[];function need(name,ok){if(!ok)throw Error(name);checks.push(name);}
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 need('Exactly four changed preparation pins',x.delta.length===4);
 const changed=new Map(x.delta.map(r=>[r.path,r]));
 need('Strict map size',Object.keys(x.newStrict.files).length===1822&&Object.keys(x.oldStrict.files).length===1822);
 for(const [p,row]of Object.entries(x.oldStrict.files)){if(changed.has(p)){const d=changed.get(p);need('Corrected strict '+p,equal(row,d.old)&&equal(x.newStrict.files[p],d.new));}else need('Unchanged strict '+p,equal(row,x.newStrict.files[p]));}
 const oldMeta={...x.oldStrict},newMeta={...x.newStrict};delete oldMeta.files;delete newMeta.files;
 need('Every non-file strict field unchanged',equal(oldMeta,newMeta));
 need('Expected plan digest',H(x.files['expected/plan.json'].raw).sha256===x.plan.official_plan_sha256);
 need('Only wrapper plan literal changes',x.files['expected/run_first_replay.py'].raw.replace(x.plan.official_plan_sha256,x.oldPlan.official_plan_sha256)===x.oldFiles['expected/run_first_replay.py'].raw);
 need('Same template/helper/object/compile', ['template_sha256','helper_sha256','object_sha256','object_bytes','compile_receipt_sha256','source_sha256','harness_sha256','execution_inputs_sha256','inventory_sha256'].every(k=>x.plan[k]===x.oldPlan[k]));
 need('Restoration counts',x.req.destinations.length===1823&&Object.keys(x.req.contents).length===974);
 const reqRows=new Map(x.req.destinations.map(r=>[r.path,r]));
 for(const r of x.oldReq.destinations){const rel=r.path.slice(x.root.length+1),next=reqRows.get(r.path);if(changed.has(rel))need('Corrected requirement '+r.path,next.sha256===changed.get(rel).new.sha256&&next.bytes===changed.get(rel).new.bytes);else need('Unchanged requirement '+r.path,equal(r,next));}
 for(const [p,row]of Object.entries(x.newStrict.files)){const r=reqRows.get(x.root+'/'+p);need('Strict input resolves '+p,!!r&&r.sha256===row.sha256&&r.bytes===row.bytes);}
 need('Full official key count',Object.keys(x.expected).length===1988&&Object.keys(x.oldExpected).length===1988);
 for(const [p,h]of Object.entries(x.oldExpected))need('Protected key '+p,x.expected[p]===(changed.has(p)?changed.get(p).new.sha256:h));
 for(const [p,h]of Object.entries(x.compile.protected_inputs_before)){const rel=p.startsWith(x.root+'/')?p.slice(x.root.length+1):p;need('Original compile protection '+p,x.newStrict.files[rel]?.sha256===h);}
 need('Original compile map complete',Object.keys(x.compile.protected_inputs_before).length===1567&&equal(x.compile.protected_inputs_before,x.compile.protected_inputs_after));
 need('Original inventory closure',x.inventory.accepted_dependency_modules===83&&x.inventory.prospective_total_module_closure===84&&x.inventory.modules.length===83);
 for(const row of x.inventory.modules)for(const kind of ['source','object'])need('Accepted pair '+row.module+' '+kind,x.expected[x.root+'/anchored_successor_normalization/native/lean/'+row.module.replaceAll('.','/')+(kind==='source'?'.lean':'.olean')]===row[kind+'_sha256']);
 need('Full inherited Joint map retained',Object.entries(x.joint.protected_inputs).every(([p,h])=>x.expected[p]===h||x.expected[p.startsWith(x.root+'/')?p.slice(x.root.length+1):x.root+'/'+p]===h));
 need('No fresh runtime collision',!x.req.destinations.some(r=>r.path===x.plan.new_official_runtime_directory||r.path.startsWith(x.plan.new_official_runtime_directory+'/')));
 need('Original READY retained',reqRows.get(x.root+'/profile_transition_image/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json').sha256==='d797eee0f93d2876068777c0bf9b17033a6596e07553de0e76eb75b5a730b3ca');
 for(const name of ['restore_inputs.py','print_retained_diagnostics.py','helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py'])need('Unchanged executable '+name,x.files[name].raw===x.oldFiles[name].raw);
 function inverse(raw,edits){let s=raw;for(const e of [...edits].reverse()){for(const pos of [...e.result_positions].reverse()){if(s.slice(pos,pos+e.new.length)!==e.new)throw Error('inverse position');s=s.slice(0,pos)+e.old+s.slice(pos+e.new.length);}}return s;}
 need('Exact two coordinator edits',x.coord.edits.length===2&&inverse(x.coord.source,x.coord.edits)===x.oldFiles['run_first_official.py'].raw);
 need('Exact three workflow edits',x.flow.edits.length===3&&inverse(x.flow.source,x.flow.edits)===x.oldFiles['workflow.yml.draft'].raw);
 const blocks=s=>{const rows=[...s.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)];return Object.fromEntries(rows.map((r,i)=>[r[2],s.slice(r.index,rows[i+1]?.index??s.length)]));};
 const oldBlocks=blocks(x.oldFiles['run_first_official.py'].raw),newBlocks=blocks(x.coord.source),unchanged=[];
 for(const [name,body]of Object.entries(oldBlocks))if(name!=='context'){need('Unchanged coordinator block '+name,body===newBlocks[name]);unchanged.push(name);}
 const prior=x.plan.prior_failed_operation,fail=JSON.parse(x.files[prior.failure_path].raw),diag=JSON.parse(x.files[prior.diagnosis_path].raw);
 need('Original failure hash',H(x.files[prior.failure_path].raw).sha256===prior.failure_sha256);
 need('Original freeze-log hash',H(x.files[prior.freeze_log_path].raw).sha256===prior.freeze_log_sha256&&H(x.files[prior.freeze_log_path].raw).bytes===503);
 need('Original diagnosis hash',H(x.files[prior.diagnosis_path].raw).sha256===prior.diagnosis_sha256);
 need('Original failed operation identity',diag.source_commit===prior.source_commit&&prior.source_commit==='b3714dcf4b1c16ee5ad02c1d461f12b868b0484a'&&diag.run_id===51827990846&&prior.run_id===51827990846&&diag.job_id===160229969751&&prior.job_id===160229969751);
 need('Only unrun first proof continues',fail.phase==='ACTUAL_METADATA_ONLY_FREEZE'&&Number.isSafeInteger(fail.metadata_freezer_invocations)&&fail.metadata_freezer_invocations===1&&['target_source_compilations','official_wrapper_invocations','old_import_compiles','old_proof_replays'].every(k=>Number.isSafeInteger(fail[k])&&fail[k]===0)&&diag.full_acceptance===false&&diag.official_proof_completed===false);
 need('Concrete narrow freezer review',x.peer.status==='PASS_PROFILE_TRANSITION_IMAGE_METADATA_FREEZER_SCHEMA_REPAIR_SOURCE'&&x.peer.freezer_sha256===x.plan.freezer_sha256&&H(x.peerRaw).sha256===x.plan.freezer_source_review_sha256);
 need('Fresh owned recovery branch',x.plan.branch==='research/41ada-profile-transition-image-first-official-repair1'&&x.plan.workflow_path==='.github/workflows/research-41ada-profile-transition-image-first-official-repair1.yml');
 need('Workflow source bound',H(x.flow.source).sha256===x.plan.workflow_sha256);
 need('Expected pins still source-only',x.plan.actual_official_run===null&&x.plan.actual_official_receipt===null&&x.plan.actual_freezer_receipt===null);
 return {schema:'p196-transition-image-schema-recovery-hosted-source-validation-v1',status:'PASS_NARROW_SOURCE_METADATA_ONLY',check_count:checks.length,checks,unchanged_coordinator_blocks:unchanged,strict_pin_changes:4,unchanged_strict_files:1818,restored_paths:1823,payloads:974,expected_official_keys:1988,original_compile_keys:1567,accepted_imports:83,target_closure:84,endpoints:4,coordinator_operations:2,workflow_operations:3,freezer_operations:1,original_failure_wrapper_calls:0,subject_calls:0,freezer_calls:0,restoration_calls:0,compiler_calls:0,checker_calls:0,archive_calls:0,original_log_fetches:0,stdout_decodes:0,official_acceptance:false};
}