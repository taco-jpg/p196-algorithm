"use strict";
/* Author SOURCE checker only; no Python/native/IO or acceptance issuance. */
return function checkCurrentProducer(H,oldRaw,np,out,ctx){
 const rows=[];function check(name,ok){rows.push({name,passed:!!ok});if(!ok)throw Error(name);}
 function canonical(x){if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return "["+x.map(canonical).join(",")+"]";return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";}
 const eq=(a,b)=>canonical(a)===canonical(b),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const old=JSON.parse(oldRaw),before=Object.fromEntries(old.records.map(r=>[r.role,r])),now=Object.fromEntries(out.records.map(r=>[r.role,r]));
 function doc(n){return JSON.parse(now[n].body);}function oldDoc(n){return JSON.parse(before[n].body);}
 check("Exact predecessor937856",H.pin(oldRaw).git_blob==="937856e7a0c7e9d18cf0d76bd3d5bdf5d844900d");
 check("Completed metadata remains SOURCE only",out.status==="SOURCE_UNREVIEWED_UNEXECUTED");
 check("Nineteen unique current records",out.records.length===19&&Object.keys(now).length===19);
 for(const r of out.records)check("Complete current body "+r.role,eq(H.pin(r.body),pin(r.identity)));
 for(const k of ["actual_Python","actual_source_review","actual_cache_availability","actual_authority","actual_controller","actual_run","actual_native"])check("Current null "+k,out[k]===null);
 const sel=JSON.parse(ctx.selection.complete_utf8),root=JSON.parse(ctx.root.complete_utf8),peer=JSON.parse(ctx.peer.complete_utf8);
 for(const [name,r]of Object.entries({selection:ctx.selection,root:ctx.root,peer:ctx.peer}))check("Complete genuine DATA "+name,eq(H.pin(r.complete_utf8),pin(r.identity)));
 check("Exact same selected DATA object",eq(out.input_selection,ctx.selection.identity)&&eq(np.input_selection,ctx.selection.identity));
 check("Root and peer join selected pins",eq(sel.root_data_adoption,ctx.root.identity)&&eq(sel.independent_data_review,ctx.peer.identity));
 check("Actual DATA accepted only",sel.original_data_commit==="c25609d39aa4bbeb5cdfdb26e99921c751760eb0"&&root.status==="ADOPT_COMPLETE_SAVED_ORIGINAL_DATA_ONLY"&&peer.status==="PASS_COMPLETE_SAVED_GIT_ORIGINAL_DATA_ONLY");
 check("Original native failure preserved",root.native_acceptance===false&&peer.native_acceptance===false&&peer.failed_native_facts.report_status==="incomplete"&&peer.failed_native_facts.canonical_runner_exit===124);
 const manifest=doc("source-manifest.json"),draft=JSON.parse(np.manifest.complete_utf8),roles=doc("role-interface.json"),donor=doc("donor.json"),contract=doc("contract.json"),recipe=doc("recipe.json"),template=doc("binding-template.json"),authority=doc("authority-template.json");
 const expectedDraft=JSON.parse(np.manifest.complete_utf8);expectedDraft.original_role_interface=pin(now["role-interface.json"].identity);
 check("Exact single-field manifest completion",eq(manifest,expectedDraft)&&eq(Object.keys(draft).filter(k=>!eq(draft[k],manifest[k])),["original_role_interface"]));
 check("Complete prepared donor remains literal",now["donor.json"].body===np.donor.complete_utf8);
 check("Current58-member original domain",peer.checks.regular_members===58&&peer.checks.expanded_bytes===17136053);
 check("Current recorded marker exact",eq(donor.marker,{bytes:8014721,sha256:"a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b"}));
 check("Restored availability and progress count unknown",donor.cache_availability===null&&donor.completed_build_count===null&&donor.native_acceptance===false);
 check("All ten current donor pins",eq(roles.existing_donor_input_roles,sel.files));
 for(const [n,r]of Object.entries(donor.files))check("Donor and selection "+n,eq(r.identity,sel.files[n]));
 const changed=out.records.filter(r=>r.role.startsWith("controls/")&&before[r.role].body!==r.body).map(r=>r.role).sort();
 check("Exactly five changed controls",eq(changed,["controls/cache_metadata_preflight.py","controls/compilation_progress.py","controls/compiler_policy_transition.py","controls/test_compiler_policy_transition.py","controls/workflow.yml.in"]));
 for(const r of np.controls)check("Exact unchanged5062 generated control "+r.role,now[r.role].body===r.complete_utf8);
 const oldDonor=oldDoc("donor.json");
 for(const n of ["cache_metadata_preflight.py","workflow.yml.in"])check("Only exact cache key changed "+n,before["controls/"+n].body.replace(oldDonor.cache_key,donor.cache_key)===now["controls/"+n].body);
 check("Policy only exact two ownership literals",before["controls/compiler_policy_transition.py"].body.replace('auth.get("assembly_fence") == 26','auth.get("assembly_fence") == 29').replace('auth.get("transport_fence") == 28','auth.get("transport_fence") == 31')===now["controls/compiler_policy_transition.py"].body);
 function regions(s,re){const h=[...s.matchAll(re)],o={};for(let i=0;i<h.length;i++){let end=i+1<h.length?h[i+1].index:s.indexOf("\nif __name__",h[i].index);if(end<0)end=s.length;o[h[i][1]]=s.slice(h[i].index,end);}return o;}
 const fa=regions(before["controls/compilation_progress.py"].body,/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm),fb=regions(now["controls/compilation_progress.py"].body,/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm);
 check("Fifteen progress declaration names exact",Object.keys(fa).length===15&&eq(Object.keys(fa),Object.keys(fb)));
 check("Only prior-execution relation and member-count methods change",eq(Object.keys(fa).filter(n=>fa[n]!==fb[n]),["require_donor_relation","load_donor"]));
 for(const n of Object.keys(fa).filter(n=>fa[n]===fb[n]))check("Literal progress function "+n,fa[n]===fb[n]);
 check("Complete prior progress equality strict",fb.require_donor_relation.includes("execution == DONOR_BOUND_EXECUTION"));
 check("Actual58 count strict",fb.load_donor.includes('len(members) == inventory.get("regular_members") == 58'));
 const ta=regions(before["controls/test_compiler_policy_transition.py"].body,/^    def (test_[A-Za-z0-9_]+)\(self\):/gm),tb=regions(now["controls/test_compiler_policy_transition.py"].body,/^    def (test_[A-Za-z0-9_]+)\(self\):/gm);
 check("Forty exact names",Object.keys(ta).length===40&&eq(Object.keys(ta),Object.keys(tb)));
 check("Only three fixture methods change",eq(Object.keys(ta).filter(n=>ta[n]!==tb[n]),["test_missing_root_authorization_stops_before_native_or_file_read","test_progress_contract_preserves_complete_fresh_replay_and_exact_donor","test_progress_relation_rejects_changed_source_runtime_or_unchanged_control"]));
 for(const n of Object.keys(ta).filter(n=>ta[n]===tb[n]))check("Literal fixture "+n,ta[n]===tb[n]);
 function py(v){if(v===null)return"None";if(v===true)return"True";if(v===false)return"False";if(Array.isArray(v))return"["+v.map(py).join(", ")+"]";if(typeof v==="object")return"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}";return JSON.stringify(v);}
 check("Whole accepted741f execution constant",now["controls/compilation_progress.py"].body.includes("DONOR_BOUND_EXECUTION = "+py(ctx.prior_execution)+"\n"));
 const donorLine=now["controls/compilation_progress.py"].body.split("\n").filter(x=>x.startsWith("DONOR = "));
 check("Exactly one current donor literal",donorLine.length===1);
 const donorLiteral=JSON.parse(donorLine[0].slice("DONOR = ".length).replace(/"(?:\\.|[^"\\])*"|\b(?:None|True|False)\b/g,t=>t[0]==='"'?t:({None:"null",True:"true",False:"false"})[t]));
 check("Exact complete generated donor constant",eq(donorLiteral,donor));
 for(const k of ["budgets","canonical_verifier","canonical_verifier_delta","current_census_context","historical_census_context","historical_native","literal_audits","mode","policy","requirements","runtime_fit"])check("Literal protected contract "+k,eq(contract[k],oldDoc("contract.json")[k]));
 check("Current source-manifest joins",eq(contract.source_manifest,now["source-manifest.json"].identity)&&eq(contract.controls.source,now["source-manifest.json"].identity)&&eq(recipe.source_manifest,now["source-manifest.json"].identity));
 check("Current role joins",eq(contract.original_role_interface,now["role-interface.json"].identity)&&eq(recipe.role_interface,now["role-interface.json"].identity)&&eq(manifest.original_role_interface,now["role-interface.json"].identity));
 for(const k of ["counts","active_mode","required_original_roles","required_full_roles","optional_original_roles","full_aliases","fresh_literals","full22_literal_audit","build_streams","schemas","runtime_command_logs"])check("Literal protected role interface "+k,eq(roles[k],oldDoc("role-interface.json")[k]));
 check("68 plus one conditional role and92/93 cap161",roles.required_full_roles===68&&roles.optional_original_roles.length===1&&roles.counts.current_materialization_roles===92&&roles.counts.maximum_with_conditional_retained_ledger===93&&roles.counts.maximum_materialization_roles===161);
 check("All7492 fresh andzero inherited",roles.counts.official_replays_required===7492&&roles.counts.accepted_unchanged_replays_required===0&&contract.requirements.all_current_official_replays_fresh===true);
 const oldTemplate=oldDoc("binding-template.json"),expectedExecution=JSON.parse(JSON.stringify(oldTemplate.compiler_policy_execution));expectedExecution.donor=donor;
 check("Inert execution only donor substituted",eq(template.compiler_policy_execution,expectedExecution));
 for(const k of ["runtime_contract","native_command","cache_epoch","candidate_commit","candidate_tree","schema_version","source","main_updated"])check("Literal binding field "+k,eq(template[k],oldTemplate[k]));
 check("Source and binding fingerprint stillnull",template.source===null&&template.compiler_policy_execution.source_state_sha256===null);
 check("Authority donor current; all other fields exact",eq(authority,{...oldDoc("authority-template.json"),progress_donor:donor}));
 check("Current40 actuals unbound",manifest.actual_tests===null&&manifest.actual_synthetic_test_count===null&&contract.controls.actual_tests===null&&contract.local_author_fixtures.actual===null);
 check("Exact predecessor local40 kept ashistory",eq(contract.historical_local_author_fixtures,oldDoc("contract.json").local_author_fixtures)&&eq(manifest.historical_authoring_execution,oldDoc("source-manifest.json").authoring_execution));
 check("Expected29/31 without issued authority",contract.authority.assembly_fence===29&&contract.authority.transport_fence===31&&Object.values(contract.actual).every(x=>x===null));
 check("Twelve current controls and21 exact inputs",manifest.files.length===12&&manifest.input_data_files.length===21&&eq(recipe.input_materialization.control_files,manifest.files)&&eq(recipe.input_materialization.input_data_files,manifest.input_data_files));
 check("First11 static original descriptors literal",eq(manifest.input_data_files.slice(0,11),oldDoc("source-manifest.json").input_data_files.slice(0,11)));
 for(const r of manifest.files){check("Full control manifest tuple "+r.path,eq(pin(r),now["controls/"+r.path].identity));check("Template control pair "+r.path,eq(template.control_files[r.path],{bytes:r.bytes,sha256:r.sha256}));}
 for(const r of manifest.input_data_files.slice(11))check("Exact donor materialization tuple "+r.path,eq(pin(r),sel.files[r.path.slice("inputs/compilation-progress/".length)]));
 check("Exact36 materialized leaf recipe",recipe.input_materialization.controller_static_leaf_count===33&&recipe.input_materialization.expected_total_controller_leaf_count===36);
 check("Current actual parent requiredbae9",recipe.input_materialization.required_source_parent===donor.controller_commit);
 check("Current inert workflow tuple",eq(recipe.workflow_rendering.template,now["controls/workflow.yml.in"].identity));
 check("All workflow substitution values null",Object.values(recipe.workflow_rendering.substitutions).every(x=>x===null));
 check("Complete741f selected asderivationpreimage",eq(recipe.binding_derivation.old_whole,sel.files["final-binding.json"]));
 check("Only two binding fields; exact expected identity",eq(recipe.binding_derivation.expected_changed_top_level_fields,["control_files","compiler_policy_execution"])&&eq(recipe.binding_derivation.expected_output,np.exact_binding_derivation.new_binding_identity)&&recipe.binding_derivation.actual_output===null);
 check("Same360-minute job and explicitsteps",contract.budgets.job_minutes===360&&contract.budgets.explicit_step_minutes===360&&manifest.job_budget_minutes===360&&manifest.explicit_step_budget_minutes===360);
 check("Same18480 native phase and1200 perfile8GiB",contract.budgets.canonical_seconds===18480&&template.runtime_contract.cpu_seconds_per_file===1200&&template.runtime_contract.wall_seconds_per_file===1200&&template.runtime_contract.virtual_memory_kib===8388608);
 check("Inherited five-audit envelope explicit",recipe.qualifications.some(x=>x.includes("Five270s")&&x.includes("unchanged300s")));
 const corr=JSON.parse(out.whole_correspondence.body);
 check("Twelve whole pairs",corr.pairs.length===12&&corr.native_pair_count===5&&corr.metadata_pair_count===7);
 function apply(text,s){let u=0,b=0;while(b<s.offset&&u<text.length){const p=text.codePointAt(u);u+=p>65535?2:1;b+=p<128?1:p<2048?2:p<65536?3:4;}check("Exact UTF8 span boundary",b===s.offset);check("Exact literal span preimage",text.slice(u,u+s.remove.length)===s.remove);return text.slice(0,u)+s.insert+text.slice(u+s.remove.length);}
 function verifyPair(p){const a=p.before.complete_utf8??p.before.body,b=p.after.complete_utf8??p.after.body;check("Pair before identity "+p.path,eq(H.pin(a),pin(p.before.identity)));check("Pair after identity "+p.path,eq(H.pin(b),pin(p.after.identity)));let f=a;for(const s of p.sequential_forward??p.forward)f=apply(f,s);check("Whole forward "+p.path,f===b);let q=b;for(const s of p.sequential_inverse??p.inverse)q=apply(q,s);check("Whole inverse "+p.path,q===a);}
 for(const p of corr.pairs)verifyPair(p);verifyPair(corr.manifest_completion);
 check("Manifest completion exact draft andcurrent",eq(corr.manifest_completion.before.identity,np.manifest.identity)&&eq(corr.manifest_completion.after.identity,now["source-manifest.json"].identity));
 const changedBudget=JSON.parse(JSON.stringify(manifest));changedBudget.job_budget_minutes=361;
 const staleRole=JSON.parse(JSON.stringify(manifest));staleRole.original_role_interface=draft.original_role_interface;
 const added=JSON.parse(JSON.stringify(manifest));added.unreviewed=true;
 const models=[["only deterministic current role accepted",eq(manifest,expectedDraft)],["stale role rejected",!eq(staleRole,expectedDraft)],["budget variation rejected",!eq(changedBudget,expectedDraft)],["extra field rejected",!eq(added,expectedDraft)]].map(([name,passed])=>({name,passed}));
 check("All4 qualified manifest-equality models",models.every(x=>x.passed));
 return {schema:"p196.current-chained-progress-producer.author-checks.v1",status:"PASS_STATIC_SOURCE_ONLY",checks:rows,check_count:rows.length,failed:0,models:{qualification:"JavaScript equality models only; no Python/runtime result",count:models.length,rows:models},metadata_builder_checks:out.check_count,current_fixtures:{names:40,unchanged_method_bodies:37,changed_method_bodies:3,actual_execution:null},current_authority:null,current_controller:null,current_native:null};
};