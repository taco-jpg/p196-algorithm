(function endpointRepairChecks(d,H){
const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}:{} )});const clone=x=>JSON.parse(JSON.stringify(x));const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function patch(s,ps,reverse=false){for(const p of reverse?[...ps].reverse():ps){const from=reverse?p.to:p.from,to=reverse?p.from:p.to;const ix=p.positions_before[0];if(s.slice(ix,ix+from.length)!==from)throw Error("patch mismatch "+p.id);s=s.slice(0,ix)+to+s.slice(ix+from.length);}return s;}
function comments(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else{out+=s[i++];}}if(depth)throw Error("open comment");return out;}
function directives(s,mod){return [...comments(s).matchAll(/^#print axioms ([A-Za-z0-9_.'\u0080-\uFFFF]+)\s*$/gm)].map(m=>m[1].includes(".")?m[1]:mod+"."+m[1]);}
const mod="P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry",phantom=mod+".forces";
const old=d.old.manifest,nw=d.selected.manifest;
const os=old.targets.find(x=>x.module===mod),ns=nw.targets.find(x=>x.module===mod);
const source=d.sources[ns.source.git_blob],audit=d.audits[ns.audit.git_blob];
add("source_audit_exact_original_hashes",H(source).git_blob==="759c2dc8da0a83053fcaf1947f586a0614e40c61"&&H(audit).git_blob==="ad99f6a974dae9c48a34f47791bc2fb1f6297508");
add("phantom_only_in_initial_source_comment",source.includes("theorem forces reverseU6=0")&&!/\btheorem\s+forces\b/.test(comments(source)));
const expected=[mod+".ten_ancestor_sixth_digit_window",mod+".physical_ten_ancestor_sixth_window"];
add("both_complete_print_rosters_are_two_genuine_endpoints",eq(directives(source,mod),expected)&&eq(directives(audit,mod),expected)&&eq(ns.axiom_endpoints,expected));
const errors=[];for(const t of nw.targets){const so=d.sources[t.source.git_blob],au=d.audits[t.audit.git_blob];if(typeof so!=="string"||typeof au!=="string"||H(so).git_blob!==t.source.git_blob||H(au).git_blob!==t.audit.git_blob||!eq(directives(so,t.module),t.axiom_endpoints)||!eq(directives(au,t.module),t.axiom_endpoints))errors.push({module:t.module,source:typeof so==="string"?directives(so,t.module):null,audit:typeof au==="string"?directives(au,t.module):null,expected:t.axiom_endpoints});}
add("all26_exact_source_audit_print_sets",errors.length===0,{errors});
const expectedM=clone(old);expectedM.targets.find(x=>x.module===mod).axiom_endpoints=expected;expectedM.scope=expectedM.scope.replace("59 endpoints","58 endpoints");expectedM.scope_counts.endpoints=58;expectedM.frozen_selection.targets=d.selected.targetsIdentity;expectedM.frozen_selection.packet=d.selected.packetIdentity;expectedM.input_cache.index=d.selected.cacheIdentity;
add("manifest_exact_inventory_counts_identity_delta",eq(nw,expectedM));
const expectedT=clone(d.old.frozenTargets);expectedT.targets.find(x=>x.module===mod).endpoints=expected;expectedT.counts.endpoints=58;
add("frozen_targets_exact_one_endpoint_one_count_delta",eq(expectedT,d.selected.frozenTargets));
const expectedP=clone(d.old.frozenPacket);expectedP.selected.targets=d.selected.targetsIdentity;expectedP.counts.endpoints=58;
add("frozen_packet_exact_count_target_identity_delta",eq(expectedP,d.selected.frozenPacket));
const expectedC=clone(d.old.cache);for(const p of d.cacheChanges){const i=expectedC.entries.findIndex(x=>x.git_blob===p.before.git_blob);if(i<0||!eq(expectedC.entries[i],p.before))throw Error("cache before");expectedC.entries[i]=p.after;}
add("cache_exact_two_metadata_identity_replacements",d.cacheChanges.length===2&&eq(expectedC,d.selected.cache));
add("all26_sources_audits_and_order_unchanged",eq(old.targets.map(t=>[t.module,t.source,t.audit]),nw.targets.map(t=>[t.module,t.source,t.audit])));
add("all139_provider_receipts_literal",eq(old.providers,nw.providers)&&eq(old.supplemental_providers,nw.supplemental_providers));
add("driver_exporter_runtime_caps_unchanged",eq(old.driver,nw.driver)&&eq(old.donor,nw.donor)&&eq(old.donors,nw.donors)&&eq(old.checker,nw.checker)&&eq(old.runtime_pins,nw.runtime_pins)&&eq(old.limits,nw.limits)&&old.workflow_job_timeout_minutes===nw.workflow_job_timeout_minutes);
add("genuine_counts_58_and_78_gates",nw.targets.length===26&&nw.targets.reduce((s,t)=>s+t.axiom_endpoints.length,0)===58&&nw.scope_counts.endpoints===58&&nw.scope_counts.new_native_gates===78);
add("runner_exact_three_patch_forward_inverse",d.runnerPatches.length===3&&patch(d.old.runner,d.runnerPatches)===d.selected.runner&&patch(d.selected.runner,d.runnerPatches,true)===d.old.runner);
add("workflow_exact_three_identity_patches_forward_inverse",d.workflowPatches.length===3&&patch(d.old.workflow,d.workflowPatches)===d.selected.workflow&&patch(d.selected.workflow,d.workflowPatches,true)===d.old.workflow);
add("cache272_roles273_unchanged",d.selected.cache.entries.length===272&&d.selected.cache.entries.reduce((s,x)=>s+x.labels.length,0)===273&&d.selected.cache.entries.filter(x=>!d.cacheChanges.some(p=>p.after.git_blob===x.git_blob)).every(x=>d.old.cache.entries.some(y=>eq(x,y))));
add("original_failed59_selection_and_first_preserved",d.originalPreparation==="15cf2cb93bedf10e7256c76b4ee7028c9633d0cc"&&d.originalIndependentFirst==="442b96bf3fa4cf7c8e8a6abdb0ac2cd1a7d50404"&&old.scope_counts.endpoints===59&&os.axiom_endpoints.includes(phantom));
return {schema:"p196.remaining26.endpoint-inventory-focused-comparison.v1",checks,counts:{pass:checks.filter(x=>x.pass).length,total:checks.length},qualification:"Only textual endpoint inventory and derived hashes/counts changed. Original independent First31/34 preserves the real phantom-endpoint defect and two reviewer metadata observations.",native_calls:0,python_parser_calls:0,lean_parser_calls:0,source_audit_changes:0,provider_rebuilds:0,official_replays:0,archive_downloads:0,raw_object_decodes:0,activation:0,ref_mutations:0};
})
