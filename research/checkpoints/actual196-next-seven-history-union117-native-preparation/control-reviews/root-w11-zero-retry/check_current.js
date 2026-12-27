function retryControlChecks(I,T,H){
 const a=[],C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const d=JSON.parse(T.delta),f=JSON.parse(T.after["FUNCTION_BINDINGS.json"]),c=JSON.parse(T.after["CONTROL_REVIEW_CONTRACT.json"]),oldc=JSON.parse(T.before["CONTROL_REVIEW_CONTRACT.json"]);
 const pin=(s,p)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 C("actual_core_parent",I.core.sha==="f443a3094737188294c7449b53adf6074c728985"&&I.core.parents.length===1&&I.core.parents[0].sha===I.data.sha);
 C("actual_data_parent",I.data.sha==="0b5adbc67199f04068ed20915e3e3114e0efaa13"&&I.data.parents.length===1&&I.data.parents[0].sha==="39b7a3d060b5c1b805073ad66e35bf68e8c8fe76");
 C("exact_data_delta",I.dataDelta.length===3&&I.dataDelta.filter(x=>!x.before).length===2&&I.dataDelta.every(x=>x.path.startsWith(I.prefix+"/")));
 C("exact_core_delta",I.coreDelta.length===15&&I.coreDelta.every(x=>x.before&&x.path.startsWith(I.prefix+"/")));
 function patch(body,p,reverse){let at=body;for(const k of p.path.slice(0,-1))at=at[k];const k=p.path.at(-1),from=reverse?p.after:p.before,to=reverse?p.before:p.after,has=Object.prototype.hasOwnProperty.call(at,k);if(has!==from.present||(has&&!eq(at[k],from.value)))throw Error("Patch mismatch "+p.id);if(to.present)at[k]=to.value;else if(Array.isArray(at))at.splice(Number(k),1);else delete at[k];}
 let jsonCount=0,textCount=0;
 for(const x of d.files){const before=T.before[x.path],after=T.after[x.path];C("whole_pins_"+x.path,pin(before,x.before)&&pin(after,x.after));const actual=[...I.dataDelta,...I.coreDelta].find(e=>e.path===I.prefix+"/"+x.path);const actualBefore=x.path==="scope.json"?H(T.approvedScope):x.before;C("actual_changed_file_"+x.path,actual&&actual.before.sha===actualBefore.git_blob&&actual.after.sha===x.after.git_blob&&actual.before.size===actualBefore.bytes&&actual.after.size===x.after.bytes);let fw=before,iv=after;
 if(x.kind==="json"){let fj=JSON.parse(before),ij=JSON.parse(after);for(const p of x.patches){patch(fj,p,false);jsonCount++;}for(const p of [...x.patches].reverse())patch(ij,p,true);fw=JSON.stringify(fj,null,2)+"\n";iv=JSON.stringify(ij,null,2)+"\n";}
 else {for(const p of x.frames){if(fw.split(p.before).length-1!==p.count)throw Error("Forward text count "+p.id);fw=fw.split(p.before).join(p.after);textCount++;}for(const p of [...x.frames].reverse()){if(iv.split(p.after).length-1!==p.count)throw Error("Inverse text count "+p.id);iv=iv.split(p.after).join(p.before);}}
 C("whole_reversible_"+x.path,fw===after&&iv===before);}
 C("15_files_122_json_6_text_frames",d.files.length===15&&jsonCount===122&&textCount===6);
 function blocks(s,re){const m=[...s.matchAll(re)],o={};for(let j=0;j<m.length;j++)o[m[j][1]]=s.slice(m[j].index,j+1<m.length?m[j+1].index:s.length);return o;}
 const before=T.before["prepare_next_history_gate.py"],after=T.after["prepare_next_history_gate.py"],ob=blocks(before,/^(?:def|class) (\w+)\b/gm),nb=blocks(after,/^(?:def|class) (\w+)\b/gm);
 C("28_original_callable_names",Object.keys(nb).length===28&&eq(Object.keys(nb),Object.keys(ob))&&f.controller.length===28);
 for(const r of f.controller)C("literal_callable_"+r.name,ob[r.name]===nb[r.name]&&r.literal===true&&pin(nb[r.name],r.after)&&pin(ob[r.name],r.before));
 const om=blocks(ob.NativeGate,/^    def (\w+)\b/gm),nm=blocks(nb.NativeGate,/^    def (\w+)\b/gm);
 C("all_seven_native_methods_literal",Object.keys(nm).length===7&&eq(Object.keys(om),Object.keys(nm))&&Object.keys(nm).every(k=>nm[k]===om[k]));
 C("exact_stage5290",nm.stage===om.stage&&pin(nm.stage,f.native_stage.after)&&H(nm.stage).bytes===5290);
 const frames=d.files.find(x=>x.path==="prepare_next_history_gate.py").frames,oldPins=JSON.parse(frames[1].before.slice("INPUT_PINS=".length)),newPins=JSON.parse(frames[1].after.slice("INPUT_PINS=".length));
 const changed=Object.keys(newPins).filter(k=>!eq(newPins[k],oldPins[k]));
 C("49_pins_four_changes",Object.keys(newPins).length===49&&eq(Object.keys(newPins),Object.keys(oldPins))&&eq(changed,["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]));
 C("four_changed_pins_actual",changed.every(k=>pin(T.after[k],newPins[k])));
 C("strict_global_flags",after.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&after.includes("1200")&&after.includes("8*1024**3"));
 const roles=Object.entries(c.roles);C("52_role_paths",roles.length===52&&eq(Object.keys(c.roles),Object.keys(oldc.roles))&&roles.every(([k,r])=>r.path===oldc.roles[k].path));
 for(const[k,r]of roles){const e=I.roleLeaves[k];C("actual_role_"+k,e.path===r.path&&e.leaf.sha===r.git_blob&&e.leaf.size===r.bytes&&e.leaf.mode==="100644"&&e.leaf.type==="blob");}
 C("only_five_role_pins_changed",eq(roles.filter(([k,r])=>!eq(r,oldc.roles[k])).map(([k])=>k),["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist"]));
 const m=JSON.parse(T.after["GIT_ORIGIN_CACHE_MANIFEST.json"]),oldm=JSON.parse(T.before["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 C("388_71_39_cache",m.entries.length===388&&Object.keys(m.original_api_commits).length===71&&m.entries.filter(e=>e.content_kind!=="utf8").length===39);
 C("all386_old_mappings_literal",oldm.entries.length===386&&eq(m.entries.slice(0,386),oldm.entries));
 C("all69_origin_records_literal",Object.keys(oldm.original_api_commits).length===69&&Object.entries(oldm.original_api_commits).every(([k,v])=>eq(v,m.original_api_commits[k])));
 C("two_exact_ordinary_additions",d.ordinary_cache_leaf_additions.length===2&&m.entries.slice(386).every(e=>e.content_kind==="utf8"&&d.ordinary_cache_leaf_additions.some(x=>x.path===e.cache_path&&x.sha===e.expected.git_blob_sha1&&x.sha===e.original_leaf.sha)));
 const cb=JSON.parse(T.after["ORIGIN_CACHE_BINDING.json"]);C("actual_cache_snapshot",cb.snapshot_commit===I.data.sha&&cb.snapshot_tree===I.data.tree.sha&&cb.snapshot_cache_tree===I.cacheLeaf.sha&&cb.cache_prefix===I.prefix+"/origin-cache"&&pin(T.after["GIT_ORIGIN_CACHE_MANIFEST.json"],cb.manifest_origin));
 C("no_original_or_opaque_action",cb.original_endpoint_requests===0&&cb.opaque_payloads_read_during_preparation===0&&cb.original_log_body_reads===0&&cb.historical_git_fetches===0&&d.opaque_cache_payload_changes===0);
 const s=JSON.parse(T.after["scope.json"]),os=JSON.parse(T.before["scope.json"]),rt=JSON.parse(T.after["RUNTIME_TARGETS.json"]),schemas=JSON.parse(T.after["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),bindings=JSON.parse(T.after["SOURCE_REVIEW_BINDINGS.json"]);
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const canonical=x=>JSON.stringify(sorted(x)).replace(/[\u007f-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 C("current_target_digest",H(canonical(s.targets)).sha256===c.target_descriptor_sha256&&after.includes('TARGET_DESCRIPTOR_SHA="'+c.target_descriptor_sha256+'"')&&eq(rt.targets,s.targets));
 C("other_six_descriptors_literal",eq(s.targets.slice(1),os.targets.slice(1)));
 C("fixed7_11_21_117",s.targets.length===7&&s.new_module_count===7&&s.new_endpoint_count===11&&s.new_native_stages===21&&s.old_module_count===117&&s.provider_union_count===117&&s.portable_provider_ready_count===117);
 C("prepared_five_fields_unarmed",s.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
 C("five_allowed_freeze_fields",eq(c.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 const w=s.targets[0],rev=JSON.parse(T.after["source-reviews/Actual196WidthElevenProfile/COMBINED_REVIEW.json"]),body=T.after["sources/Actual196WidthElevenProfile.lean.txt"];
 C("current_genuine_exact",pin(body,{bytes:w.source_bytes,sha256:w.source_sha256,git_blob:w.source_git_blob})&&pin(T.after["source-reviews/Actual196WidthElevenProfile/COMBINED_REVIEW.json"],w.original_source_review)&&w.original_source_review.commit==="e04ee3424b72f24eb06189d4264d36447545422c");
 C("source_and_original_audit_authority",w.source_origin_commit===rev.reviewed_commit&&w.source_origin_commit===rev.source_origin_commit&&w.source_origin_commit==="cdab7505376c38aaf40eb62ee4570618c7e956de"&&w.audit_origin_commit===rev.audit_origin_commit&&w.audit_origin_commit==="0deb5686023c895e8702182f240da76c662602a9"&&w.audit_git_blob===rev.audit.git_blob&&w.audit_origin_path===rev.audit.path);
 C("snapshot_contract_unchanged",eq(w.review_snapshot_files,{})&&w.review_snapshot_commit===w.source_origin_commit&&schemas.reviewed_snapshot_commit_per_module[w.module]===w.source_origin_commit&&bindings.targets[0].review_snapshot_commit===w.source_origin_commit);
 C("full_W11_types_literal",eq(rev.raw_public_types,I.fullTypes.modules[0].raw_public_types)&&eq(rev.raw_expanded_types,I.fullTypes.modules[0].raw_expanded_types)&&rev.explicit_imported_types===2&&eq(w.argument_order,rev.argument_order)&&eq(w.explicit_argument_counts,rev.explicit_argument_counts));
 C("all_fixed_full_types_preserved",c.roles.project_closure.git_blob===oldc.roles.project_closure.git_blob&&newPins["FULL_TYPE_INVENTORY.json"].git_blob===oldPins["FULL_TYPE_INVENTORY.json"].git_blob&&I.fullTypes.new_endpoint_count===11);
 C("both_distinct_current_reviews_required",eq(c.controls_required,["root","independent"])&&c.distinct_reviewer_strings_required===true&&eq(c.required_literals,oldc.required_literals));
 C("no_old_build_or_replay",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>s[k]===0));
 const approvedScope=JSON.parse(T.approvedScope),normalized=JSON.parse(T.approvedScope),normalizedFields=[];
 for(const k of Object.keys({...approvedScope,...os}))if(!eq(approvedScope[k],os[k]))normalizedFields.push(k);
 for(const k of c.freeze_fields)normalized[k]=os[k];
 C("actual_parent_scope_authenticated",I.approved.sha==="39b7a3d060b5c1b805073ad66e35bf68e8c8fe76"&&pin(T.approvedScope,{bytes:I.approvedScopeLeaf.size,git_blob:I.approvedScopeLeaf.sha,sha256:H(T.approvedScope).sha256}));
 C("exact_five_field_parent_unfreeze",eq([...normalizedFields].sort(),[...c.freeze_fields].sort())&&eq(normalized,os));
 C("current_genuine_28_no_native",rev.checks_passed===28&&rev.checks_failed===0&&rev.native_acceptance===false&&rev.explicit_argument_counts[w.endpoints[0]]===3&&rev.explicit_argument_counts[w.endpoints[1]]===5);
 return a;
}


function retryBindingChecks(I,T,H){
 const a=[],C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const core=JSON.parse(T.after["CONTROL_REVIEW_CONTRACT.json"]),bound=JSON.parse(T.boundContract),ready=JSON.parse(T.boundReadiness),beforeReady=JSON.parse(T.after["READINESS.json"]);
 C("actual_bound_doc_parent",I.boundActual.parents.length===1&&I.boundActual.parents[0].sha===I.core.sha);
 C("bound_contract_only_identity",bound.reviewed_commit===I.core.sha&&bound.source_identity_binding_pending===false&&eq({...bound,reviewed_commit:null,source_identity_binding_pending:true},core));
 C("bound_readiness_only_identity",ready.source_core===I.core.sha&&ready.current_source_identity_bound===true&&eq({...ready,source_core:null,current_source_identity_bound:false},beforeReady));
 const modified=I.boundDelta.filter(x=>x.before).map(x=>x.path.slice(I.prefix.length+1));
 C("thirteen_doc_changes_three_modified",I.boundDelta.length===13&&eq(modified,["AUTHOR_CHECKS.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json"]));
 C("ten_docs_only_added",I.boundDelta.filter(x=>!x.before).length===10&&I.boundDelta.filter(x=>!x.before).every(x=>x.path.startsWith(I.prefix+"/retry2_assembly/")));
 const author=JSON.parse(T.authorChecks);C("author_checks_separate_not_replayed",author.passed===507&&author.failed===0&&author.native_processes===0&&author.original_requests===0&&author.ref_mutations===0);
 const n=JSON.parse(T.parentNormalization),p=JSON.parse(T.approvedScope),prepared=JSON.parse(T.before["scope.json"]);
 const pin=(s,q)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===q[k]);};
 C("normalization_record_pins_current",n.source_core===I.core.sha&&n.actual_parent.commit===I.approved.sha&&pin(T.approvedScope,n.actual_parent)&&pin(T.before["scope.json"],n.prepared_scope)&&pin(T.after["scope.json"],n.current_scope)&&pin(T.delta,n.following_metadata_delta));
 C("normalization_exact_five_recorded_patches",n.patches.length===5&&eq(n.allowed_fields,core.freeze_fields)&&n.patches.every(x=>x.path.length===1&&core.freeze_fields.includes(x.path[0])&&x.before.present&&x.after.present&&eq(x.before.value,p[x.path[0]])&&eq(x.after.value,prepared[x.path[0]])));
 let fw=JSON.parse(T.approvedScope),iv=JSON.parse(T.before["scope.json"]);for(const x of n.patches)fw[x.path[0]]=x.after.value;for(const x of [...n.patches].reverse())iv[x.path[0]]=x.before.value;
 C("normalization_whole_record_inverse",JSON.stringify(fw,null,2)+"\n"===T.before["scope.json"]&&JSON.stringify(iv,null,2)+"\n"===T.approvedScope);
 return a;
}
function allRetryControlChecks(I,T,H){return [...retryControlChecks(I,T,H),...retryBindingChecks(I,T,H)];}
