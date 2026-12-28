"use strict";
function verifyRuntime(T,E,H){
 const checks=[],C=(name,pass,detail)=>checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=x=>JSON.stringify(x,null,2)+"\n",sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const core=E.core,prefix=E.prefix+"/",now=new Map(E.current_tree.tree.map(x=>[x.path,x])),old=new Map(E.parent_tree.tree.map(x=>[x.path,x]));
 const at=(p)=>now.get(p.startsWith(prefix)?p.slice(prefix.length):p),pin=(x,p)=>!!x&&x.type==="blob"&&x.mode==="100644"&&x.sha===(p.git_blob||p.git_blob_sha1)&&x.size===p.bytes;
 const B=JSON.parse(T.binding),D=JSON.parse(T.delta),contract=JSON.parse(T.contract),scope=JSON.parse(T.scope),baselineScope=JSON.parse(T.baseline_scope),manifest=JSON.parse(T.manifest),baselineManifest=JSON.parse(T.baseline_manifest),grafts=JSON.parse(T.grafts),program=JSON.parse(T.program_delta);
 C("actual current commit/tree",E.core_metadata.sha===core&&E.core_metadata.tree.sha===E.core_tree);
 C("actual current prefix chain",E.current_path.chain[0].sha===E.core_tree&&E.current_path.leaf.sha===E.current_tree.sha&&!E.current_tree.truncated);
 C("actual parent commit/tree",E.parent_metadata.sha===D.actual_parent&&E.parent_metadata.tree.sha===D.actual_parent_tree);
 C("actual parent prefix chain",E.parent_path.chain[0].sha===D.actual_parent_tree&&E.parent_path.leaf.sha===E.parent_tree.sha&&!E.parent_tree.truncated);
 C("actual current source binding",B.source_commit===core&&B.source_tree===E.core_tree&&B.source_subtree===E.current_tree.sha&&B.source_identity_binding_pending===false);
 C("bound current control contract",contract.reviewed_commit===core&&contract.source_identity_binding_pending===false&&eq(B.roles,contract.roles));
 for(const r of E.references)C("complete ordinary reference "+r.id,eq(H(T[r.id]),r.pin));
 const delta={add:[],modify:[],delete:[]};
 for(const p of [...new Set([...now.keys(),...old.keys()])].sort()){const a=old.get(p),b=now.get(p);if(a?.type==="tree"||b?.type==="tree")continue;if(a?.sha===b?.sha&&a?.mode===b?.mode)continue;delta[!a?"add":!b?"delete":"modify"].push({path:p,before:a||null,after:b||null});}
 C("actual20 modifications5 additions0 deletions",delta.modify.length===20&&delta.add.length===5&&delta.delete.length===0);
 const expectedMods=[...D.pairs.map(x=>x.path),"CONTROL_DELTA.json","CORE_MANIFEST.json"].sort(),expectedAdds=[...D.new_files.map(x=>x.path),...D.cache_additions.map(x=>x.path.slice(prefix.length))].sort();
 C("exact actual changed path set",eq(delta.modify.map(x=>x.path),expectedMods)&&eq(delta.add.map(x=>x.path),expectedAdds));
 const before={};
 function inverseOps(value,operations){let root=JSON.parse(JSON.stringify(value));for(const o of [...operations].reverse()){let p=root;for(const k of o.path.slice(0,-1))p=p[k];const k=o.path[o.path.length-1];if(o.op==="replace"){if(!eq(p[k],o.after))throw Error("inverse replace mismatch "+o.path);p[k]=o.before;}
 else if(o.op==="add"){if(!eq(p[k],o.after))throw Error("inverse add mismatch "+o.path);delete p[k];}
 else if(o.op==="remove"){const rows=Object.entries(p);rows.splice(o.index,0,[k,o.before]);for(const key of Object.keys(p))delete p[key];Object.assign(p,Object.fromEntries(rows));}
 else if(o.op==="splice"){const a=p[k];if(!eq(a.slice(o.index,o.index+o.after.length),o.after))throw Error("inverse splice mismatch");a.splice(o.index,o.after.length,...o.before);}
 else throw Error("Unknown operation");}return root;}
 for(const p of D.pairs){const current=T[E.path_ids[p.path]];C("current changed file pin "+p.path,eq(H(current),p.after)&&pin(at(p.path),p.after));
 let restored;if(p.frame){const f=p.frame;C("exact replacement window "+p.path,current.slice(f.start,f.start+f.after.length)===f.after);restored=current.slice(0,f.start)+f.before+current.slice(f.start+f.after.length);}else restored=J(inverseOps(JSON.parse(current),p.operations));
 before[p.path]=restored;C("whole inverse actual parent "+p.path,eq(H(restored),p.before)&&pin(old.get(p.path),p.before));}
 for(const p of D.new_files)C("current new documentary pin "+p.path,pin(at(p.path),p.pin)&&eq(H(T[E.path_ids[p.path]]),p.pin));
 for(const p of program.programs){let s=T[E.path_ids[p.path]];C("program before and after pins "+p.path,eq(H(s),p.after)&&eq(H(T[E.baseline_program_ids[p.path]]),p.before));
 for(const f of [...p.frames].reverse()){C("unique exact program frame "+f.label,s.split(f.after).length-1===f.count);s=s.replace(f.after,f.before);}
 C("whole program inverse "+p.path,s===T[E.baseline_program_ids[p.path]]);}
 C("only5controller1reader frames",program.programs.length===2&&program.programs[0].frames.length===5&&program.programs[1].frames.length===1);
 const controller=T.controller;
 const stage=controller.slice(controller.indexOf("    def stage("),controller.indexOf("    def execute("));
 C("strict5290 stage exact",H(stage).bytes===5290&&H(stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 C("28top-level blocks7native methods",Array.from(controller.matchAll(/^def /gm)).length+Array.from(controller.matchAll(/^class /gm)).length===28&&Array.from(controller.matchAll(/^    def /gm)).length===7);
 const boundPins=B.exact_input_pins,controllerPins=JSON.parse(controller.slice(controller.indexOf("INPUT_PINS=")+11,controller.indexOf("\n}",controller.indexOf("INPUT_PINS="))+2));
 C("all74 input pins are literal controller map",Object.keys(boundPins).length===74&&eq(boundPins,controllerPins));
 C("all74 actual input leaves match",Object.entries(boundPins).every(([p,h])=>pin(at(p),h)));
 C("all77 actual role leaves match",Object.keys(B.roles).length===77&&Object.values(B.roles).every(p=>pin(at(p.path),p)));
 C("all111 physical destinations exist",grafts.grafts.length===111&&grafts.grafts.every(p=>pin(at(p.path),p)));
 C("all111 physical destinations literal from parent",grafts.grafts.every(p=>pin(old.get(p.path),p)&&at(p.path).sha===old.get(p.path).sha));
 C("original-members tree literal",at("original-members").sha===old.get("original-members").sha);
 C("original92 archive leaf literal",at("original92-actual-evidence.tar.gz").sha===old.get("original92-actual-evidence.tar.gz").sha);
 const provider=JSON.parse(T.providers),closure=JSON.parse(T.closure),baseline=JSON.parse(T.baseline_report);
 C("literal126 complete provider body",T.providers===T.baseline_providers&&provider.providers.length===126&&provider.provider_count===126);
 C("literal130-node247-edge closure",T.closure===T.baseline_closure&&closure.project_order.length===130&&Object.values(closure.project_edges).reduce((n,a)=>n+a.length,0)===247);
 C("literal full nine-endpoint inventory",T.full_types===T.baseline_full_types);
 C("all prior role leaves except five current runtime data roles preserved",Object.entries(B.roles).filter(([k])=>!["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist"].includes(k)).every(([k,v])=>eq(v,baseline[k])&&pin(old.get(v.path.slice(prefix.length)),v)));
 const support=[...now.values()].filter(x=>x.type==="blob"&&!x.path.includes("/")&&(/^(restore.*\.py|original_provider\.py|validate_received_originals\.py)$/.test(x.path)));
 C("all17 restoration support programs literal",support.length===17&&support.every(x=>old.get(x.path)?.sha===x.sha));
 C("source-review executable literal",T.source_review_contract===T.baseline_source_review_contract);
 C("workflow toolchain limits and flags literal",T.workflow===T.baseline_workflow);
 C("fixed4/9/12/126 scope",scope.new_module_count===4&&scope.new_endpoint_count===9&&scope.new_native_stages===12&&scope.old_module_count===126&&scope.targets.length===4&&scope.targets.reduce((n,x)=>n+x.endpoints.length,0)===9);
 C("current target descriptor exact",H(JSON.stringify(sort(scope.targets))).sha256===contract.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
 C("three remaining targets literal",eq(scope.targets.slice(1),baselineScope.targets.slice(1)));
 const first=scope.targets[0];
 C("repaired first source and original audit authority",first.source_origin_commit==="be89362881b0613466e69c7a8fcd9a1273486fc3"&&first.source_git_blob==="744797a146ef342fa49355f066de861b1c612723"&&first.audit_origin_commit==="7d8b315610f7596e33f38e2b1ee310898c86faf5"&&first.audit_git_blob==="1106651e62f47640749addf7c39ef0c0e5a5bacd");
 C("old imported audit physical blob preserved",at("sources/ImportedAudit1.lean.txt").sha===first.audit_git_blob&&old.get("sources/ImportedAudit1.lean.txt").sha===first.audit_git_blob);
 const norm=JSON.parse(T.normalization),normed=JSON.parse(before["scope.json"]);
 for(const f of norm.field_changes){C("prior frozen field normalization "+f.field,eq(normed[f.field],f.before)&&eq(baselineScope[f.field],f.after));normed[f.field]=f.after;}
 C("exact five-field prepared template normalization",norm.field_changes.length===5&&J(normed)===T.baseline_scope);
 C("current controls remain unset",scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 C("Task33 and Task42 remain excluded",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false&&scope.prospective_selected_provider_count===130);
 C("531/125/48 current cache counts",manifest.entries.length===531&&Object.keys(manifest.original_api_commits).length===125&&manifest.entries.filter(x=>x.content_kind!=="utf8").length===48);
 C("529 complete prior cache entries literal",baselineManifest.entries.length===529&&eq(manifest.entries.slice(0,529),baselineManifest.entries));
 C("123 complete prior original metadata records literal",Object.keys(baselineManifest.original_api_commits).length===123&&Object.entries(baselineManifest.original_api_commits).every(([k,v])=>eq(manifest.original_api_commits[k],v)));
 C("all531 cache destinations authenticate actual leaves",manifest.entries.every(e=>pin(at(e.cache_path),e.expected)));
 C("all531 cache destinations distinct and complete",new Set(manifest.entries.map(e=>e.cache_path)).size===531&&E.current_tree.tree.filter(e=>e.type==="blob"&&e.path.startsWith("origin-cache/")).length===531);
 for(let i=0;i<2;i++){const e=manifest.entries[529+i],m=E.new_origin_metadata[i],p=E.new_origin_paths[i];C("new actual original "+i,m.sha===e.original_commit&&m.tree.sha===e.original_root_tree&&eq(m,manifest.original_api_commits[e.original_commit])&&p.chain[0].sha===m.tree.sha&&pin(p.leaf,e.expected));}
 C("reader exact current counts",T.reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 531, 125, 48"));
 const cb=JSON.parse(T.cache_binding);C("cache binding actual DATA and counts",cb.snapshot_commit===E.data_metadata.sha&&cb.snapshot_tree===E.data_metadata.tree.sha&&cb.address_count===531&&cb.original_api_commit_count===125&&cb.opaque_member_count===48);
 const allow=JSON.parse(T.allowlist),oldallow=JSON.parse(T.baseline_allowlist);oldallow.reviewed_snapshot_commit_per_module[first.module]=first.source_origin_commit;C("allowlist exact single snapshot update",eq(allow,oldallow));
 C("source genuine report exact current cache pin",H(T.first_review).git_blob==="4c47e789e9449fc9b008ae2b03c3f8f0fae38317"&&JSON.parse(T.first_review).status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("no executions or original/archive/opaque reads",E.operations.native_processes===0&&E.operations.accepted_proof_replays===0&&E.operations.original_requests===0&&E.operations.original_parser_invocations===0&&E.operations.archive_requests===0&&E.operations.opaque_body_reads===0);
 return{schema:"p196-current-clock-runtime-root-focused-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,actual_delta_counts:{modify:delta.modify.length,add:delta.add.length,delete:delta.delete.length},native_acceptance:false};
}module.exports={verifyRuntime};