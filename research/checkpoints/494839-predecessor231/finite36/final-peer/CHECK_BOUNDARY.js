function reviewRepairBoundary(B,H,T) {
 const checks=[], ck=(id,pass)=>checks.push({id,pass:!!pass}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), canon=es=>T.canon(es);
 const hh=B.handoff, roots={};
 for(const label of ["stage","candidate","ready"]) {
  const p=B.plans[label], own=T.owned(p.owned_files), anc=T.ancestors(p); roots[label]=anc[""].sha;
  ck(label+":leaf-count",Object.keys(p.owned_files).length===p.owned_leaf_count);ck(label+":owned-root",own[""].sha===p.owned_tree);
  for(const t of p.owned_tree_records){const x=own[t.path];ck(label+":owned-hash:"+t.path,x.sha===t.sha&&x.bytes===t.bytes);ck(label+":owned-record:"+t.path,eq(x.tree,canon(t.tree)));if(label!=="ready"){const a=B.evidence.trees[t.sha];ck(label+":actual-owned:"+t.path,a?.truncated===false&&a.sha===t.sha&&eq(canon(a.tree),x.tree));}}
  for(const a of p.ancestor_boundaries){const old=B.evidence.trees[a.before.sha],h=T.hash(a.before.tree),now=anc[a.path];ck(label+":actual-before:"+a.path,old?.truncated===false&&old.sha===a.before.sha&&eq(canon(old.tree),canon(a.before.tree)));ck(label+":before-hash:"+a.path,h.sha===a.before.sha&&h.bytes===a.before.bytes);ck(label+":after-siblings:"+a.path,now.sha===a.after.sha&&now.bytes===a.after.bytes&&eq(now.tree,canon(a.after.tree)));if(label!=="ready"){const act=B.evidence.trees[a.after.sha];ck(label+":actual-after:"+a.path,act?.truncated===false&&eq(canon(act.tree),now.tree));}}
  ck(label+":root",roots[label]===p.expected_root);
  if(label!=="ready")for(const [path,pin]of Object.entries(p.owned_files)){const e=T.lookup(B.evidence.trees,p.expected_root,p.owned_prefix+"/"+path);ck(label+":leaf:"+path,e?.sha===pin.git_blob&&e.mode==="100644"&&e.type==="blob"&&e.size===pin.bytes);}
 }
 ck("all-roots",roots.stage===hh.stage.tree&&roots.candidate===hh.candidate.tree&&roots.ready===hh.ready.expected_tree);
 for(const label of ["stage","candidate"]){const c=B.evidence.commits[label],d=hh[label];ck(label+":sole-parent",c.sha===d.commit&&c.tree.sha===d.tree&&c.parents.length===1&&c.parents[0].sha===d.parent);}
 ck("old-activation-root",B.evidence.commits.base.sha===hh.stage.parent&&B.evidence.commits.base.tree.sha===B.plans.stage.base_tree&&B.plans.stage.base_tree===B.old_review.expected_ready_root);
 const oldRec=B.evidence.base_owned;ck("old-owned-complete",oldRec.truncated===false);const oldLeaves=Object.fromEntries(oldRec.tree.filter(e=>e.type==="blob").map(e=>[e.path,{git_blob:e.sha,bytes:e.size}]));
 ck("old-owned-count",Object.keys(oldLeaves).length===133);
 function delta(a,b){return [...new Set([...Object.keys(a),...Object.keys(b)])].sort().filter(k=>!a[k]||!b[k]||a[k].git_blob!==b[k].git_blob).map(k=>({path:k,status:!a[k]?"added":!b[k]?"removed":"modified",sha:b[k]?.git_blob}));}
 for(const label of ["stage","candidate"]){const p=B.plans[label],prior=label==="stage"?oldLeaves:B.plans.stage.owned_files,d=delta(prior,p.owned_files),want=d.map(x=>({...x,path:p.owned_prefix+"/"+x.path})).concat([{path:hh.workflow,status:"modified",sha:p.actual_workflow.after.git_blob}]).sort((a,b)=>a.path.localeCompare(b.path));
  const got=B.evidence.comparisons[label];ck(label+":complete-compare",got.too_large!==true&&got.total_commits===1&&got.ahead_by===1&&got.behind_by===0&&eq(want,got.files.map(f=>({path:f.filename,status:f.status,sha:f.sha})).sort((a,b)=>a.path.localeCompare(b.path))));
  ck(label+":exact-elements",eq(p.tree_elements.map(e=>({path:e.path,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path)),want.map(e=>({path:e.path,sha:e.sha}))));
  ck(label+":owned-delta",label==="stage"?d.filter(x=>x.status==="added").length===15&&d.filter(x=>x.status==="modified").length===2&&d.length===17:d.filter(x=>x.status==="added").length===6&&d.filter(x=>x.status==="modified").length===1&&d.length===7);
  ck(label+":preserved-count",Object.keys(prior).filter(k=>p.owned_files[k]?.git_blob===prior[k].git_blob).length===p.preserved_owned_files);
  ck(label+":declared-delta",eq([...d].sort((a,b)=>a.path.localeCompare(b.path)),p.changed_owned_files.map(e=>({path:e.path,status:e.status,sha:e.after.git_blob})).sort((a,b)=>a.path.localeCompare(b.path))));
 }
 const rd=delta(B.plans.candidate.owned_files,B.plans.ready.owned_files);ck("ready-only-inputs",rd.length===1&&rd[0].path==="gate/INPUTS.json"&&rd[0].sha===hh.ready.inputs.git_blob);
 ck("ready-two-paths",eq(B.plans.ready.tree_elements,hh.ready.exact_delta));
 for(const r of B.inventory.rows){const e=T.lookup(B.evidence.trees,hh.candidate.tree,r.path);ck("operative:"+r.path,e?.sha===r.pin.git_blob&&e.size===r.pin.bytes&&e.type==="blob"&&e.mode==="100644");}
 ck("operative-count",B.inventory.rows.length===91&&B.inventory.counts.subject_files===36&&B.inventory.counts.gate_files===54);
 const inputs=B.docs.final_inputs.value,base=B.docs.base_inputs.value;
 function jsonInverse(name,b,c,inv,n){ck(name+":operation-count",inv.operations.length===n);const f=JSON.parse(b.text),r=JSON.parse(c.text);
 for(const op of inv.operations){ck(name+":before:"+op.field,eq(f[op.field]??null,op.before));ck(name+":after:"+op.field,eq(r[op.field],op.after));f[op.field]=op.after;if(op.before_present===false)delete r[op.field];else r[op.field]=op.before;}
 ck(name+":forward",JSON.stringify(f,null,2)+"\n"===c.text);ck(name+":inverse",JSON.stringify(r,null,2)+"\n"===b.text);
 ck(name+":baseline-pin",eq(b.pin,inv.baseline));ck(name+":current-pin",eq(c.pin,inv.current));}
 jsonInverse("stage-inputs",B.docs.base_inputs,B.docs.stage_inputs,B.docs.stage_inverse.value,9);
 jsonInverse("final-inputs",B.docs.stage_inputs,B.docs.final_inputs,B.docs.final_inverse.value,5);
 function digestOnly(name,b,c,oldSha,newSha){ck(name+":one-before",b.text.split(oldSha).length===2);ck(name+":one-after",c.text.split(newSha).length===2);ck(name+":forward",b.text.replace(oldSha,newSha)===c.text);ck(name+":inverse",c.text.replace(newSha,oldSha)===b.text);}
 digestOnly("stage-workflow",B.docs.base_workflow,B.docs.stage_workflow,B.docs.base_inputs.pin.sha256,B.docs.stage_inputs.pin.sha256);
 digestOnly("final-workflow",B.docs.stage_workflow,B.docs.final_workflow,B.docs.stage_inputs.pin.sha256,B.docs.final_inputs.pin.sha256);
 digestOnly("ready-workflow",B.docs.final_workflow,B.docs.ready_workflow,B.docs.final_inputs.pin.sha256,B.docs.ready_inputs.pin.sha256);
 ck("one-ready-literal",(B.docs.final_inputs.text.match(/^  "ready": false,$/gm)||[]).length===1);
 ck("ready-only-true",B.docs.final_inputs.text.replace('  "ready": false,','  "ready": true,')===B.docs.ready_inputs.text);
 ck("scope-unchanged",eq(inputs.scope,base.scope)&&eq(inputs.scope,hh.scope));ck("all36-sources-exact",eq(inputs.source_packet.current_sources,base.source_packet.current_sources)&&inputs.source_packet.current_sources.length===36);
 for(const field of ["controller","restoration","toolchain","limits","actions","evidence","qualification","late_metadata_bindings","recent_metadata_bindings","additional_metadata_bindings","finite97_current_metadata_bindings","finite97_current_originals","selected_finite97_current_modules","finite97_installed_recent_modules","current_recent_selection"])ck("unchanged:"+field,eq(inputs[field],base[field]));
 ck("fixed39",inputs.required_synthetic_tests===39&&B.plans.stage.required_synthetic_cases===39&&B.plans.candidate.required_synthetic_cases===39);
 ck("fixture-current",eq(inputs.tests,hh.current_fixture)&&eq(inputs.tests,B.root_review.current));
 ck("root-repair40",B.root_review.checks===40&&B.root_review.failures===0&&eq(inputs.fixture_review,hh.root_repair_review));
 ck("native-skipped-preserved",inputs.prior_finite36_preflight.status==="ORIGINAL_FIXED39_FAILURE_RETAINED_ZERO_NATIVE_INVOCATIONS"&&B.failure.status==="SOURCE_UNENTERED_FIXED39_PREFLIGHT_FAILURE"&&B.failure.subject_invocations===0);
 ck("old-review979",B.old_review.checks===979&&B.old_review.failures===0);
 ck("branch-unactivated",B.evidence.branch.object.sha===hh.expected_existing_branch_head);
 ck("stage-bindings",inputs.source_stage_commit===hh.stage.commit&&inputs.source_stage_tree===hh.stage.tree);
 ck("hosted-gates-preserved",B.docs.final_workflow.text.includes('ast.parse(data.decode("utf-8")')&&B.docs.final_workflow.text.includes('cfg["required_synthetic_tests"] != 39')&&B.docs.final_workflow.text.includes('fetch-depth: 3'));
 return {schema:"p196-finite36-case39-independent-boundary-comparison-v1",count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),roots,checks};
}
