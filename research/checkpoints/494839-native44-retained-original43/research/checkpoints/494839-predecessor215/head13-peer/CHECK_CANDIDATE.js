function verifyHead13(B,H) {
  const checks=[], add=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
  const parse=k=>JSON.parse(B.files[k].text), text=k=>B.files[k].text;
  const idx=parse("index"), tr=parse("tree_projection"), cfg=parse("inputs"), prev=parse("inputs_baseline"), wi=parse("workflow_inverse"), ii=parse("inputs_inverse"), ready=parse("ready_projection"), bound=parse("boundary"), oi=parse("operative"), rest=parse("restoration");
  const prefix=idx.owned_prefix, workflow=idx.actual_workflow.path;
  const expectedScope={subjects:2,original_dependencies:57,accepted191_dependencies:50,other_original_dependencies:7,total_modules:59,new_source_axiom_commands:6,planned_current_source_first_invocations:2,planned_observed_failure_repair_invocations:0,planned_qualification_gap_reverifications:0,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
  for(const [key,file] of Object.entries(B.files)) add("full_blob_identity/"+key,pinEq(H.pin(file.text),file.pin),file.pin);
  for(const [name,c] of [["inputs",cfg],["index",idx],["boundary",bound],["restoration",rest],["ready_projection",ready],["operative",oi]]) add("unchanged_scope/"+name,eq(c.scope,expectedScope),c.scope);
  add("inert_config",cfg.ready===false&&bound.ready===false&&idx.ready===false&&tr.ready===false,{cfg:cfg.ready,boundary:bound.ready,index:idx.ready,tree:tr.ready});
  add("fixed37",cfg.required_synthetic_tests===37&&idx.required_synthetic_tests===37&&bound.required_synthetic_tests===37&&rest.required_synthetic_cases===37,37);
  add("no_invocation_claim",bound.current_fixture_invocations===0&&bound.current_controller_invocations===0&&bound.current_subject_invocations===0&&bound.activation_ref_actions===0&&tr.activation_entered===false,{fixture:bound.current_fixture_invocations,controller:bound.current_controller_invocations,subject:bound.current_subject_invocations,ref:bound.activation_ref_actions});
  const cc=B.git.candidate_commit,sc=B.git.stage_commit,base=B.git.base_commit;
  add("candidate_identity",cc.sha==="874d123a56d33d0c5698de666d59ffde53fa4861"&&cc.tree.sha==="b5acda8b0465f3be34c970ea4e79a957060013ec",{sha:cc.sha,tree:cc.tree.sha});
  add("candidate_sole_parent",cc.parents.length===1&&cc.parents[0].sha===sc.sha,cc.parents.map(x=>x.sha));
  add("stage_sole_base_parent",sc.sha===cfg.source_stage_commit&&sc.tree.sha===cfg.source_stage_tree&&sc.parents.length===1&&sc.parents[0].sha===base.sha&&base.sha===cfg.source_checkpoint,{sha:sc.sha,tree:sc.tree.sha,parents:sc.parents.map(x=>x.sha),base:base.sha});
  add("base_only",cfg.source_checkpoint_role==="BASE_ONLY",cfg.source_checkpoint_role);
  add("declared_commit_links",idx.source_stage_commit===sc.sha&&idx.source_stage_tree===sc.tree.sha&&tr.source_stage_commit===sc.sha&&tr.source_stage_tree===sc.tree.sha&&bound.candidate===cc.sha&&bound.candidate_tree===cc.tree.sha,{candidate:cc.sha,stage:sc.sha});
  const ops=ii.operations; add("input15operations",ops.length===15&&new Set(ops.map(x=>x.key)).size===15,ops.map(x=>x.key));
  let forward=JSON.parse(text("inputs_baseline"));
  for(const op of ops){add("input_inverse_before/"+op.key,Object.hasOwn(forward,op.key)===op.had_before&&(!op.had_before||eq(forward[op.key],op.before)),{had_before:op.had_before});forward[op.key]=op.after;add("input_inverse_after/"+op.key,eq(cfg[op.key],op.after),{key:op.key});}
  add("input_whole_forward",JSON.stringify(forward,null,2)+"\n"===text("inputs"),{before:B.files.inputs_baseline.pin,after:B.files.inputs.pin});
  let reverse=JSON.parse(text("inputs"));
  for(const op of [...ops].reverse()){if(op.had_before)reverse[op.key]=op.before;else delete reverse[op.key];}
  add("input_whole_reverse",JSON.stringify(reverse,null,2)+"\n"===text("inputs_baseline"),{before:ii.before,after:ii.after});
  const changed=new Set(ops.map(x=>x.key));
  for(const k of new Set([...Object.keys(prev),...Object.keys(cfg)]))if(!changed.has(k))add("input_unaffected/"+k,Object.hasOwn(prev,k)===Object.hasOwn(cfg,k)&&eq(prev[k],cfg[k]),{key:k});
  add("inverse_pins",pinEq(ii.before,B.files.inputs_baseline.pin)&&pinEq(ii.after,B.files.inputs.pin),{before:ii.before,after:ii.after});
  const occurrence=(s,t)=>s.split(t).length-1;
  let wf=text("workflow_baseline"), wr=text("workflow");
  add("workflow_one_operation",wi.operations.length===1,wi.operations);
  for(const op of wi.operations){add("workflow_inverse_occurrences",occurrence(wf,op.before)===1&&occurrence(wr,op.after)===1,op);wf=wf.replace(op.before,op.after);wr=wr.replace(op.after,op.before);}
  add("workflow_whole_forward",wf===text("workflow"),B.files.workflow.pin);
  add("workflow_whole_reverse",wr===text("workflow_baseline"),B.files.workflow_baseline.pin);
  add("workflow_inverse_pins",pinEq(wi.before,B.files.workflow_baseline.pin)&&pinEq(wi.after,B.files.workflow.pin),{before:wi.before,after:wi.after});
  const ri=ready.input_operation,rw=ready.workflow_operation;
  add("ready_one_literal",ri.count===1&&ri.before==='"ready": false'&&ri.after==='"ready": true'&&occurrence(text("inputs"),ri.before)===1,ri);
  add("ready_inputs_whole",text("inputs").replace(ri.before,ri.after)===text("ready_inputs")&&parse("ready_inputs").ready===true,B.files.ready_inputs.pin);
  add("ready_workflow_whole",rw.count===1&&occurrence(text("workflow"),rw.before)===1&&text("workflow").replace(rw.before,rw.after)===text("ready_workflow")&&rw.before===B.files.inputs.pin.sha256&&rw.after===B.files.ready_inputs.pin.sha256,B.files.ready_workflow.pin);
  for(const [k,p] of [["inputs",ready.inert_inputs],["workflow",ready.inert_workflow],["ready_inputs",ready.ready_inputs],["ready_workflow",ready.ready_workflow]])add("ready_pin/"+k,pinEq(B.files[k].pin,p),p);
  const simp=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),sort=es=>es.map(simp).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),sameTrees=(a,b)=>eq(sort(a),sort(b));
  const leaves=tr.leaves,listed=[...idx.files.map(x=>({path:x.path,pin:x.pin})),{path:"FINAL_INDEX.json",pin:B.files.index.pin}];
  add("candidate_index_self",idx.files.length===319&&leaves.length===320&&new Set(listed.map(x=>x.path)).size===320&&eq([...listed].sort((a,b)=>a.path.localeCompare(b.path)),[...leaves].sort((a,b)=>a.path.localeCompare(b.path))),{listed:idx.files.length,all:leaves.length});
  const actualOwned=B.git.candidate_owned,stageOwned=B.git.stage_owned;
  add("owned_tree_complete",actualOwned.sha===tr.candidate.owned_tree&&actualOwned.truncated===false&&stageOwned.truncated===false,{current:actualOwned.sha,stage:stageOwned.sha});
  const actualLeaf=new Map(actualOwned.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),oldLeaf=new Map(stageOwned.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  add("exact_owned_leaf_count",actualLeaf.size===320&&oldLeaf.size===222,{current:actualLeaf.size,stage:oldLeaf.size});
  for(const r of listed){const a=actualLeaf.get(r.path);add("actual_owned_leaf/"+r.path,!!a&&a.type==="blob"&&a.mode==="100644"&&a.sha===r.pin.git_blob&&a.size===r.pin.bytes,{expected:r.pin,actual:a?{mode:a.mode,type:a.type,sha:a.sha,size:a.size}:null});}
  const delta=[];
  for(const [p,a]of actualLeaf){const o=oldLeaf.get(p);if(!o)delta.push({path:p,kind:"A",before:null,after:a.sha});else if(!eq(simp(a),simp(o)))delta.push({path:p,kind:"M",before:o.sha,after:a.sha});}
  for(const [p,o]of oldLeaf)if(!actualLeaf.has(p))delta.push({path:p,kind:"D",before:o.sha,after:null});
  delta.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const adds=delta.filter(x=>x.kind==="A"),mods=delta.filter(x=>x.kind==="M"),dels=delta.filter(x=>x.kind==="D");
  add("stage_delta_counts",adds.length===98&&mods.length===2&&dels.length===0&&oldLeaf.size-mods.length===220,{adds:adds.length,modified:mods,deleted:dels.length,preserved:oldLeaf.size-mods.length});
  add("stage_delta_only_two_modifications",eq(mods.map(x=>x.path).sort(),["gate/INPUTS.json","gate/controller.py"]),mods);
  add("stage_modified_inputs_baseline",oldLeaf.get("gate/INPUTS.json").sha===B.files.inputs_baseline.pin.git_blob,{old:oldLeaf.get("gate/INPUTS.json").sha});
  add("stage_modified_controller_baseline",oldLeaf.get("gate/controller.py").sha===parse("controller_peer").baseline.git_blob,{old:oldLeaf.get("gate/controller.py").sha});
  for(const [p,o]of oldLeaf)if(!mods.some(x=>x.path===p))add("unchanged_stage_leaf/"+p,!!actualLeaf.get(p)&&eq(simp(o),simp(actualLeaf.get(p))),{sha:o.sha});
  const ancestorPaths=["","research","research/checkpoints",".github",".github/workflows"],allowed={"":["research",".github"],research:["checkpoints"],"research/checkpoints":[prefix.split("/").at(-1)],".github":["workflows"],".github/workflows":[workflow.split("/").at(-1)]};
  const treeReadByPath=B.git.candidate_ancestors,stageByPath=B.git.stage_ancestors;
  for(const path of ancestorPaths){
    const n=treeReadByPath[path],o=stageByPath[path],ar=tr.candidate.ancestor_records.find(x=>x.path===path);
    add("actual_ancestor_projection/"+path,n.truncated===false&&o.truncated===false&&n.sha===ar.sha&&sameTrees(n.tree,ar.tree),{current:n.sha,stage:o.sha,count:n.tree.length});
    const nm=new Map(n.tree.map(x=>[x.path,x])),om=new Map(o.tree.map(x=>[x.path,x]));
    for(const key of new Set([...nm.keys(),...om.keys()]))if(!allowed[path].includes(key))add("unchanged_sibling/"+path+"/"+key,!!nm.get(key)&&!!om.get(key)&&eq(simp(nm.get(key)),simp(om.get(key))),simp(nm.get(key)??om.get(key)));
    const diff=[...new Set([...nm.keys(),...om.keys()])].filter(k=>!nm.has(k)||!om.has(k)||!eq(simp(nm.get(k)),simp(om.get(k)))).sort();
    add("ancestor_only_allowed_child/"+path,eq(diff,[...allowed[path]].sort()),diff);
  }
  const wname=workflow.split("/").at(-1);
  add("workflow_only_outside_addition",!stageByPath[".github/workflows"].tree.some(x=>x.path===wname)&&treeReadByPath[".github/workflows"].tree.find(x=>x.path===wname)?.sha===B.files.workflow.pin.git_blob,{path:workflow,pin:B.files.workflow.pin});
  const concat=parts=>{const out=new Uint8Array(parts.reduce((n,a)=>n+a.length,0));let pos=0;for(const a of parts){out.set(a,pos);pos+=a.length;}return out;};
  const unhex=s=>Uint8Array.from(s.match(/../g).map(x=>parseInt(x,16)));
  const treeHash=entries=>{
    const es=entries.map(simp).sort((a,b)=>{const ka=a.path+(a.type==="tree"?"/":""),kb=b.path+(b.type==="tree"?"/":"");return ka<kb?-1:ka>kb?1:0;});
    const raw=concat(es.flatMap(e=>[H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),unhex(e.sha)]));
    return {sha:H.sha1Bytes(concat([H.utf8("tree "+raw.length+"\0"),raw])),bytes:raw.length};
  };
  function verifyProjected(which,actual){
    const p=tr[which],map=new Map(p.owned_tree_records.map(x=>[x.path,x])),ars=new Map(p.ancestor_records.map(x=>[x.path,x]));
    add(which+"/owned_tree_records_count",map.size===63&&map.has(""),{count:map.size});
    for(const r of p.owned_tree_records){
      const expectedEntries=[];
      const pref=r.path?r.path+"/":"";
      for(const [path,leaf]of actualLeaf)if(path.startsWith(pref)&&!path.slice(pref.length).includes("/")){
        let sha=leaf.sha;
        if(which==="ready_projection"&&path==="gate/INPUTS.json")sha=B.files.ready_inputs.pin.git_blob;
        expectedEntries.push({path:path.slice(pref.length),mode:leaf.mode,type:leaf.type,sha});
      }
      for(const [path,child]of map)if(path&&path.startsWith(pref)&&!path.slice(pref.length).includes("/"))expectedEntries.push({path:path.slice(pref.length),mode:"040000",type:"tree",sha:child.sha});
      const h=treeHash(r.tree);
      add(which+"/tree_hash/"+r.path,h.sha===r.sha&&h.bytes===r.bytes,{expected:r.sha,computed:h.sha,bytes:h.bytes});
      add(which+"/tree_children/"+r.path,sameTrees(r.tree,expectedEntries),{children:r.tree.length});
      if(actual){const observed=r.path?actual.tree.find(e=>e.type==="tree"&&e.path===r.path)?.sha:actual.sha;add(which+"/actual_tree_hash/"+r.path,observed===r.sha,{observed,expected:r.sha});}
    }
    for(const r of p.ancestor_records){
      const h=treeHash(r.tree);add(which+"/ancestor_hash/"+r.path,h.sha===r.sha&&h.bytes===r.bytes,{computed:h.sha,expected:r.sha});
      const parentBase=treeReadByPath[r.path].tree.map(simp);
      if(which==="ready_projection"){
        const replacements=r.path===""?{research:ars.get("research").sha,".github":ars.get(".github").sha}:r.path==="research"?{checkpoints:ars.get("research/checkpoints").sha}:r.path==="research/checkpoints"?{[prefix.split("/").at(-1)]:p.owned_tree}:r.path===".github"?{workflows:ars.get(".github/workflows").sha}:{[wname]:B.files.ready_workflow.pin.git_blob};
        for(const e of parentBase)if(replacements[e.path])e.sha=replacements[e.path];
      }
      add(which+"/ancestor_children/"+r.path,sameTrees(r.tree,parentBase),{children:r.tree.length});
    }
    add(which+"/root_reference",ars.get("").sha===p.root_tree&&map.get("").sha===p.owned_tree,{root:p.root_tree,owned:p.owned_tree});
  }
  verifyProjected("candidate",actualOwned);verifyProjected("ready_projection",null);
  add("ready_expected_root",tr.ready_projection.root_tree==="bc5f0b1486ff3d2dc34a3f2b5b3fbabf838dd095"&&bound.expected_ready_root===tr.ready_projection.root_tree,tr.ready_projection.root_tree);
  add("ready_exact_two_paths",eq(tr.ready_changed_paths,[prefix+"/gate/INPUTS.json",workflow])&&eq(bound.ready_changes_only,tr.ready_changed_paths),tr.ready_changed_paths);
  add("operative28",oi.inputs.length===28&&new Set(oi.inputs.map(x=>x.path)).size===28,{count:oi.inputs.length});
  const cfgExpected=new Map([[prefix+"/gate/INPUTS.json",B.files.inputs.pin],[prefix+"/gate/controller.py",cfg.controller],[prefix+"/gate/tests.py",cfg.tests],[prefix+"/gate/RESTORATION.json",cfg.restoration],[prefix+"/gate/OFFICIAL_AUTHENTICATION_BASIS.json",cfg.official_success_authentication_basis],[workflow,B.files.workflow.pin],...Object.entries(cfg.staged_metadata_bindings).map(([n,p])=>[prefix+"/gate/"+n,p]),...rest.subjects.map(x=>[prefix+"/"+x.stored_source,x.source])]);
  add("derived_operative_exact_count",cfgExpected.size===28,cfgExpected.size);
  for(const r of oi.inputs){
    const body=B.operative.find(x=>x.path===r.path),got=r.path===workflow?{sha:B.files.workflow.pin.git_blob,size:B.files.workflow.pin.bytes,mode:"100644"}:actualLeaf.get(r.path.slice(prefix.length+1));
    add("operative_exact_pin/"+r.path,pinEq(cfgExpected.get(r.path),r.pin)&&!!body&&pinEq(H.pin(body.text),r.pin)&&got?.sha===r.pin.git_blob&&got?.size===r.pin.bytes&&got?.mode==="100644",r.pin);
  }
  add("metadata20",Object.keys(cfg.staged_metadata_bindings).length===20,Object.keys(cfg.staged_metadata_bindings));
  add("subject2",rest.subjects.length===2&&eq(rest.subjects.map(x=>x.source),cfg.source_packet.current_sources.map(x=>x.source)),rest.subjects.map(x=>({module:x.module,source:x.source})));
  let prints=0;
  for(const s of rest.subjects){const body=B.operative.find(x=>x.path===prefix+"/"+s.stored_source).text,names=[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>{const n=x[1].trim(),prefix=body.slice(0,x.index),scope=[...prefix.matchAll(/^namespace (.+)$/gm)].map(y=>y[1].trim()).join(".");return n.startsWith("W20ScalarT240.")?n:scope+"."+n;}),decl=cfg.source_packet.current_sources.find(x=>x.module===s.module);prints+=names.length;add("exact_print_names/"+s.module,eq(names,decl.axiom_commands),names);}
  add("six_prints",prints===6,prints);
  add("original_counts",rest.foundation_bundle.selected.length===50&&rest.original_objects.length===7&&Object.keys(rest.imports).length===59,{foundation:rest.foundation_bundle.selected.length,other:rest.original_objects.length,imports:Object.keys(rest.imports).length});
  add("selected_native33_two",eq(rest.selected_recent_modules,["P196.W20ScalarT240.ActualPackedCarryGates","P196.W20ScalarT240.PersistentThirdColumnSupport"]),rest.selected_recent_modules);
  add("selected_forward_one",eq(rest.selected_forward_official_modules,["P196.W20ScalarT240.ActualPrefixForward"]),rest.selected_forward_official_modules);
  add("raw_gates_unchanged",eq(cfg.qualification,prev.qualification)&&cfg.qualification.native33_raw_verification==="REQUIRED_BEFORE_INSTALL_FOR_SELECTED_TWO_ORIGINALS"&&cfg.qualification.forward_official_raw_verification==="REQUIRED_BEFORE_INSTALL_FOR_SELECTED_ONE_ORIGINAL"&&rest.qualification.raw_verification_completed===false,cfg.qualification);
  add("old_qualifications_unchanged",cfg.qualification.GuardedForward==="QUALIFIED_LOCAL_PASS"&&cfg.qualification.PrefixTreeMembership==="QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING"&&cfg.qualification.native195_raw_adoption===false&&cfg.qualification.canonical_acceptance===false&&cfg.qualification.ledger_adoption===false,{GuardedForward:cfg.qualification.GuardedForward,PrefixTreeMembership:cfg.qualification.PrefixTreeMembership});
  const cp=parse("controller_peer"),fp=parse("fixture_peer");
  add("closed_controller275_binding",pinEq(cp.current,cfg.controller)&&cp.checks.length===275&&cp.failed.length===0&&pinEq(cp.restoration,cfg.restoration),{review:B.files.controller_peer.pin,current:cp.current});
  add("closed_fixture807_binding",pinEq(fp.fixture,cfg.tests)&&pinEq(fp.controller,cfg.controller)&&pinEq(fp.restoration,cfg.restoration)&&fp.counts.total===807&&fp.counts.failed===0&&fp.fixture_invocations===0&&fp.native_invocations===0,{review:B.files.fixture_peer.pin});
  add("closed_source5001_binding",pinEq(cfg.source_packet.closed_source_review,B.files.source_peer.pin)&&text("source_peer").includes("pass5001")&&text("source_peer").includes("264253b7588b9f458950a9e7e0db65d7d444795d"),B.files.source_peer.pin);
  const api=parse("controller_api"),act=api.after_blocks.find(x=>x.name==="validate_activation");
  add("activation_complete_block",act?.pin.git_blob==="89afeda709baedf2fcf421a2a40e83e73ed7ce18"&&pinEq(H.pin(act.complete_text),act.pin)&&text("controller").includes(act.complete_text),act?.pin);
  for(const r of api.after_blocks)add("current_controller_API_bound/"+r.name,pinEq(H.pin(r.complete_text),r.pin)&&text("controller").includes(r.complete_text),r.pin);
  add("activation_chain_semantics",act.complete_text.includes('parent_rows[1] == cfg["source_stage_commit"]')&&act.complete_text.includes('len(rows) == 2')&&act.complete_text.includes('len(parent_rows) == 2')&&act.complete_text.includes('["M\\t" + config_path, "M\\t" + WORKFLOW]'),{block:act.pin,chain:["future_activation",cc.sha,sc.sha]});
  add("checkout_three_ancestors",text("workflow").includes("fetch-depth: 3")&&text("workflow").includes("ref: \u0024{{ github.sha }}"),{depth:3});
  add("workflow_fixture_before_controller",text("workflow").indexOf("Verify frozen files and run 37 synthetic controller cases")<text("workflow").indexOf("Restore57 exact original imports")&&text("workflow").includes('if cfg["ready"] is not True')&&text("workflow").includes('cfg["required_synthetic_tests"] != 37'),{required:37});
  add("workflow_frozen_gate",text("workflow").includes(cfg.controller.sha256)===false&&text("workflow").includes(B.files.inputs.pin.sha256)&&text("workflow").includes('verify((gate / filename).read_bytes(), cfg[field])')&&text("workflow").includes('for filename, pin in cfg["staged_metadata_bindings"].items()'),{config_digest:B.files.inputs.pin.sha256});
  add("workflow_limits_preserved",eq(cfg.limits,prev.limits)&&text("workflow").includes("timeout-minutes: 200")&&text("workflow").includes("185m python3")&&text("workflow").includes("120s python3")&&text("workflow").includes("2147483648"),cfg.limits);
  return {schema:"p196-head13-independent-immutable-candidate-comparison-v1",subject:{candidate:cc.sha,tree:cc.tree.sha,source_stage:sc.sha,source_stage_tree:sc.tree.sha,expected_ready_root:tr.ready_projection.root_tree},counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,failed:checks.filter(x=>!x.pass),owned_delta:delta,reuse:{source:B.files.source_peer.pin,controller:B.files.controller_peer.pin,fixture:B.files.fixture_peer.pin},qualification:{kind:"READ_ONLY_IMMUTABLE_CANDIDATE_AND_DATA_ONLY_TREE_PROJECTION",activation_entered:false,fixtures_executed:0,controller_executed:0,native_executed:0,raw_originals_decoded:0,original_endpoints_accessed:0,ready_tree_materialized_claim:false}};
}
