function reviewForwardCandidate(I,H,treeHash){
 const checks=[],ck=(label,v)=>{checks.push({label,pass:!!v});if(!v)throw Object.assign(Error(label),{checks});},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const h=I.handoff.value,b=I.boundary.value,cm=I.candidate,st=I.stage;
 ck("fresh exact candidate and sole parent",cm.sha===h.candidate.commit&&cm.tree.sha===h.candidate.tree&&cm.parents.length===1&&cm.parents[0].sha===h.source_stage.commit);
 ck("fresh exact inert stage",st.sha===h.source_stage.commit&&st.tree.sha===h.source_stage.tree&&st.parents.length===1&&st.parents[0].sha===h.source_stage.sole_parent);
 for(const [key,z]of Object.entries(I.files))ck("whole identity "+key,same(H.pin(z.text),z.pin));
 ck("exact boundary pin",same(I.boundary.pin,h.boundary));
 const nodes=new Map();
 for(const t of b.expected_and_actual_trees){ck("complete candidate tree "+t.sha,t.actual.sha===t.sha&&t.actual.truncated===false);ck("exact tree bytes "+t.sha,treeHash(H,t.actual.tree)===t.sha);nodes.set(t.sha,t.actual.tree);}
 ck("35 candidate trees",nodes.size===35);
 for(const a of b.ancestor_boundaries){
  ck("parent tree exact "+a.path,a.before.truncated===false&&treeHash(H,a.before.tree)===a.before.sha);
  ck("new tree exact "+a.path,a.after.truncated===false&&treeHash(H,a.after.tree)===a.after.sha);
  const norm=t=>t.filter(x=>!a.allowed_changed_children.includes(x.path)).map(x=>[x.path,x.mode,x.type,x.sha]).sort();
  ck("unchanged ancestor siblings "+a.path,same(norm(a.before.tree),norm(a.after.tree)));
 }
 function atPath(root,path){let sha=root,e;for(const part of path.split("/")){e=nodes.get(sha)?.find(x=>x.path===part);if(!e)throw Error("tree path "+path);sha=e.sha;}return e;}
 const owned=atPath(h.candidate.tree,h.owned_prefix);ck("owned tree entry",owned.type==="tree");
 const actualFiles=[];
 function walk(sha,p){for(const e of nodes.get(sha)){if(e.type==="tree")walk(e.sha,p+e.path+"/");else actualFiles.push({path:p+e.path,sha:e.sha,mode:e.mode,type:e.type});}}
 walk(owned.sha,h.owned_prefix+"/");actualFiles.push({path:h.workflow,...atPath(h.candidate.tree,h.workflow)});
 ck("exact209 paths",actualFiles.length===209&&b.files.length===209);
 const fmap=new Map(actualFiles.map(x=>[x.path,x]));
 for(const f of b.files)ck("exact leaf "+f.path,fmap.get(f.path)?.sha===f.pin.git_blob&&fmap.get(f.path)?.mode==="100644"&&fmap.get(f.path)?.type==="blob");
 ck("bounded additive delta",h.counts.added_paths===105&&h.counts.modified_paths===1&&h.counts.removed_paths===0&&b.delta.length===106);
 ck("all18 complete text readbacks retained",b.complete_committed_readbacks.length===18&&b.complete_committed_readbacks.every(x=>x.status==="COMMITTED_FULL_READBACK_EXACT"&&x.commit===h.candidate.commit));
 for(const x of I.operative.value.paths)ck("operative byte binding "+x.path,fmap.get(x.path)?.sha===x.pin.git_blob&&b.complete_committed_readbacks.some(r=>r.path===x.path&&same(r.pin,x.pin)));
 ck("all9 operative repository inputs",I.operative.value.paths.length===9);
 const inv=I.files.input_inverse.value,old=I.files.stage_inputs.value,final=I.files.inert_inputs.value,forward=JSON.parse(JSON.stringify(old)),back=JSON.parse(JSON.stringify(final));
 ck("exact six-field inverse cardinality",inv.operations.length===6);
 const allowed=["source_stage_commit","source_stage_tree","author_comparison","fixture_author","fixture_inverse","author_validation"];
 for(const op of inv.operations){ck("allowed final field "+op.path.join("."),op.path.length===1&&allowed.includes(op.path[0]));ck("exact before final field "+op.path[0],same(forward[op.path[0]],op.before));ck("exact after final field "+op.path[0],same(back[op.path[0]],op.after));forward[op.path[0]]=op.after;back[op.path[0]]=op.before;}
 ck("complete six-field forward bytes",JSON.stringify(forward,null,2)+"\n"===I.files.inert_inputs.text);
 ck("complete six-field inverse bytes",JSON.stringify(back,null,2)+"\n"===I.files.stage_inputs.text);
 const ready=I.files.ready_inputs.value,flip=JSON.parse(JSON.stringify(final));flip.ready=true;
 ck("sole ready field byte change",final.ready===false&&ready.ready===true&&JSON.stringify(flip,null,2)+"\n"===I.files.ready_inputs.text);
 ck("workflow sole digest change",I.files.inert_workflow.text.split(h.inert_inputs.sha256).length===2&&I.files.inert_workflow.text.replace(h.inert_inputs.sha256,h.ready_inputs.sha256)===I.files.ready_workflow.text);
 ck("unchanged exact1/23/24/3 scope",same(ready.scope,h.scope)&&ready.scope.subjects===1&&ready.scope.original_dependencies===23&&ready.scope.total_modules===24&&ready.scope.new_source_axiom_commands===3);
 ck("only unchanged Forward source",same(ready.source_packet.selected_modules,["P196.W20ScalarT240.ActualPrefixForward"])&&ready.source_packet.current_source.git_blob==="833866648ac7576893da7d2960736e2f97e4bd41");
 ck("fixed35 and attempt1 guard",ready.required_synthetic_tests===35&&I.files.ready_workflow.text.includes('os.environ["GITHUB_RUN_ATTEMPT"] != "1"'));
 ck("source/header control pins unchanged",same(ready.controller,h.controller)&&same(ready.tests,h.fixture)&&same(ready.restoration,h.restoration));
 ck("closed source/controller/fixture bindings",ready.author_validation.independent_fixture_static_checks===634&&ready.author_validation.independent_controller_restoration_static_checks===554&&ready.author_validation.original_source_static_checks===138);
 ck("read-only token and exact branch",I.files.ready_workflow.text.includes("permissions:\n  contents: read")&&I.files.ready_workflow.text.includes("      - "+h.branch+"\n")&&I.files.ready_workflow.text.includes("persist-credentials: false"));
 ck("AST and fixtures precede native",I.files.ready_workflow.text.indexOf("ast.parse")<I.files.ready_workflow.text.indexOf("Restore23 exact accepted imports"));
 ck("no prior proof recompiles or adoption",ready.scope.old_source_compiles===0&&ready.scope.old_proof_replays===0&&ready.scope.diagnostic_object_adoption===0&&ready.scope.ledger_adoption===false&&ready.scope.canonical_acceptance===false);
 function patch(sha,parts,pin){const es=nodes.get(sha).map(x=>({...x})),e=es.find(x=>x.path===parts[0]);if(parts.length===1){ck("ready path old leaf "+parts[0],e.type==="blob");e.sha=pin;}else e.sha=patch(e.sha,parts.slice(1),pin);const next=treeHash(H,es);nodes.set(next,es);return next;}
 let projected=h.candidate.tree;
 for(const op of I.projection.value.paths){ck("ready old path pin "+op.path,atPath(h.candidate.tree,op.path).sha===op.before.git_blob);projected=patch(projected,op.path.split("/"),op.after.git_blob);}
 ck("two and only two ready paths",I.projection.value.paths.length===2);
 ck("exact projected ready tree",projected===h.expected_ready_tree&&projected===b.ready_projection.expected_tree);
 return {schema:"p196-forward-official-root-candidate-review-v1",status:"PASS_EXACT_CANDIDATE_AND_TWO_PATH_READY_PROJECTION",candidate:h.candidate,expected_ready_tree:projected,checks,checked:checks.length,failed:0,original_endpoint_requests:0,fixture_invocations:0,native_invocations:0,canonical_acceptance:false,ledger_adoption:false,qualification:"One unchanged official Forward producer check; old Forward diagnostic object excluded from imports; future object comparison does not automatically upgrade downstream records."};
}
