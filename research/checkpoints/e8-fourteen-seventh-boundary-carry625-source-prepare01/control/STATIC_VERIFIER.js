(function VerifyFourteenPreparation(I,T,H,G){
 const checks=[],ck=(id,v,detail)=>checks.push({id,pass:!!v,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const pin=t=>G.textPin(t),txt=k=>T[I.inputs[k].git_blob],obj=k=>JSON.parse(txt(k));
 const count=(s,t)=>t.length?s.split(t).length-1:0;
 for(const [k,p] of Object.entries(I.inputs))ck("input."+k,typeof T[p.git_blob]==="string"&&eq(pin(T[p.git_blob]),p));
 const B={driver:txt("baseline_driver"),workflow:txt("baseline_workflow"),outer:obj("baseline_outer"),proof_plan:obj("baseline_proof_plan"),static:obj("baseline_static"),descriptor:obj("baseline_descriptor"),required105:obj("baseline_required105"),input_bindings:obj("baseline_input_bindings")};
 const E=eval(txt("extractor")),P=eval(txt("derive_helpers")),bdefs=E(B.driver,G);B.validation=bdefs.find(x=>x.name==="validate_primitive_plan").text;
 const N={validation:txt("validation"),descriptor:obj("descriptor"),required105:obj("required105"),input_bindings:obj("input_bindings")},C=obj("config");
 const out=eval(txt("generator"))(B,C,N,H,G,P),A=obj("api"),X=obj("inverse"),Q=obj("checkout"),F=obj("physical");
 for(const k of ["driver","workflow","outer","proof_plan","static","descriptor","required105","input_bindings"]){
  const t=typeof out[k]==="string"?out[k]:JSON.stringify(out[k],null,2)+"\n";
  ck("generator."+k,t===txt(k)&&eq(pin(t),I.inputs[k])&&eq(out.pins[k],A.current[k]));
 }
 ck("fixed_parent",eq(A.fixed_parent,I.fixed_parent)&&eq({commit:C.fixed_parent.commit,tree:C.fixed_parent.tree},I.fixed_parent)&&eq(Q.fixed_parent,I.fixed_parent));
 ck("baseline.successful",A.baseline.candidate==="cd5ca757368273cf2b8fe2ce8f07ef975b6a4306"&&A.baseline.run===52291667445&&A.baseline.job===161716466617&&A.baseline.conclusion==="success");
 ck("baseline.authorities",eq(A.baseline.terminal,I.inputs.baseline_terminal)&&eq(A.baseline.actual_source_admission,I.inputs.baseline_admission)&&eq(A.baseline.genuine_handoff,I.inputs.baseline_peer));
 for(const k of ["driver","workflow"]){
  ck("inverse."+k+".forward",P.apply(B[k],X[k].groups)===txt(k));
  ck("inverse."+k+".reverse",P.apply(txt(k),X[k].groups,true)===B[k]);
  ck("inverse."+k+".regions",eq(X[k].groups,out[k+"_groups"]));
  for(const [i,g] of X[k].groups.entries())ck("inverse."+k+"."+i+".selected_occurrences",g.before_offsets.length===g.after_offsets.length&&g.before_offsets.length===g.count&&g.count>0);
 }
 function applyJson(base,groups,reverse){
  const o=JSON.parse(JSON.stringify(base));
  for(const g of (reverse?[...groups].reverse():groups)){
   const p=g.path;let parent=o;for(const key of p.slice(0,-1))parent=parent[key];
   const key=p.at(-1),a=reverse?"after":"before",b=reverse?"before":"after";
   if(Object.prototype.hasOwnProperty.call(parent,key)!==g[a+"_present"]||(g[a+"_present"]&&!eq(parent[key],g[a])))throw Error("JSON inverse "+p.join("/"));
   if(g[b+"_present"])parent[key]=g[b];else delete parent[key];
  }return o;
 }
 for(const [k,v] of Object.entries(X.json)){
  ck("json."+k+".forward",eq(applyJson(B[k],v.groups,false),obj(k)));
  ck("json."+k+".reverse",eq(applyJson(obj(k),v.groups,true),B[k]));
 }
 const defs=E(txt("driver"),G),changed=[];
 ck("functions.complete42",defs.length===42&&bdefs.length===42&&A.functions.length===42);
 for(const [i,r] of A.functions.entries()){
  ck("function."+r.name+".baseline",eq(r.before,bdefs[i]));
  ck("function."+r.name+".current",eq(r.after,defs[i]));
  ck("function."+r.name+".header",r.before.header===r.after.header&&r.signature_unchanged===true);
  ck("function."+r.name+".full_body_status",r.whole_unchanged===(r.before.text===r.after.text));
  for(const [side,t] of [["before",B.driver],["after",txt("driver")]]){
   const d=r[side];ck("function."+r.name+"."+side+".offsets",t.slice(d.start_utf16,d.end_utf16)===d.text&&t.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&eq(pin(d.text),d.pin)&&eq(pin(d.header),d.header_pin));
  }
  if(!r.whole_unchanged)changed.push(r.name);
 }
 ck("functions.exact_changed6",eq(changed,["common","validate_static","validate_primitive_plan","prepare","checked_staging","freeze"])&&A.unchanged_complete_body_count===36);
 ck("nested.complete7",A.nested_functions.length===7);
 for(const r of A.nested_functions){
  ck("nested."+r.name+".whole",r.whole_unchanged&&r.signature_unchanged&&r.before.text===r.after.text&&r.before.header===r.after.header);
  for(const [side,t]of[["before",B.driver],["after",txt("driver")]]){const d=r[side];ck("nested."+r.name+"."+side+".offset",t.slice(d.start_utf16,d.end_utf16)===d.text&&t.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&eq(pin(d.text),d.pin)&&eq(pin(d.header),d.header_pin));}
 }
 const parts=T[A.parts_helper.source.git_blob];ck("parts.full_unchanged",eq(A.parts_helper,obj("baseline_api").parts_helper)&&eq(pin(parts),A.parts_helper.source));
 for(const d of A.parts_helper.declarations)ck("parts."+d.name+".complete",parts.slice(d.start_utf16,d.end_utf16)===d.text&&parts.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&eq(pin(d.text),d.pin));
 const O=obj("outer"),newPlan=obj("proof_plan"),stat=obj("static"),D=obj("descriptor"),required=obj("required105"),bindings=obj("input_bindings");
 ck("limits.exact",eq(O.limits,B.outer.limits)&&eq(O.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260}));
 ck("input.exact625",eq(O.accepted_input,B.outer.accepted_input)&&eq(bindings.input,C.unchanged.input)&&bindings.no_input_union===true);
 ck("helpers.exact",eq(Object.keys(O.helpers),Object.keys(B.outer.helpers))&&Object.entries(O.helpers).every(([k,x])=>x.sha256===B.outer.helpers[k].sha256&&x.bytes===B.outer.helpers[k].bytes));
 ck("staging.counts",stat.bundle_files.length===18&&O.staging.evidence_copies.length===16&&O.staging.actual_metadata.length===3&&O.staging.source_control_bindings.length===9&&O.staging.fresh_write_count===30);
 ck("staging.original465",eq(newPlan.evidence.slice(0,465),B.proof_plan.evidence.slice(0,465)));
 ck("staging.original21",eq(newPlan.support_files.slice(0,21),B.proof_plan.support_files.slice(0,21)));
 const small=x=>({path:x.path,sha256:x.sha256,bytes:x.bytes});
 ck("staging.extra_order",eq(newPlan.evidence.slice(465),[...O.staging.evidence_copies,...O.staging.actual_metadata].map(small)));
 ck("staging.support_order",eq(newPlan.support_files.slice(21),O.staging.source_control_bindings.map(small)));
 ck("staging.bundle_sum",stat.bundle_bytes===stat.bundle_files.reduce((n,r)=>n+r.bytes,0)&&stat.bundle_bytes===1656264);
 for(const x of stat.bundle_files){const r=Q.paths.find(r=>r.path===C.names.cp+"/"+x.path);ck("bundle."+x.path,!!r&&r.sha256===x.sha256&&r.bytes===x.bytes&&!r.opaque);}
 for(const x of O.staging.source_control_bindings){const old=B.outer.staging.source_control_bindings.find(r=>r.path===x.path);ck("control."+x.path,!!old&&old.sha256===x.sha256&&old.bytes===x.bytes);}
 for(const [k,p] of [["controller",bindings.current_controller],["transport",bindings.current_transport]])ck("input."+k+".unchanged",eq(p,B.input_bindings["current_"+k]));
 ck("mandatory.c458_c6b",Q.paths.some(r=>r.git_blob==="c45838dcea434ff52728e78acfd5a5039999550d")&&Q.paths.some(r=>r.git_blob==="c6b42d5dfd25c7e5918db7cbe5920ff422b264eb"));
 ck("driver.plan_digest",O.runner.sha256===I.inputs.driver.sha256&&O.runner.bytes===I.inputs.driver.bytes);
 ck("workflow.outer_digest",txt("workflow").includes(I.inputs.outer.sha256));

 const source=txt("source"),SA=obj("source_api"),SP=obj("source_packet"),SD=obj("source_dependencies"),peer=obj("source_peer"),peerChecks=obj("source_checks"),cust=obj("source_author_custody");
 ck("source.pins",eq(SP.source,SA.source)&&eq(SP.source,I.inputs.source)&&eq(peer.subject.source,I.inputs.source)&&eq(cust.source,I.inputs.source));
 ck("source.counts",eq(SP.counts,{modules:1,endpoints:2,old_complete_declarations_unchanged:20,new_declarations:4,complete_declarations:24,accepted_records:105,pending_records:0,supplier_declarations:83,complete_supplier_files:16,private_aliases:21}));
 ck("source.explicit_scope",SA.explicit_f1_requirement!==undefined&&A.explicit_scope.phase9_sixth_low===0&&A.explicit_scope.phase10_sixth_low===1&&!A.explicit_scope.upper_tail_pending_provider_imported);
 ck("source.no_pending",!SA.compiled&&SA.new_accepted_theorems===0&&SA.pending_mathematical_providers.length===0&&SD.pending_source_dependencies.length===0);
 ck("source.target1_ep2",eq(newPlan.target_order,[C.names.module])&&newPlan.target_counts.modules===1&&newPlan.target_counts.printed_endpoints===2&&D.targets.length===1);
 const target=D.targets[0];ck("source.import_options",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),target.imports)&&eq([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),target.options));
 ck("source.no_untrusted_proof",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source));
 for(const d of SA.own_declarations)ck("source.own."+d.name,count(source,d.full)===1&&count(source,d.header)===1&&eq(pin(d.full),d.body_computed_pin)&&source.slice(d.start_utf16,d.end_utf16)===d.full&&source.slice(d.header_start_utf16,d.header_end_utf16)===d.header);
 ck("source.public_headers",eq(peer.public_endpoints,SA.public_endpoints)&&eq(target.intended_types.map(x=>x.statement),SA.public_endpoints.map(x=>x.header))&&target.intended_types.every(x=>count(source,x.source_header)===1));
 ck("peer.exact",peer.schema==="p196.e8.fourteen-seventh-boundary-source02.genuine-review.v1"&&peer.status==="PASS_GENUINE_SOURCE02_REVIEW_UNCOMPILED"&&peer.reviewer==="periodic_gluing"&&!peer.source_correction_required&&peer.remaining_subject_blockers.length===0);
 ck("peer.counts",peer.independent_checks.passed===3839&&peer.independent_checks.failed===0&&peer.finding_count===27&&eq(peer.independent_checks.combined,I.inputs.source_checks)&&peerChecks.checks.length===3839&&peerChecks.checks.every(x=>x.pass===true));
 ck("peer.input_scope",eq(peer.accepted_input,SP.accepted_input)&&eq(SD.accepted_input,SP.accepted_input)&&peer.scope.explicit_phase9_inlet_zero===true&&peer.scope.explicit_phase10_inlet_one===true);
 ck("peer.subject",eq(peerChecks.candidate,peer.subject.candidate)&&eq(cust.candidate,peer.subject.candidate)&&eq(peer.subject.packet,I.inputs.source_packet)&&eq(peer.subject.api,I.inputs.source_api)&&eq(peer.subject.dependencies,I.inputs.source_dependencies));
 const whole=obj("source_whole"),det=obj("source_detached");
 for(const [k,cnt,nodes,adds,x]of[["source",533,13,63,whole],["detached",451,5,13,det]])ck("source."+k+".canonical",x.status==="PASS_COMPLETE_ADDITIVE_CANONICAL_TREE"&&x.counts.passed===cnt&&x.counts.failed===0&&x.counts.pending_nodes===0&&x.counts.canonical_nodes===nodes&&x.counts.additions===adds&&x.counts.overwrites===0&&x.counts.deletions===0&&x.checks.length===cnt&&x.checks.every(c=>c.pass));
 ck("descriptor.review_binding",eq(D.current_source_review,I.inputs.source_peer)&&eq(D.current_source_checks,I.inputs.source_checks)&&eq(D.current_source_whole_checks,I.inputs.source_whole)&&eq(D.current_source_detached_checks,I.inputs.source_detached)&&eq(D.source_peer_final_custody_locator,I.inputs.source_peer_custody));
 ck("author.custody",cust.status==="CLOSED_AUTHOR_SOURCE_UNIT_UNCOMPILED"&&cust.pending_canonical_readbacks.length===0&&eq(peer.author_custody.custody,I.inputs.source_author_custody)&&eq(peer.author_custody.manifest,cust.manifest));
 const map=obj("map"),root=obj("root625"),r624=obj("root624"),sixth=obj("sixth_proof"),carry=obj("carry_proof"),tail=obj("tail_proof");
 ck("actual.map625",Object.keys(map).length===625&&!map[C.names.module]&&eq(I.inputs.map,root.actual_input.map)&&eq(root.added.exact_record,map[root.added.module]));
 ck("actual625.parent",root.parent.all624_complete_records_unchanged===true&&eq(root.parent.admission,I.inputs.root624)&&eq(root.parent.map,r624.actual_input.map));
 ck("actual625.acceptance",eq(root.added.prior_lean_admission,I.inputs.sixth_proof)&&root.added.proof_reused_without_recompilation===true&&root.added.new_mathematical_credit===0&&eq(root.added.source,sixth.source)&&eq(root.added.object,sixth.object));
 ck("required105.exact_envelope",required.count===105&&Object.keys(required.records).length===105&&required.original_record_count===102&&required.accepted_tail_count===1&&required.accepted_carry_count===1&&required.accepted_sixth_count===1&&required.canonical_map_created===false&&required.input_union===false);
 ck("required105.source_equality",eq(required.records,SD.records)&&eq(required.input,bindings.input)&&eq(required.current_source_dependencies,I.inputs.source_dependencies));
 for(const [name,record]of Object.entries(required.records))ck("required105."+name,eq(record,map[name])&&eq(record,B.required105.records[name]));
 const seen=new Set(),visiting=new Set();function visit(m){if(seen.has(m))return;if(visiting.has(m))throw Error("cyclic accepted import");if(!map[m])throw Error("missing accepted import "+m);visiting.add(m);for(const c of map[m].imports)if(c.startsWith("P196."))visit(c);visiting.delete(m);seen.add(m);}
 target.imports.forEach(visit);ck("required105.DAG",seen.size===105&&eq([...seen].sort(),Object.keys(required.records).sort())&&eq([...seen].sort(),target.required_project_dependency_names)&&newPlan.scope.same_cohort_imports.length===0);
 for(const [module,proof,sk,ok]of[[root.added.module,sixth,"source","object"],[carry.accepted_module,carry,"accepted_source","accepted_object"],["P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",tail,"source","object"]])ck("accepted.proof."+module,map[module].source_sha256===proof[sk].sha256&&map[module].object_sha256===proof[ok].sha256);
 const supplierText={};for(const d of SA.complete_supplier_files){const t=T[d.pin.git_blob];supplierText[d.module]=t;ck("supplier.file."+d.role,eq(pin(t),d.pin)&&map[d.module].source_sha256===d.pin.sha256);}
 ck("supplier.count16",Object.keys(supplierText).length===16&&SA.supplier_declarations.length===83);
 for(const [i,d]of SA.supplier_declarations.entries()){const t=supplierText[d.module];ck("supplier.declaration."+i+"."+d.name,count(t,d.text)===1&&count(t,d.header)===1&&eq(pin(d.text),d.complete_body_computed_pin)&&eq(pin(d.header),d.complete_header_computed_pin)&&t.slice(d.start_utf16,d.end_utf16)===d.text&&t.slice(d.header_start_utf16,d.header_end_utf16)===d.header);}
 const a=SA.own_private_alias,sp=SA.supplier_declarations.filter(d=>d.module===a.supplier_module&&d.private&&d.name===a.private_name.split(".").at(-1)&&eq(d.complete_body_computed_pin,a.supplier_body_computed_pin));
 ck("alias.own_phase17",sp.length===1&&eq(sp[0].source,a.supplier_source)&&sp[0].header===a.supplier_header&&count(source,a.complete_alias)===1&&eq(a.accepted_root,I.inputs.carry_proof)&&eq(a.accepted_target_receipt,SD.phase17_supplier.target_receipt));
 for(const [i,a]of SA.inherited_private_aliases.entries()){
  const d=SA.supplier_declarations.filter(d=>d.module===a.supplier_module&&d.private&&d.name===a.supplier_declaration&&eq(d.complete_body_computed_pin,a.supplier_body_computed_pin));
  const m=SA.supplier_declarations.filter(d=>d.module===a.defining_module&&d.kind==="macro"&&d.name===a.alias&&eq(d.complete_body_computed_pin,a.complete_alias_computed_pin));
  ck("alias.inherited."+i,d.length===1&&m.length===1&&eq(d[0].source,a.supplier_source)&&eq([...m[0].text.matchAll(/\x60([A-Za-z0-9_.]+)/g)].map(x=>x[1]),[a.supplier_module,a.private_name]));
 }

 ck("checkout.workflow",eq(Q.workflow,I.inputs.workflow)&&eq(Q.driver,I.inputs.driver)&&eq(Q.outer,I.inputs.outer)&&eq(Q.paths,F.rows)&&eq(Q.selectors,F.selectors));
 const start=txt("workflow").indexOf("sparse-checkout: |"),end=txt("workflow").indexOf("\n      - name:",start);
 const sels=txt("workflow").slice(start,end<0?txt("workflow").length:end).split("\n").slice(1).filter(l=>/^ {12}\S/.test(l)).map(l=>l.trim().replace(/^\//,""));
 ck("checkout.selectors",eq(sels,Q.selectors)&&Q.paths.length===137&&new Set(Q.paths.map(r=>r.path)).size===137&&eq([...Q.selectors].sort(),Q.paths.map(r=>r.path).sort()));
 ck("checkout.parent_commit",F.parent_commit.sha===I.fixed_parent.commit&&F.parent_commit.tree.sha===I.fixed_parent.tree);
 for(const [sha,node]of Object.entries(F.parent_trees))ck("checkout.parent_node."+sha,node.sha===sha&&node.truncated===false&&G.treeHash(node.tree)===sha);
 function resolve(path){let sha=I.fixed_parent.tree;const seg=path.split("/");for(let i=0;i<seg.length;i++){const node=F.parent_trees[sha];if(!node)throw Error("missing physical parent "+sha);const e=node.tree.find(e=>e.path===seg[i]);if(!e)return{missing:true,path:seg.slice(0,i).join("/"),sha,missing_child:seg[i]};if(i===seg.length-1)return{entry:e,parent_tree:sha};if(e.type!=="tree")throw Error("non-directory parent");sha=e.sha;}}
 for(const r of Q.paths){const v=resolve(r.path);ck("checkout."+r.path+".parent",r.source==="fixed_ROOT168"?!v.missing&&v.entry.sha===r.git_blob&&v.entry.mode==="100644"&&v.entry.type==="blob"&&v.entry.size===r.bytes:!!v.missing&&eq(v,r.absence_parent?{missing:true,...r.absence_parent}:null));if(!r.opaque)ck("checkout."+r.path+".ordinary",eq(pin(T[r.git_blob]),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}));else ck("checkout."+r.path+".opaque_identity_only",r.source==="fixed_ROOT168"&&typeof r.sha256==="string"&&r.sha256.length===64&&T[r.git_blob]===undefined);}
 ck("checkout.counts",Q.paths.filter(r=>r.source==="fixed_ROOT168").length===108&&Q.paths.filter(r=>r.source==="candidate_addition").length===29&&Q.paths.filter(r=>r.opaque).length===91);
 ck("future.null",Object.values(A.future_actuals).every(x=>x===null)&&D.actual_source_freeze===null&&D.native_result===null);
 ck("author.zero_actions",Object.values(A.actions).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.e8.fourteen-seventh-boundary-first-source-preparation.static-checks.v1",status:failed.length?"FAIL":"PASS_EXACT_DERIVATION_SOURCE_INPUT_AND_PHYSICAL_BINDINGS",counts:{passed:checks.length-failed.length,failed:failed.length,total:checks.length},checks,failed,source:I.inputs.source,controls:A.current,qualification:"Pure static verification only. Accepted proofs are reused by exact source/object and complete-record identity; no compiler, checker, runtime, original, opaque-body, LOCAL source-object or ref action is performed."};
})
