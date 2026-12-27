function verifyIndependentTenMirrorFifteen(I,H) {
  const checks=[];
  const check=(name,ok)=>checks.push({name,ok:!!ok});
  const same=(a,b)=>H.canon(a)===H.canon(b);
  const J=s=>JSON.parse(s);
  const F=I.current,O=I.historical,S=I.scalar,b=J(F["SOURCE_BOUNDARY.json"]);
  const source=F[b.source_file],audit=F[b.audit_file];
  const parent=F["reference/Mirror23.lean.txt"],parentAudit=F["reference/Mirror23FullTypeAudit.lean.txt"];
  const fullType=(s,name)=>{const token="theorem "+name,a=s.indexOf(token);if(a<0)throw Error("Missing theorem "+name);const z=s.indexOf(" := by",a);if(z<0)throw Error("Missing theorem body");return s.slice(a+token.length,z);};
  const literalType=s=>{const a=s.indexOf("\nexample");if(a<0)throw Error("Missing literal example");const z=s.indexOf(" := by",a);if(z<0)throw Error("Missing literal body");return s.slice(a+"\nexample".length,z);};
  const declaration=(text,name)=>{
    const all=[...text.matchAll(/^(?:private )?(?:theorem|def|lemma) ([A-Za-z0-9_]+)/gm)];
    const i=all.findIndex(x=>x[1]===name);if(i<0)throw Error("Missing declaration "+name);
    const a=all[i].index,ends=[i+1<all.length?all[i+1].index:text.length,text.indexOf("\n#print axioms",a),text.indexOf("\nend ",a)].filter(x=>x>a);
    return text.slice(a,Math.min(...ends)).trimEnd()+"\n";
  };
  const identity=(label,text,p)=>{const x=H.fingerprint(text);for(const k of ["bytes","sha256","git_blob_sha1"])check(label+"."+k,x[k]===p[k]);};
  for(const [path,p]of Object.entries(I.bindings))identity("input."+path,I.input_texts[path],p);
  identity("current.source",source,b.source);identity("current.audit",audit,b.audit);
  check("source.unchanged_from_dd997",source===O[b.source_file]);
  const currentType=fullType(source,b.endpoint),oldParentType=fullType(parent,b.endpoint.replace(/_fifteen_exclusion$/,"")),newAuditType=literalType(audit),parentLiteral=literalType(parentAudit);
  check("source.complete_type",currentType===b.complete_source_type);
  check("audit.expanded_complete_type",newAuditType===b.complete_literal_audit_type);
  const marker="columnSum d L 9 = 17 →";
  const parentCut=oldParentType.indexOf(marker)+marker.length,currentCut=currentType.indexOf(marker)+marker.length,literalCut=parentLiteral.indexOf(marker)+marker.length;
  const priorConclusion=oldParentType.slice(parentCut).trim(),literalConclusion=parentLiteral.slice(literalCut).trim();
  check("source.original_telescope_and_five",oldParentType.slice(0,parentCut)===currentType.slice(0,currentCut));
  check("source.full_parent_conclusion",currentType.split(priorConclusion).length===2);
  check("audit.single_parent_replacement",O[b.audit_file].split(priorConclusion).length===2);
  check("audit.exact_expanded_replacement",audit===O[b.audit_file].replace(priorConclusion,literalConclusion));
  check("audit.source_forms_distinct",newAuditType!==currentType);
  check("audit.parent_literal_retained",newAuditType.includes(literalConclusion));
  check("audit.new_conclusion_unchanged",newAuditType===currentType.replace(priorConclusion,literalConclusion));
  check("audit.full_endpoint_application",audit.includes("exact "+b.module+"."+b.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  const pp=J(I.parent_types);
  check("parent.source_type",pp.complete_source_type===oldParentType&&pp.full_type===oldParentType);
  check("parent.literal_type",pp.complete_literal_audit_type===parentLiteral&&pp.full_literal_type===parentLiteral);
  check("parent.same_telescope",pp.public_telescope===b.public_telescope);
  check("scope.original17_14_5",b.original_binders===17&&b.original_premises===14&&b.leading_conclusion_implications===5);
  check("scope.no_extra_premise",b.additional_public_premises===0&&same(b.new_public_premises,[]));
  check("scope.one_endpoint",(source.match(/^theorem /gm)||[]).length===1);
  check("scope.twelve_private_helpers",(source.match(/^private theorem /gm)||[]).length===12);
  check("scope.exact_direct_import",same(source.match(/^import .+$/gm),["import "+b.module.replace(/FifteenExclusion$/,"")]));
  check("scope.original_implication_introduction",source.includes("intro hUfour hUfive hUseven hUeight hUnine"));
  check("scope.entire_parent_proof_retained",source.includes("refine ⟨hPrevious, ?_⟩"));
  check("scope.same_eight_branch_guards",same(b.branch_guards,["U10=14","U14=3","U15=9","Q17=7","Q18=17","U20=11","Q20=12","Q21=10"]));

  const led=J(F["PRIVATE_COPY_LEDGER.json"]);
  check("copies.seven_parent",led.copies.length===7);
  for(const r of led.copies){const a=declaration(source,r.name),p=declaration(parent,r.name);check("copies.exact."+r.name,a===p);identity("copies.pin."+r.name,a,r.body);}
  const scalar=S["source/Mirror23SuccessorScalar.lean"],scalarAudit=S["audit/Mirror23SuccessorScalarAudit.lean"];
  check("copies.three_scalar",same(led.scalar_copies.names,["same_predecessor_lower_bound","fifteen_successor_forces_eighteen","fifteen_future_forbids_eighteen"]));
  const auditExamples=[...scalarAudit.matchAll(/^example([\s\S]*?) := /gm)].map(m=>m[1]);
  for(const [i,name]of led.scalar_copies.names.entries()){
    const current=declaration(source,name),original=declaration(scalar,name);
    check("copies.scalar_private_only."+name,current==="private "+original);
    check("copies.scalar_literal_type."+name,original.slice(("theorem "+name).length,original.indexOf(" := by"))===auditExamples[i]);
  }
  const future=declaration(source,"fifteen_future23_exclusion"),actual=declaration(source,"actual_fifteen_successor"),pub=declaration(source,b.endpoint);
  const required=[
    ["future.same_B","let B := nextColumns q L",future],
    ["future.same_C","let C := nextColumns B (L + 1)",future],
    ["future.explicit_same_small","change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall",future],
    ["future.internal_width24","(hL : 24 ≤ L)",future],
    ["future.q_cut24","(q 23 + carry q (L - 24)) / 10",future],
    ["future.B_cut24","(B 23 + carry B ((L + 1) - 24)) / 10",future],
    ["future.final_actual_cuts","(qbit 24) (bbit 24) (cbit 23) b21 b22 eb23 ec21new ec22new ed22",future],
    ["actual.scalar_application","exact fifteen_successor_forces_eighteen",actual],
    ["public.original_future_hypotheses","actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal",pub],
    ["public.internal_L26","have hL26 : 26 ≤ L := by omega",pub],
    ["public.same_A_row23","row_grow (columnSum a V) V 22 hAad (by omega) hGrowA",pub],
    ["public.same_AP_join","rw [hAP 23 (by omega), hAl23, hA22] at he",pub],
    ["public.lower_bound","have hP23lower : 2 ≤ columnSum p W 23 :=",pub],
    ["public.same_P_scalar","actual_fifteen_successor (columnSum d L) L (columnSum p W 23)",pub],
    ["public.same_future_obstruction","hQad hB (by omega) hg h0 h1 hsmall hQ18seventeen hQ19 hQ20twelve hQ21ten hQ22",pub],
    ["public.contradiction_join","exact hNot18 hQ23",pub],
    ["public.same_witness_return","hFrameKeep, hMirrorKeep, hP23lower",pub]
  ];
  for(const [name,needle,text]of required)check("math_binding."+name,text.includes(needle));
  check("math_binding.no_new_width_premise",!b.public_telescope.includes("24 ≤")&&!b.public_telescope.includes("26 ≤"));
  check("math_binding.retained_Q22_17_18",currentType.includes("Q (columnSum d L) L 22 = 17")&&currentType.includes("Q (columnSum d L) L 22 = 18"));
  for(const token of ["sorry","admit","axiom","native_decide","unsafe","by_contra"])check("source.no_"+token,!new RegExp("\\b"+token+"\\b").test(source));
  const receipt=J(S["LEAN_VERIFICATION.json"]);
  check("scalar.receipt_whole_copy",S["LEAN_VERIFICATION.json"]===F["SCALAR_LEAN_VERIFICATION.json"]);
  check("scalar.source_whole_copy",scalar===F["reference/CompiledScalar.lean.txt"]);
  check("scalar.audit_whole_copy",scalarAudit===F["reference/CompiledScalarAudit.lean.txt"]);
  identity("scalar.source",scalar,receipt.source);identity("scalar.audit",scalarAudit,receipt.audit);
  check("scalar.receipt_status",receipt.status==="THREE_SCALAR_LEMMAS_COMPILED_REPLAYED_AND_IMPORTED_AUDITED");
  check("scalar.receipt_scope",same(receipt.scope,led.scalar_copies.names));
  check("scalar.compile_success",receipt.compile.exit_code===0&&receipt.compile.command[0]==="/usr/bin/timeout"&&receipt.compile.command[1]==="60s");
  check("scalar.replay_success",receipt.verification[0].stage==="official_replay"&&receipt.verification[0].returncode===0);
  check("scalar.imported_literal_success",receipt.verification[1].stage==="imported_full_type_audit"&&receipt.verification[1].returncode===0&&receipt.verification[1].command.includes("-DwarningAsError=true")&&receipt.verification[1].command.includes("-DautoImplicit=false"));
  for(const r of receipt.verification)check("scalar.log_hash."+r.stage,H.fingerprint(r.log).sha256===r.log_sha256);
  check("scalar.exact_axioms",same(receipt.axioms,["propext","Quot.sound"])&&!receipt.compile.output.includes("sorryAx")&&!receipt.verification[1].log.includes("sorryAx"));
  check("scalar.failed_probe_qualified",receipt.preflight.returncode===1&&receipt.preflight.replay_attempts===1&&receipt.preflight.reason.includes("PATH"));
  check("scalar.no_whole_endpoint_credit",receipt.project_native_admission===false&&receipt.project_accepted_count_unchanged===62&&receipt.limitation.includes("endpoint remains uncompiled"));

  const g=J(F["EXACT_SOURCE_GRAPH_COMPOSITION.json"]),pg=J(F["reference/PARENT_SOURCE_GRAPH.json"]);
  const nodes=Object.keys(g.graph),edges=Object.entries(g.graph).flatMap(([n,imps])=>imps.map(d=>[n,d]));
  check("graph.68_nodes",nodes.length===68&&g.total_nodes===68);
  check("graph.105_project_edges",edges.filter(([,d])=>d.startsWith("P196.")).length===105&&g.project_edges===105);
  check("graph.5_Std_edges",edges.filter(([,d])=>!d.startsWith("P196.")).length===5&&g.standard_edges===5);
  check("graph.exact_parent_graph",Object.keys(pg.graph).every(n=>same(g.graph[n],pg.graph[n])));
  check("graph.only_target_added",nodes.length===Object.keys(pg.graph).length+1&&same(g.graph[b.module],[b.module.replace(/FifteenExclusion$/,"")]));
  check("graph.no_missing_project_module",edges.filter(([,d])=>d.startsWith("P196.")).every(([,d])=>Object.hasOwn(g.graph,d)));
  const visiting=new Set(),done=new Set();let cycle=false;
  const visit=n=>{if(visiting.has(n)){cycle=true;return;}if(done.has(n))return;visiting.add(n);for(const d of g.graph[n]||[])if(Object.hasOwn(g.graph,d))visit(d);visiting.delete(n);done.add(n);};
  visit(b.module);
  check("graph.all_reachable_acyclic",!cycle&&done.size===68);
  check("graph.exact_historical_basis",g.basis.accepted_inputs===61&&g.basis.pending_suppliers===6&&g.basis.target_modules===1&&g.new_native_admission===false);
  check("graph.pending_list_preserved",same(g.pending_suppliers,[...pg.pending_suppliers,b.module.replace(/FifteenExclusion$/,"")]));
  identity("graph.current_source",source,g.current_source);identity("graph.current_audit",audit,g.current_audit);
  identity("boundary.graph",F["EXACT_SOURCE_GRAPH_COMPOSITION.json"],b.source_graph_identity);
  check("source.uncompiled_status",b.compiled===false&&b.native_acceptance===false&&b.scalar_compile_evidence.full_actual_endpoint_compiled===false&&b.P196==="UNDECIDED");
  const raw=J(I.raw_candidate),packet=J(I.raw_packet),rows=packet.tree.filter(x=>x.type==="blob");
  check("candidate.raw_commit",raw.sha===I.candidate.commit&&raw.tree.sha===I.candidate.tree);
  check("candidate.raw_parents",same(raw.parents.map(x=>x.sha),I.candidate.parents));
  check("candidate.complete_packet",packet.sha===I.candidate.packet_tree&&!packet.truncated&&rows.length===Object.keys(F).length);
  for(const r of rows){const got=H.fingerprint(F[r.path]);check("candidate.actual_blob."+r.path,got.bytes===r.size&&got.git_blob_sha1===r.sha&&got.mode===r.mode);}
  const computed=H.buildGitTree(Object.entries(F).map(([path,t])=>({path,...H.fingerprint(t)})),H);
  check("candidate.complete_tree_reconstruction",computed.sha===packet.sha);
  const spine=I.raw_spine.map(J);
  for(const [i,x]of spine.entries())check("candidate.raw_spine_hash."+i,H.hashEntries(x.tree,H)===x.sha&&!x.truncated);
  check("candidate.raw_spine.root",spine[0].sha===raw.tree.sha);
  check("candidate.raw_spine.research",spine[0].tree.find(x=>x.path==="research").sha===spine[1].sha);
  check("candidate.raw_spine.checkpoints",spine[1].tree.find(x=>x.path==="checkpoints").sha===spine[2].sha);
  check("candidate.raw_spine.packet",spine[2].tree.find(x=>x.path===I.candidate.root.split("/").at(-1)).sha===packet.sha);
  const reproduced=J(I.author_reproduced),sealed=J(F["AUTHOR_DATA_CHECKS.json"]);
  check("author.exact_current_report",I.author_reproduced===F["AUTHOR_DATA_CHECKS.json"]);
  check("author.current_all_pass",Array.isArray(reproduced.checks)&&reproduced.checks.length>0&&reproduced.checks.every(x=>x.ok===true)&&Array.isArray(reproduced.failed)&&reproduced.failed.length===0);
  check("author.source_binding",same(reproduced.source,H.fingerprint(source)));
  check("author.audit_binding",same(reproduced.audit,H.fingerprint(audit)));
  check("author.no_historical_or_native_run",reproduced.full_endpoint_compiled===false&&reproduced.historical_scalar_suites_executed===0&&reproduced.original_requests===0&&reproduced.Lean_executions_in_this_checker===0);
  const failed=checks.filter(x=>!x.ok);
  return {schema:"P196.Uniform.TenMirrorFifteen.IndependentData.v1",status:failed.length?"FAIL_INDEPENDENT_CURRENT_SOURCE_DATA":"PASS_INDEPENDENT_CURRENT_SOURCE_DATA",candidate:I.candidate,check_count:checks.length,failed_count:failed.length,checks,failed,source:H.fingerprint(source),audit:H.fingerprint(audit),full_source_type:H.fingerprint(currentType),expanded_literal_audit_type:H.fingerprint(newAuditType),current_author_records:sealed.checks.length,complete_endpoint_compiled:false,scalar_suites_reexecuted:0,Lean_executions:0,original_requests:0};
}

function materializeTenMirrorFifteenInput(texts,r,H){
 const get=p=>{if(typeof texts[p]!=="string")throw Error("Missing input "+p);return texts[p];};
 for(const x of r.inputs){const p=H.fingerprint(get(x.path));for(const k of ["bytes","sha256","git_blob_sha1"])if(p[k]!==x[k])throw Error("Input binding "+x.path+" "+k);}
 const group=prefix=>Object.fromEntries(Object.entries(texts).filter(([p])=>p.startsWith(prefix)).map(([p,t])=>[p.slice(prefix.length),t]));
 return {candidate:r.candidate,current:group(r.current_prefix),historical:{[r.source_path]:get(r.historical_source),[r.audit_path]:get(r.historical_audit)},scalar:group(r.scalar_prefix),parent_types:get(r.parent_types),raw_candidate:get(r.raw_candidate),raw_packet:get(r.raw_packet),raw_spine:r.raw_spine.map(get),input_texts:Object.fromEntries(r.bound_input_paths.map(p=>[p,get(p)])),bindings:Object.fromEntries(r.bound_input_paths.map(p=>{const x=r.inputs.find(x=>x.path===p);return[p,{bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode}];})),author_reproduced:get(r.author_reproduced)};
}
