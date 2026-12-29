function review235Source(F,C,original,current,audit,delta,H,U,makeStrictReview) {
 const records=[],types=[];
 const small=x=>typeof x==="string"&&x.length>1200?H.fingerprint(x):x;
 const eq=(name,a,b)=>records.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:small(a),expected:small(b)});
 const yes=(name,pass,detail)=>records.push({name,pass:!!pass,detail});
 const fp=(name,text,sha)=>eq(name,H.fingerprint(text).git_blob_sha1,sha);
 for(const r of C.manifest){
  const p=H.fingerprint(C.files[r.path]);
  eq("whole_current_body:"+r.path,[p.bytes,p.sha256,p.git_blob_sha1],[r.bytes,r.sha256,r.git_blob_sha1]);
 }
 const history=Object.keys(C.files).filter(p=>p.startsWith("history/initial_packet/"));
 eq("historical_body_count",history.length,39);
 yes("all39_original_bodies_exact",history.every(p=>C.files[p]===F[p.slice(23)]),"Whole string equality, no author suite");
 fp("rejected_source",original,"2205e38a553c9b973eb4207fe7add833e5f2184f");
 fp("current_source",current,"9ed7758d16372193e1433040883fc7d42baf5430");
 fp("full_unchanged_audit",audit,"a2b7b0391832f10986af4bba4b9e3480640ead01");
 fp("actual228_source",F["reference/OneEightLow111SmallSurvivorSuccessor.lean"],"1a17abdd414655d401c1c4517140ec49e3f2457f");
 fp("actual228_audit",F["reference/OneEightLow111SmallSurvivorSuccessorAudit.lean"],"a7a035a93585db5c063a657a3c6ad6c4631e70c1");
 fp("actual228_admission",F["reference/ACTUAL228_ROOT_COMPONENT_ADMISSION.json"],"90c0e2b005f8568e6dbef48e29d0daeea483b4d5");
 fp("actual228_transport",F["reference/ACTUAL228_OBJECT_TRANSPORT.json"],"e7dc5f55a84a9241aa5698bb3278b60227ee8093");
 fp("retained232_source",F["reference/OneEightLow111SmallSevenLowerFour.lean"],"7c1bd11bc41ec5dfd63e5e7e73283edd30d8deae");
 fp("retained234_source",F["reference/OneEightLow111FiveThirteenNineSuccessor.lean"],"90e303ba76367e9b06dd3dc5a65dab1a5a927c68");
 eq("current_source_copy",C.files["source/OneEightLow111ThirteenEightSuccessor.lean"],current);
 eq("current_audit_copy",C.files["source/OneEightLow111ThirteenEightSuccessorAudit.lean"],audit);
 const g=delta.group;
 eq("unique_before_span",original.split(g.before).length-1,1);
 eq("unique_after_span",current.split(g.after).length-1,1);
 eq("whole_forward_inverse",original.replace(g.before,g.after),current);
 eq("whole_reverse_inverse",current.replace(g.after,g.before),original);
 eq("exact_minimal_span",g,{after:"    have step := row_ng T L i hT iL hcT",before:"    have step := row_ng T L i hR iL hcR",count:1});
 const old=U.decls(original),ds=U.decls(current),ads=U.decls(audit);
 eq("all22_declaration_order",ds.map(d=>d.name),old.map(d=>d.name));
 eq("declaration_count",ds.length,22);
 for(let n=0;n<ds.length;n++){
  eq("unchanged_header:"+ds[n].name,ds[n].header,old[n].header);
  if(ds[n].name!=="same_matched_six_eight_low011_successor")eq("unchanged_complete_declaration:"+ds[n].name,ds[n].block,old[n].block);
 }
 const wanted=["Matched","LowerMismatch","UpperMismatch","SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport","SixEightMatchedNextCase","SixEightLow011Entry","SixEightNextPhase","SixEightSuccessorSupport"];
 const origins=[["reference/NineMatchedAncestorPorts.lean",F["reference/NineMatchedAncestorPorts.lean"]],["reference/ActualAncestorPhaseClosure.lean",F["reference/ActualAncestorPhaseClosure.lean"]],["reference/OneEightLow111SmallSurvivorSuccessor.lean",F["reference/OneEightLow111SmallSurvivorSuccessor.lean"]],["current_source",current]];
 const defs=origins.flatMap(([path,text])=>U.decls(text).filter(d=>d.kind==="def"&&wanted.includes(d.name)).map(d=>({...d,origin_path:path})));
 eq("actual13_definition_closure",defs.map(d=>d.name).sort(),wanted.slice().sort());
 const declared=JSON.parse(F["LITERAL_DEFINITIONS.json"]);
 for(const d of defs)eq("actual_definition_template:"+d.name,declared.find(t=>t.name===d.name)?.block,d.block);
 const S=makeStrictReview(U,defs),names=["same_matched_six_eight_low011_successor","same_small_low110_thirteen_eight_successor"];
 eq("public_names",ds.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names);
 eq("literal_names",ads.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names.map(n=>"literal_"+n));
 for(const name of names){
  const d=ds.find(d=>d.name===name),a=ads.find(d=>d.name==="literal_"+name),x=S.binders(d.header),y=S.binders(a.header);
  eq("source_arity:"+name,x.args.length,17);eq("literal_arity:"+name,y.args.length,17);eq("caller_names:"+name,x.args,y.args);
  eq("input_group_count:"+name,x.groups.length,y.groups.length);
  for(let i=0;i<x.groups.length;i++){
   const e=S.compare(x.groups[i].type,y.groups[i].type);
   yes("full_input:"+name+":"+x.groups[i].names.join(","),e.pass,{arithmetic_normalization:0});
   types.push({name,kind:"input",names:x.groups[i].names,source_type:x.groups[i].type,literal_type:y.groups[i].type,...e});
  }
  const e=S.compare(x.result,y.result);yes("full_result:"+name,e.pass,{capture_avoiding:true,arithmetic_normalization:0});
  types.push({name,kind:"result",source_type:x.result,literal_type:y.result,...e});
  eq("fully_applied_literal:"+name,a.body.replace(/\s+/g," ").trim(),"by exact "+name+" "+x.args.join(" "));
  yes("public_proof_has_no_omega:"+name,!/\bomega\b/.test(d.body),H.fingerprint(d.body));
 }
 yes("all_literals_fully_expanded",types.every(t=>t.literal_expansions.length===0),"No research proposition alias remains in the literal types");
 const par=U.decls(F["reference/OneEightLow111SmallSurvivorSuccessor.lean"]).find(d=>d.name==="same_small_low110_surviving_next_support"),ad=ds.find(d=>d.name===names[1]);
 eq("whole_original17_telescope",U.telescope(ad.header).telescope,U.telescope(par.header).telescope);
 const at=S.expanded(U.telescope(ad.header).result).ast,pt=S.expanded(U.telescope(par.header).result).ast;
 yes("whole_parent_result",at.op==="∧"&&JSON.stringify(at.left)===JSON.stringify(pt),"Full expanded original parent is the first conjunct");
 yes("same_parent_application",ad.body.includes("P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"),"Same original17 arguments");
 yes("same_shifted_application",ad.body.includes("P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet"),"Same j=i+1; no unrelated witness");
 yes("parent_value_returned_intact",ad.body.includes("refine ⟨previous,?_⟩"),"Original whole parent retained");
 const query=t=>Array.from(t.matchAll(/^#(check|print axioms)\s+(\S+)\s*$/gm)).map(m=>({kind:m[1],name:m[2]}));
 const queries=names.flatMap(n=>[{kind:"check",name:n},{kind:"print axioms",name:n}]);
 eq("source4_query_order",query(current),queries);
 eq("audit4_query_order",query(audit),queries.map(r=>({...r,name:"literal_"+r.name})));
 const imports=t=>Array.from(t.matchAll(/^import\s+(\S+)\s*$/gm)).map(m=>m[1]);
 eq("sole_accepted_import",imports(current),["OneEightLow111SmallSurvivorSuccessor"]);
 eq("audit_import",imports(audit),["OneEightLow111ThirteenEightSuccessor"]);
 yes("no_source_trust_hole",!/\b(sorry|admit|axiom|unsafe)\b/.test(current),"No new placeholder, axiom or unsafe code");
 yes("no_audit_trust_hole",!/\b(sorry|admit|axiom|unsafe)\b/.test(audit),"All full literals use exact public applications");
 const reuse=JSON.parse(F["EXACT_HELPER_REUSE.json"]).helpers,rs=U.decls(F["reference/OneEightLow111SmallSevenLowerFour.lean"]);
 eq("reused_helper_count",reuse.length,5);
 for(const r of reuse){eq("whole_helper_copy:"+r.name,ds.find(d=>d.name===r.name).block,rs.find(d=>d.name===r.name).block);eq("zero_new_credit:"+r.name,r.new_mathematical_credit,0);}
 eq("all_six_row_ng_argument_alignments",Array.from(current.matchAll(/have step := row_ng ([UTR]) L ([ij]) (h[UTR]) ([ij]L) (hc[UTR])/g)).map(m=>m.slice(1)),[["U","i","hU","iL","hcU"],["T","i","hT","iL","hcT"],["R","i","hR","iL","hcR"],["U","j","hU","jL","hcU"],["T","j","hT","jL","hcT"],["R","j","hR","jL","hcR"]]);
 yes("exact_low011_entry",ds.find(d=>d.name==="SixEightLow011Entry").body.includes("carry U i=0 ∧ carry T i=1 ∧ carry R i=1"),"No U7 reflected-R0 hypothesis transplanted");
 yes("actual_free_reflected_bits",current.includes("let a := carry U (L-j)")&&current.includes("let b := carry T (L-j)")&&current.includes("let c := carry R (L-j)"),"Three actual bits at the same cut");
 yes("retained_lower_upper",current.includes("(Q i=9 ∧ LowerMismatch P W j ∧ U j=5)")&&current.includes("(Q i=13 ∧ UpperMismatch P W j ∧ U j=16)"),"No unsupported survivor elimination");
 yes("internal_room",current.includes("room_after_nonhead P W i hP inside hP0 notHead"),"No added caller room premise");
 yes("same_matched6_ancestor",current.includes("same_matched_ancestor_phase_step P U W i 6\n    hP room hGrowP hPU (by decide) matched"),"Same P/U and admissibility");
 yes("uncompiled_status",current.includes("SOURCE_ONLY_UNCOMPILED"),"Native pending");
 const hd=JSON.parse(F["history/AUTHOR_PREFREEZE_PROOF_DELTA.json"]);let before=original;
 for(const g of hd.groups.slice().reverse()){eq("old_prefreeze_unique:"+g.name,before.split(g.after).length-1,1);before=before.replace(g.after,g.before);}
 eq("whole_old_prefreeze_inverse",before,F["history/INITIAL_SOURCE_PREFREEZE.lean.txt"]);
 return {schema:"p196-source235-independent-current-comparisons-v1",status:records.every(r=>r.pass)?"PASS":"FAIL",comparisons:records.length,failed:records.filter(r=>!r.pass),records,type_evidence:types,actual_definition_declarations:defs,execution:{author185_suite:0,author95_suite:0,old_source_suite:0,native:0,provider:0,environment_probe:0,ref_mutation:0}};
}