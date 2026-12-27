"use strict";
function verifySeventeenColumn24Packet(files,H) {
 const checks=[]; const check=(name,passed,detail)=>checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});
 const parse=p=>JSON.parse(files[p]); const eq=(a,b)=>H.canon(a)===H.canon(b);
 const bindings=parse("INPUT_BINDINGS.json");
 for(const [p,b] of Object.entries(bindings.files)){const fp=H.fingerprint(files[p]);check("input_identity:"+p,["bytes","sha256","git_blob_sha1"].every(k=>fp[k]===b[k]));}
 const prefix="inputs/current/",C=parse(prefix+"ENDPOINT_CONTRACT.json"),CP=parse(prefix+"EXACT_PRIVATE_COPY_BINDINGS.json"),K=parse(prefix+"CHECKED_COMPONENTS.json"),author=parse(prefix+"AUTHOR_STATIC_COMPOSITION.json");
 const sp=Object.keys(files).find(p=>p.startsWith(prefix+"draft/")&&!p.endsWith("FullTypeAudit.lean.txt")),S=files[sp],A=files[prefix+"draft/FullTypeAudit.lean.txt"];
 const P=files["inputs/parent/Source.lean.txt"],PA=files["inputs/parent/FullTypeAudit.lean.txt"],PR=parse("inputs/parent/INDEPENDENT_SOURCE_REVIEW.json");
 const raw=parse("inputs/git/CANDIDATE_COMMIT.json"),tree=parse("inputs/git/CANDIDATE_PACKET_TREE.json"),delta=parse("inputs/git/CANDIDATE_DELTA.json");
 check("candidate_raw_commit",raw.sha===bindings.candidate.commit&&raw.tree.sha===bindings.candidate.tree);
 check("candidate_two_ordered_parents",eq(raw.parents.map(x=>x.sha),["29d65865260736c835336e7637de66f6bdf9251e","822a0f972651c8160dda7b38548804953caaa597"]));
 check("candidate_whole_packet",tree.sha===bindings.candidate.packet_tree&&tree.truncated===false&&tree.tree.filter(x=>x.type==="blob").length===7);
 for(const e of tree.tree.filter(x=>x.type==="blob")){const fp=H.fingerprint(files[prefix+e.path]);check("current_actual_git:"+e.path,e.sha===fp.git_blob_sha1&&e.size===fp.bytes&&e.mode==="100644");}
 check("candidate_exact_seven_additions",delta.files.length===7&&delta.files.every(x=>x.status==="added"&&x.filename.startsWith(bindings.candidate.root+"/")));
 check("candidate_packet_tree_hash",H.buildGitTree(tree.tree.filter(x=>x.type==="blob").map(x=>({path:x.path,git_blob_sha1:x.sha,mode:x.mode,bytes:x.size})),H).sha===tree.sha);
 check("current_source_binding",eq(H.fingerprint(S),C.source));
 check("current_audit_binding",eq(H.fingerprint(A),C.audit));
 check("source_exact_known_identity",C.source.bytes===65126&&C.source.sha256==="d5bcd3de9b81b065cadc87b8b18d47abbe71d841ed63448a09e43393506b53b2");
 check("audit_exact_known_identity",C.audit.bytes===27391&&C.audit.sha256==="916d4f33e706192e4e958f75c003f55500da8d2f145abbec865bf5b110fc0d20");
 check("parent_genuine_current_source",PR.status==="PASS_UNCOMPILED"&&PR.candidate.commit===K.parent_source&&K.parent_source_review==="ce30d9e9c5567d52bb2171e26459c701314369b7");
 check("parent_source_whole_identity",["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(P)[k]===PR.source[k]));
 check("parent_audit_whole_identity",["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(PA)[k]===PR.audit[k]));
 const imports=S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 check("sole_corrected_parent_import",eq(imports,["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion"]));
 check("one_public_endpoint",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[C.endpoint]));
 check("exact_31_private_declarations",eq([...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),CP.map(x=>x.name))&&CP.length===31);
 check("no_local_T_R_Q_shadowing",! /^(?:private )?(?:def|abbrev|theorem) [TRQ]\b/m.test(S));
 function stripLeanComments(s){let out="",depth=0,line=false,quote=false;for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];if(line){if(c==="\n"){line=false;out+="\n";}continue;}if(depth){if(c==="/"&&n==="-"){depth++;i++;}else if(c==="-"&&n==="/"){depth--;i++;}else if(c==="\n")out+="\n";continue;}if(quote){out+=c;if(c==="\\"){out+=s[++i]||"";}else if(c==='"')quote=false;continue;}if(c==='"'){quote=true;out+=c;}else if(c==="-"&&n==="-"){line=true;i++;}else if(c==="/"&&n==="-"){depth=1;i++;}else out+=c;}return out;}
 check("no_source_or_audit_holes",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(stripLeanComments(S+"\n"+A)));
 check("strict_options_retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000"].every(x=>S.includes(x))&&!/set_option\s+(?:warningAsError|linter\.[\w.]+)\s+false/.test(S+"\n"+A));
 function mainColon(s){let d=0;for(let i=0;i<s.length;i++){const x=s[i];if("([{".includes(x))d++;else if(")]}".includes(x))d--;else if(x===":"&&d===0)return i;}throw Error("colon");}
 function topParts(s,op){let d=0,start=0,out=[];for(let i=0;i<s.length;i++){const x=s[i];if("([{".includes(x))d++;else if(")]}".includes(x))d--;else if(x===op&&d===0){out.push(s.slice(start,i));start=i+1;}}out.push(s.slice(start));return out;}
 function strip(s){let t=s.trim();while(t.startsWith("(")&&t.endsWith(")")){let d=0,close=-1;for(let i=0;i<t.length;i++){if(t[i]==="(")d++;if(t[i]===")"&&--d===0){close=i;break;}}if(close!==t.length-1)break;t=t.slice(1,-1).trim();}return t;}
 function binders(s){let d=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(d===0)start=i;d++;}else if(s[i]===")"&&--d===0)out.push(s.slice(start,i+1));}return out;}
 const p0=S.indexOf("theorem "+C.endpoint),p1=S.indexOf(" := by",p0),sourceHeader=S.slice(p0,p1).trimEnd(),type=sourceHeader.slice(("theorem "+C.endpoint).length);
 const a0=A.indexOf("example"),a1=A.indexOf(" :=",a0),literal=A.slice(a0+7,a1).trimEnd(),old=PR.complete_source_type,oldLit=PR.complete_literal_audit_type;
 check("source_type_contract_exact",sourceHeader===C.full_source_type);
 check("literal_type_contract_exact",literal===C.complete_expanded_literal_audit_type);
 const kc=mainColon(type),kp=mainColon(old),kl=mainColon(literal),kpl=mainColon(oldLit);
 const tel=type.slice(0,kc),bds=binders(tel),names=bds.map(x=>x.match(/^\((\w+)/)[1]);
 check("original_telescope_byte_exact",tel===old.slice(0,kp)&&literal.slice(0,kl)===oldLit.slice(0,kpl));
 check("original_17_binders",eq(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 check("original_14_proof_premises",names.filter(x=>x.startsWith("h")).length===14);
 const ca=topParts(type.slice(kc+1),"→"),pa=topParts(old.slice(kp+1),"→"),la=topParts(literal.slice(kl+1),"→"),pla=topParts(oldLit.slice(kpl+1),"→"),conj=topParts(ca[5],"∧"),lconj=topParts(la[5],"∧");
 check("original_five_implications_exact",ca.length===6&&la.length===6&&eq(ca.slice(0,5),pa.slice(0,5))&&eq(la.slice(0,5),pla.slice(0,5)));
 check("entire_parent_source_conclusion",conj.length===2&&strip(conj[0])===strip(pa[5]));
 check("entire_parent_expanded_literal_conclusion",lconj.length===2&&strip(lconj[0])===strip(pla[5]));
 check("source_audit_new_conclusion_identical",conj[1]===lconj[1]);
 const expectedLiteral=type.slice(0,kc+1)+la.slice(0,5).map(x=>x+"→").join("")+conj[0].replace(pa[5].trim(),pla[5].trim())+"∧"+conj[1];
 check("full_literal_reconstruction",expectedLiteral===literal);
 const append=topParts(strip(conj[1]),"→");
 check("new_branch_has_nine_internal_conditions",append.length===10&&append[8].trim()==="Q (columnSum d L) L 22 = 17");
 check("exact_five_new_exclusions",eq(topParts(append[9],"∧").map(x=>x.trim()),["columnSum d L 23 ≠ 14","Q (columnSum d L) L 23 ≠ 3","Q (columnSum d L) L 23 ≠ 4","Q (columnSum d L) L 23 ≠ 13","Q (columnSum d L) L 23 ≠ 18"]));
 check("no_new_public_premises",C.additional_public_premises===0&&eq(C.new_public_premises,[])&&C.original_binders===17&&C.original_premises===14&&C.original_conclusion_implications===5);
 check("literal_audit_import_and_full_application",A.startsWith("import "+C.module+"\n")&&A.includes(C.module+"."+C.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree")&&A.includes("#print axioms "+C.module+"."+C.endpoint));
 const proof=S.slice(p1,S.indexOf("\n#print axioms",p1));
 check("parent_application_original_17_plus_five",proof.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine"));
 check("parent_retained_as_first_conjunct",proof.includes("refine ⟨hPrevious, ?_⟩"));
 check("same_canonical_A_P_extracted_once",(proof.match(/obtain ⟨_, hTwo, a, p, V, W, hFrame, hMirror, hP23lower⟩/g)||[]).length===1);
 check("same_parent_projection_paths",proof.includes("hPrevious.1.1.1.1.2")&&proof.includes("hPrevious.1.2")&&proof.includes("have hCurrent := hPrevious.2"));
 check("same_physical_state_projections",proof.includes("⟨hBase.2.1, hBase.2.2.1, hBase.2.2.2.1⟩")&&proof.includes("rcases hTwo.2.2")&&proof.includes("hTwo.1 hState.2.1 hTwo.2.1 hRh23 hFuture"));
 check("internal_L26_and_actual_BCD",proof.includes("have hL26 : 26 ≤ L := by omega")&&proof.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
 check("actual_same_history_application",proof.includes("same_history_five_exclusions (columnSum a V) (columnSum p W) (columnSum d L) V W L")&&proof.includes("hA0 hA22 hAl23 hPl23 hP23lower hP23upper hU23 hcU hcT hcR"));
 check("future_Q_history_application",proof.includes("hQ18seventeen hQ19 hQ20twelve hQ21ten hQ22seventeen"));
 let mid=pla[5];for(let i=0;i<4;i++)mid=topParts(strip(mid),"∧")[0];
 const midRight=topParts(strip(mid),"∧")[1],midConclusion=topParts(strip(midRight),"→").at(-1),midRows=topParts(strip(midConclusion),"∧")[0],rs=topParts(strip(midRows),"∨");
 check("existing_nine_middle_rows_expose_Q19",rs.length===9&&rs.filter(r=>r.includes("(columnSum d L 20) = 11")).length===3&&rs.filter(r=>r.includes("(columnSum d L 20) = 11")).every(r=>r.includes("(Q (columnSum d L) L 19) = 16")));

 const providerKeys=["scalar10","scalar3","future","ancestor","same_history"],origins={[K.parent_source]:P},providerFiles={},providerReceipts={};
 for(const k of providerKeys){
  const pp="inputs/components/"+k+"/",sourcePath=Object.keys(files).find(p=>p.startsWith(pp+"source/")),auditPath=Object.keys(files).find(p=>p.startsWith(pp+"audit/")),v=parse(pp+"LEAN_VERIFICATION.json");
  origins[K[k].commit]=files[sourcePath];providerFiles[k]={source:files[sourcePath],audit:files[auditPath]};providerReceipts[k]=v;
  for(const [kind,path] of [["source",sourcePath],["audit",auditPath],["receipt",pp+"LEAN_VERIFICATION.json"]]){
   const rel=path.slice(pp.length);check("component_git_binding:"+k+":"+kind,H.fingerprint(files[path]).git_blob_sha1===K[k].blobs[rel]);
  }
  const rc=parse("inputs/git/"+k+"_COMMIT.json");check("component_raw_commit:"+k,rc.sha===K[k].commit&&rc.tree.sha===K[k].tree&&eq(rc.parents.map(x=>x.sha),[K[k].parent,...K[k].additional_parents]));
  if(v.source)check("component_recorded_source:"+k,["bytes","sha256","git_blob_sha1"].every(x=>v.source[x]===H.fingerprint(files[sourcePath])[x]));
  if(v.audit)check("component_recorded_audit:"+k,["bytes","sha256","git_blob_sha1"].every(x=>v.audit[x]===H.fingerprint(files[auditPath])[x]));
  check("component_no_original196_acceptance:"+k,v.full_actual196_endpoint_compiled!==true&&v.full_endpoint_compiled!==true);
 }
 function span(s,name,n){const ms=[...s.matchAll(new RegExp("^(?:private )?theorem "+name+"\\b","gm"))];if(ms.length!==1)throw Error("declaration count "+name);let count=0,len=0;for(const ch of s.slice(ms[0].index)){const k=H.utf8(ch).length;if(count+k>n)break;count+=k;len+=ch.length;if(count===n)break;}return s.slice(ms[0].index,ms[0].index+len);}
 const copies={};
 for(const x of CP){
  const original=span(origins[x.source_commit],x.name,x.original.bytes),consumer=span(S,x.name,x.consumer.bytes);copies[x.name]={original,consumer};
  check("copy_original_pin:"+x.name,eq(H.fingerprint(original),x.original));
  check("copy_consumer_pin:"+x.name,eq(H.fingerprint(consumer),x.consumer));
  check("copy_only_declared_visibility_separator:"+x.name,consumer===(x.visibility_only?"private ":"")+original.trimEnd()+x.consumer_trailing_whitespace&&original.slice(original.trimEnd().length)===x.original_trailing_whitespace);
 }
 for(const k of ["future","ancestor","same_history"])for(const n of ["row_bit","row_high","row_low","row_ng","row_grow"]){
  if(new RegExp("^(?:private )?theorem "+n+"\\b","m").test(providerFiles[k].source))check("component_row_helper_same_whole_body:"+k+":"+n,providerFiles[k].source.includes(copies[n].consumer.trimEnd()));
 }
 const defs=files["inputs/accepted/OuterElevenSupport.lean.txt"],manifest=parse("inputs/accepted/accepted_imports.json");
 const definitionRecord=manifest.imports.find(x=>x.module==="P196.Actual196NongrowthAdjacency.OuterElevenSupport"),foundation=manifest.imports.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 check("accepted_definition_source_identity",definitionRecord.source.bytes===H.fingerprint(defs).bytes&&definitionRecord.source.sha256===H.fingerprint(defs).sha256);
 for(const [n,body] of [["T","nextColumns U L"],["R","nextColumns (T U L) L"],["Q","nextColumns (R U L) L"]]){
  check("standalone_project_definition_compatibility:"+n,providerFiles.same_history.source.includes("abbrev "+n+" (U : Nat → Nat) (L : Nat) := "+body)&&defs.includes("def "+n+" (U : Nat → Nat) (L : Nat) : Nat → Nat :=\n  "+body));
 }
 const expectedAxioms=new Set(["propext","Classical.choice","Quot.sound"]);
 const objectPins=Object.fromEntries(providerKeys.map(k=>[k,providerReceipts[k].object]));
 for(const k of providerKeys){
  const v=providerReceipts[k],stages=k==="scalar10"?[v.prior_stages[0],v.prior_stages[1],v.current_audit]:v.stages;
  check("saved_three_successful_component_stages:"+k,stages.length===3&&stages.every(x=>x.returncode===0)&&stages[0].stage==="compile"&&stages[1].stage==="official_replay"&&stages[2].stage.startsWith("imported_audit"));
  for(const [i,s] of stages.entries()){
   check("saved_log_integrity:"+k+":"+i,H.fingerprint(s.log).sha256===s.log_sha256);
   check("saved_resource_bounds:"+k+":"+i,s.limits.cpus===1&&s.limits.memory_bytes===8589934592&&s.limits.stack_bytes===67108864&&s.limits.wall_seconds===60&&s.limits.cpu_seconds===60&&s.seconds>=0&&s.seconds<=60);
   check("saved_foundation_unchanged:"+k+":"+i,s.foundation_sha256_after===foundation.object.sha256);
   check("saved_strict_command:"+k+":"+i,i===1?s.command[0].endsWith("/lean4checker"):["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"].every(x=>s.command.includes(x)));
   const axioms=[...s.log.matchAll(/depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>m[1].split(",").map(x=>x.trim()));
   check("saved_axiom_boundary:"+k+":"+i,(i===1||axioms.length===(k==="scalar10"?10:k==="scalar3"?3:1))&&axioms.every(xs=>xs.every(x=>expectedAxioms.has(x)))&&!/\bsorryAx\b|\berror:/.test(s.log));
   for(const [path,sha] of Object.entries(s.dependency_objects||{}))check("saved_dependency_object:"+k+":"+i+":"+path,Object.values(objectPins).some(o=>o.sha256===sha));
  }
 }
 const sv=providerReceipts.scalar10;
 check("scalar10_failed_audit_preserved",sv.prior_stages[2].returncode===1&&sv.prior_stages[2].log.includes("unused variable")&&sv.current_audit.returncode===0&&sv.same_source_and_object===true&&sv.compile_replay_repeated===false);
 check("future23_24_indices_explicit",copies.seventeen_future24_exclusions.consumer.includes("let B := nextColumns q L")&&copies.seventeen_future24_exclusions.consumer.includes("let C := nextColumns B (L + 1)")&&copies.seventeen_future24_exclusions.consumer.includes("row_high q L 24")&&copies.seventeen_future24_exclusions.consumer.includes("row_high B (L + 1) 24")&&copies.seventeen_future24_exclusions.consumer.includes("hsmall 24 (by omega)"));
 check("checked_ancestor_internal_width_strengthening",copies.same_seventeen_ancestor24.consumer.includes("25 ≤ V ∧ 27 ≤ L")&&copies.same_seventeen_ancestor24.consumer.includes("same_matched_A23 A P V")&&copies.same_seventeen_ancestor24.consumer.includes("same_ancestor24_output_bounds"));
 check("same_history14_uses_exact_bounded_modulo",copies.same_history_five_exclusions.consumer.includes("rw [Nat.mod_eq_of_lt hSmall] at ep")&&copies.same_history_five_exclusions.consumer.includes("have hUpper : U 24 ≤ 14"));
 check("same_history_four_q_cases_use_same_ancestor",(copies.same_history_five_exclusions.consumer.match(/same_seventeen_ancestor24 A P U V W L/g)||[]).length===4);
 check("future_current_zero_normalization_retained",copies.seventeen_future24_exclusions.consumer.includes("simp only [cl21, Nat.add_zero, ch22] at he"));
 check("consumer_source_only",C.full_original196_consumer_compiled===false&&K.parent_full_endpoint_compiled===false&&C.accepted_count===62);

 const priorGraph=parse("inputs/parent/PRIOR_SOURCE_GRAPH.json"),graph=JSON.parse(JSON.stringify(priorGraph.graph));graph[C.module]=imports;
 const mods=Object.keys(graph),accepted=new Set(manifest.imports.map(x=>x.module)),reached=new Set(),missing=[];
 function visit(m){if(reached.has(m))return;reached.add(m);if(!graph[m]){missing.push(m);return;}for(const n of graph[m])if(n.startsWith("P196."))visit(n);}visit(C.module);
 const graphSummary={total_nodes:mods.length,project_edges:mods.reduce((n,m)=>n+graph[m].filter(x=>x.startsWith("P196.")).length,0),standard_edges:mods.reduce((n,m)=>n+graph[m].filter(x=>!x.startsWith("P196.")).length,0),accepted_inputs:mods.filter(m=>accepted.has(m)).length,pending_suppliers:mods.filter(m=>!accepted.has(m)&&m!==C.module),target_modules:1};
 check("derived_current_graph_counts",graphSummary.total_nodes===69&&graphSummary.project_edges===106&&graphSummary.standard_edges===5&&graphSummary.accepted_inputs===62&&graphSummary.pending_suppliers.length===6);
 check("derived_current_graph_reachable",reached.size===69&&missing.length===0);
 check("prior_frozen_graph_preserved",priorGraph.total_nodes===68&&priorGraph.project_edges===105&&priorGraph.standard_edges===5&&Object.keys(priorGraph.graph).every(m=>eq(graph[m],priorGraph.graph[m])));
 check("accepted62_manifest_preserved_scope",manifest.imports.length===62&&accepted.size===62);
 for(const r of manifest.imports)check("accepted_import_edge_reuse:"+r.module,eq([...graph[r.module]].sort(),[...r.imports].sort()));
 const passed=n=>checks.find(x=>x.name===n)?.passed===true;
 const translated={
  one_sole_parent_import:passed("sole_corrected_parent_import"),
  no_local_T_R_Q_shadowing:passed("no_local_T_R_Q_shadowing"),
  all_31_private_declarations_present:passed("exact_31_private_declarations"),
  single_original196_public_endpoint:passed("one_public_endpoint"),
  same_original_public_binder_prefix:passed("original_telescope_byte_exact"),
  entire_old_conclusion_conjunct_preserved:passed("entire_parent_source_conclusion"),
  entire_old_expanded_literal_audit_conclusion_preserved:passed("entire_parent_expanded_literal_conclusion"),
  audit_literal_original_binder_prefix:passed("original_telescope_byte_exact"),
  no_proof_holes:passed("no_source_or_audit_holes"),
  source_audit_numeral196:S.includes("Canonical (orbit 196 t)")&&A.includes("Canonical (orbit 196 t)"),
  parent_endpoint_applied_all_original_arguments:passed("parent_application_original_17_plus_five"),
  same_A_P_witness_destruct_once:passed("same_canonical_A_P_extracted_once"),
  checked_combined_theorem_exact_private_visibility:passed("copy_only_declared_visibility_separator:same_history_five_exclusions"),
  checked_actual_future_theorem_exact_private_visibility:passed("copy_only_declared_visibility_separator:seventeen_future24_exclusions"),
  checked_predecessor_theorem_exact_private_visibility:passed("copy_only_declared_visibility_separator:same_seventeen_ancestor24")
 };
 for(const x of CP)translated["whole_exact_helper_"+x.name]=passed("copy_original_pin:"+x.name)&&passed("copy_consumer_pin:"+x.name)&&passed("copy_only_declared_visibility_separator:"+x.name);
 const translatedRecords=Object.entries(translated).map(([name,passed])=>({name,passed}));
 check("author46_structural_claims_independently_covered",author.check_count===46&&author.failed===0&&eq(author.checks,translatedRecords));
 check("author_separator_failure_preserved",author.execution_count===2&&author.initial_failure.check==="whole_exact_helper_incoming_a_base"&&author.initial_failure.source_edits===0&&author.initial_failure.original_suffix===""&&author.initial_failure.assembled_suffix==="\n"&&author.prior_component_reexecutions===0);
 const failed=checks.filter(x=>!x.passed);
 return {schema:"P196.Uniform.SeventeenColumn24.IndependentData.v1",status:failed.length?"FAIL":"PASS",candidate:bindings.candidate,check_count:checks.length,failed_count:failed.length,failed,checks,author_structural_claims_translation:{records:translatedRecords,exact_record_content_equal:eq(author.checks,translatedRecords),original_author_checker_supplied:false,original_author_checker_executed:false,qualification:"The seven-file candidate supplies the 46-record structural report, not its executable checker. This independent checker covers those same current predicates; no old suite or native component was executed."},derived_graph:graphSummary,execution:{data_only:true,native:0,lean:0,controller:0,project_helper:0,original_provider:0,compact_decoder:0,old_parent_suites:0,component_native_reexecutions:0}};
}
verifySeventeenColumn24Packet
