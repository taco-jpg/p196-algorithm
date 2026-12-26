function verifyLaterSourcePacket(files,meta,H,T){
 const checks=[],J=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,ok,details=null)=>checks.push({id,passed:!!ok,details});
 const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
 const ids=["bytes","sha256","git_blob_sha1","mode"];
 const fp=(p,pin,id)=>{const actual=typeof files[p]==="string"?H.fingerprint(files[p]):{};for(const k of ids)ck(id+":"+k,actual[k]===pin[k],{expected:pin[k],actual:actual[k]??null});return actual;};
 const once=(s,x)=>x.length>0&&s.split(x).length===2;
 const norm=s=>s.replace(/\s+/g," ").trim();
 const declarations=s=>{const a=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure|instance|opaque)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];return a.map((m,i)=>{const body=s.slice(m.index,i+1<a.length?a[i+1].index:s.length),j=body.indexOf(":=");return{name:m[1],header:j<0?body:body.slice(0,j),body:j<0?"":body.slice(j+2),full:body};});};
 const targetType=(s,short)=>{const marker="theorem "+short,start=s.indexOf(marker),end=s.indexOf(" := by",start);return s.slice(start+marker.length,end);};
 const auditType=s=>s.slice(s.indexOf("example")+"example".length,s.indexOf(" := by",s.indexOf("example")));
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 ck("packet:125_complete_files",Object.keys(files).length===125);
 ck("packet:actual_raw_commit",meta.raw.sha===meta.identity.candidate&&meta.raw.tree.sha===meta.identity.tree);
 ck("packet:sole_actual_parent",meta.raw.parents.length===1&&meta.raw.parents[0].sha==="af735e8dd676d03e93e1f26ae9e9fb8c8baa96c7");
 const rows=meta.tree.tree.filter(r=>r.type==="blob");
 ck("packet:recursive_untruncated",meta.tree.truncated===false);
 ck("packet:actual_leaf_count",rows.length===125);
 ck("packet:actual_paths_exact",eq(rows.map(r=>r.path).sort(),Object.keys(files).sort()));
 for(const r of rows){
  const h=H.fingerprint(files[r.path]);ck("packet:whole:"+r.path,h.bytes===r.size&&h.git_blob_sha1===r.sha&&h.mode===r.mode);
  ck("packet:regular:"+r.path,r.mode==="100644"&&r.type==="blob");
  const read=meta.reads.find(x=>x.path===r.path);ck("packet:read_coverage:"+r.path,!!read&&ids.every(k=>read[k]===h[k]));
 }
 const manifest=J("SOURCE_MANIFEST.json");ck("manifest:self_exclusion",manifest.excluded_self==="SOURCE_MANIFEST.json"&&manifest.files.length===124);
 ck("manifest:exact_path_set",eq(manifest.files.map(x=>x.path).sort(),Object.keys(files).filter(x=>x!=="SOURCE_MANIFEST.json").sort()));
 for(const r of manifest.files)fp(r.path,r,"manifest:"+r.path);
 const body=J("BODY_BINDINGS.json");ck("body_map:exact_exclusions",eq(body.excluded_manifest_self_paths,["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]));
 ck("body_map:exact_path_set",eq(body.rows.map(x=>x.path).sort(),Object.keys(files).filter(x=>!body.excluded_manifest_self_paths.includes(x)).sort()));
 for(const r of body.rows)fp(r.path,r,"body_map:"+r.path);
 const rebuilt=T.buildGitTree(rows.map(r=>({path:r.path,bytes:r.size,git_blob_sha1:r.sha,mode:r.mode})),H);
 ck("tree:reconstructed_packet",rebuilt.sha===meta.identity.packet&&meta.tree.sha===meta.identity.packet);
 for(const d of meta.tree.tree.filter(r=>r.type==="tree"))ck("tree:subtree:"+d.path,rebuilt.trees.some(t=>t.path===d.path&&t.sha===d.sha));
 const targets=J("TARGETS.json").targets,final=J("FINAL_STATUS.json");
 ck("targets:exact_two",targets.length===2&&eq(targets.map(t=>t.id),["fifteenth","seventeenth"]));
 ck("targets:final_map_exact",eq(final.targets,targets));
 const freshFindings=[];
 for(const target of targets){
  const tag=target.id,s=files[target.source.file],a=files[target.audit.file],old=files[target.original.source.file],types=J(target.contract),oldTypes=J(target.original.types),delta=J(target.delta),short=target.endpoint.split(".").at(-1);
  fp(target.source.file,target.source,tag+":source");fp(target.audit.file,target.audit,tag+":audit");
  fp(target.original.source.file,target.original.source,tag+":original_source");
  ck(tag+":three_quotient_spans",delta.groups.length===3);
  let forward=old,inverse=s;
  for(const g of delta.groups){
   ck(tag+":"+g.name+":unique_old",once(forward,g.old));ck(tag+":"+g.name+":unique_new",once(inverse,g.new));
   for(const k of ids){ck(tag+":"+g.name+":old_span:"+k,H.fingerprint(g.old)[k]===g.old_identity[k]);ck(tag+":"+g.name+":new_span:"+k,H.fingerprint(g.new)[k]===g.new_identity[k]);}
   ck(tag+":"+g.name+":header_unchanged",g.old.slice(0,g.old.indexOf(":="))===g.new.slice(0,g.new.indexOf(":=")));
   ck(tag+":"+g.name+":same_quotient_split",g.new.includes("have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega"));
   ck(tag+":"+g.name+":explicit_two_low_rewrites",(g.new.match(/rw \[hlow\] at h/g)||[]).length===2);
   ck(tag+":"+g.name+":quotient_rewrite_then_omega",(g.new.match(/rcases hquot with hquot \| hquot <;> rw \[hquot\] at h <;> omega/g)||[]).length===2);
   forward=forward.replace(g.old,g.new);inverse=inverse.replace(g.new,g.old);
  }
  ck(tag+":whole_forward",forward===s);ck(tag+":whole_inverse",inverse===old);
  ck(tag+":audit_whole_unchanged",a===files[target.original.audit.file]);
  ck(tag+":source_type_exact",targetType(s,short)===types.complete_source_type);
  ck(tag+":literal_type_exact",auditType(a)===types.complete_literal_audit_type);
  ck(tag+":initial_LF_preserved",types.complete_source_type.startsWith("\n")&&types.complete_literal_audit_type.startsWith("\n")&&types.public_telescope.startsWith("\n"));
  ck(tag+":telescope_source_prefix",types.complete_source_type.startsWith(types.public_telescope+" :\n"));
  ck(tag+":telescope_audit_prefix",types.complete_literal_audit_type.startsWith(types.public_telescope+" :\n"));
  const binders=[...types.public_telescope.matchAll(/\(([A-Za-z][A-Za-z0-9_']*)\s*:/g)].map(m=>m[1]);
  ck(tag+":exact_original_17_names",eq(binders,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  ck(tag+":original_14_premises",binders.length-3===14&&types.original_premises===14);
  ck(tag+":five_original_implications",types.complete_source_type.includes("columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →")&&types.conclusion_implications===5&&types.new_premises===0);
  for(const key of ["module","endpoint","original_binders","original_premises","conclusion_implications","new_premises","public_telescope","complete_source_type","complete_literal_audit_type","retained_source_type","retained_literal_type","new_conditional"])ck(tag+":prior_contract:"+key,eq(types[key],oldTypes[key]));
  const marker="theorem "+short;ck(tag+":entire_public_suffix_exact",s.slice(s.indexOf(marker))===old.slice(old.indexOf(marker)));
  ck(tag+":imports_exact",eq(imports(s),imports(old)));ck(tag+":options_exact",eq(s.match(/^set_option .*/gm),old.match(/^set_option .*/gm)));
  ck(tag+":no_source_bypass",!/\b(?:sorry|admit|native_decide|unsafe|noncomputable|Classical|by_contra)\b/.test(s));
  ck(tag+":no_axiom_declarations",!/^\s*axiom\b/m.test(s));
  ck(tag+":warning_options_not_disabled",!/set_option\s+(?:warningAsError|linter\.[A-Za-z0-9_.]+)\s+false/.test(s));
  const ds=declarations(s),od=declarations(old);ck(tag+":declaration_count_exact",ds.length===od.length&&ds.length===(tag==="seventeenth"?87:53));
  for(let i=0;i<od.length;i++){ck(tag+":header:"+od[i].name,ds[i]?.header===od[i].header);if(!delta.groups.some(g=>g.name===od[i].name))ck(tag+":unchanged_declaration:"+od[i].name,ds[i]?.full===od[i].full);}
  const inc=ds.find(d=>d.name==="incoming_prefix");
  const unused=["hLW","hU"].filter(n=>new RegExp("\\("+n+"\\s*:").test(inc.header)&&!new RegExp("(^|[^A-Za-z0-9_'])"+n+"([^A-Za-z0-9_']|$)").test(inc.body));
  if(unused.length)freshFindings.push({target:tag,declaration:"incoming_prefix",unused,classification:"STATIC_ONLY_UNUSED_PRIVATE_PARAMETERS"});
  ck(tag+":no_native_or_current_approval_in_historical_target",target.independent_current_source_review===null&&target.object===null&&target.native_receipt===null&&target.admission===null);
  ck(tag+":audit_import_exact",eq(imports(a),[target.module]));
  ck(tag+":audit_full_endpoint",a.includes("exact "+target.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 }
 ck("finding:known_fifteenth_unfixed_pair",freshFindings.length===1&&freshFindings[0].target==="fifteenth"&&eq(freshFindings[0].unused,["hLW","hU"]));
 const s17=targets.find(t=>t.id==="seventeenth"),s15=targets.find(t=>t.id==="fifteenth"),ss=files[s17.source.file],cs=J(s17.contract),ct=J(s15.contract);
 ck("inheritance:entire_current_fifteenth_source_type",cs.retained_source_type===ct.complete_source_type);
 ck("inheritance:entire_current_fifteenth_literal_type",cs.retained_literal_type===ct.complete_literal_audit_type);
 const bd=J("original/seventeenth/EXACT_SOURCE_DELTA.json");let bf=files["original/seventeenth/SourceBeforeBinderCorrection.lean.txt"],bi=files[s17.original.source.file];
 for(const g of bd.groups){ck("binder:unique_old",once(bf,g.old));ck("binder:unique_new",once(bi,g.new));ck("binder:names_only",g.old.replace("(hLW :","(_hLW :").replace("(hU :","(_hU :")===g.new);bf=bf.replace(g.old,g.new);bi=bi.replace(g.new,g.old);}
 ck("binder:whole_forward",bf===files[s17.original.source.file]);ck("binder:whole_inverse",bi===files["original/seventeenth/SourceBeforeBinderCorrection.lean.txt"]);
 const closure=J("EXACT_SOURCE_CLOSURE.json"),input=J("INPUT_BINDINGS.json"),priorInput=J("reference/OriginalAccepted47Inputs.json"),priorClosure=J("original/seventeenth/EXACT_SOURCE_CLOSURE.json");
 ck("inputs:47_count",input.accepted_records.length===47&&input.accepted_inputs===47);
 for(const k of ["accepted_records","accepted_provider_maps","original45_spec"])ck("inputs:unchanged_original47:"+k,eq(input[k],priorInput[k]));
 ck("inputs:original45_manifest",J("authority/ORIGINAL_INPUT_SPEC45.json").imports.length===45);
 ck("inputs:original45_records_exact",eq(input.accepted_records.slice(0,45),J("authority/ORIGINAL_INPUT_SPEC45.json").imports));
 ck("inputs:no_old_recompile",input.original47_recompile===0&&input.old_proof_replay===0&&input.new_source_execution===0);
 const sourceBodies={};
 for(const r of input.accepted_records){
  const b=closure.accepted_source_bindings[r.module];ck("accepted:"+r.module+":binding",!!b);
  if(!b)continue;fp(b.file,b,"accepted:"+r.module);
  ck("accepted:"+r.module+":original_source_sha",b.sha256===r.source.sha256&&b.bytes===r.source.bytes);
  ck("accepted:"+r.module+":object_exact_original",eq(r.object,priorInput.accepted_records.find(x=>x.module===r.module)?.object));
  sourceBodies[r.module]=files[b.file];
 }
 ck("closure:54_90_5",closure.nodes===54&&closure.project_edges===90&&closure.standard_edges===5&&Object.keys(closure.graph).length===54);
 ck("closure:47_5_2",closure.accepted_inputs===47&&closure.pending_dependencies===5&&closure.repaired_targets===2);
 ck("closure:topology_unchanged",eq(closure.graph,priorClosure.graph)&&eq(closure.edges,priorClosure.edges));
 for(const p of input.pending_dependencies){
  sourceBodies[p.module]=files[p.source.file];fp(p.source.file,p.source,"pending:"+p.module+":source");fp(p.audit.file,p.audit,"pending:"+p.module+":audit");
  ck("pending:"+p.module+":historical_nulls",p.object===null&&p.admission===null&&p.native_receipt===null&&p.current_source_review===null);
  const name=p.source.file.split("/")[1],review=JSON.parse(meta.fiveReviews["reviews/"+name+"/INDEPENDENT_SOURCE_REVIEW.json"]);
  ck("pending:"+p.module+":later_genuine_status",review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="d9e136349acd69b5fe62822f8d880e8873009590");
  for(const k of ["bytes","sha256","git_blob_sha1"])ck("pending:"+p.module+":later_review_source:"+k,review.source[k]===p.source[k]);
  for(const k of ["bytes","sha256","git_blob_sha1"])ck("pending:"+p.module+":later_review_audit:"+k,review.audit[k]===p.audit[k]);
  ck("pending:"+p.module+":later_review_scope",eq(review.exact_source_scope,{new_modules:1,endpoints:1}));
 }
 for(const t of targets)sourceBodies[t.module]=files[t.source.file];
 const edges=[];
 for(const [mod,body]of Object.entries(sourceBodies)){
  const im=imports(body);ck("closure:exact_imports:"+mod,eq(im,closure.graph[mod]));
  for(const dep of im){const kind=dep.startsWith("P196.")?"project":"standard";edges.push({from:mod,to:dep,kind});ck("closure:closed:"+mod+"->"+dep,kind==="standard"||own(sourceBodies,dep));}
 }
 const edgeKey=e=>e.from+"|"+e.to+"|"+e.kind;
 ck("closure:all_edges_exact",eq(edges.map(edgeKey).sort(),closure.edges.map(edgeKey).sort()));
 const visiting=new Set(),done=new Set();let cycle=false;
 function dfs(m){if(visiting.has(m)){cycle=true;return;}if(done.has(m))return;visiting.add(m);for(const d of closure.graph[m]||[])if(own(closure.graph,d))dfs(d);visiting.delete(m);done.add(m);}
 Object.keys(closure.graph).forEach(dfs);ck("closure:acyclic",!cycle&&done.size===54);
 const zeroModule="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail";
 ck("closure:exact_zero_tail_alias",files["reference/zero_tail/Source.lean.txt"]===sourceBodies[zeroModule]);
 for(const a of meta.apiBindings){fp(a.file,a.full_source,"API:provider:"+a.name);ck("API:header:"+a.name,once(files[a.file],a.header));ck("API:header_hash:"+a.name,H.fingerprint(a.header).sha256===a.header_identity.sha256);}
 ck("API:width_lower",files["reference/accepted_sources/P196/Foundations/LychrelDigitSums.lean"].includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 ck("source:width_not_new_premise",ss.includes("late_width_room V W L (actual_width_room t d L hcan hpal) hWV hLW"));
 ck("source:single_actual_incoming_witness",ss.includes("a, p, V, W, ha, hp, _hVold, hWV, hLW, hGrowA, hGrowP, hAP, hPU,"));
 ck("source:two_actual_incoming_joins",ss.includes("V W L hV hW hLW hA hP hU hGrowA hGrowP hAP hPU"));
 ck("source:all_future_constraints_actual",ss.includes("actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
 ck("source:raw_cases_exact",cs.conditional_raw_Q17_values.join(",")==="11,12,13,14,16"&&cs.new_conditional_exclusions.join(",")==="11,12,13,14");
 ck("source:no_original_tuple_deletion",cs.original_support_tuple_exclusions===0);
 ck("source:conditional_state_exact",eq(cs.forced_state,{U17:1,T17:3,R17:7,Q17:16,cU18:1,cT18:1,cR18:1,cQ17:1,B17:14,C17:9,cB18:1,cC18:0}));
 const priorReview=J("original/fifteenth/INDEPENDENT_SOURCE_REVIEW.json"),priorRB=J("original/fifteenth/INDEPENDENT_SOURCE_REVIEW_READBACK.json");
 ck("prior_fifteenth:real_review",priorReview.schema===1&&priorReview.status==="PASS_UNCOMPILED"&&priorReview.candidate.commit==="770b2bd53d30006e4d1825ddca47b01c1c2f854a");
 ck("prior_fifteenth:review_whole_readback",priorRB.review_commit==="b11d0bc60b39f893d669da432f0c46dbd01d7672"&&priorRB.source.sha256===s15.original.source.sha256);
 ck("prior_fifteenth:source_bound",priorReview.source.sha256===s15.original.source.sha256&&priorReview.audit.sha256===s15.audit.sha256);
 ck("prior_fifteenth:type_bound",priorReview.complete_source_type===ct.complete_source_type&&priorReview.complete_literal_audit_type===ct.complete_literal_audit_type);
 ck("prior_fifteenth:reviewer_role_disclosed",priorReview.reviewer.agent==="/root/audit_existing");
 const failure=J("original_failure/ROOT_NATIVE_FAILURE.json"),run=J("original_failure/run.json");
 ck("failure:honest_failed_original",failure.status==="AUTHENTICATED_NATIVE_FAILURE_NO_NEW_ACCEPTANCE");
 ck("failure:only_first_target_stage",run.stages?.length===1&&run.targets?.length===0);
 ck("failure:all_six_current_target_native_zero",final.targets.every(t=>t.native_receipt===null&&t.object===null));
 ck("author:exact_current_report",meta.authorReproduction.whole_report_exact&&meta.authorReproduction.checks===386&&meta.authorReproduction.failed.length===0);
 ck("external:later_five_review_raw_parent",meta.fiveReviewRaw.sha==="bb9d2a047f0f15ec94fe71f1cf6447a0943adf7b"&&meta.fiveReviewRaw.parents[0].sha==="d9e136349acd69b5fe62822f8d880e8873009590");
 ck("external:author_readback_candidate",meta.authorReadback.candidate===meta.identity.candidate&&meta.authorReadback.packet_tree===meta.identity.packet);
 ck("finding:primary_linter_exact",H.fingerprint(meta.linter).git_blob_sha1==="e000e700528c86c3e31238e9185baddc8c5a2042"&&meta.linter.includes('if s.startsWith "_" then return true'));
 const failed=checks.filter(x=>!x.passed);return{schema:1,status:failed.length?"FAIL_DATA":freshFindings.length?"BLOCKED_STATIC_FINDING":"PASS_UNCOMPILED",check_count:checks.length,failed_count:failed.length,checks,findings:freshFindings,qualification:"Pure DATA verification plus separately recorded full mathematical/source reading. No Lean, linter, model, controller, original-provider or ref execution."};
}