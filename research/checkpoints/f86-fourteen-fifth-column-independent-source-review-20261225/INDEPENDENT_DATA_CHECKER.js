// Independent DATA-only source verifier. No Lean, model, native, project helper, network or ref operation.
function verifyFifthIndependent({files,evidence},H) {
 const checks=[],cache={};
 const add=(id,passed,detail)=>{const x={check:id,passed:!!passed};if(detail!==undefined)x.detail=detail;checks.push(x);};
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const body=p=>{if(typeof files[p]!=="string")throw Error("Missing complete body: "+p);return files[p];};
 const j=p=>JSON.parse(body(p));
 const pin=p=>cache[p]||(cache[p]=H.fingerprint(body(p)));
 const cp=r=>({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
 const rows=evidence.rows,actual=evidence.packet.tree,am=new Map(actual.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 add("candidate_commit",evidence.raw.sha==="50716550426330ad6ba890cdf3160c104632f531");
 add("candidate_tree",evidence.raw.tree.sha==="2c5d6a2bcd30e2a6e64826a4b9a45ca33c36f298");
 add("sole_parent",eq(evidence.raw.parents.map(r=>r.sha),["795cc5a12582f1ac10afba572dcd842db856470d"]));
 add("normal_commit_join",evidence.normal.sha===evidence.raw.sha && evidence.normal.tree.sha===evidence.raw.tree.sha);
 add("packet_untruncated",evidence.packet.truncated===false && actual.length===66);
 add("57_unique_paths",rows.length===57 && new Set(rows.map(r=>r.path)).size===57 && am.size===57 && Object.keys(files).length===57);
 add("exact_total_bytes",rows.reduce((n,r)=>n+r.bytes,0)===2334217);
 for(const r of rows){const a=am.get(r.path),f=pin(r.path);add("bytes:"+r.path,f.bytes===r.bytes);add("sha256:"+r.path,f.sha256===r.sha256);add("git:"+r.path,f.git_blob_sha1===r.git_blob_sha1);add("tree_blob:"+r.path,!!a&&a.sha===f.git_blob_sha1);add("tree_mode:"+r.path,!!a&&a.mode===r.mode&&r.mode==="100644");add("tree_size:"+r.path,!!a&&a.size===f.bytes);}
 const rebuilt=H.buildGitTree(rows,H);
 add("rebuilt_packet",rebuilt.sha===evidence.packet.sha&&rebuilt.sha==="f22597d9c9436e72374b59a3930ddd0f085f6013");
 for(const r of actual.filter(r=>r.type==="tree"))add("subtree:"+r.path,rebuilt.trees.some(t=>t.path===r.path&&t.sha===r.sha));
 const parts=["research","checkpoints","f86-fourteen-fifth-column-same-history-source-20261225"];let expected=evidence.raw.tree.sha;
 for(let i=0;i<3;i++){const t=evidence.ancestors[i],r=t.tree.find(x=>x.path===parts[i]);add("ancestor:"+i,t.sha===expected&&H.hashEntries(t.tree,H)===t.sha);add("ancestor_child:"+i,!!r&&r.type==="tree"&&r.mode==="040000");expected=r?.sha;}
 add("ancestor_packet",expected===rebuilt.sha);
 const prefix="research/checkpoints/f86-fourteen-fifth-column-same-history-source-20261225/";
 add("only53_additions",evidence.normal.files.length===53&&evidence.normal.files.every(x=>x.status==="added"&&x.filename.startsWith(prefix)));
 for(const r of evidence.normal.files){const p=r.filename.slice(prefix.length);add("added:"+p,am.get(p)?.sha===r.sha);}
 add("early4_exact",evidence.earlyRows.length===4&&evidence.earlyRows.every(r=>eq(cp(r),cp(pin(r.path)))));
 for(const file of ["INPUT_BINDINGS.json","BODY_BINDINGS.json","SOURCE_MANIFEST.json"]){const m=j(file);add("map_unique:"+file,new Set(m.files.map(r=>r.path)).size===m.files.length);add("map_count:"+file,m.files.length===({"INPUT_BINDINGS.json":54,"BODY_BINDINGS.json":55,"SOURCE_MANIFEST.json":56})[file]);for(const r of m.files)add("map:"+file+":"+r.path,eq(cp(r),cp(pin(r.path)))&&r.mode==="100644");}
 const sp="OuterElevenTenEightSeventeenFourteenFifthColumnSupport.lean",ap="AUDIT_OuterElevenTenEightSeventeenFourteenFifthColumnSupport.lean",source=body(sp),audit=body(ap),c=j("CURRENT_ENDPOINT_CONTRACT.json"),pt=j("PUBLIC_TYPES.json"),delta=j("PUBLIC_TYPE_DELTA.json"),old=j("pending/Pruning/CURRENT_ENDPOINT_CONTRACT.json");
 add("source_fixed",pin(sp).bytes===35935&&pin(sp).sha256==="80181fa617107aec798e75da3085a183b3a7bdb1b03073e7e2c1fda22fafc7b7");
 add("audit_fixed",pin(ap).bytes===8276&&pin(ap).sha256==="766c6317529d295aed36bf0f8972da80b79152f817675e93e26a843cda488c90");
 const name="actual196_0001000_ten_eight_seventeen_fourteen_fifth_column_support",start=source.indexOf("theorem "+name)+8+name.length,end=source.indexOf(" := by",start),st=source.slice(start,end),as=audit.indexOf("example")+7,at=audit.slice(as,audit.indexOf(" :=",as)),telescope=st.slice(0,st.indexOf("\n    columnSum d L 4"));
 add("extracted_source_type",start>name.length&&end>start&&st===c.literal_type&&st===pt.source_type);
 add("extracted_audit_type",as>6&&at===c.audit_literal_type&&at===pt.audit_literal_type);
 add("type_initial_LF",st.startsWith("\n")&&at.startsWith("\n"));
 add("source_type_hash",H.fingerprint(st).sha256===c.literal_type_sha256);
 add("audit_type_hash",H.fingerprint(at).sha256===c.audit_literal_type_sha256);
 add("original_telescope",telescope===c.public_telescope&&telescope===old.public_telescope&&telescope===pt.public_telescope);
 let depth=0,groups=[],a=-1;for(let i=0;i<telescope.length;i++){if(telescope[i]==="("){if(depth===0)a=i;depth++;}if(telescope[i]===")"){depth--;if(depth===0)groups.push(telescope.slice(a,i+1));}}
 const names=groups.map(x=>x.slice(1,x.indexOf(":")).trim());
 add("17_binders",groups.length===17&&eq(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 add("14_premises",names.filter(x=>x.startsWith("h")).length===14&&c.original_premises===14);
 const impl="\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
 add("five_conclusion_implications",st.slice(telescope.length).startsWith(impl)&&at.slice(telescope.length).startsWith(impl)&&c.conclusion_implications===5);
 add("no_extra_premise",c.additional_public_premises===0&&eq(c.exact_source_scope,{new_modules:1,endpoints:1}));
 const cut=t=>{const i=t.indexOf("\n    (\n");return{lead:t.slice(0,i),tail:t.slice(i)};},os=cut(old.literal_type),oa=cut(old.audit_literal_type);
 add("whole_prior_source_retained",st===os.lead+"\n    ("+os.tail+"\n    ) ∧\n"+delta.new_conjunct);
 add("whole_prior_audit_retained",at===oa.lead+"\n    ("+oa.tail+"\n    ) ∧\n"+delta.new_conjunct);
 add("prior_source_delta",os.tail===delta.old_source_conclusion);
 add("prior_audit_delta",oa.tail===delta.old_expanded_audit_conclusion);
 add("new_conjunct_literal",st.endsWith(delta.new_conjunct)&&at.endsWith(delta.new_conjunct));

 add("single_source_import",eq(source.match(/^import .+$/gm),["import "+old.module]));
 add("single_audit_import",eq(audit.match(/^import .+$/gm),["import "+c.module]));
 add("audit_endpoint_application",audit.includes("@"+c.endpoint)||audit.includes(c.endpoint));
 add("single_public_theorem",source.match(/^theorem /gm)?.length===1&&c.endpoint===c.module+"."+name);
 add("source_axiom_marker",eq(source.match(/^#print axioms .+$/gm),["#print axioms "+name]));
 add("audit_axiom_marker",audit.match(/^#print axioms .+$/gm)?.length===1);
 add("no_proof_escape",!/(?:\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b)/.test(source));
 add("exact_options",eq(source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"]));
 const declarations=[...source.matchAll(/^(private theorem|theorem) (\w+)/gm)];
 add("21_declarations",declarations.length===21&&declarations.filter(x=>x[1]==="private theorem").length===20);
 function decl(text,name){const start=text.indexOf("private theorem "+name);if(start<0)return null;const re=/\n(?:private theorem|theorem|\/--|#print axioms|end )/g;re.lastIndex=start+1;const m=re.exec(text);return text.slice(start,m?m.index:undefined).trimEnd()+"\n";}
 const copies=j("COPIED_PRIVATE_SPANS.json");
 add("16_whole_copies",copies.spans.length===16&&new Set(copies.spans.map(r=>r.name)).size===16);
 for(const r of copies.spans){const provider=body(r.provider_file),x=decl(source,r.name),y=decl(provider,r.name);add("copy_decl:"+r.name,x===r.body&&x===y);add("copy_pin:"+r.name,eq(cp(H.fingerprint(x)),cp(r)));add("copy_provider:"+r.name,eq(cp(pin(r.provider_file)),r.provider));add("copy_unique:"+r.name,source.split(r.body).length===2&&provider.split(r.body).length===2);add("copy_offsets:"+r.name,H.fingerprint(source.slice(0,source.indexOf(r.body))).bytes===r.target_utf8_offset&&H.fingerprint(provider.slice(0,provider.indexOf(r.body))).bytes===r.source_utf8_offset);}
 const adap=j("INCOMING_ADAPTATIONS.json");let groupCount=0;
 for(const r of adap.adaptations){const base=decl(body(adap.provider_file),r.prior),target=decl(source,r.name);let fwd=base;for(const[i,g]of r.groups.entries()){add("adapt_before:"+r.name+":"+i,fwd.split(g.before).length===2);fwd=fwd.replace(g.before,g.after);groupCount++;}add("adapt_forward:"+r.name,fwd===target);let inv=target;for(const[i,g]of[...r.groups].reverse().entries()){add("adapt_after:"+r.name+":"+i,inv.split(g.after).length===2);inv=inv.replace(g.after,g.before);}add("adapt_inverse:"+r.name,inv===base);}
 add("two_adaptations_nine_groups",adap.adaptations.length===2&&groupCount===9);
 const apis=j("API_BINDINGS.json").headers;add("10_api_headers",apis.length===10);
 for(const r of apis){const b=body(r.file);add("api_provider:"+r.name,eq(cp(pin(r.file)),r.provider));add("api_header:"+r.name,b.includes(r.header));add("api_pin:"+r.name,H.fingerprint(r.header).sha256===r.sha256);add("api_offset:"+r.name,H.fingerprint(b.slice(0,b.indexOf(r.header))).bytes===r.utf8_offset);}
 const fifty=j("authority/accepted_imports50.json"),idx=j("authority/ACCEPTED50_IDENTITY_INDEX.json"),current=j("authority/accepted_source_inputs51.json");
 add("old50_manifest_fixed",pin("authority/accepted_imports50.json").sha256==="c5ec103e5aad38791da7334dd22b0c47903c314d96afef91c49084f5ca1eab8b");
 add("old50_identity_fixed",pin("authority/ACCEPTED50_IDENTITY_INDEX.json").sha256==="c8de92d64c5317c3867b0f8d43ba087eb794b15d09c8056f2a5020945e340ec7");
 add("old50_records_exact",fifty.imports.length===50&&current.imports.length===51&&eq(current.imports.slice(0,50),fifty.imports));
 add("accepted51_unique",new Set(current.imports.map(r=>r.module)).size===51);
 for(const r of fifty.imports){const q=idx.imports.find(x=>x.module===r.module);add("accepted_source:"+r.module,!!q&&q.source.sha256===r.source.sha256&&q.source.bytes===r.source.bytes);add("accepted_object:"+r.module,!!q&&q.object.sha256===r.object.sha256&&q.object.bytes===r.object.bytes);add("accepted_imports:"+r.module,!!q&&eq(q.imports,r.imports));add("accepted_authority:"+r.module,!!r.original_acceptance&&typeof r.original_acceptance==="object");}
 const adm=j("authority/Third_ROOT_NATIVE_ACCEPTANCE.json"),res=j("NATIVE_ADMISSION_RESOLUTION.json"),t=adm.targets[0],r=current.imports[50];
 add("third_saved_locator",evidence.admissionLocator.sha256===pin("authority/Third_ROOT_NATIVE_ACCEPTANCE.json").sha256&&evidence.admissionLocator.git_blob_sha1===pin("authority/Third_ROOT_NATIVE_ACCEPTANCE.json").git_blob_sha1&&evidence.admissionLocator.ref==="d2bba2f512ddcb61104cb56683a7eb53519301fb");
 add("third_raw_commit",evidence.admissionRaw.sha===res.admission.commit&&evidence.admissionRaw.parents[0].sha===adm.original_selected_custody.commit);
 add("third_genuine_status",adm.schema===1&&adm.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&adm.targets.length===1);
 add("third_admission_scope",adm.admitted_scope.accepted_inputs===50&&adm.admitted_scope.new_modules===1&&adm.admitted_scope.new_endpoints===1&&adm.admitted_scope.native_stages===3);
 add("third_record",eq(r,res.accepted_record)&&r.module===t.module&&eq(r.imports,t.source_imports));
 add("third_source",eq(r.source,t.source)&&pin("accepted/Third/Source.lean.txt").sha256===t.source.sha256);
 add("third_audit",pin("accepted/Third/Audit.lean.txt").sha256===t.audit.sha256);
 add("third_object",r.object.bytes===t.object.bytes&&r.object.sha256===t.object.sha256&&r.object.git_blob_sha1===t.object.git_blob_sha1&&r.object.commit===adm.original_selected_custody.commit&&r.object.path===adm.original_selected_custody.root+"/"+t.object.file);
 add("third_mode_qualification",r.object.original_mode===420&&t.object.original_zip_mode===420&&t.object.mode==="100644");
 add("third_null_keys",t.trace_sha256===null&&t.canonical_replay_key===null&&r.original_acceptance.trace_sha256===null&&r.original_acceptance.canonical_replay_key===null);
 add("no_full_archive_inference",res.selected_custody.full_archive_custody===false&&r.original_acceptance.full_archive_custody===false);
 add("third_source_alias",body("accepted/Third/Source.lean.txt")===body("pending/Third/Source.lean.txt"));
 add("third_audit_alias",body("accepted/Third/Audit.lean.txt")===body("pending/Third/Audit.lean.txt"));
 const tr=j("pending/Third/INDEPENDENT_SOURCE_REVIEW.json");
 add("third_full_type_compatibility",tr.full_type===t.full_public_type&&tr.full_literal_type===t.full_audit_type);

 const closure=j("EXACT_SOURCE_CLOSURE.json"),graph=closure.graph,order=closure.topological_order;
 add("scope51_2_1",closure.accepted_inputs===51&&closure.pending_inputs===2&&closure.new_modules===1&&closure.endpoints===1);
 add("graph_union",eq(graph,{...closure.accepted_graph,...closure.pending_graph,...closure.target_graph}));
 add("accepted_graph51",eq(closure.accepted_graph,Object.fromEntries(current.imports.map(x=>[x.module,x.imports]))));
 add("54_unique_nodes",Object.keys(graph).length===54&&order.length===54&&new Set(order).size===54);
 let pe=0,se=0;for(const[m,imports]of Object.entries(graph)){add("node:"+m,order.includes(m));for(const d of imports){if(Object.hasOwn(graph,d)){pe++;add("project_edge:"+m+"=>"+d,order.indexOf(d)<order.indexOf(m));}else{se++;add("std_edge:"+m+"=>"+d,d==="Std");}}}
 add("90_project_5_Std",pe===90&&se===5&&closure.project_edges===90&&closure.standard_edges===5);
 const deps=j("PENDING_DEPENDENCIES.json").dependencies;add("two_pending",deps.length===2&&new Set(deps.map(x=>x.module)).size===2);
 for(const d of deps){const rr=j(d.genuine_source_review.file);add("pending_source:"+d.module,eq(cp(pin(d.source.file)),cp(d.source)));add("pending_audit:"+d.module,eq(cp(pin(d.audit.file)),cp(d.audit)));add("pending_review_pin:"+d.module,eq(cp(pin(d.genuine_source_review.file)),cp(d.genuine_source_review)));add("pending_review_candidate:"+d.module,rr.candidate.commit===d.source_commit&&rr.status==="PASS_UNCOMPILED"&&rr.source.sha256===d.source.sha256&&rr.audit.sha256===d.audit.sha256);add("pending_full_type:"+d.module,rr.full_type.startsWith("\n")&&rr.full_literal_type.startsWith("\n")&&rr.original_binders===17&&rr.original_premises===14&&rr.conclusion_implications===5);add("pending_no_native:"+d.module,d.native_acceptance===null&&d.object===null);add("pending_import:"+d.module,eq(body(d.source.file).split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),closure.pending_graph[d.module]));}
 const hist=j("pending/Pruning/PENDING_DEPENDENCIES.json"),supp=j("pending/Pruning/CURRENT_DEPENDENCY_REVIEW_SUPPLEMENT.json");
 add("historical_null",hist.dependencies[1].genuine_source_review===null&&supp.historical_fourth_review===null&&supp.historical_metadata_unchanged===true);
 add("later_fourth_review_separate",deps[0].genuine_source_review.commit===supp.fourth.review_commit);
 const prior=j("PRIOR_PACKET_BINDINGS.json");
 add("prior48_frozen_rows",prior.files.length===48&&eq(prior.files.map(x=>({path:x.path,...cp(x),mode:x.mode})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),evidence.prior48Rows));
 add("prior48_tree",H.buildGitTree(prior.files,H).sha===prior.packet_tree&&prior.packet_tree==="6834f699d1e724a5bc5cf47ccefd10b4eef1d9e1");
 const status=j("CURRENT_SOURCE_STATUS.json");
 add("current_uncompiled",status.independent_source_review===null&&status.native_acceptance===null&&status.new_object===null&&status.Lean_executions===0&&status.model_executions===0);
 const anchors={
 SAME_A:"NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha",
 SAME_P:"NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp",
 V_width:"have hV15 : 15 ≤ V := grand_width_fifteen",
 W_width:"have hW16 : 16 ≤ W := by omega",
 L_width:"have hL17 : 17 ≤ L := by omega",
 SAME_growth15:"hPU 15 (Nat.lt_trans (hPi 15 (by decide)) (Nat.lt_succ_self W))",
 nested_quotient_split:"have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega",
 quotient_rewrite:"all_goals rw [hquot] at he",
 low_U:"change (U 14 + carry U 14) / 10 = 0",
 low_T:"change (T U L 14 + carry (T U L) 14) / 10 = 0",
 high_U:"have hURec15 : 0 = (U 15 + carry U (L - 16)) / 10",
 high_T:"have hTRec15 : carry (T U L) (L - 15) =",
 high_R:"have hRRec15 : carry (R U L) (L - 15) =",
 retained_prior:"refine ⟨hOld, ?_⟩",
 actual_cut_instance:"physical_fifteenth_zero_cut (columnSum d L) L",
 final_Q_relation:"rw [ha0, hb, hc] at hQ14"};
 for(const[id,text]of Object.entries(anchors))add("paper_review_source_anchor:"+id,source.includes(text));
 add("whole_paper_review",evidence.mathematicalReview.whole_source_read===true&&evidence.mathematicalReview.whole_audit_read===true&&evidence.mathematicalReview.defects.length===0&&evidence.mathematicalReview.no_Lean_execution===true);
 add("author937_exact",evidence.authorReproduction.equal_to_saved===true&&evidence.authorReproduction.check_count===937&&evidence.authorReproduction.failed===0&&evidence.authorReproduction.saved_report.sha256===pin("AUTHOR_DATA_CHECKS.json").sha256);
 const coverage=evidence.coverage;
 add("coverage57",coverage.length===57&&new Set(coverage.map(r=>r.path)).size===57&&coverage.every(r=>eq(cp(r),cp(pin(r.path)))));
 add("no_execution",eq(evidence.execution,{Lean:0,model:0,native:0,controller:0,project_helper:0,original_provider:0,ref:0}));
 const failed=checks.filter(r=>!r.passed);
 return{schema:1,status:failed.length?"FAIL_INDEPENDENT_SOURCE_DATA":"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED",check_count:checks.length,failed:failed.length,checks,source:pin(sp),audit:pin(ap),source_literal_type:H.fingerprint(st),audit_literal_type:H.fingerprint(at),public_telescope:H.fingerprint(telescope),declaration_count:declarations.length,scope:{accepted:51,pending:2,new_modules:1,endpoints:1,nodes:54,project_edges:90,standard_edges:5},native_acceptance:null,control_approval:null};
}
