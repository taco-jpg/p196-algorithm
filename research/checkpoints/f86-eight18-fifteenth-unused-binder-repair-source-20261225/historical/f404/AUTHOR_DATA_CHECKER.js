function verifyLaterQuotientRepair(files,reuseRows,H){
 const checks=[],J=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,ok,details=null)=>{checks.push({name,passed:!!ok,details});};
 const fp=(s,r)=>{const f=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===f[k]);};
 const ts=J("TARGETS.json").targets,copy=J("COPY_PROPAGATION.json"),C=J("EXACT_SOURCE_CLOSURE.json"),I=J("INPUT_BINDINGS.json"),oldI=J("reference/OriginalAccepted47Inputs.json");
 const decls=s=>Array.from(s.matchAll(/^(?:private\s+)?(?:theorem|def|abbrev|instance|opaque)\s+([A-Za-z_][A-Za-z0-9_']*)[\s\S]*?(?=:=| where\b)/gm)).map(m=>({name:m[1],header:m[0]}));
 ck("exact_two_repaired_targets",ts.length===2);
 let spanCount=0;
 for(const t of ts){
  const s=files[t.source.file],old=files[t.original.source.file],a=files[t.audit.file],ty=J(t.contract),oty=J(t.original.types),D=J(t.delta);
  ck(t.id+":source_identity",fp(s,t.source));ck(t.id+":old_source_identity",fp(old,t.original.source));
  ck(t.id+":audit_identity",fp(a,t.audit));ck(t.id+":audit_exact_original",a===files[t.original.audit.file]);
  ck(t.id+":exact_three_groups",D.groups.length===3);spanCount+=D.groups.length;
  let forward=old,inverse=s;
  for(const g of D.groups){
   ck(t.id+":"+g.name+":single_old_span",forward.split(g.old).length===2);
   ck(t.id+":"+g.name+":single_new_span",inverse.split(g.new).length===2);
   ck(t.id+":"+g.name+":old_span_hash",fp(g.old,g.old_identity));
   ck(t.id+":"+g.name+":new_span_hash",fp(g.new,g.new_identity));
   const c=copy.helpers.find(x=>x.name===g.name);
   ck(t.id+":"+g.name+":same_demonstrated_helper",!!c&&c.old===g.old&&c.new===g.new);
   forward=forward.replace(g.old,g.new);inverse=inverse.replace(g.new,g.old);
   ck(t.id+":"+g.name+":explicit_quotient_cases",g.new.includes("have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1")&&g.new.includes("rw [hlow] at h")&&g.new.includes("rw [hquot] at h"));
  }
  ck(t.id+":whole_forward_exact",forward===s);ck(t.id+":whole_inverse_exact",inverse===old);
  for(const k of ["module","endpoint","original_binders","original_premises","conclusion_implications","new_premises","public_telescope","complete_source_type","complete_literal_audit_type","retained_source_type","retained_literal_type","new_conditional"]){ck(t.id+":contract:"+k,eq(ty[k],oty[k]));}
  ck(t.id+":full_source_type_present",s.includes(ty.complete_source_type));
  ck(t.id+":full_literal_audit_type_present",a.includes(ty.complete_literal_audit_type));
  ck(t.id+":full_telescope_17_14_five",ty.original_binders===17&&ty.original_premises===14&&ty.conclusion_implications===5&&ty.new_premises===0);
  const short=t.endpoint.split(".").pop(),needle="theorem "+short;
  ck(t.id+":public_suffix_exact",old.includes(needle)&&s.slice(s.indexOf(needle))===old.slice(old.indexOf(needle)));
  const od=decls(old),nd=decls(s);ck(t.id+":declaration_count",od.length===nd.length);
  od.forEach((d,i)=>ck(t.id+":unchanged_header:"+d.name,!!nd[i]&&eq(d,nd[i])));
  ck(t.id+":imports_exact",eq(old.match(/^import .*$/gm),s.match(/^import .*$/gm)));
  ck(t.id+":options_exact",eq(old.match(/^set_option .*$/gm),s.match(/^set_option .*$/gm)));
  ck(t.id+":no_proof_bypass",!/\b(?:sorry|admit|native_decide)\b/.test(s));
  ck(t.id+":no_current_review_or_native_admission",t.independent_current_source_review===null&&t.object===null&&t.native_receipt===null&&t.admission===null);
 }
 ck("six_proof_spans",spanCount===6);
 ck("accepted_count_47",I.accepted_inputs===47&&oldI.accepted_inputs===47);
 for(const k of ["accepted_records","accepted_provider_maps","original45_spec"])ck("accepted_authority_exact:"+k,eq(I[k],oldI[k]));
 ck("five_pending_sources",I.pending_dependencies.length===5&&C.pending_source_bindings.length===5);
 for(const t of I.pending_dependencies){
  ck(t.module+":pending_source_exact",fp(files[t.source.file],t.source));
  ck(t.module+":pending_audit_exact",fp(files[t.audit.file],t.audit));
  ck(t.module+":no_pending_object_admission",t.object===null&&t.admission===null&&t.native_receipt===null&&t.current_source_review===null);
 }
 const oldC=J("original/seventeenth/EXACT_SOURCE_CLOSURE.json");
 ck("closure_topology_exact",eq(C.graph,oldC.graph)&&eq(C.edges,oldC.edges));
 ck("closure_54_90_5",Object.keys(C.graph).length===54&&C.edges.filter(e=>e.kind==="project").length===90&&C.edges.filter(e=>e.kind==="standard").length===5);
 ck("source_partition_47_5_2",C.accepted_inputs===47&&C.pending_dependencies===5&&C.repaired_targets===2);
 const rows=Object.values(C.accepted_source_bindings);
 ck("accepted_source_count",rows.length===47);
 for(const r of rows){
  const body=files[r.file],reuse=reuseRows.find(x=>x.path===r.file);
  ck("accepted_binding:"+r.file,typeof body==="string"?fp(body,r):!!reuse&&["bytes","sha256","git_blob_sha1","mode"].every(k=>reuse[k]===r[k]));
 }
 const se=ts.find(x=>x.id==="seventeenth"),ss=files[se.source.file],olds=files["original/seventeenth/SourceBeforeBinderCorrection.lean.txt"];
 const bd=J("original/seventeenth/EXACT_SOURCE_DELTA.json");
 ck("prior_binder_correction_preserved",ss.includes("(_hLW :")&&ss.includes("(_hU :")&&olds.includes("(hLW :")&&olds.includes("(hU :"));
 ck("prior_static_finding_preserved",typeof files["original/seventeenth/STATIC_FINDING.json"]==="string"&&!!bd);
 const failure=J("original_failure/ROOT_NATIVE_FAILURE.json"),log=files["original_failure/compile.log"],run=J("original_failure/run.json");
 ck("actual_failure_status_preserved",failure.status==="AUTHENTICATED_NATIVE_FAILURE_NO_NEW_ACCEPTANCE");
 ck("actual_compile_log_exact",fp(log,copy.origin.failure_compile_log));
 ck("actual_failed_sites_preserved",log.includes("198")&&log.includes("216")&&log.includes("222")&&log.includes("228"));
 ck("actual_failure_run_body_present",typeof run==="object"&&!!run);
 const inputMap=J("DATA_INPUT_BINDINGS.json").files;
 for(const r of inputMap)ck("complete_data_input:"+r.path,typeof files[r.path]==="string"&&fp(files[r.path],r));
 const bad=checks.filter(c=>!c.passed);
 return {schema:1,status:bad.length?"FAIL":"PASS_DATA_ONLY",check_count:checks.length,failed_count:bad.length,checks,qualification:"Pure text, hash, JSON and graph inspection only. No source/model/native program was executed and no independent approval is asserted."};
}
