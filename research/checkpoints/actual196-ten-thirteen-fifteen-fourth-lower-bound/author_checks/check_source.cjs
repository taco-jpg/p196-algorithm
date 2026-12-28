"use strict";
const typeTools=(()=>{const module={exports:{}};
function declarations(body){
 const m=[...body.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)];
 return m.map((x,i)=>{let s=body.slice(x.index,i+1<m.length?m[i+1].index:body.length);
 s=s.split(/\n(?:\/--|\/-!|end |#print )/)[0].trimEnd();
 return {name:x[3],private:!!x[1],kind:x[2],text:s};});
}
function extract(body,audit,moduleName){
 const out={endpoints:[],full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{}};
 const publicMatches=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(publicMatches.length!==examples.length)throw Error("Public/example count mismatch");
 publicMatches.forEach((m,i)=>{
  const name=moduleName+"."+m[1],raw=body.slice(m.index+m[0].length,body.indexOf(":=",m.index));
  const em=examples[i],eraw=audit.slice(em.index+em[0].length,audit.indexOf(":=",em.index));
  const eb=audit.slice(audit.indexOf(":=",em.index),i+1<examples.length?examples[i+1].index:audit.indexOf("#print",em.index));
  const call=eb.match(/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/);
  const args=[...raw.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(v=>v[1].trim().split(/\s+/));
  out.endpoints.push(name);out.raw_public_types[name]=raw;out.raw_expanded_types[name]=eraw;
  out.full_public_types[name]=raw.trim();out.full_expanded_types[name]=eraw.trim();
  out.argument_order[name]=args;out.explicit_argument_counts[name]=args.length;
  out.calls[name]=call?{name:call[1],args:call[2].trim().split(/\s+/)}:null;
 });return out;
}
module.exports={declarations,extract};

return module.exports;})();
function run(records,H){
 const checks=[],ck=(id,ok)=>checks.push({id,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const refs=Object.fromEntries(records.map(r=>[r.id,r])),get=id=>{if(!refs[id])throw Error("Missing "+id);return refs[id].content;};
 for(const r of records){const p=H(r.content);ck("whole-input-pin:"+r.id,r.complete===true&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob===p.git_blob);}
 ck("sixteen-complete-inputs",records.length===16&&Object.keys(refs).length===16);
 const source=get("source"),audit=get("audit"),api=JSON.parse(get("api")),deps=JSON.parse(get("dependencies")),prov=JSON.parse(get("provenance")),status=JSON.parse(get("status")),binding=JSON.parse(get("binding")),construction=JSON.parse(get("construction"));
 const moduleName="P196.Actual196NongrowthAdjacency.TenThirteenFifteenFourthLowerBound",current="f7f687aac6e6c46c6e9e6b0632a741e92f552b49",prefix="research/checkpoints/actual196-ten-thirteen-fifteen-fourth-lower-bound";
 const types=typeTools.extract(source,audit,moduleName),ds=typeTools.declarations(source),by=Object.fromEntries(ds.map(d=>[d.name,d]));
 ck("one-explicit-imported-type",types.endpoints.length===1&&api.explicit_imported_types===1&&binding.explicit_imported_types===1);
 ck("actual-source-and-audit-origins",api.source_origin===current&&api.audit_origin===current&&binding.source_origin===current&&binding.audit_origin===current&&binding.reviewed_commit===current);
 for(const [id,p] of [["source",api.source],["audit",api.audit]]){ck("full-pin:"+id,p.bytes===H(get(id)).bytes&&p.sha256===H(get(id)).sha256&&p.git_blob===H(get(id)).git_blob);ck("actual-binding-pin:"+id,eq(p,binding[id]));}
 ck("exact-source-audit-paths",api.source.path===prefix+"/sources/TenThirteenFifteenFourthLowerBound.lean.txt"&&api.audit.path===prefix+"/sources/ImportedAudit.lean.txt");
 for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){ck("complete-current-api:"+key,eq(api[key],types[key]));ck("complete-actual-binding:"+key,eq(binding[key],types[key]));}
 const name=moduleName+".actual196_ten_thirteen_fifteen_fourth_ge_seventeen",raw=types.raw_public_types[name],body=by.actual196_ten_thirteen_fifteen_fourth_ge_seventeen.text;
 ck("expected-single-endpoint",types.endpoints[0]===name);
 ck("raw214-eight-callers",H(raw).bytes===214&&types.explicit_argument_counts[name]===8&&eq(types.argument_order[name],["k","W","d","hcanon","hW","h0","h1","h2"]));
 ck("exact-third15-fourth17-public",raw.includes("(h2 : columnSum d W 2 = 15)")&&raw.trimEnd().endsWith("17 ≤ columnSum d W 3"));
 ck("no-fourth-or-clock-premise",!raw.includes("(h3")&&!raw.includes("(hk")&&raw.includes("(hW : 5 ≤ W)")&&!raw.slice(0,raw.lastIndexOf(":")).includes("columnSum d W 3"));
 ck("full-audit-type-exact",raw===types.raw_expanded_types[name]);
 ck("source-and-audit-print",source.includes("#print axioms "+name)&&audit.includes("#print axioms "+name));
 ck("three-exact-imports",eq(source.split("\n").filter(l=>l.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction"]));
 ck("imports-equal-dependencies",eq(deps.imports,source.split("\n").filter(l=>l.startsWith("import "))));
 ck("no-admission-or-unavailable-tactics",!/\bsorry\b|\badmit\b|^\s*axiom\s|\bby_contra\b|\bnorm_num\b/m.test(source));
 const groupIds=["chain-source","seven-source","clock-source"];
 ck("three-literal-donor-groups",prov.literal_helper_groups.length===3&&eq(prov.literal_helper_groups.map(g=>g.count),[20,3,1])&&prov.literal_helper_count===24);
 prov.literal_helper_groups.forEach((g,i)=>{
  const r=refs[groupIds[i]],dmap=Object.fromEntries(typeTools.declarations(r.content).map(d=>[d.name,d]));
  ck("whole-donor-source:"+groupIds[i],g.source.ref===r.ref&&g.source.path===r.path&&g.source.git_blob===H(r.content).git_blob&&g.count===g.helpers.length&&g.new_mathematical_credit===0);
  for(const h of g.helpers)ck("literal-private-donor:"+h.name,by[h.name]?.private===true&&by[h.name]?.text===dmap[h.name]?.text&&h.bytes===H(by[h.name].text).bytes&&h.git_blob===H(by[h.name].text).git_blob&&h.sha256===H(by[h.name].text).sha256);
 });
 for(const [i,id] of [[0,"chain-review"],[1,"seven-genuine"]]){const g=prov.literal_helper_groups[i],r=refs[id],q=JSON.parse(r.content);ck("held-donor-genuine:"+id,g.genuine.ref===r.ref&&g.genuine.path===r.path&&g.genuine.git_blob===H(r.content).git_blob&&q.status==="SOURCE_API_PASS_NATIVE_PENDING"&&q.source_origin===g.source.ref);}
 ck("twenty-eight-declarations",ds.length===28&&ds.filter(d=>!d.private).length===1);
 ck("four-new-declarations",prov.new_declarations.length===4&&prov.new_scalar_theorems===0);
 for(const d of prov.new_declarations)ck("new-body-pin:"+d.name,by[d.name]?.text!==undefined&&d.git_blob===H(by[d.name].text).git_blob&&d.bytes===H(by[d.name].text).bytes);
 const baseline=Object.fromEntries(typeTools.declarations(get("seven-source")).map(d=>[d.name,d]));
 ck("template-authority",construction.baseline.ref===refs["seven-source"].ref&&construction.baseline.path===refs["seven-source"].path&&construction.baseline.git_blob===H(get("seven-source")).git_blob&&construction.new_source_pin.git_blob===H(source).git_blob);
 ck("three-profile-one-public-pairs",construction.profile_pairs.length===3&&construction.public_pair.new_name==="actual196_ten_thirteen_fifteen_fourth_ge_seventeen");
 let frames=0;
 for(const p of [...construction.profile_pairs,construction.public_pair]){
  ck("whole-old-template:"+p.old_name,p.old===baseline[p.old_name]?.text&&eq(p.old_pin,H(p.old)));
  ck("whole-current-template:"+p.new_name,p.new===by[p.new_name]?.text&&eq(p.new_pin,H(p.new)));
  let f=p.old,b=p.new;
  p.frames.forEach((fr,j)=>{ck("unique-forward-frame:"+p.new_name+":"+j,f.split(fr.old).length===2);f=f.replace(fr.old,fr.new);frames++;});
  [...p.frames].reverse().forEach((fr,j)=>{ck("unique-inverse-frame:"+p.new_name+":"+j,b.split(fr.new).length===2);b=b.replace(fr.new,fr.old);});
  ck("complete-forward-inverse:"+p.new_name,f===p.new&&b===p.old);
 }
 ck("twenty-eight-exact-template-frames",frames===28);
 const supplier=deps.consumed_public_supplier,supplierName="P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction.actual196_one_six_fourteen_fourth_ge_eight";
 const supplierTypes=typeTools.extract(get("chain-source"),get("chain-audit"),"P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction"),supplierReview=JSON.parse(get("chain-review"));
 ck("exact-public-supplier",supplier.name===supplierName&&supplier.explicit_callers===8);
 ck("supplier-current-source-authority",supplier.source_origin==="b749926e864b8a74ee7ebccce945805059757622"&&supplier.source_origin===refs["chain-source"].ref&&supplier.source.git_blob===H(get("chain-source")).git_blob&&supplier.source.path===refs["chain-source"].path);
 ck("supplier-original-audit-authority",supplier.audit_origin==="52b3f378f8e5dbf507dbbb3ea7f7a0ece4ad601f"&&supplier.audit_origin===refs["chain-audit"].ref&&supplier.audit.git_blob===H(get("chain-audit")).git_blob&&supplier.audit.path===refs["chain-audit"].path);
 ck("supplier-current-genuine-authority",supplier.genuine.ref===refs["chain-review"].ref&&supplier.genuine.git_blob===H(get("chain-review")).git_blob&&supplierReview.source_origin===supplier.source_origin&&supplierReview.audit_origin===supplier.audit_origin&&supplierReview.source.path===supplier.source.path&&supplierReview.audit.path===supplier.audit.path);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ck("complete-consumed-supplier:"+key,eq(supplier[key][supplierName],supplierTypes[key][supplierName]));ck("genuine-consumed-supplier:"+key,eq(supplierReview[key][supplierName],supplierTypes[key][supplierName]));}
 ck("supplier-binding-complete",eq(binding.direct_public_supplier,supplier));
 const transitive=deps.transitive_supplier,transitiveReview=JSON.parse(get("incoming-review"));
 ck("current-transitive-sibling-binding",transitive.source_origin==="b749926e864b8a74ee7ebccce945805059757622"&&transitive.source_origin===transitiveReview.source_origin&&transitive.audit_origin===transitiveReview.audit_origin&&eq(transitive.source,transitiveReview.source)&&eq(transitive.audit,transitiveReview.audit)&&transitive.genuine.ref===refs["incoming-review"].ref&&transitive.genuine.git_blob===H(get("incoming-review")).git_blob);
 ck("transitive-module-import-real",get("chain-source").includes("import "+transitive.module)&&deps.supplier_transitive_unaccepted_imports.includes(transitive.module));
 ck("supplier-status-not-upgraded",supplier.native_acceptance===false&&transitive.native_acceptance===false&&deps.native_acceptance===false&&deps.direct_unaccepted_imports.length===1&&deps.direct_unaccepted_imports[0]==="P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction");
 ck("copied-donors-not-imports",deps.copied_helpers_are_not_Lean_imports===true&&deps.stronger_seven_module_imported===false&&deps.fourth17_module_imported===false&&deps.general_six_module_imported===false);
 const p=by.incoming_ten_thirteen_fifteen_small_profile.text,q=by.incoming_five_six_seventeen_small_profile.text,r=by.incoming_two_thirteen_eight_small_profile.text;
 ck("first-third15-selects17-with-high1",p.includes("NgCell (p 2) 0 1 15")&&p.includes("ng_zero_one_fifteen _ _ _ hcell2")&&p.includes("p 2 = 17 ∧ p 3 ≤ 17")&&p.includes("carry p (L-3) = 1"));
 ck("first-growing-excluded",p.includes("False.elim (growing_ten_thirteen_impossible p L ha _hL hg h0 h1)"));
 ck("first-fourth-bound16-to17",p.includes("nextColumns p L 3 ≤ 16")&&p.includes("NgCell (p 3) 1 1 (nextColumns p L 3)")&&p.includes("first_small_fourth _ _ _ _ h3 hcell3"));
 ck("second-third17-selects8-with-high0",q.includes("NgCell (p 2) 1 0 17")&&q.includes("ng_one_zero_seventeen _ _ _ hcell2")&&q.includes("p 2 = 8 ∧ p 3 ≤ 8")&&q.includes("carry p (L-3) = 0"));
 ck("second-growing-excluded",q.includes("growing_five_six_high_third_impossible p L ha _hL hg h0 h1 (by omega)"));
 ck("second-fourth-bound17-to8",q.includes("nextColumns p L 3 ≤ 17")&&q.includes("NgCell (p 3) 0 0 (nextColumns p L 3)")&&q.includes("second_small_fourth _ _ _ _ h3 hcell3"));
 ck("third-third8-selects14-with-high0",r.includes("NgCell (p 2) 0 1 8")&&r.includes("ng_zero_one_eight _ _ _ hcell2")&&r.includes("p 2 = 14 ∧ p 3 ≤ 3")&&r.includes("carry p (L-3) = 0"));
 ck("third-growing-excluded",r.includes("False.elim (growing_two_thirteen_impossible p L ha _hL hg h0 h1)"));
 ck("third-fourth-bound8-to3",r.includes("nextColumns p L 3 ≤ 8")&&r.includes("NgCell (p 3) 1 0 (nextColumns p L 3)")&&r.includes("third_small_fourth _ _ _ _ h3 hcell3"));
 const small=by.third_small_fourth.text;
 ck("third-bound-retains-binary-wrap-case",small.includes("a = 0 ∨ a = 1")&&small.includes("rcases ha01 with ha0 | ha1")&&small.includes("rw [ha0] at hl he")&&small.includes("rw [ha1] at hl he"));
 for(const [tag,x,low,high] of [["P",p,"[0,0,0,1]","[0,0,1,1]"],["Q",q,"[0,0,1,0]","[0,1,0,0]"],["R",r,"[0,0,0,1]","[0,0,1,0]"]]){ck("complete-low-vector:"+tag,x.includes("[carry p 0,carry p 1,carry p 2,carry p 3] = "+low));ck("complete-high-vector:"+tag,x.includes("[carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = "+high));}
 ck("all-three-actual-predecessors",body.includes("actual_predecessor k W d hk hcanon hW")&&body.includes("actual_predecessor (k-1) W p hkP hcanP hW")&&body.includes("actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"));
 for(const [tag,len] of [["P","L"],["Q","M"],["R","N"]]){ck("same-width-substitution:"+tag,body.includes("have h"+len+"W : "+len+" = W := by")&&body.includes("[nextWidth,if_pos hng"+tag+"] using hnext"+tag)&&body.includes("subst "+len));ck("full-actual-join-retained:"+tag,body.includes("hnext"+tag+",hjoin"+tag)&&body.includes("(hjoin"+tag+" 0 hfit0)")&&body.includes("(hjoin"+tag+" 1 hfit1)")&&body.includes("(hjoin"+tag+" 2 hfit2)"));}
 ck("strict-nested-clock-evidence",body.includes("positive_pred_strict k hk")&&body.includes("positive_pred_strict (k-1) hkP")&&body.includes("positive_pred_strict ((k-1)-1) hkQ"));
 ck("three-same-fourth-transports",body.includes("rw [hjoinP 3 hfit3]\n    exact hsmall")&&body.includes("rw [hjoinQ 3 hfit3]\n    exact hp3")&&body.includes("rw [hjoinR 3 hfit3]\n    exact hq3"));
 ck("exact-terminal-supplier-same-R",body.includes(supplierName+"\n      (((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2")&&body.includes("(Nat.le_trans hbound hr3)"));
 ck("closed-eight-versus-three-contradiction",body.includes("False.elim ((by decide : ¬ (8 : Nat) ≤ 3)"));
 ck("public-large-arm-preserved",body.includes("by_cases hlarge : 17 ≤ columnSum d W 3\n  · exact hlarge")&&body.includes("have hsmall : columnSum d W 3 ≤ 16 := by omega"));
 ck("root-and-template-credit",prov.root_preliminary_route_attributed===true&&prov.construction_template.new_statement_is_distinct===true&&prov.construction_template.old_source_modified===false);
 ck("no-new-scalar-consultation-claim",prov.limited_algebra_consultation===null&&prov.new_scalar_theorems===0);
 ck("eight-whole-core-bindings",binding.core_readbacks.length===8&&binding.core_readbacks.every(x=>x.ref===current&&x.whole_read===true)&&binding.actual_core_files.length===8&&binding.actual_core_files.every(x=>x.status==="added"));
 ck("pending-current-review-and-native",status.source_commit===current&&status.audit_commit===current&&status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_current_review==="PENDING"&&!status.native_acceptance&&!status.lean_executed);
 ck("no-old-suite-or-census",prov.old_suites_replayed===false&&prov.new_source_diagnostics_executed===0);
 ck("builder-only-correction-disclosed",prov.builder_corrections.length===1&&prov.builder_corrections[0].source_published_before_correction===false&&prov.builder_corrections[0].checks_executed_before_correction===0);
 ck("zero-restricted-operations",["original_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>status[k]===0));
 ck("complete-mathematics-and-dependency-notice",get("mathematics").includes("SAME R")&&get("mathematics").includes("b749")&&get("mathematics").includes("No fixed native batch"));
 return {schema:"p196-author-source-checks-v1",status:checks.every(c=>c.ok)?"AUTHOR_SOURCE_API_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,independent_review:false,native_acceptance:false,lean_executed:false,old_suites_replayed:false,scalar_diagnostics_executed:0};
}
module.exports={run};
