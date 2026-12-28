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
 ck("fifteen-complete-inputs",records.length===15&&Object.keys(refs).length===15);
 const source=get("source"),audit=get("audit"),api=JSON.parse(get("api")),deps=JSON.parse(get("dependencies")),prov=JSON.parse(get("provenance")),status=JSON.parse(get("status")),binding=JSON.parse(get("binding"));
 const moduleName="P196.Actual196NongrowthAdjacency.TenThirteenSixObstruction",current="81c6ab5522b84f60b663ec048c6ff7aa9d324a4c",types=typeTools.extract(source,audit,moduleName),ds=typeTools.declarations(source),byName=Object.fromEntries(ds.map(d=>[d.name,d]));
 ck("one-explicit-imported-type",types.endpoints.length===1&&api.explicit_imported_types===1&&binding.explicit_imported_types===1);
 ck("actual-source-and-audit-origins",api.source_origin===current&&api.audit_origin===current&&binding.source_origin===current&&binding.audit_origin===current&&binding.reviewed_commit===current);
 ck("source-pin",api.source.bytes===H(source).bytes&&api.source.sha256===H(source).sha256&&api.source.git_blob===H(source).git_blob);
 ck("audit-pin",api.audit.bytes===H(audit).bytes&&api.audit.sha256===H(audit).sha256&&api.audit.git_blob===H(audit).git_blob);
 ck("exact-source-audit-paths",api.source.path==="research/checkpoints/actual196-ten-thirteen-six-obstruction/sources/TenThirteenSixObstruction.lean.txt"&&api.audit.path==="research/checkpoints/actual196-ten-thirteen-six-obstruction/sources/ImportedAudit.lean.txt"&&eq(api.source,binding.source)&&eq(api.audit,binding.audit));
 for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){ck("complete-current-api:"+key,eq(api[key],types[key]));ck("complete-actual-binding:"+key,eq(binding[key],types[key]));}
 const name=moduleName+".actual196_ten_thirteen_six_impossible",raw=types.raw_public_types[name],body=byName.actual196_ten_thirteen_six_impossible.text;
 ck("expected-single-endpoint",types.endpoints[0]===name);
 ck("raw-type196-and-eight-callers",H(raw).bytes===196&&types.explicit_argument_counts[name]===8&&eq(types.argument_order[name],["k","W","d","hcanon","hW","h0","h1","h2"]));
 ck("no-fourth-column-or-clock-premise",!raw.includes("(h3")&&!raw.includes("columnSum d W 3")&&!raw.includes("(hk")&&raw.includes("(hW : 5 ≤ W)")&&raw.trimEnd().endsWith("False"));
 ck("full-audit-type-exact",raw===types.raw_expanded_types[name]);
 ck("source-and-audit-print",source.includes("#print axioms "+name)&&audit.includes("#print axioms "+name));
 ck("three-exact-imports",eq(source.split("\n").filter(l=>l.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"]));
 ck("no-admission-or-unavailable-tactics",!/\bsorry\b|\badmit\b|^\s*axiom\s|\bby_contra\b|\bnorm_num\b/m.test(source));
 const donor=typeTools.declarations(get("task49-source")),donorMap=Object.fromEntries(donor.map(d=>[d.name,d]));
 ck("eighteen-whole-Task49-donors",prov.literal_helper_donor.count===18&&prov.literal_helper_donor.helpers.length===18&&prov.literal_helper_donor.ref===refs["task49-source"].ref&&prov.literal_helper_donor.git_blob===H(get("task49-source")).git_blob);
 for(const h of prov.literal_helper_donor.helpers){const d=byName[h.name],old=donorMap[h.name];ck("literal-private-donor:"+h.name,d?.text===old?.text&&h.git_blob===H(d.text).git_blob&&h.bytes===H(d.text).bytes);}
 ck("pinned-Task49-genuine-reference",prov.literal_helper_donor.genuine.ref===refs["task49-review"].ref&&prov.literal_helper_donor.genuine.git_blob===H(get("task49-review")).git_blob&&prov.literal_helper_donor.new_mathematical_credit===0);
 const clock=typeTools.declarations(get("clock-source")).find(d=>d.name==="positive_pred_strict");
 ck("literal-pure-clock-helper",byName.positive_pred_strict.text===clock.text&&prov.literal_clock_helper.declaration_pin.git_blob===H(clock.text).git_blob&&prov.literal_clock_helper.source_pin.git_blob===H(get("clock-source")).git_blob);
 ck("twenty-four-declarations",ds.length===24&&ds.filter(d=>!d.private).length===1);
 ck("five-new-declarations",prov.new_declarations.length===5);
 for(const d of prov.new_declarations)ck("new-body-pin:"+d.name,byName[d.name]?.text!==undefined&&d.git_blob===H(byName[d.name].text).git_blob&&d.bytes===H(byName[d.name].text).bytes);
 const supplier=deps.consumed_public_supplier,supplierName="P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven";
 const supplierTypes=typeTools.extract(get("task30-source"),get("task30-audit"),"P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"),supplierReview=JSON.parse(get("task30-review"));
 ck("exact-public-supplier",supplier.name===supplierName&&supplier.explicit_callers===8);
 ck("supplier-source-authority",supplier.source_origin===refs["task30-source"].ref&&supplier.source.git_blob===H(get("task30-source")).git_blob&&supplier.source.path===refs["task30-source"].path);
 ck("supplier-original-audit-authority",supplier.audit_origin===refs["task30-audit"].ref&&supplier.audit.git_blob===H(get("task30-audit")).git_blob&&supplier.audit.path===refs["task30-audit"].path);
 ck("supplier-genuine-authority",supplier.genuine.ref===refs["task30-review"].ref&&supplier.genuine.git_blob===H(get("task30-review")).git_blob&&supplierReview.source_origin===supplier.source_origin&&supplierReview.audit_origin===supplier.audit_origin);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ck("complete-consumed-supplier:"+key,eq(supplier[key][supplierName],supplierTypes[key][supplierName]));ck("genuine-consumed-supplier:"+key,eq(supplierReview[key][supplierName],supplierTypes[key][supplierName]));}
 ck("supplier-binding-complete",eq(binding.direct_public_supplier,supplier));
 ck("supplier-status-not-upgraded",supplier.native_acceptance===false&&deps.native_acceptance===false&&deps.direct_unaccepted_imports.length===1&&deps.supplier_transitive_unaccepted_imports.includes("P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming"));
 ck("copied-donors-not-imports",deps.copied_helpers_are_not_Lean_imports===true&&deps.Task49_module_imported===false&&deps.fourth17_module_imported===false);
 const p=byName.incoming_ten_thirteen_six_profile.text,q=byName.incoming_five_six_thirteen_bounded_profile.text,r=byName.incoming_two_thirteen_six_bounded_profile.text,s=byName.ng_one_zero_output_le_four.text;
 ck("first-profile-has-no-fourth-premise",!p.split(":= by")[0].includes("(h3")&&p.includes("p 3 ≤ 9"));
 ck("first-growing-alternative-excluded",p.includes("exact growing_ten_thirteen_impossible p L ha hL hg h0 h1"));
 ck("first-fourth-bound-uses-same-high-transition",p.includes("have hback3 := high_transition p L 3 ha")&&p.includes("carry p (L-3) = (p 3+carry p (L-4))/10")&&p.includes("rw [hh3] at hback3"));
 ck("second-growing-alternative-excluded",q.includes("exact growing_five_six_high_third_impossible p L ha hL hg h0 h1"));
 ck("second-third-cell-reuses-existing-family",q.includes("ng_one_zero_thirteen_seventeen _ _ _ 0 (by decide)"));
 ck("second-fourth-bound-retains-arbitrary-output",q.includes("ng_zero_zero _ (nextColumns p L 3) _ _")&&q.includes("nextColumns p L 3 ≤ 9")&&q.includes("p 3 ≤ 4"));
 ck("third-growing-alternative-excluded",r.includes("exact growing_two_thirteen_impossible p L ha hL hg h0 h1"));
 ck("third-fourth-bound-consumes-small-output",r.includes("nextColumns p L 3 ≤ 4")&&r.includes("ng_one_zero_output_le_four _ _ _ _ h3")&&r.includes("p 3 ≤ 1"));
 ck("new-small-output-cases-retain-wrap",s.includes("NgCell x 1 0 y a b")&&s.includes("hy : y ≤ 4")&&s.includes("a = 0 ∨ a = 1")&&s.includes("rcases haCases with ha0 | ha1")&&s.includes("apply False.elim\n    rw [ha1] at hl he"));
 ck("all-three-actual-predecessors",body.includes("actual_predecessor k W d hk hcanon hW")&&body.includes("actual_predecessor (k-1) W p hkp hcanP hW")&&body.includes("actual_predecessor ((k-1)-1) W q hkq hcanQ hW"));
 for(const tag of ["P","Q","R"]){ck("same-width-substitution:"+tag,body.includes("have h"+tag+"W : L"+tag+" = W := by")&&body.includes("[nextWidth,h"+tag+"NG,if_pos rfl] using hnext"+tag)&&body.includes("subst L"+tag));ck("full-actual-join-retained:"+tag,body.includes("hnext"+tag+",hjoin"+tag)&&body.includes("(hjoin"+tag+" 0")&&body.includes("(hjoin"+tag+" 1")&&body.includes("(hjoin"+tag+" 2"));}
 ck("strict-nested-clock-evidence",body.includes("positive_pred_strict k hk")&&body.includes("positive_pred_strict (k-1) hkp")&&body.includes("positive_pred_strict ((k-1)-1) hkq"));
 ck("same-fourth-bound-transports",body.includes("rw [hjoinQ 3 (by omega)]\n    exact hP3")&&body.includes("rw [hjoinR 3 (by omega)]\n    exact hQ3"));
 ck("exact-terminal-supplier-same-R",body.includes(supplierName+"\n      (((k-1)-1)-1) W r hcanR hW hR0 hR1 hR2")&&body.includes("(Nat.le_trans hbound hR3)"));
 ck("root-preliminary-route-attributed",prov.root_preliminary_route_attributed===true);
 ck("limited-consultation-qualified",prov.limited_algebra_consultation.agent==="Native117"&&prov.limited_algebra_consultation.source_review===false&&prov.limited_algebra_consultation.census===false);
 ck("seven-whole-core-bindings",binding.core_readbacks.length===7&&binding.core_readbacks.every(x=>x.ref===current&&x.whole_read===true)&&binding.actual_core_files.length===7);
 ck("pending-current-review-and-native",status.source_commit===current&&status.audit_commit===current&&status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_current_review==="PENDING"&&!status.native_acceptance&&!status.lean_executed);
 ck("no-old-suite-or-census",prov.old_suites_replayed===false&&prov.new_source_diagnostics_executed===0);
 ck("zero-restricted-operations",["original_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>status[k]===0));
 return {schema:"p196-author-source-checks-v1",status:checks.every(c=>c.ok)?"AUTHOR_SOURCE_API_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,independent_review:false,native_acceptance:false,lean_executed:false,old_suites_replayed:false,scalar_diagnostics_executed:0};
}
module.exports={run};
