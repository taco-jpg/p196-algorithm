const {H}=require("./hash_runtime.cjs");
const {declarations,extract}=require("./interface_runtime.cjs");
function check(input){
 const checks=[];const C=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const byId=Object.fromEntries(input.references.map(r=>[r.id,r]));
 const R=id=>{if(!byId[id])throw Error("Missing complete input "+id);return byId[id].content;};
 for(const r of input.references){const p=H(r.content);C("complete immutable input "+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref)&&typeof r.path==="string");}
 const source=R("current-source"),audit=R("current-audit"),api=JSON.parse(R("current-api")),binding=JSON.parse(R("current-binding")),dep=JSON.parse(R("current-dependencies")),status=JSON.parse(R("current-status")),meta=JSON.parse(R("current-core-metadata"));
 const core="09770fec298bb00e21700828314325fa57d1a9ed",moduleName="P196.Actual196NongrowthAdjacency.NineSevenTwelveSmallFourthObstruction",prefix="research/checkpoints/actual196-nine-seven-twelve-small-fourth-obstruction";
 const maps=extract(source,audit,moduleName),decls=declarations(source),D=Object.fromEntries(decls.map(d=>[d.name,d]));
 C("source authority and original audit authority",api.source_origin===core&&api.audit_origin===core&&binding.source_origin===core&&binding.audit_origin===core&&binding.reviewed_commit===core);
 C("source and audit exact current pins",eq(H(source),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob})&&eq(H(audit),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
 C("complete original paths",api.source.path===prefix+"/sources/NineSevenTwelveSmallFourthObstruction.lean.txt"&&api.audit.path===prefix+"/sources/ImportedAudit.lean.txt");
 C("binding embeds complete current API",eq(binding.api_bindings,api));
 C("actual core tree and subtree",meta.commit===core&&meta.root_tree===binding.source_tree&&meta.subtree===binding.source_subtree&&meta.root_tree==="606c0b60fa5b12ec1f5aecb8c67038d7f529316c"&&meta.subtree==="1b0f0fe2e0da7835455a9b545496de6417393ddd");
 const cm=meta.records.find(r=>r.kind==="commit");
 C("actual core single parent is sealed low frontier",cm&&eq(cm.data.parents.map(x=>x.sha),["3f7429450d3d2a6f37fdc9dbcce1c017e075e808"]));
 C("complete nontruncated actual metadata",meta.records.every(r=>r.data.truncated!==true)&&meta.entries.filter(e=>e.type==="blob").length===9);
 for(const f of binding.source_core_files){const leaf=meta.entries.find(e=>e.path===f.path);C("actual source-core leaf "+f.path,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===f.git_blob&&leaf.size===f.bytes&&f.exact===true);}
 C("three complete public endpoints",maps.endpoints.length===3&&eq(maps.endpoints,api.endpoints));
 C("numeric imported type count",api.explicit_imported_types===3&&api.full_type_count===3);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){C("full extracted current map "+key,eq(maps[key],api[key]));}
 const rawLengths=[192,207,247],callCounts=[7,8,11];
 maps.endpoints.forEach((e,i)=>{C("exact source and imported audit type "+e,maps.raw_public_types[e]===maps.raw_expanded_types[e]&&maps.full_public_types[e]===maps.full_expanded_types[e]);C("raw bytes and full caller count "+e,H(maps.raw_public_types[e]).bytes===rawLengths[i]&&maps.argument_order[e].length===callCounts[i]&&eq(maps.calls[e],{name:e,args:maps.argument_order[e]}));});
 const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 C("source three complete axiom commands",eq(prints(source),maps.endpoints)&&eq(api.source_axiom_commands,maps.endpoints));
 C("audit three complete axiom commands",eq(prints(audit),maps.endpoints)&&eq(api.audit_axiom_commands,maps.endpoints));
 C("sole exact direct import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming"])&&eq(dep.direct_imports,["P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming"]));
 C("audit imports candidate only",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[moduleName]));
 C("no admissions or unavailable tactic substitutions",!/\b(sorry|admit|axiom|by_contra|native_decide)\b/.test(source+"\n"+audit));
 C("required deterministic source options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000"));
 C("32 complete declaration bodies",decls.length===32&&new Set(decls.map(x=>x.name)).size===32&&decls.filter(d=>!d.private).length===3);
 C("eighteen literal donors retained",dep.literal_helpers.length===18);
 for(const h of dep.literal_helpers){const record=input.references.find(r=>r.ref===h.source.ref&&r.path===h.source.path);const donor=record&&declarations(record.content).find(d=>d.name===h.name);C("whole literal declaration "+h.name,donor&&D[h.name]&&donor.text===D[h.name].text&&eq(H(donor.text),h.declaration)&&h.new_credit===0);}
 const adap=dep.adapted_helper,old=declarations(R("task53-source")).find(d=>d.name===adap.old_name).text,cur=D[adap.new_name].text;
 C("adaptation whole donor and candidate declarations",adap.old_declaration.trimEnd()===old&&adap.new_declaration.trimEnd()===cur);
 C("only target15-to17 and identifier adaptation",old.replaceAll("two_six_fifteen_forces_nongrowing","two_six_seventeen_forces_nongrowing").replace("nextColumns p L 2 = 15","nextColumns p L 2 = 17")===cur);
 C("complete inverse restores donor",cur.replaceAll("two_six_seventeen_forces_nongrowing","two_six_fifteen_forces_nongrowing").replace("nextColumns p L 2 = 17","nextColumns p L 2 = 15")===old);
 C("adaptation uses named let-bound carry equalities",cur.includes("rcases haCases with ha0 | ha1")&&cur.includes("rw [ha0]")&&cur.includes("rw [ha1]")&&!cur.includes("with rfl | rfl"));
 const t51mod="P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming",t51=extract(R("task51-source"),R("task51-audit"),t51mod),t51api=JSON.parse(R("task51-api")),t51g=JSON.parse(R("task51-genuine"));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){C("Task51 complete source/audit to API "+key,eq(t51[key],t51api[key]));C("Task51 exact genuine scope "+key,eq(t51[key],t51g[key]));}
 const selected=t51mod+".actual196_thirteen_eighteen_impossible";
 C("Task51 selected exact public type",dep.task51.full_type===t51.full_public_types[selected]&&dep.task51.raw_type===t51.raw_public_types[selected]&&t51.explicit_argument_counts[selected]===7);
 C("Task51 source reviewed but unaccepted",t51g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&dep.task51.status===t51g.status&&t51g.source_origin===byId["task51-source"].ref&&t51g.audit_origin===byId["task51-audit"].ref&&t51g.native_acceptance===false);
 C("Task51 current import status preserved",eq(dep.direct_unaccepted_imports,[t51mod])&&eq(status.direct_unaccepted_imports,[t51mod]));
 C("Task53 author-only donor status explicit",dep.other_donor_statuses.task53.whole_module_genuine_held===false&&dep.other_donor_statuses.task53.module_imported===false);
 C("Task50 endpoint not promoted",dep.other_donor_statuses.task50.module_imported===false&&dep.other_donor_statuses.task50.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("low frontier copied scalar only, no hidden module import",dep.other_donor_statuses.low_frontier.module_imported===false&&dep.other_donor_statuses.low_frontier.status==="SOURCE_ONLY_UNCOMPILED");
 const profileExpectations=[
 ["nine_seven_twelve_profile","carry p L = 0 ∧ p 0 = 4 ∧ p 1 = 13 ∧ p 2 = 15 ∧ p 3 = 10+2*w","[0,0,1,1,1]","[0,1,1,1,w]"],
 ["nongrowing_four_thirteen_fifteen_profile","p 0 = 2 ∧ p 1 = 6 ∧ p 2 = 17 ∧ p 3 = 14+w","[0,0,0,1,1]","[0,0,1,1,1]"],
 ["two_six_seventeen_profile","carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 3 ∧ p 2 = 8 ∧ p 3 = 17","[0,0,0,0,1]","[0,0,0,1,w]"]];
 for(const [n,head,low,high]of profileExpectations){const b=D[n].text;C("full physical head "+n,b.includes(head));C("correlated low and high ports "+n,b.includes(low)&&b.includes(high)&&b.includes("(hL : 4 ≤ L)")&&b.includes("(hw : w ≤ 1)"));C("four exact columns transported "+n,(b.match(/ng_cell p L/g)||[]).length===4);}
 const bound=D.admissible_one_three_eight_fourth_le_sixteen.text;
 C("existing first-one theorem reused directly",bound.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng")&&dep.accepted_first_one_api.name==="DecimalPrefixObstruction.no_overflow_outer_ge_two");
 C("terminal first and second growing cells retained",bound.includes("change p 0 = 10 at hp0")&&bound.includes("growing_one_three_second_scalar (p 1) a b hx1 haBit hbBit hq1 he1"));
 C("terminal third quotient retained",bound.includes("growing_one_three_eight_third (p 2) a b c hx2 haBit hbBit hcBit hq2 he2")&&bound.includes("have hl3 : carry p 3 = b"));
 C("terminal reflected remainder bound retained",bound.includes("have hright : (6+9*b+c)%10 ≤ 7")&&bound.includes("Nat.mod_lt (p 3+b)"));
 C("let-bound terminal bit uses named rewrites",bound.includes("rcases hb01 with hb0 | hb1")&&bound.includes("rw [hb0]")&&bound.includes("rw [hb1]")&&!bound.includes("with rfl | rfl"));
 C("actual terminal bound uses same fourth join",D.actual196_one_three_eight_fourth_le_sixteen.text.includes("rw [hpjoin 3 (by omega)] at hbound"));
 const actuals=["actual196_one_three_eight_fourth_le_sixteen","actual_two_six_seventeen_small_impossible","actual_four_thirteen_fifteen_small_impossible","actual196_nine_seven_twelve_small_fourth_impossible"];
 for(const n of actuals){const b=D[n].text;C("same positive predecessor clock "+n,b.includes("actual_positive_clock k W d hcanon hW")&&b.includes("have _hpclock : k-1 < k")&&b.includes("actual_predecessor k W d hk hcanon hW"));C("complete actual joins used "+n,b.includes("hpjoin 0 (by omega)")&&b.includes("hpjoin 1 (by omega)")&&b.includes("hpjoin 2 (by omega)")&&b.includes("hpjoin 3 (by omega)"));}
 for(const n of actuals.slice(1)){const b=D[n].text;C("nongrowth preserves actual width "+n,b.includes("have hLW : L = W")&&b.includes("simpa only [nextWidth,if_pos hpng] using hpnext")&&b.includes("subst L"));C("next actual call is to same predecessor "+n,b.includes("(k-1) W p"));}
 C("growing four-thirteen excluded at same actual width4",D.actual_four_thirteen_fifteen_small_impossible.text.includes("FourThirteenElevenOneIncoming.actual196_thirteen_eighteen_impossible\n        (k-1) L p hp hL hp0 hp1"));
 C("all boundary widths retained",maps.full_public_types[maps.endpoints[0]].includes("(hL : 4 ≤ L)")&&maps.full_public_types[maps.endpoints[1]].includes("(hW : 5 ≤ W)")&&maps.full_public_types[maps.endpoints[2]].includes("(hW : 5 ≤ W)"));
 C("both terminal w values retained",maps.full_public_types[maps.endpoints[2]].includes("(hw : w ≤ 1)")&&maps.full_public_types[maps.endpoints[2]].includes("columnSum d W 3 = 1+5*w"));
 const diagnostics=JSON.parse(R("current-diagnostic"));
 C("new diagnostic saved once without rerun",diagnostics.runs===1&&diagnostics.assignments===684&&diagnostics.eligible===15&&diagnostics.failures.length===0&&diagnostics.rows.length===5);
 C("saved five diagnostics have complete eligible inputs",diagnostics.rows.reduce((s,r)=>s+r.assignments,0)===684&&diagnostics.rows.reduce((s,r)=>s+r.eligible,0)===15&&diagnostics.rows.every(r=>r.eligible_inputs.length===r.eligible));
 C("author preserves pending statuses",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.source_api_review==="PENDING"&&status.native_status==="PENDING"&&binding.native_acceptance===false&&binding.distinct_source_api_review==="PENDING");
 for(const key of ["local_native_invocations","old_proof_replays","old_scalar_suite_replays","actual_orbit_computations","original_log_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"]){C("no unauthorized or old execution "+key,status[key]===0);}
 return {schema:"p196-nine-seven-twelve-author-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,source_origin:core,audit_origin:core,source_only:true,lean_invocations:0,scalar_diagnostic_replays:0,old_suite_replays:0};
}
module.exports={check};
