const {H}=require("./hash_runtime.cjs");
const {declarations,extract}=require("./interface_runtime.cjs");
function check(I){
  const checks=[];const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
  const by=Object.fromEntries(I.references.map(r=>[r.id,r]));
  for(const r of I.references){const p=H(r.content);add("whole input "+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);}
  const s=by["current-source"].content,a=by["current-audit"].content;
  const api=JSON.parse(by["current-api"].content),dep=JSON.parse(by["current-dependencies"].content);
  const status=JSON.parse(by["current-status"].content),diag=JSON.parse(by["new-scalar-diagnostic"].content);
  const actual=extract(s,a,api.module),decl=declarations(s),donor=declarations(by["accepted-helper-donor"].content);
  add("exact namespace",s.includes("namespace "+api.module+"\n")&&s.endsWith("end "+api.module+"\n"));
  add("only accepted direct import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(dep.direct_imports));
  add("source and audit pins",JSON.stringify(H(s))===JSON.stringify({bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob})&&JSON.stringify(H(a))===JSON.stringify({bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
  for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])add("complete reconstructed "+key,JSON.stringify(actual[key])===JSON.stringify(api[key]));
  const ep=actual.endpoints[0];
  add("one explicit imported type",api.explicit_imported_types===1&&actual.endpoints.length===1&&api.full_type_count===1);
  add("complete raw audit equality",actual.raw_public_types[ep]===actual.raw_expanded_types[ep]);
  add("fifteen exact imported callers",actual.explicit_argument_counts[ep]===15&&JSON.stringify(actual.calls[ep].args)===JSON.stringify(actual.argument_order[ep])&&actual.calls[ep].name===ep);
  add("raw type 310 UTF8 bytes",H(actual.raw_public_types[ep]).bytes===310);
  add("source print exactly endpoint",JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(actual.endpoints));
  add("audit print exactly endpoint",JSON.stringify([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(actual.endpoints));
  add("no prohibited placeholders or unavailable tactics",!(/\b(?:sorry|admit|axiom|by_contra|native_decide)\b/).test(s));
  add("no hidden declarations",decl.length===29&&decl.filter(d=>!d.private).length===1);
  for(const name of dep.literal_helper_donor.names){add("literal helper "+name,decl.find(d=>d.name===name)?.text===donor.find(d=>d.name===name)?.text);}
  const outer=by["accepted-outer-one-source"],image=by["accepted-outer-one-image"],record=JSON.parse(by["accepted-outer-one-record"].content);
  add("accepted full actual API",declarations(outer.content).find(d=>d.name==="actual196_outer_one_tail")?.text===dep.accepted_outer_one.selected_theorem);
  add("accepted source dependency",outer.content.startsWith("import P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage\n")&&image.content.startsWith("import P196.Foundations.LychrelDigitSums\n"));
  add("accepted module metadata source",record.status==="STANDALONE_ACCEPTED_MODULE"&&record.module===dep.direct_imports[0]&&record.source_bytes===outer.bytes&&record.source_sha256===outer.sha256);
  add("accepted exact endpoint",record.endpoints.includes(dep.direct_imports[0]+".actual196_outer_one_tail"));
  add("three accepted original stage records",record.stage_receipts.length===3&&record.stage_receipts.every(r=>r.status==="PASS"));
  const union=JSON.parse(by["accepted-union133"].content);
  const row=union.providers.find(x=>x.module===dep.direct_imports[0]);
  add("accepted union133 authority",union.provider_count===133&&JSON.stringify(row)===JSON.stringify(dep.accepted_outer_one.provider_row));
  add("accepted union whole source pins",row.source.bytes===outer.bytes&&row.source.git_blob===outer.git_blob&&row.source.sha256===outer.sha256);
  const get=n=>decl.find(d=>d.name===n)?.text||"";
  add("growing head14 uses actual low quotient",get("fourteen_forces_nongrowing").includes("have hlow : carry p 1 = p 0 / 10 := rfl"));
  add("first full four-column profile",get("incoming_fourteen_family_profile").includes("e+2*a*w = a+w")&&get("incoming_fourteen_family_profile").includes("[0,0,0,a,1-v]")&&get("incoming_fourteen_family_profile").includes("[0,0,a,1-v,e]"));
  add("second full four-column profile",get("incoming_seven_family_profile").includes("e+a*(1-w) = 1")&&get("incoming_seven_family_profile").includes("[0,0,1,1,1-v]")&&get("incoming_seven_family_profile").includes("[0,1,1,1-v,e]"));
  add("no let-bound rfl split in physical profiles",!get("three_family_forces_nongrowing").includes("rcases")&&!get("incoming_fourteen_family_profile").includes("with rfl")&&!get("incoming_seven_family_profile").includes("with rfl"));
  add("growing final fourth preserves C",get("three_family_forces_nongrowing").includes("growing_three_fourth_impossible (p 3) a v w B C haBit hvBit hwBit hB hC he3"));
  add("one actual predecessor in terminal obstruction",(get("actual_three_family_impossible").match(/actual_predecessor/g)||[]).length===1);
  add("two actual predecessors in main",(get("actual196_fourteen_two_eleven_return_impossible").match(/actual_predecessor/g)||[]).length===2);
  add("strict actual clock statements",s.includes("have _hclock : k-1 < k")&&s.includes("have _hpclock : k-1 < k")&&s.includes("have _hqclock : (k-1)-1 < k-1"));
  add("all three SAME nongrowing width transports",(s.match(/simpa only \[nextWidth,if_pos h(?:ng|png|qng)\] using/g)||[]).length===3);
  add("terminal exact actual call",get("actual_three_family_impossible").includes("Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) p W hp hp0'"));
  add("main exact SAME q call",get("actual196_fourteen_two_eleven_return_impossible").includes("actual_three_family_impossible ((k-1)-1) W q a v w hq hW"));
  add("new diagnostic one saved execution",diag.runs===1&&diag.assignments===3360&&diag.eligible===60&&diag.failures.length===0&&diag.rows.length===10);
  add("diagnostic wrap retained",diag.rows.find(r=>r.name==="ng_seven_third").eligible_inputs.some(r=>r.x===9&&r.a===0&&r.v===0&&r.l===1&&r.h===1));
  add("diagnostic growing fourth no eligible residues",diag.rows.find(r=>r.name==="growing_three_fourth_residue").eligible===0);
  add("candidate status honest",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.source_api_review==="PENDING"&&status.native_status==="PENDING"&&status.standalone_direct_unaccepted_imports.length===0);
  for(const k of ["local_native_invocations","old_proof_replays","old_scalar_suite_replays","actual_orbit_computations","original_log_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])add("zero action "+k,status[k]===0);
  add("source origin strings actual when bound",I.binding_expected!==true||(api.source_origin===by["current-source"].ref&&api.audit_origin===by["current-audit"].ref));
  if(I.binding_expected===true){
    const b=JSON.parse(by["actual-binding"].content),g=JSON.parse(by["actual-core-metadata"].content);
    add("binding exact core source and audit",b.reviewed_commit===by["current-source"].ref&&b.source_origin===by["current-source"].ref&&b.audit_origin===by["current-audit"].ref);
    add("binding exact ordinary paths",b.source.path===by["current-source"].path&&b.audit.path===by["current-audit"].path&&b.source.commit===b.source_origin&&b.audit.commit===b.audit_origin);
    add("binding source audit hashes",b.source.git_blob===by["current-source"].git_blob&&b.audit.git_blob===by["current-audit"].git_blob);
    add("actual Git commit and tree",g.commit===b.reviewed_commit&&g.root_tree===b.actual_core_tree&&g.subtree===b.actual_core_subtree&&g.records[0].data.sha===b.reviewed_commit&&g.records[0].data.tree.sha===g.root_tree);
    add("actual sole parent",g.records[0].data.parents.length===1&&g.records[0].data.parents[0].sha===b.sole_parent);
    for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])add("binding complete "+key,JSON.stringify(b[key])===JSON.stringify(actual[key]));
    for(const r of b.core_leaf_authentication)add("actual core leaf "+r.path,g.entries.some(e=>e.path===r.path&&e.type==="blob"&&e.sha===r.git_blob&&e.size===r.bytes));
    add("exact nine-file core",g.entries.filter(e=>e.type==="blob").length===9&&b.all_current_core_files.length===9);
    const old=JSON.parse(by["historical-core-api"].content),now=JSON.parse(by["current-api"].content);now.source_origin=old.source_origin;now.audit_origin=old.audit_origin;now.binding_qualification=old.binding_qualification;
    add("API actual-binding three documentary fields only",JSON.stringify(old)===JSON.stringify(now));
    add("binding independent and native gates retained",b.independent_review==="PENDING"&&b.native_verified===false);
  }
  return {schema:"p196-fourteen-family-author-checks-v1",status:checks.every(x=>x.pass)?"SOURCE_AUTHOR_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Source/API and saved diagnostic binding only; no Lean execution or diagnostic replay."};
}
module.exports={check};
