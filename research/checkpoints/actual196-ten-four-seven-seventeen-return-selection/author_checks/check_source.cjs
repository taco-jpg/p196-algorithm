"use strict";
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


function run(records,H) {
  const checks=[];
  const check=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const byId=Object.fromEntries(records.map(r=>[r.id,r]));
  const get=id=>{if(!byId[id])throw Error("Missing complete input "+id);return byId[id];};
  const obj=id=>JSON.parse(get(id).content);
  check("unique-input-identifiers",new Set(records.map(r=>r.id)).size===records.length);
  for(const r of records){
    check("whole-input:"+r.id,r.complete===true&&typeof r.content==="string"&&pin(H(r.content),r)&&/^[a-f0-9]{40}$/.test(r.ref)&&typeof r.path==="string");
  }
  const s=get("source"),a=get("audit"),api=obj("api"),dep=obj("dependencies"),inv=obj("inverse"),status=obj("status"),binding=obj("binding"),res=obj("residual-assessment");
  const moduleName="P196.Actual196NongrowthAdjacency.TenFourSevenSeventeenReturnSelection";
  const endpoint=moduleName+".actual196_ten_four_seven_seventeen_return_selection";
  const core="9a7f5324dad0c26864679440ad43b00dba3eca61";
  const prefix="research/checkpoints/actual196-ten-four-seven-seventeen-return-selection";
  const caller=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
  const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"];
  const ex=extract(s.content,a.content,moduleName),raw=ex.raw_public_types[endpoint];
  check("current-source-origin",s.ref===core&&s.path===prefix+"/sources/TenFourSevenSeventeenReturnSelection.lean.txt");
  check("current-original-audit-origin",a.ref===core&&a.path===prefix+"/sources/ImportedAudit.lean.txt");
  check("exact-source-pin",s.bytes===6916&&s.git_blob==="81e7d1c092340c2ef2a49c3a976d757faa9f2d2a"&&s.sha256==="bbef4e54c8de0de86d6683a7dba8b59100a1d4f4d7526447877f7a92faf0d395");
  check("exact-audit-pin",a.bytes===4122&&a.git_blob==="8f9868100c63e758dcc83e5db9177985ba7979c1"&&a.sha256==="2a2e323b94a87a0bf6d35e5ac05cedf818c3781a28003832da124f0f6bcdf4e7");
  check("one-public-one-audit",ex.endpoints.length===1&&ex.endpoints[0]===endpoint&&[...a.content.matchAll(/^example\b/gm)].length===1);
  check("source-audit-raw-equality",ex.raw_public_types[endpoint]===ex.raw_expanded_types[endpoint]);
  check("raw-3629-trim-3623",H(raw).bytes===3629&&H(raw.trim()).bytes===3623);
  check("exact-nine-callers",eq(ex.argument_order[endpoint],caller)&&ex.explicit_argument_counts[endpoint]===9&&eq(ex.calls[endpoint],{name:endpoint,args:caller}));
  for(const [label,o] of [["api",api],["binding",binding]]){
    check(label+":module-and-numeric-count",o.module===moduleName&&o.explicit_imported_types===1&&eq(o.endpoints,[endpoint]));
    check(label+":strict-string-origins",o.source_origin===core&&o.audit_origin===core);
    check(label+":source-path-and-pin",o.source.path===s.path&&pin(o.source,s));
    check(label+":audit-path-and-pin",o.audit.path===a.path&&pin(o.audit,a));
    for(const k of maps)check(label+":"+k,eq(o[k],ex[k]));
    for(const k of ["argument_order","explicit_argument_counts","calls"])check(label+":"+k,eq(o[k],ex[k]));
    check(label+":native-pending",o.native_acceptance===false&&o.status==="SOURCE_ONLY_UNCOMPILED");
  }
  check("binding-reviewed-core",binding.reviewed_commit===core&&binding.core_tree==="b1d948136e9ef4e04c7f7fe286902aa33f3f5461"&&binding.core_parent==="630cdb22da21b4568333a1b9a81ebdc4cf46f5ea");
  check("binding-complete-supplier-maps",eq(binding.complete_direct_supplier_types,dep.suppliers));
  check("binding-complete-parent-inverse",eq(binding.complete_parent_inverse,inv));
  check("seven-whole-core-readbacks",binding.core_readbacks.length===7&&binding.core_readbacks.every(x=>x.ref===core&&x.whole_read===true));
  check("core-exact-seven-additions",binding.actual_core_files.length===7&&binding.actual_core_files.every(x=>x.status==="added"&&x.path.startsWith(prefix+"/")));
  for(const role of ["source","audit","dependencies","inverse","mathematics"]){
    const r=get(role),x=binding.core_readbacks.find(x=>x.path===r.path);
    check("bound-core-whole-body:"+role,!!x&&pin(x,r));
  }
  const expectedImports=[
    "import P196.Actual196NongrowthAdjacency.TenFourSevenSeventeenReturnFrontier",
    "import P196.Actual196NongrowthAdjacency.TenThirteenSixObstruction",
    "import P196.Actual196NongrowthAdjacency.TenThirteenFifteenFourthLowerBound"
  ];
  check("three-exact-imports",eq(s.content.match(/^import .+$/gm),expectedImports)&&eq(dep.imports,expectedImports));
  check("three-unaccepted-imports",eq(dep.direct_unaccepted_imports,expectedImports.map(x=>x.slice(7)))&&dep.native_acceptance===false);
  check("audit-single-current-import",eq(a.content.match(/^import .+$/gm),["import "+moduleName]));
  const sd=declarations(s.content);
  check("one-theorem-no-private-reproof",sd.length===1&&!sd[0].private&&sd[0].name===endpoint.split(".").at(-1));
  check("no-proof-placeholders-or-unavailable-tactics",!/\b(?:sorry|admit|axiom|by_contra|norm_num)\b/.test(s.content));
  check("deterministic-source-options",s.content.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
  check("source-and-audit-print",eq(s.content.match(/^#print axioms .+$/gm),["#print axioms "+endpoint])&&eq(a.content.match(/^#print axioms .+$/gm),["#print axioms "+endpoint]));
  const supplierExtracted={};
  for(const sp of dep.suppliers){
    const sr=get(sp.id+"-source"),ar=get(sp.id+"-audit"),sx=extract(sr.content,ar.content,sp.module);supplierExtracted[sp.id]=sx;
    check("supplier-origin:"+sp.id,sp.source_origin===sr.ref&&sp.audit_origin===ar.ref);
    check("supplier-source-binding:"+sp.id,sp.source.path===sr.path&&pin(sp.source,sr));
    check("supplier-audit-binding:"+sp.id,sp.audit.path===ar.path&&pin(sp.audit,ar));
    check("supplier-current-source-only:"+sp.id,sp.native_acceptance===false);
    for(const k of maps)check("supplier-complete-"+k+":"+sp.id,eq(sp[k],{[sp.name]:sx[k][sp.name]}));
    check("supplier-raw-audit-literal:"+sp.id,sx.raw_public_types[sp.name]===sx.raw_expanded_types[sp.name]);
    check("supplier-arg-count:"+sp.id,eq(sp.argument_order,{[sp.name]:sx.argument_order[sp.name]})&&eq(sp.explicit_argument_counts,{[sp.name]:sp.id==="parent"?9:8}));
    check("supplier-explicit-audit-call:"+sp.id,eq(sx.calls[sp.name],{name:sp.name,args:sx.argument_order[sp.name]}));
  }
  const parent=dep.suppliers.find(x=>x.id==="parent"),six=dep.suppliers.find(x=>x.id==="six"),fifteen=dep.suppliers.find(x=>x.id==="fifteen");
  const pRaw=supplierExtracted.parent.raw_public_types[parent.name],suffix="∧ a ≤ b ∧ a ≤ c ";
  check("exact-parent-3605",H(pRaw).bytes===3605&&pRaw===inv.parent_raw_type&&pin(H(pRaw),inv.parent_raw_pin));
  check("exact-24-byte-append",inv.append===suffix&&H(suffix).bytes===24&&pin(H(suffix),inv.append_pin));
  check("forward-complete-type",raw===pRaw+suffix&&raw===inv.new_raw_type&&pin(H(raw),inv.new_raw_pin));
  check("inverse-complete-type",raw.slice(0,-suffix.length)===pRaw&&raw.endsWith(suffix));
  for(const k of maps)check("parent-inverse-map:"+k,inv.parent[k][parent.name]===supplierExtracted.parent[k][parent.name]);
  check("public-input-contract-literal",raw.slice(0,raw.indexOf("    0 < k"))===pRaw.slice(0,pRaw.indexOf("    0 < k")));
  const proof=sd[0].text.slice(sd[0].text.indexOf(":= by")+6);
  const unpack=proof.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].replace(/\s/g,"").split(",");
  const returned=[...proof.matchAll(/exact ⟨([\s\S]*?)⟩/g)].at(-1)[1].replace(/\s/g,"").split(",");
  const parentDecl=declarations(get("parent-source").content).find(x=>x.name===parent.name.split(".").at(-1));
  const parentReturn=[...parentDecl.text.matchAll(/exact ⟨([\s\S]*?)⟩/g)].at(-1)[1].replace(/\s/g,"").split(",");
  check("parent-original-55-tuple-items",parentReturn.length===55&&eq(unpack,parentReturn)&&eq(unpack,inv.original_tuple_items));
  check("return-original-55-items-verbatim",returned.length===57&&eq(returned.slice(0,55),unpack)&&eq(returned,inv.returned_tuple_items));
  check("only-two-added-proof-fields",eq(returned.slice(55),["hab","hac"])&&inv.original_tuple_item_count===55&&inv.returned_tuple_item_count===57);
  check("no-history-disjunction-replacement",inv.all_original_fields_preserved===true&&inv.existential_history_replaced_by_cases===false&&!raw.includes("∨"));
  check("complete-parent-call",proof.includes("TenFourSevenSeventeenReturnFrontier.actual196_ten_four_seven_seventeen_return_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
  check("preserve-original-prefix-hypothesis",proof.includes("have hs := hpreS\n  simp only [List.cons.injEq,and_true] at hs")&&!proof.includes(" at hpreS"));
  check("same-oldest-clock-width-canonical",raw.includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) s (W-1)"));
  check("supplier-width-from-parent",proof.includes("have hSW : 5 ≤ W-1 := by omega")&&raw.includes("9 ≤ W"));
  const exactArgs="((((k-1)-1)-1)-1) (W-1) s hcanS hSW hs.1 hs1 hs2";
  check("both-suppliers-same-witness-and-clock",proof.split(exactArgs).length-1===2);
  check("six-exact-call",proof.includes("TenThirteenSixObstruction.actual196_ten_thirteen_six_impossible\n          "+exactArgs));
  check("six-binary-countercase",proof.includes("have hab : a ≤ b := by\n    by_cases hab : a ≤ b")&&proof.includes("have ha1 : a = 1 := by omega\n      have hb0 : b = 0 := by omega"));
  check("six-first-three-specialization",proof.includes("simpa only [ha1,Nat.mul_one,Nat.reduceAdd] using hs.2.1")&&proof.includes("simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hs.2.2.1"));
  check("fifteen-exact-call",proof.includes("TenThirteenFifteenFourthLowerBound.actual196_ten_thirteen_fifteen_fourth_ge_seventeen\n          "+exactArgs));
  check("fifteen-uses-established-a-le-b",proof.indexOf("have hab : a ≤ b")<proof.indexOf("have hac : a ≤ c")&&proof.includes("have hc0 : c = 0 := by omega\n      have hb1 : b = 1 := by omega"));
  check("fifteen-third-specialization",proof.includes("simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using hs.2.2.1"));
  check("fifteen-fourth-eight-specialization",proof.includes("have hs3 : columnSum s (W-1) 3 = 8")&&proof.includes("simpa only [hc0,Nat.mul_zero,Nat.add_zero] using hs.2.2.2"));
  check("closed-seventeen-versus-eight-contradiction",proof.includes("False.elim ((by decide : ¬ (17 : Nat) ≤ 8) (hs3 ▸ hbound))"));
  check("six-full-required-contract",supplierExtracted.six.full_public_types[six.name].endsWith("False")&&supplierExtracted.six.full_public_types[six.name].includes("(h2 : columnSum d W 2 = 6)"));
  check("fifteen-full-required-contract",supplierExtracted.fifteen.full_public_types[fifteen.name].endsWith("17 ≤ columnSum d W 3")&&supplierExtracted.fifteen.full_public_types[fifteen.name].includes("(h2 : columnSum d W 2 = 15)"));
  const compact=raw.replace(/\s/g,"");
  for(const [label,field] of Object.entries({
    p:"Canonical(orbit196(k-1))pW",
    q:"Canonical(orbit196((k-1)-1))qW",
    r:"Canonical(orbit196(((k-1)-1)-1))rW",
    s:"Canonical(orbit196((((k-1)-1)-1)-1))s(W-1)",
    pPrefix:"=[5,2,3,18]",
    qPrefix:"=[2,11,1,9]",
    rPrefix:"=[1,5,10,14]",
    sPrefix:"=[10,4+9*a,6+9*b,8+9*c]",
    boundary8:"(W=8→c=0)",
    boundary9:"(W=9→t=c)"
  }))check("retained-SAME-field:"+label,compact.includes(field));
  check("all-four-full-joins",raw.match(/\(∀ i : Nat, i < W →/g)?.length===4);
  check("all-four-low-and-high-vectors",raw.match(/\[carry \(columnSum/g)?.length===8);
  check("all-three-nongrowth-one-growth-equalities",["carry (columnSum p W) W = 0","carry (columnSum q W) W = 0","carry (columnSum r W) W = 0","carry (columnSum s (W-1)) (W-1) = 1"].every(x=>raw.includes(x)));
  check("all-four-binary-guards",["a ≤ 1","b ≤ 1","c ≤ 1","t ≤ 1"].every(x=>raw.includes(x)));
  for(const [id,sp] of [["parent-review",parent],["six-current-review",six],["fifteen-current-review",fifteen]]){
    const r=obj(id);
    check("current-genuine-schema:"+id,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
    check("current-genuine-origins:"+id,r.source_origin===sp.source_origin&&r.audit_origin===sp.audit_origin);
    check("current-genuine-source-audit:"+id,r.source.path===sp.source.path&&pin(r.source,sp.source)&&r.audit.path===sp.audit.path&&pin(r.audit,sp.audit));
    for(const k of maps)check("current-genuine-consumed-"+k+":"+id,r[k][sp.name]===sp[k][sp.name]);
    check("genuine-not-native:"+id,r.native_acceptance===false);
  }
  check("historical-source-status-preserved",six.independent_review==="PENDING"&&fifteen.independent_review==="PENDING"&&six.genuine===null&&fifteen.genuine===null);
  check("author-status-source-only",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_current_review==="PENDING"&&status.native_acceptance===false&&status.lean_executed===false);
  check("root-composition-prior-authorship-disclosed",status.root_preliminary_composition_attributed===true&&status.prior_parent_and_bound_authorship_disclosed===true&&get("mathematics").content.includes("Root proposed this composition"));
  check("builder-only-correction-disclosed",status.builder_corrections.length===1&&status.builder_corrections[0].candidate_bytes_changed===false&&status.builder_corrections[0].source_published_before_correction===false);
  check("fixed-cohort-unchanged",status.current_fixed_batch_changed===false&&dep.current_fixed_batch_changed===false&&binding.current_fixed_batch_changed===false&&res.current_fixed_batch_changed===false);
  for(const k of ["scalar_diagnostics_executed","original_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])check("author-action-zero:"+k,status[k]===0);
  check("no-old-suite-replay",status.old_suites_replayed===false);
  const union=obj("accepted129-union"),admission=obj("accepted132-admission"),receipt=obj("accepted132-receipt");
  check("retained129-actual-union",union.provider_count===129&&union.providers.length===129&&union.order.length===129&&union.status==="VERIFIED_RECEIVED_GIT_PROVIDER_UNION");
  check("current132-custody-only",admission.available_providers===132&&admission.status==="VERIFIED_CUSTODY_ADMITTED"&&receipt.available_providers===132&&receipt.returned_failures===0);
  check("residual-current-source-and-history",res.consumer_source===core&&res.complete_history_retained===true);
  check("residual-assessment-not-theorem",res.status==="SOURCE_ONLY_BRANCH_ASSESSMENT_NO_NEW_RETURN_CLAIM"&&res.most_direct_open_branch.new_route_formalized_in_this_packet===false);
  check("five-necessary-normal-forms",eq(res.bit_normal_forms_only,[
    {a:0,b:0,c:0,prefix:[10,4,6,8]},
    {a:0,b:0,c:1,prefix:[10,4,6,17]},
    {a:0,b:1,c:0,prefix:[10,4,15,8]},
    {a:0,b:1,c:1,prefix:[10,4,15,17]},
    {a:1,b:1,c:1,prefix:[10,13,15,17]}
  ]));
  check("residual-same-open-branch",eq(res.most_direct_open_branch.prefix,[10,13,15,17])&&res.most_direct_open_branch.same_witness==="s"&&res.most_direct_open_branch.clock==="((((k-1)-1)-1)-1)"&&res.most_direct_open_branch.width==="W-1");
  check("earlier-route-unrecovered-qualified",res.most_direct_open_branch.exact_Task38_Task40_immutable_locator_recovered_in_this_inspection===false&&res.recommended_next_step.includes("Recover and consume"));
  for(const id of ["accepted-high-third-source","accepted-fourteen-eight-source"]){
    const r=get(id),mod=r.content.match(/^namespace (P196\.[^\s]+)$/m)?.[1];
    const provider=union.providers.find(p=>p.module===mod);
    const held=res.compiled_evidence.inspected_relevant_interfaces.find(x=>x.source.ref===r.ref&&x.source.path===r.path);
    check("compiled-provider-current-source:"+id,!!provider&&!!held&&provider.source.git_blob===r.git_blob&&provider.source.bytes===r.bytes&&provider.source.sha256===r.sha256);
    check("compiled-assessment-provider-literal:"+id,eq(held.provider,provider)&&pin(held.source,r));
    const types={};
    for(const d of declarations(r.content).filter(x=>!x.private&&x.kind==="theorem")){
      const start=d.text.indexOf(d.name)+d.name.length;types[d.name]=d.text.slice(start,d.text.indexOf(":=",start));
    }
    check("compiled-whole-type-map:"+id,eq(held.raw_public_types,types));
    check("compiled-provider-has-acceptance:"+id,provider.acceptance_kind.length>0&&typeof provider.acceptance==="object");
  }
  const high=get("accepted-high-third-source").content,eight=get("accepted-fourteen-eight-source").content;
  check("compiled-high-third-conditional-fifteen-only",high.includes("(columnSum d W 2 = 15 → columnSum d W 3 ≤ 9)"));
  check("compiled-eight-requires-fourth-eight",eight.includes("(h3 : columnSum d W 3 = 8)"));
  for(const k of ["scalar_diagnostics_executed","accepted_proof_replays","native_invocations","original_reads","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])check("residual-action-zero:"+k,res[k]===0);
  return {
    schema:"p196-source-only-author-checks-v1",module:moduleName,source_origin:core,audit_origin:core,
    passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,
    current_reference_count:records.length,current_reference_bytes:records.reduce((n,r)=>n+r.bytes,0),
    raw_type_bytes:[H(raw).bytes],trimmed_type_bytes:[H(raw.trim()).bytes],caller_counts:[9],
    parent_raw_bytes:H(pRaw).bytes,appended_bytes:H(suffix).bytes,
    original_tuple_items:55,returned_tuple_items:57,
    independent_review:false,native_acceptance:false,lean_executed:false,
    old_suites_replayed:false,scalar_diagnostics_executed:0
  };
}
module.exports={run};
