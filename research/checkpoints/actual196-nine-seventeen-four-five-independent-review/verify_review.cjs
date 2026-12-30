"use strict";
function inversePrefix(word) {
  let ng=[{source:[],low:0,high:0}];
  for (const v of word) {
    const next=[];
    for (const s of ng) for(let a=0;a<19;a++) for(let z=0;z<2;z++)
      if(Math.floor((a+z)/10)===s.high && (a+s.low)%10+(a+z)%10===v)
        next.push({source:s.source.concat(a),low:Math.floor((a+s.low)/10),high:z});
    ng=next;
  }
  const nonGrowing=ng.filter(s=>s.source.length>0&&s.source[0]>0).map(s=>s.source);
  let growing=[];
  if(word.length&&word[0]>0&&word[0]<=10) {
    const first=word[0]<=9?word[0]+9:9;
    let gs=[{source:[first],low:Math.floor(first/10),high:1,previous:first}];
    for(const v of word.slice(1)) {
      const next=[];
      for(const s of gs) for(let a=0;a<19;a++) for(let z=0;z<2;z++)
        if(Math.floor((s.previous+z)/10)===s.high &&
           (a+s.low)%10+(s.previous+z)%10===v)
          next.push({source:s.source.concat(a),low:Math.floor((a+s.low)/10),high:z,previous:a});
      gs=next;
    }
    growing=gs.filter(s=>[0,1].some(z=>Math.floor((s.previous+z)/10)===s.high)).map(s=>s.source);
  }
  return {nongrowing:nonGrowing,growing,all:nonGrowing.concat(growing)};
}
function review(input,rootClosure,H) {
  const records=[], finite=[], same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const test=(name,condition,detail)=>{records.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});};
  const pin=(value,want,name)=>test(name,same(H(value),want),H(value));
  const src=input.source,audit=input.audit,api=input.api,deps=input.dependencies;
  pin(src,api.source,"complete_candidate_source");
  pin(audit,api.audit,"complete_candidate_audit");
  test("source_status_uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED"&&src.includes("SOURCE_ONLY_UNCOMPILED"));
  test("no_proof_holes_or_native_decide",!/\b(sorry|admit|native_decide)\b/.test(src));
  test("no_custom_axioms_or_unsafe_escape",!/(^|\n)\s*(axiom|unsafe|constant)\b/.test(src)&&!src.includes("skipKernelTC"));
  test("explicit_implicit_control",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
  const endpoint=api.endpoints[0], short=endpoint.name.split(".").pop();
  test("one_public_endpoint",api.endpoints.length===1&&(src.match(/^theorem /gm)||[]).length===1);
  test("complete_public_type",src.includes("theorem "+short+endpoint.raw_type+" := by"));
  pin(endpoint.raw_type,endpoint.raw_type_pin,"complete_public_type_pin");
  test("all_twelve_callers",same(endpoint.arguments,["k","W","c","t","e","digits","hW","hc","ht","he","can","word"]));
  test("named_audit_call",audit.includes("example"+endpoint.raw_type+" :=\n  "+short+" "+endpoint.arguments.join(" ")));
  test("expanded_audit_call",audit.includes("example"+api.expanded_audit.raw_type+" :=\n  "+short+" "+endpoint.arguments.join(" ")));
  pin(api.expanded_audit.raw_type,api.expanded_audit.pin,"expanded_audit_type_pin");
  test("endpoint_axiom_audit",audit.includes("#print axioms "+endpoint.name));
  for(const d of api.definitions) {
    test("complete_definition:"+d.name,src.includes(d.text+"\n"));
    pin(d.text,d.pin,"definition_pin:"+d.name);
  }
  const step=api.definitions.find(x=>x.name==="SameNongrowingFiveStep").text;
  const history=api.definitions.find(x=>x.name==="ThreeNongrowingHistory").text;
  test("expanded_history_literal",api.expanded_audit.raw_type.endsWith(history.split(" : Prop :=\n")[1]));
  test("step_iff_full_definition",audit.includes(step.split(" : Prop :=\n")[1]+" := Iff.rfl"));
  test("all_actual_step_fields",["Canonical (orbit 196 (k-1)) previous K","Admissible K","K=W","5≤K","nextWidth","∀ i, i<W","carry (columnSum previous K) K=0","wordPrefix (columnSum digits W) 5=target","wordPrefix (columnSum previous K) 5=source","NoOverflow target source 0 0","∀ i, i<5"].every(s=>step.includes(s)));
  test("three_exact_nested_clocks",["SameNongrowingFiveStep k W digits p K","SameNongrowingFiveStep (k-1) K p q L","SameNongrowingFiveStep (k-1-1) L q r J","K=W ∧ L=W ∧ J=W ∧ 4≤k"].every(s=>history.includes(s)));
  test("no_new_orbit_age_premise",!endpoint.raw_type.includes("4≤k")&&endpoint.raw_type.includes("(hW : 9≤W)"));
  for(const [key,s] of Object.entries(input.supplier_sources)) {
    pin(s.body,s.pin,"whole_accepted_supplier:"+key);
    const root=rootClosure.providers.find(x=>x.module===s.module);
    test("supplier_matches_existing_accepted_pair:"+key,!!root&&same(root.source,s.pin));
  }
  for(const x of input.complete_interfaces) {
    const s=input.supplier_sources[x.supplier];
    test("literal_complete_interface:"+x.name,s.body.includes(x.header+" :=")&&x.private===false);
    pin(x.header,x.header_pin,"interface_pin:"+x.name);
  }
  const used=deps.accepted_providers,ref=new Map(rootClosure.providers.map(x=>[x.module,x]));
  const manifest=new Map(input.accepted_manifest.providers.map(x=>[x.module,x]));
  const identity=x=>({module:x.module,imports:x.imports,source:{bytes:x.source.bytes,sha256:x.source.sha256,git_blob:x.source.git_blob},object:{bytes:x.object.bytes,sha256:x.object.sha256,git_blob:x.object.git_blob}});
  test("exact_106_provider_count",used.length===106&&ref.size===106&&manifest.size===106);
  for(const row of used) test("accepted_pair:"+row.module,ref.has(row.module)&&manifest.has(row.module)&&same(identity(row),identity(ref.get(row.module)))&&same(identity(row),identity(manifest.get(row.module))));
  test("zero_pending_dependencies",deps.pending_providers.length===0&&deps.pending_dependency_count===0);
  const direct=[...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  test("exact_direct_import",same(direct,deps.direct_imports));
  const seen=new Set(),stack=new Set(),holes=[],cycles=[];
  function visit(n) {if(!n.startsWith("P196."))return;if(stack.has(n)){cycles.push(n);return;}if(seen.has(n))return;const row=ref.get(n);if(!row){holes.push(n);return;}stack.add(n);row.imports.forEach(visit);stack.delete(n);seen.add(n);}
  direct.forEach(visit);
  test("closed_exact_import_graph",seen.size===106&&!holes.length&&!cycles.length,{reachable:seen.size,holes,cycles});
  test("retained_native_authority_is_accepted",JSON.parse(input.accepted_result_body).status==="COMPILE_REPLAY_FULL_AUDIT_PASS");
  const params=new Set();
  for(const row of input.finite_cases) {
    const {c,t,e}=row.parameters; params.add([c,t,e].join(","));
    const R=[9,17,4,5+9*c,7+t+9*e],S=[4,18,11,12+4*c,3+10*c+(4+t)*e],T=[2,9,5,16+2*c,1+5*c+2*e],U=[1,4,12,17+c,10+2*c+e];
    test("finite_parameter_formula:"+[c,t,e],same([R,S,T,U],[row.R,row.S,row.T,row.U])&&[c,t,e].every(n=>n===0||n===1));
    const levels=[[R,S,"first"],[S,T,"second"],[T,U,"third"]];
    for(const [target,source,label] of levels) {
      const got=inversePrefix(target);
      test("independent_inverse:"+[c,t,e]+":"+label,same(got.all,[source])&&same(got.all,row[label+"_predecessors"])&&got.growing.length===0);
      finite.push({parameters:{c,t,e},step:label,target,expected:source,result:got});
    }
  }
  test("all_eight_parameter_cases",params.size===8);
  test("finite_lean_certificates_ordinary_decide",["private theorem first_inverse","private theorem second_inverse","private theorem third_inverse"].every(s=>src.includes(s))&&(src.match(/\n  decide\n/g)||[]).length===3);
  test("same_witness_used_at_every_edge",["can word\n    (first_inverse","pCan pWord\n    (second_inverse","qCan qWord\n    (third_inverse"].every(s=>src.includes(s)));
  test("physical_equations_from_accepted_originals",src.includes("folded_carry_transition")&&src.includes("folded_emission_no_overflow")&&src.includes("rw [join i (by omega)] at emission")&&src.includes("exact ⟨transition.1,transition.2,emission⟩"));
  test("actual_final_age_from_same_r",src.includes("(k-1-1-1) J r (by omega) rCan"));
  test("boundary_supplier_not_reproved_or_imported",!direct.some(s=>s.includes("Boundary"))&&!src.includes("theorem actual_one_four_twelve_thirteen_growing"));
  const failed=records.filter(x=>!x.pass);
  return {schema:"P196_M265_DISTINCT_ROOT_SOURCE_REVIEW_V1",status:failed.length?"SOURCE_REVIEW_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",source_commit:"ff4fad65e01d64d66af4b79d2d662afbb2cd88af",reviewer:"Root95",author:"M193",source:H(src),audit:H(audit),full_source_read:true,source_unchanged:true,endpoint,complete_definitions:api.definitions,used_accepted_interfaces:input.complete_interfaces,checks:{passed:records.length-failed.length,failed:failed.length,records},independent_finite:{engine:"Independent iterative frontier evaluation of original noOverflowPred and overflowTailPred; head-positive filter and final growing carry checked; multiplicity preserved.",records:finite,parameter_cases:8,level_cases:24,unique_lean_domains:20},mathematical_observations:["The positive actual clock follows from width>=4. previous_columns selects the original actual predecessor, and all five target coefficients are transported through its full nextColumns join.","Completeness of original prefixPredecessors and each exact singleton select the SAME actual previous word. The selected heads4,2,1 are all<=8, so accepted outer_small_no_overflow forces each width to remain unchanged.","Each actual five-cell carry transition and emission is recorded using its SAME canonical source, symmetry, nongrowth bit, and full map. No independently chosen local word substitutes for that source.","The second and third edges use the preceding actual witness at clocks k-1 and k-1-1. Their widths remain equal to W>=9. The final actual width forces positive clock k-3, hence k>=4, without an extra input premise.","All eight bit assignments are preserved as implications. Their finite local inverse lists do not establish full-word realizability or actual occurrence.","The accepted later [1,4,12] growing boundary is neither imported nor reproved. This packet establishes no global exclusion, closed return, descent, or P196 resolution."],source_blockers:failed.map(x=>x.name),native_status:"NOT_RUN",native_invocations:0,accepted_provider_builds:0,accepted_provider_replays:0,p196_status:"UNRESOLVED"};
}
module.exports={review,inversePrefix};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),{H}=require("./evidence_utils.cjs");
 const report=review(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),JSON.parse(fs.readFileSync(process.argv[3],"utf8")),H);
 process.stdout.write(JSON.stringify(report,null,2)+"\n");process.exitCode=report.checks.failed?1:0;
}
