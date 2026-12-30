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

function review(input,known119,H){
 const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pn=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.blob});
 const src=input.source,audit=input.audit,api=input.API,deps=input.dependencies;
 test("complete_source_identity",eq(H(src),pn(api.source)));
 test("complete_audit_identity",eq(H(audit),pn(api.audit)));
 test("new_leaf_uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED");
 test("no_proof_holes",!/\b(sorry|admit|native_decide)\b/.test(src)&&!/(^|\n)\s*(axiom|unsafe|constant)\b/.test(src));
 test("two_public_endpoints",api.endpoints.length===2&&(src.match(/^theorem /gm)||[]).length===2);
 const callers=[["k","W","e","f","digits","hW","he","hf","can","word"],["k","W","c","e","f","digits","hW","hc","he","hf","can","word"]];
 for(let n=0;n<2;n++){const ep=api.endpoints[n];test("whole_type_"+n,src.includes(ep.declaration+" := by")&&eq(H(ep.raw_type),ep.raw_type_pin));test("caller_order_"+n,eq(ep.arguments,callers[n]));test("named_audit_"+n,audit.includes("example"+ep.raw_type+" :=")&&audit.includes(ep.local_name+" "+ep.arguments.join(" ")));}
 test("full_301_254_byte_types",api.endpoints[0].raw_type_pin.bytes===301&&api.endpoints[1].raw_type_pin.bytes===254);
 for(const def of api.definitions){test("complete_definition_"+def.local_name,src.includes(def.declaration)&&eq(H(def.declaration),def.pin));test("expanded_definition_audit_"+def.local_name,audit.includes(def.body));}
 test("three_complete_predicates",api.definitions.length===3&&eq(api.definitions.map(x=>x.pin.bytes),[82,764,574]));
 for(const def of api.complete_inherited_predicates){test("accepted_parent_"+def.name,Object.values(input.supplier_sources).some(s=>s.body.includes(def.declaration))&&eq(H(def.declaration),def.pin));const body=def.declaration.slice(def.declaration.indexOf(" : Prop :=")+10).trim();test("accepted_parent_audit_"+def.name,audit.includes(body));}
 test("whole_inherited443_448",eq(api.complete_inherited_predicates.map(x=>x.pin.bytes),[443,448]));
 for(const [name,supplier] of Object.entries(input.supplier_sources))test("whole_supplier_"+name,eq(H(supplier.body),pn(supplier.pin)));
 const headers=deps.complete_imported_interfaces;
 for(const h of headers){const supplier=input.supplier_sources[h.supplier];test("full_imported_header_"+h.name,!!supplier&&supplier.body.includes(h.header)&&eq(H(h.header),h.header_pin)&&eq(H(supplier.body),pn(h.source_pin))&&!h.private);}
 test("all12_interfaces",headers.length===12);
 const pair=x=>({module:x.module,imports:x.imports,source:pn(x.source),object:pn(x.object)});
 test("original119_unchanged",input.original119.length===119&&known119.length===119&&input.original119.every(x=>{const r=known119.find(y=>y.module===x.module);return r&&eq(pair(x),pair(r));}));
 const all=deps.accepted_providers,names=new Set(all.map(x=>x.module));
 test("current121_accepted_zero_pending",all.length===121&&names.size===121&&deps.pending_providers.length===0);
 test("original119_retained",known119.every(x=>{const r=all.find(y=>y.module===x.module);return r&&eq(pair(x),pair(r));}));
 const gm=JSON.parse(input.original_gates.M255),gl=JSON.parse(input.original_gates.LowSmall);
 const sm=input.supplier_sources.M255,sl=input.supplier_sources.LowSmall;
 const pm=all.find(x=>x.module===sm.module),pl=all.find(x=>x.module===sl.module);
 test("M255_source_object_exact",eq(pn(pm.source),pn(gm.source))&&eq(pn(pm.object),pn(gm.object))&&eq(H(sm.body),pn(gm.source)));
 test("M255_primary_gate_identity",eq(H(input.original_gates.M255),pn(pm.locators.acceptance_pin)));
 test("M255_prior_gate_all_three_pass",gm.status==="COMPILE_REPLAY_FULL_AUDIT_PASS"&&gm.result.accepted&&gm.result.stages.length===3&&gm.result.stages.every(s=>s.returncode===0&&!s.timed_out&&s.status==="PASS"&&s.only_permitted_axioms&&s.providers_unchanged&&s.inputs_unchanged));
 test("LowSmall_source_object_exact",eq(pn(pl.source),pn(gl.target.source))&&eq(pn(pl.object),pn(gl.object))&&eq(H(sl.body),pn(gl.target.source)));
 test("LowSmall_primary_gate_identity",eq(H(input.original_gates.LowSmall),pn(pl.acceptance.primary_result)));
 test("LowSmall_prior_gate_all_three_pass",gl.status==="PASSED"&&gl.stages.length===3&&gl.stages.every(s=>s.exit_code===0&&!s.wall_timeout&&s.status==="passed")&&gl.same_object_unchanged&&gl.input_files_unchanged);
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 test("LowSmall_prior_axioms_permitted",[gl.build_axioms,gl.imported_axioms].every(a=>Object.values(a).every(xs=>xs.every(x=>allowed.has(x)))));
 const holes=[],vis=new Set(),active=new Set(),cycles=[];function visit(n){if(n==="Std"||n==="Lean")return;if(active.has(n)){cycles.push(n);return;}if(vis.has(n))return;const x=all.find(y=>y.module===n);if(!x){holes.push(n);return;}active.add(n);for(const d of x.imports)visit(d);active.delete(n);vis.add(n);}for(const root of deps.direct_imports)visit(root);
 test("full121_reachable_acyclic",vis.size===121&&!holes.length&&!cycles.length,{reachable:vis.size,holes,cycles});
 const first=[],second=[];
 for(let c=0;c<2;c++)for(let e=0;e<2;e++)for(let f=0;f<2;f++){const w=[10,12,18,17+c,2+c+e+9*f],v=c===0?11+4*f+e*f:1+e+5*f-e*f,expected=[[5,6,9,8+c,v]],actual=inversePrefix(w);test("original_inverse_first_"+[c,e,f].join(""),eq(actual.all,expected)&&!actual.growing.length);first.push({c,e,f,current:w,expected,actual});}
 for(let e=0;e<2;e++)for(let f=0;f<2;f++){const w=[5,6,9,8,11+4*f+e*f],expected=[[2,13,4,4,5+2*f+e*f],[2,13,9,3,15+2*f+e*f]],actual=inversePrefix(w);test("original_inverse_second_"+[e,f].join(""),eq(actual.all,expected)&&!actual.growing.length);second.push({e,f,current:w,expected,actual});}
 const generic=inversePrefix([5,6,9,8]);test("generic_growing_alternatives_really_exist",generic.growing.length>0);
 const fourth18=[];for(const v of [1,2,6])fourth18.push({current:[5,6,9,9,v],inverse:inversePrefix([5,6,9,9,v])});
 test("c_one_further_modes_retained",src.includes("(c=0 →")&&src.includes("intro zero")&&!src.includes("c=1 →"));
 test("SAME_first_witness_used_by_second",src.includes("(k-1) K e f previous (by omega) he hf pcan selectedZero")&&src.includes("earlier,L,second,sameL.trans sameK"));
 test("small_obstruction_exact_guard",src.includes("(k-1) K 4 previous (by omega) (by decide) pcan forbidden4"));
 test("actual_five_cell_exports",src.includes("(∀ i, i<5 →")&&src.includes("folded_carry_transition")&&src.includes("folded_emission_no_overflow")&&src.includes("join i (by omega)"));
 test("no_M265_M266_import",!src.includes("import P196.Actual196NongrowthAdjacency.NineSeventeenFourFiveAncestry")&&!src.includes("import P196.Actual196NongrowthAdjacency.OneFourTwelveSelectedFiveGrowing"));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"P196_M267_ROOT_DISTINCT_SOURCE_REVIEW_V1",status:failures.length?"SOURCE_REVIEW_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95",author:"M193/Serotine659",candidate_commit:"bb984fa39565019afd0b5de654965e9eb166f92c",source:H(src),audit:H(audit),complete_endpoints:api.endpoints,complete_definitions:api.definitions,complete_inherited_predicates:api.complete_inherited_predicates,checks:{passed:checks.length-failures.length,failed:failures.length,records:checks},independent_inverse:{first,second,generic_fourth8:generic,retained_fourth18:fourth18},mathematical_findings:["Both endpoints keep the actual canonical caller and only an own-width6 guard; the original predecessor theorem gives enough room for all five cells.","The selected first source has small head5, so the original outer-small theorem gives mode0 and equal width. Its exported five-step predicate retains the whole accepted M255 and Structure contracts.","At c0, the selected fifth11/15/16 removes all growing prefix candidates. The accepted LowSmall theorem applies to the SAME discarded row [2,13,4,4] at its own width.","The next predecessor is attached to the SAME first previous/K at clock k-1. Its canonical clock and width support the reported age bounds without adding an age premise.","The c1 [5,6,9,9] source remains in full. Its later incoming mode is not constrained by this proof.","Generic [5,6,9,8] has growing alternatives, so removing the selected-fifth premise would be unsound."],source_changes:0,audit_changes:0,identified_source_objections:failures.map(x=>x.name),native_status:"NOT_RUN",native_invocations:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,p196_status:"UNRESOLVED"};
}
module.exports={review,inversePrefix};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),{H}=require("./evidence_utils.cjs");
 const r=review(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),JSON.parse(fs.readFileSync(process.argv[3],"utf8")).accepted_providers,H);
 process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.checks.failed?1:0;
}
