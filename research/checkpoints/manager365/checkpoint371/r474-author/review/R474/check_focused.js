"use strict";
return function checkR474(I) {
  function req(k){if(typeof I[k]!=="string")throw Error("Missing named input: "+k);return I[k];}
  const helpers=JSON.parse(req("HELPERS"));
  const H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl};")(),R=Function(helpers.R+";return {maskLeanPreservingLength};")();
  const P=Function(req("PARSER"))();
  const clean=x=>x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd();
  const checks=[];
  function add(name,passed,details){checks.push({name,passed:!!passed,...(details===undefined?{}:{details})});}
  function eq(name,a,b){add(name,a===b,a===b?undefined:{expected_type:typeof b,actual_type:typeof a,expected_length:typeof b==="string"?b.length:null,actual_length:typeof a==="string"?a.length:null});}
  function one(list,predicate,label){const a=list.filter(predicate);if(a.length!==1)throw Error("Named lookup "+label+" matches "+a.length);return a[0];}
  const manifest=JSON.parse(req("INPUTS"));
  for(const item of manifest.inputs){
    const actual=H.ident(req(item.role));
    for(const key of ["bytes","sha256","git_blob"])eq("identity."+item.role+"."+key,actual[key],item.identity[key]);
  }
  const src=req("SOURCE"),api=JSON.parse(req("API")),pa=JSON.parse(req("PARENT_API"));
  const inv=JSON.parse(req("INVERSE")),supply=JSON.parse(req("SUPPLY")),arg=JSON.parse(req("ARGUMENT")),history=JSON.parse(req("HISTORY")),deps=JSON.parse(req("DEPENDENCIES")),consumer=JSON.parse(req("CONSUMER"));
  const ownNames=[...src.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  eq("source.own_count",ownNames.length,10);
  eq("source.private_count",[...src.matchAll(/^private (?:def|theorem) /gm)].length,6);
  eq("source.public_count",[...src.matchAll(/^(?:def|theorem) /gm)].length,4);
  const ds=ownNames.map(name=>{const d=E.apiDecl(src,name,api.source.git_blob);d.body=clean(d.body);d.declaration=d.declaration.trimEnd();return d;});
  for(const d of ds){
    const held=one(api.declarations,x=>x.qualified===d.qualified,"own "+d.qualified);
    for(const key of ["name","qualified","namespace","kind","header","binders","type","body","declaration","owner"])eq("own."+d.name+"."+key,d[key],held[key]);
    eq("own."+d.name+".args",JSON.stringify(d.args),JSON.stringify(held.args));
  }
  for(let n=0;n<6;n++){
    eq("donor."+ds[n].name,ds[n].declaration,pa.declarations[n].declaration.trimEnd());
    eq("donor_metadata."+ds[n].name,api.copied_private[n].declaration_literal,true);
  }
  const point=one(ds,x=>x.name==="EighteenExceptionalTwelvePredecessorAt","point");
  const local=one(ds,x=>x.name==="actual_exceptional_twelve_predecessor","local");
  const quant=one(ds,x=>x.name==="SeventeenHighEighteenExceptionalTwelvePredecessorData","quant");
  const raw=one(ds,x=>x.name==="seventeen_high_eighteen_exceptional_twelve_predecessor","raw");
  const pPoint=one(pa.declarations,x=>x.name==="EighteenPriorEightOnePhysicalMiddleAt","parent point");
  const pLocal=one(pa.declarations,x=>x.name==="actual_prior_eight_one_physical_middle","parent local");
  const pQuant=one(pa.declarations,x=>x.name==="SeventeenHighEighteenPriorEightOnePhysicalMiddleData","parent quant");
  const pRaw=one(pa.declarations,x=>x.name==="seventeen_high_eighteen_prior_eight_one_physical_middle","parent raw");
  eq("raw.original17",raw.binders,pRaw.binders);eq("raw.arity17",raw.arity,17);
  eq("point.arity19",point.arity,19);eq("local.arity20",local.arity,20);eq("quant.arity16",quant.arity,16);
  eq("raw.whole_parent_type",raw.type,"("+pRaw.type+") ∧\n    SeventeenHighEighteenExceptionalTwelvePredecessorData L W P J a r u v q h p g b c e f");
  eq("raw.single_parent_call",raw.body.split("seventeen_high_eighteen_prior_eight_one_physical_middle").length-1,1);
  eq("raw.adapter_body",raw.body,pRaw.body.replace("seventeen_high_eighteen_prior_eight_one_tau_zero_q_one","seventeen_high_eighteen_prior_eight_one_physical_middle").replace("actual_prior_eight_one_physical_middle","actual_exceptional_twelve_predecessor"));
  eq("quant.guards_literal",quant.body,pQuant.body.replaceAll("EighteenPriorEightOnePhysicalMiddleAt","EighteenExceptionalTwelvePredecessorAt"));
  eq("local.only_parent_binder",local.binders,pLocal.binders.replace("EighteenPriorEightOneTauZeroQOneAt","EighteenPriorEightOnePhysicalMiddleAt"));
  eq("supply.local_header",supply.entry_contract,local.header);eq("supply.raw_header",supply.raw17_contract,raw.header);
  const fields=supply.new_predicate_fields;
  eq("supply.fields46",fields.length,46);
  fields.forEach((f,n)=>{eq("supply.field_index."+n,f.index,n+1);add("supply.field_literal."+n,point.body.includes(f.field));});
  eq("point.complete_body",point.body,"EighteenPriorEightOnePhysicalMiddleAt L W P J a r u v q h p g b c e f i s j ∧\n  (q (s - 8) = 1 → a (s - 9) = 12 →\n    "+fields.map(x=>x.field).join(" ∧\n    ")+")");
  const startPrefix=pLocal.body.slice(0,pLocal.body.indexOf("  refine ⟨saved, ?_⟩"))
    .replace("  rcases old with ⟨zeroData, profileSupply⟩","  rcases old with ⟨parent, physicalSupply⟩\n  rcases parent with ⟨zeroData, profileSupply⟩")
    .replace("  have transported := flat.1\n","  have transported := flat.1\n  have sameExit : j = s + 1 := transported.2.2.2.2.1\n");
  add("local.parent_extraction_prefix",local.body.startsWith(startPrefix));
  const markers=[
    "rcases exceptionalSupply aTwelveHere with",
    "have qAtXBackZero : carry q (W - (s - 9)) = 0",
    "have rcZ := actual_ng_cell W r (s - 10)",
    "have ucZ := actual_ng_cell W u (s - 10)",
    "have vcZ := actual_ng_cell W v (s - 10)",
    "have aZCell := actual_growing_cell L a (s - 10)",
    "have aWTransition := folded_carry_transition a L (s - 11)",
    "have bcW := actual_ng_cell L b (s - 11)",
    "have ccW := actual_ng_cell L c (s - 11)",
    "have ecW := actual_ng_cell L e (s - 11)",
    "have eWLower : 10 ≤ e (s - 11)",
    "have fcW := actual_growing_cell J f (s - 11)",
    "have fVTransition := folded_carry_transition f J (s - 12)",
    "rw [lastNext, fRefOldest] at fVTransition",
    "have eWUpper : e (s - 11) ≤ 10",
    "have fVNine : f (s - 12) = 9",
    "have sixteen : 16 ≤ s",
    "rw [atThree, fThree] at fVNine",
    "have priorBand := originalBefore (s - 10)",
    "have cellsZ := physical_cells W P q h p g u v (s - 10)",
    "have qWTransition := folded_carry_transition q W (s - 11)",
    "have hZUpper : h (s - 10) ≤ 11",
    "have aWCell := actual_growing_cell L a (s - 11)",
    "have aVTransition := folded_carry_transition a L (s - 12)",
    "have aLower : a (s - 11) ≤ r (s - 11)",
    "have rcW := actual_ng_cell W r (s - 11)",
    "have ucW := actual_ng_cell W u (s - 11)",
    "have vcW := actual_ng_cell W v (s - 11)",
    "have rWSmall : r (s - 11) ≤ 1",
    "have rWTwo : r (s - 11) = 2",
    "have reversed : ReversedHNineAt W P q h p g u v (s - 10)",
    "have trueUVW := true_uv_at W u v q (s - 11)"
  ];
  markers.forEach((m,n)=>add("source.stage."+n,local.body.includes(m)));
  const order=[
    ["fifteen,","have fcW :="],
    ["have eWLower","have fcW :="],
    ["have fcW :=","have eWUpper"],
    ["have fVNine","have sixteen"],
    ["have sameExit","have priorBand"],
    ["have priorBand","have cellsZ"],
    ["have hZUpper","have hpAtZ"],
    ["have aLower","have qTenAtZ"],
    ["have qTenAtZ","have qSeventeenAtW"],
    ["have qSeventeenAtW","have reversed"]
  ];
  order.forEach(([a,b],n)=>add("source.order."+n,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b)));
  add("source.no_new_transport",!/(?:reversed_h_to_existing_exit|one_ten_to_existing_exit|ten_phase_to_existing_exit)\s/.test(local.body));
  add("source.no_TenCarryPhase",!local.body.includes("TenCarryPhaseAt"));
  add("source.no_unavailable_proof_tokens",!(/\b(?:sorry|admit|axiom|native_decide|by_contra)\b|Nat\.find/.test(src)));
  add("source.autoImplicit_false",src.includes("set_option autoImplicit false"));
  add("source.async_false",src.includes("set_option Elab.async false"));
  eq("api.complete_contracts",api.declarations.length+api.used_contracts.length,421);
  eq("api.inherited_literal",JSON.stringify(api.used_contracts),JSON.stringify([...pa.used_contracts,...pa.declarations]));
  eq("api.counts",JSON.stringify(api.counts),JSON.stringify({own_declarations:10,public_declarations:4,private_declarations:6,imported_complete_declarations:411,total_complete_declarations:421,public:[4,72,2],full:[647,7517,370],body_partition:{terminal_rfl:364,recursive:5,constructor:1}}));
  const direct=[
    ["FOUNDATION","Admissible"],["FOUNDATION","carry_bounded"],
    ["FOUNDATION","folded_carry_transition"],["FOUNDATION","next_column_no_overflow"],
    ["FOUNDATION","next_column_overflow_interior"],
    ["RH_OWNER","ReversedHNineAt"],["RH_OWNER","TrueUVAt"],["RH_OWNER","true_uv_at"],
    ["H4_OWNER","H4CellsAt"],["H4_OWNER","H4NineAt"],
    ["BAND_OWNER","GrowingCoupledNineAt"],["TRANSPORT_OWNER","EighteenPriorEightOneTransportAt"]
  ];
  for(const[role,name]of direct){
    const sha=one(manifest.inputs,x=>x.role===role,"manifest "+role).identity.git_blob;
    const d=E.apiDecl(req(role),name,sha);d.body=clean(d.body);
    const held=one(api.used_contracts,x=>x.owner===sha&&x.qualified===d.qualified,role+" "+name);
    for(const key of ["header","binders","type","body","qualified","kind","owner"])eq("owner."+role+"."+name+"."+key,d[key],held[key]);
  }
  const generated=Function(req("AUDIT_GENERATOR"))()({HELPERS:req("HELPERS"),SOURCE:src,PARENT_FULL:req("PARENT_FULL")});
  eq("audit.public_generator",req("PUBLIC"),generated.public);
  eq("audit.full_generator",req("FULL"),generated.full);
  const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),parentBlocks=P.blocks(req("PARENT_FULL"));
  eq("audit.public_count",pb.length,4);eq("audit.public_binders",pb.reduce((s,x)=>s+x.args.length,0),72);
  eq("audit.public_body_count",pb.filter(x=>x.proof==="exact Iff.rfl").length,2);
  eq("audit.full_count",fb.length,647);eq("audit.full_binders",fb.reduce((s,x)=>s+x.args.length,0),7517);
  eq("audit.full_terminal_body_subset",fb.filter(x=>/^exact (?:Iff\.rfl|rfl)$/.test(x.proof)).length,364);
  eq("audit.parent_count",parentBlocks.length,643);
  eq("audit.all643_parent_blocks",JSON.stringify(fb.slice(0,643).map(x=>x.block)),JSON.stringify(parentBlocks.map(x=>x.block)));
  for(let n=0;n<4;n++){
    const d=ds.filter(x=>!x.declaration.startsWith("private "))[n],b=pb[n],last=fb[643+n];
    eq("audit.public."+n+".query",b.query,d.qualified);
    eq("audit.public."+n+".binders",b.binders,d.binders);
    eq("audit.public."+n+".args",JSON.stringify(b.args),JSON.stringify(d.args));
    eq("audit.public."+n+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
    eq("audit.public."+n+".type",b.type,d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type);
    eq("audit.full_added."+n,last.block,b.block);
  }
  for(const role of ["PUBLIC","FULL"]){
    const body=req(role),masked=R.maskLeanPreservingLength(body);
    const imports=[...masked.matchAll(/^import /gm)].map(x=>x.index);
    const firstOrdinary=masked.search(/^(?:open |set_option |example|#print)/m);
    add("audit."+role+".leading_import_header",imports.length>0&&imports.every(x=>x<firstOrdinary));
    add("audit."+role+".autoImplicit",body.includes("set_option autoImplicit false"));
    add("audit."+role+".async",body.includes("set_option Elab.async false"));
    eq("audit."+role+".print_axioms",[...body.matchAll(/^#print axioms /gm)].length,role==="PUBLIC"?4:647);
  }
  eq("inverse.source_whole",inv.source_operation.body,src);
  eq("inverse.source_pieces",inv.source_operation.source_pieces.map(x=>x.body).join(""),src);
  add("inverse.full_suffix",req("FULL").endsWith(inv.full_inverse.suffix));
  const stripped=req("FULL").slice(0,-inv.full_inverse.suffix.length);
  eq("inverse.full_parent",inv.full_inverse.parent_import+stripped.slice(inv.full_inverse.selected_import.length),req("PARENT_FULL"));
  eq("inverse.public",inv.public_operation.body,req("PUBLIC"));
  eq("scope.native",api.execution.native,0);eq("scope.enumeration",api.execution.enumeration,0);
  eq("scope.no_exclusion",api.scope.exceptional_arm_exclusion,false);
  eq("scope.parent_pending",api.scope.parent_R473_peer,"PENDING_AT_CONSTRUCTION");
  eq("scope.new_transport",api.scope.new_transport,false);
  eq("scope.topics32",arg.topics.length,32);
  eq("scope.consumer_profiles3",consumer.actual_remaining_profiles.length,3);
  eq("scope.supply_guard_count",supply.conditional_guard.length,2);
  eq("scope.parent_addendum",supply.parent_peer_join.git_blob,"d30d7dac1c3e3ced455b7276b8bd55dc48ab347f");
  eq("scope.corrected_parent",history.events[0].selected,"5c339f996b7cbbfef073965586c2030342ff1085");
  eq("scope.original_rejected",history.events[0].rejected_original,"a3f0130e00e3d0aeffdbcf3ad8490f9722b398ec");
  eq("dependency.parent_source",deps.direct_parent.source.git_blob,pa.source.git_blob);
  const failed=checks.filter(x=>!x.passed);
  return {schema:"R474_FOCUSED_SOURCE_API_REPORT_V1",status:failed.length?"CHECKS_FAILED_SOURCE_ONLY":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,records:checks,mathematical_topics:32,source:api.source,public:api.public,full:api.full,counts:api.counts,execution:{native:0,host:0,provider:0,ref:0,branch:0,enumeration:0},qualification:"Source/DATA checks and source inspection are not Lean compilation or an independent proof verdict. Inherited declarations and audit assertions are compared literally, not mathematically replayed."};
};
