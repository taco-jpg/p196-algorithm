"use strict";
return function check(I) {
  const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
  const obj=k=>JSON.parse(req(k)),helpers=obj("HELPERS");
  const H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl,binderArgs};")();
  const R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
  const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});};
  const yes=(id,a)=>same(id,Boolean(a),true);
  const clean=x=>typeof x==="string"?x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd():x;
  const must=(xs,p,label)=>{const f=xs.filter(p);if(f.length!==1)throw Error("Expected exactly one "+label+"; found "+f.length);return f[0];};
  const manifest=obj("INPUTS");
  for(const item of manifest.inputs){const actual=H.ident(req(item.role));for(const f of["bytes","sha256","git_blob"])same("identity."+item.role+"."+f,actual[f],item.identity[f]);}
  const source=req("SOURCE"),api=obj("API"),parent=obj("PARENT_API"),own=api.declarations,used=api.used_contracts;
  const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
  const key=d=>d.owner+":"+d.qualified;
  same("api.own",own.length,12);same("api.imported",used.length,254);same("api.total",own.length+used.length,266);
  same("api.keys.unique",new Set([...own,...used].map(key)).size,266);
  same("api.total.label",api.counts.total_complete_declarations,266);
  same("api.parent.join",used,[...parent.used_contracts,...parent.declarations]);
  for(const d of own){
    const actual=E.apiDecl(source,d.name,H.ident(source).git_blob);
    for(const f of fields)same("own."+d.name+"."+f,["body","declaration"].includes(f)?clean(actual[f]):actual[f],d[f]);
  }
  for(const d of [...parent.used_contracts,...parent.declarations]){
    const actual=must(used,x=>key(x)===key(d),key(d));
    for(const f of fields)same("parent."+d.qualified+"."+f,actual[f],d[f]);
  }
  let direct=0;
  for(const role of manifest.direct_owner_roles){
    const body=req(role),sha=H.ident(body).git_blob;
    for(const d of used.filter(x=>x.owner===sha)){
      const actual=E.apiDecl(body,d.name,sha);direct++;
      for(const f of fields)same("direct."+role+"."+d.qualified+"."+f,["body","declaration"].includes(f)?clean(actual[f]):actual[f],d[f]);
    }
  }
  same("owner.direct.count",direct,manifest.direct_owner_contracts);
  same("owner.direct.roles",manifest.direct_owner_roles.length,21);
  const get=n=>must(own,d=>d.name===n,n);
  same("private.copied.count",api.copied_private.length,6);
  for(const c of api.copied_private){
    const donorRole=c.name==="physical_cells"?"H4_OWNER":"PARENT_SOURCE";
    const donor=E.apiDecl(req(donorRole),c.name,c.owner),selected=get(c.name);
    same("private."+c.name+".literal",selected.declaration,clean(donor.declaration));
    same("private."+c.name+".metadata",c.declaration,selected.declaration);
    same("private."+c.name+".owner",c.owner,H.ident(req(donorRole)).git_blob);
  }
  const partialNames=[...req("PARTIAL").matchAll(/^(?:private )?(?:def|theorem) (\S+)/gm)].map(m=>m[1]);
  same("partial.declarations",partialNames.length,7);
  for(const n of partialNames)same("partial."+n+".unchanged",get(n).declaration,clean(E.apiDecl(req("PARTIAL"),n,H.ident(req("PARTIAL")).git_blob).declaration));
  const publicOwn=own.filter(d=>!d.header.startsWith("private "));
  same("public.own.count",publicOwn.length,6);
  const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
  same("public.blocks",pb.length,6);same("public.args",pb.reduce((x,b)=>x+b.args.length,0),119);
  same("public.body",pb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,2);
  same("full.blocks",fb.length,572);same("full.args",fb.reduce((x,b)=>x+b.args.length,0),6195);
  same("full.parent.blocks",old.length,566);same("full.query.unique",new Set(fb.map(b=>b.query)).size,572);
  const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length;
  const rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
  same("full.terminal_rfl",tr,326);same("full.recursive",rec,5);same("full.constructor",con,1);same("full.complete.body",tr+rec+con,332);
  for(let n=0;n<old.length;n++){same("audit.parent."+n+".query",fb[n].query,old[n].query);same("audit.parent."+n+".whole",fb[n].block,old[n].block);}
  for(let n=0;n<publicOwn.length;n++){
    const d=publicOwn[n],b=pb[n],q=fb[old.length+n];
    same("audit.public."+d.name+".query",b.query,d.qualified);
    same("audit.public."+d.name+".binders",b.binders,d.binders);
    same("audit.public."+d.name+".args",b.args,d.args);
    const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;
    same("audit.public."+d.name+".type",b.type,expected);
    same("audit.public."+d.name+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
    same("audit.full."+d.name+".whole",q.block,b.block);
    yes("audit.public."+d.name+".namespace",b.opens.includes(d.namespace));
  }
  const generated=Function(req("GENERATOR"))()(I);
  same("generator.public.whole",generated.public,req("PUBLIC"));same("generator.full.whole",generated.full,req("FULL"));
  const inv=obj("INVERSE");
  const unique=(s,t)=>{if(!t||s.indexOf(t)<0||s.indexOf(t)!==s.lastIndexOf(t))throw Error("Nonunique exact span");};
  function sourceApply(s,reverse){
    for(const op of reverse?[...inv.source.operations].reverse():inv.source.operations){
      if(op.op==="replace_once"){const a=reverse?op.after:op.before,b=reverse?op.before:op.after;unique(s,a);s=s.replace(a,b);}
      else if(op.op==="insert_before"){if(reverse){unique(s,op.text);s=s.replace(op.text,"");}else{unique(s,op.marker);s=s.replace(op.marker,op.text+op.marker);}}
      else throw Error("Unknown source operation");
    }return s;
  }
  same("inverse.source.forward",sourceApply(req("PARTIAL"),false),source);
  same("inverse.source.backward",sourceApply(source,true),req("PARTIAL"));
  same("inverse.source.spans",inv.source.operations.length,3);
  const [imp,suffix]=inv.full_audit.operations;
  yes("inverse.audit.initial",req("PARENT_FULL").startsWith(imp.before));
  same("inverse.audit.forward",imp.after+req("PARENT_FULL").slice(imp.before.length)+suffix.text,req("FULL"));
  yes("inverse.audit.tail",req("FULL").endsWith(suffix.text));
  same("inverse.audit.backward",imp.before+req("FULL").slice(imp.after.length,-suffix.text.length),req("PARENT_FULL"));
  const apiForward=JSON.parse(req("PARENT_API")),apiBackward=JSON.parse(req("API"));
  for(const op of inv.api.operations){
    if(op.op==="delete"){same("inverse.api.before."+op.key,apiForward[op.key],op.old);delete apiForward[op.key];}
    else if(op.op==="add"){yes("inverse.api.absent."+op.key,!(op.key in apiForward));apiForward[op.key]=op.value;}
    else if(op.op==="replace"){same("inverse.api.before."+op.key,apiForward[op.key],op.old);apiForward[op.key]=op.value;}
    else if(op.op==="append_array"){same("inverse.api.old_length."+op.key,apiForward[op.key].length,op.old_length);apiForward[op.key].push(...op.items);}
    else throw Error("Unknown API operation");
  }
  for(const op of [...inv.api.operations].reverse()){
    if(op.op==="add")delete apiBackward[op.key];
    else if(op.op==="delete")apiBackward[op.key]=op.old;
    else if(op.op==="replace")apiBackward[op.key]=op.old;
    else if(op.op==="append_array"){same("inverse.api.appended."+op.key,apiBackward[op.key].slice(op.old_length),op.items);apiBackward[op.key].splice(op.old_length);}
  }
  const serial=(o,ks)=>JSON.stringify(Object.fromEntries(ks.map(k=>[k,o[k]])),null,2)+"\n";
  same("inverse.api.forward",serial(apiForward,inv.api.after_key_order),req("API"));
  same("inverse.api.backward",serial(apiBackward,inv.api.before_key_order),req("PARENT_API"));
  const endpoint=get("seventeen_high_eighteen_prior_eight_band");
  const parentEndpoint=must(parent.declarations,d=>d.name==="seventeen_high_eighteen_outer_fourteen_prior_eight","R456 endpoint");
  same("original17.binders",endpoint.binders,parentEndpoint.binders);
  same("original17.arity",endpoint.arity,17);
  yes("original17.wholeParentFirst",endpoint.type.startsWith("("+parentEndpoint.type+") ∧"));
  same("original17.parent.calls",(endpoint.body.match(/have retained := seventeen_high_eighteen_outer_fourteen_prior_eight/g)||[]).length,1);
  same("original17.room.calls",(endpoint.body.match(/have ten := actual_prior_eight_intrinsic_room/g)||[]).length,1);
  same("original17.consumer.calls",(endpoint.body.match(/exact actual_prior_eight_earlier_band/g)||[]).length,1);
  for(const token of["refine ⟨retained, ?_⟩","supplied.2 count positive bounded walk eighteen","precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa","priorSupply bHigh aFirst bFirst aLast cLow","refine ⟨prior.1, ?_⟩","intro eightValue","have outer := prior.2 eightValue","before (n - 3)","3 + (n - 3) = n"])
    yes("original17.retention."+token,endpoint.body.includes(token));
  yes("original17.roomBeforeBands",endpoint.body.indexOf("have ten :=")<endpoint.body.indexOf("have bands :"));
  yes("original17.originalCurrentBand",endpoint.body.includes("bands (i + 2 * count - 6)"));
  yes("original17.originalPreviousBand",endpoint.body.includes("bands (i + 2 * count - 7)"));
  const supply=obj("SUPPLY");
  same("supply.binders",supply.original17.binders,endpoint.binders);same("supply.args",supply.original17.arguments,endpoint.args);
  same("supply.wholeParent",supply.original17.whole_parent_type,parentEndpoint.type);
  same("supply.noNewInput",supply.original17.new_arguments,0);
  same("supply.quantified.whole",supply.quantified_endpoint.complete_body,get("SeventeenHighEighteenPriorEightBandData").body);
  same("supply.state.whole",supply.complete_new_state,get("EighteenPriorEightEarlierAt").body);
  same("supply.terminal.guards",supply.guards.terminal_five,["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"]);
  same("supply.outer.guards",supply.guards.outer_five,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0"]);
  same("supply.Q8",supply.guards.selected_conditional,"q (s - 5) = 8");
  const room=get("actual_prior_eight_intrinsic_room").body,contradiction=get("actual_prior_eight_not_one").body;
  for(const token of["priorF","deepF","fThree","e (s - 5) = 1 ∨ e (s - 5) = 2","by_cases atEight : s = 8","by_cases atNine : s = 9","rw [index, fThree] at priorF","rw [index, fThree] at deepF"])
    yes("room.actualF."+token,room.includes(token));
  for(const token of["intro oneH","have currentNine := currentBand.1.1.1","have previousNine := previousBand.1.1.1","have previousH : h (s - 7) = 12","actual_growing_cell W q (s - 6)","actual_growing_cell W q (s - 7)","folded_carry_transition q W (s - 8)","have actualOlderBack := older.2","aq.2.2.1 (s - 8)","rcases modes with one | tenValue"])
    yes("H1.actual."+token,contradiction.includes(token));
  for(const token of["carry h (s - 6) = 1","carry h (P - (s - 6)) = 0","carry p (s - 6) = 0","carry p (P - (s - 6)) = 0"])
    yes("H1.sharedCuts."+token,contradiction.includes(token));
  yes("H1.beforeMap.olderIndex",contradiction.indexOf("have olderNext")<contradiction.indexOf("have older := folded_carry_transition"));
  const state=get("EighteenPriorEightEarlierAt").body,proof=get("actual_prior_eight_earlier_band").body;
  yes("state.wholeR456First",state.startsWith("EighteenPriorEightOuterAt"));
  for(const token of["10 ≤ s","GrowingCoupledNineAt W P q h p g (s - 6)","GrowingCoupledNineAt W P q h p g (s - 7)","H4CellsAt W P q h p g u v (s - 6)","h (s - 6) ≠ 1","H4NineAt W P q h p g u v (s - 6) 1 4 9 0 1 0 1","FlatNineAt P h p g (s - 6)","q (s - 6) = 10 →","OneTenPhaseAt W P q h p g u v (s - 6) 0 1 0"])
    yes("state.complete."+token,state.includes(token));
  same("state.actualPhysical.calls",(proof.match(/have cells := physical_cells/g)||[]).length,1);
  same("state.notOne.calls",(proof.match(/have notOne := actual_prior_eight_not_one/g)||[]).length,1);
  yes("state.noMissingOriginalBand",proof.includes("flat, currentBand"));
  yes("state.Q10conditional",proof.includes("intro qTen")&&proof.includes("uTwelve, vFive, qTen"));
  for(const token of["using farULow","using farUBack","using farVLow","using farVBack","using qOut"])
    yes("state.OneTen.actual."+token,proof.includes(token));
  const consumers=obj("CONSUMERS");
  same("consumer.contract.count",consumers.contracts.length,2);
  for(const item of consumers.contracts){
    const role=item.name==="h4_direct_flat"?"H4_OWNER":"ONE_TEN_TRANSPORT_OWNER";
    same("consumer."+item.name+".source",item.source,H.ident(req(role)));
    const actual=E.apiDecl(req(role),item.name,item.source.git_blob);
    for(const f of fields)same("consumer."+item.name+"."+f,item.contract[f],actual[f]);
    yes("consumer."+item.name+".notInvoked",item.status.includes("NOT_INVOKED"));
  }
  for(const [prop,name]of[["one_ten_definition","OneTenPhaseAt"],["h4_definition","H4NineAt"]]){
    const d=must(used,x=>x.name===name,name);
    for(const f of fields)same("consumer.definition."+name+"."+f,consumers[prop][f],d[f]);
  }
  yes("consumer.Q1boundary",consumers.uncovered[0].missing_for_OneTenPhaseAt.includes("q i = 10"));
  same("consumer.noNewInput",consumers.original_scope_requirements.no_original_input_added,true);
  const mask=R.maskLeanPreservingLength(source);
  yes("source.noWrongR9Cast",!/\bEarlierQOneActualPorts\b/.test(mask));
  yes("source.noNewTraversal",!/\b(?:reversed_h_to_existing_exit|cluster_to_classified_terminal|high_direct_flat_to_existing_exit|one_ten_to_existing_exit|h4_direct_flat)\b/.test(mask));
  yes("source.noUnavailableTokens",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b|\bNat\.find\b|\bMathlib\b/.test(mask));
  same("source.singleImport",[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight"]);
  yes("source.autoImplicit",source.includes("set_option autoImplicit false"));
  yes("source.async",source.includes("set_option Elab.async false"));
  same("history.noSourceEdits",obj("HISTORY").source_after_selection_changes,0);
  same("history.counts",obj("HISTORY").count_labels.R457,{own:12,imported:254,total:266});
  same("argument.topics",obj("ARGUMENT").topics.length,30);
  for(const role of["API","SUPPLY","ARGUMENT","DEPENDENCIES","HISTORY","CONSUMERS"])for(const f of["native","host","provider","ref","enumeration"])same("scope."+role+"."+f,obj(role).execution[f],0);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"R457_SOURCE_DATA_CHECK_REPORT_V1",status:failed.length?"CHECK_FAILURE":"PASS_SOURCE_DATA_ONLY",
    selection:{source:H.ident(source),public:H.ident(req("PUBLIC")),full:H.ident(req("FULL")),api:H.ident(req("API"))},input_manifest:H.ident(req("INPUTS")),
    counts:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length,own_contracts:12,imported_contracts:254,total_contracts:266,
      direct_owner_contracts:direct,direct_owners:21,reference_consumers:2,inputs:manifest.inputs.length,topics:30,public:[6,119,2],full:[572,6195,332]},
    checks,failures:failed,execution:{javascript:"executed source/text/API/hash comparisons",lean_parser:0,lean_compiler:0,native:0,host:0,provider:0,ref:0,enumeration:0},
    scope:"Source/API evidence only. H1 is excluded under the complete supplied context; H4 and Q1-flat remain. No new transport, count, global closure or native admission."};
};