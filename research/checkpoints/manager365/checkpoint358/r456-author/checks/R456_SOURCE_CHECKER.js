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
  same("api.own",own.length,13);same("api.imported",used.length,241);same("api.total",own.length+used.length,254);
  same("api.keys.unique",new Set([...own,...used].map(key)).size,254);
  same("api.total.label",api.counts.total_complete_declarations,254);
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
  same("owner.direct.roles",manifest.direct_owner_roles.length,18);
  const get=n=>must(own,d=>d.name===n,n);
  same("private.copied.count",api.copied_private.length,5);
  for(const c of api.copied_private){
    const donor=E.apiDecl(req("R454_SOURCE"),c.name,c.owner),selected=get(c.name);
    same("private."+c.name+".literal",selected.declaration,clean(donor.declaration));
    same("private."+c.name+".metadata",c.declaration,selected.declaration);
    same("private."+c.name+".owner",c.owner,H.ident(req("R454_SOURCE")).git_blob);
  }
  const partialNames=[...req("PARTIAL").matchAll(/^(?:private )?(?:def|theorem) (\S+)/gm)].map(m=>m[1]);
  same("partial.declarations",partialNames.length,7);
  for(const n of partialNames)same("partial."+n+".unchanged",get(n).declaration,clean(E.apiDecl(req("PARTIAL"),n,H.ident(req("PARTIAL")).git_blob).declaration));
  const publicOwn=own.filter(d=>!d.header.startsWith("private "));
  same("public.own.count",publicOwn.length,7);
  const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
  same("public.blocks",pb.length,7);same("public.args",pb.reduce((x,b)=>x+b.args.length,0),118);
  same("public.body",pb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,4);
  same("full.blocks",fb.length,566);same("full.args",fb.reduce((x,b)=>x+b.args.length,0),6076);
  same("full.parent.blocks",old.length,559);same("full.query.unique",new Set(fb.map(b=>b.query)).size,566);
  const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length;
  const rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
  same("full.terminal_rfl",tr,324);same("full.recursive",rec,5);same("full.constructor",con,1);same("full.complete.body",tr+rec+con,330);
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
  same("inverse.source.spans",inv.source.operations.length,2);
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
  const endpoint=get("seventeen_high_eighteen_outer_fourteen_prior_eight");
  const parentEndpoint=must(parent.declarations,d=>d.name==="seventeen_high_eighteen_outer_fourteen_prior_cluster","R455 endpoint");
  same("original17.binders.literal",endpoint.binders,parentEndpoint.binders);
  same("original17.arity",endpoint.arity,17);
  yes("original17.parent.first",endpoint.type.startsWith("("+parentEndpoint.type+") ∧"));
  same("original17.parent.call.once",(endpoint.body.match(/have retained := seventeen_high_eighteen_outer_fourteen_prior_cluster/g)||[]).length,1);
  same("original17.consumer.call.once",(endpoint.body.match(/exact actual_entry_prior_eight_outer/g)||[]).length,1);
  for(const token of["refine ⟨retained, ?_⟩","supplied.2 count positive bounded walk eighteen","precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa","priorSupply bHigh aFirst bFirst aLast cLow","have prior := priorSupply","refine ⟨prior, ?_⟩","intro eightValue","before (n - 3)","3 + (n - 3) = n","incoming.2.1 joint prior"])
    yes("original17.supply."+token,endpoint.body.includes(token));
  yes("original17.room.before.bands",endpoint.body.indexOf("have eight : 8")<endpoint.body.indexOf("have bands :"));
  const supply=obj("SUPPLY");
  same("supply.binders",supply.original17.binders,endpoint.binders);same("supply.args",supply.original17.arguments,endpoint.args);
  same("supply.parent.type",supply.original17.whole_parent_type,parentEndpoint.type);same("supply.new.inputs",supply.original17.new_caller_arguments,0);
  same("supply.quantified.whole",supply.quantified_endpoint.complete_body,get("SeventeenHighEighteenOuterFourteenPriorEightData").body);
  same("supply.guard.terminal",supply.guards.terminal_five,["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"]);
  same("supply.guard.outer",supply.guards.outer_five,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0"]);
  same("supply.guard.Q8",supply.guards.selected_conditional,"q (s - 5) = 8");
  same("supply.entry.body",supply.retained_profiles.entry_complete,get("EighteenPriorEightEntryAt").body);
  same("supply.outer.body",supply.retained_profiles.outer_complete,get("EighteenPriorEightOuterAt").body);
  same("supply.F.body",supply.retained_profiles.F_window_complete,get("EighteenZeroOneFWindowAt").body);
  const entry=get("EighteenPriorEightEntryAt").body,entryProof=get("actual_entry_prior_eight_ports").body,outer=get("EighteenPriorEightOuterAt").body;
  for(const token of["r (s - 5) = 15","u (s - 5) = 11","v (s - 5) = 4","FlatNineAt P h p g (s - 5)","TrueUVAt W u v q (s - 5)","q (s - 6) = 1 ∧ r (s - 6) = 14","q (s - 6) = 10 ∧ r (s - 6) = 15","a (s - 6) = 6","a (s - 6) = 15"])
    yes("entry.correlated."+token,entry.includes(token));
  yes("entry.actual.far.band",entryProof.includes("savedFarBand.1"));
  yes("entry.actual.uv",entryProof.includes("true_uv_at W u v q (s - 5)"));
  const outerProof=get("actual_entry_prior_eight_outer").body,FProof=get("actual_zero_one_one_fourteen_F_window").body,F=get("EighteenZeroOneFWindowAt").body;
  for(const token of["old.1.1.1","have tZero := zeroEntry.2","have savedOuter := outer","have savedJoint := joint","rcases outer with","ePreviousBackZero","ae.2.2.2.1 (s + 1) fullRoom","L - 1 - (s + 1) = 0","rw [reflectedIndex, _e0] at reflected","actual_zero_one_one_fourteen_F_window"])
    yes("outer.supply."+token,outerProof.includes(token));
  yes("outer.room.before.F",outerProof.indexOf("have followingRoom : s + 1 < J")<outerProof.indexOf("have window := actual_zero_one_one_fourteen_F_window"));
  for(const token of["a (s - 5) = 9 ∧ b (s - 5) = 4 ∧ c (s - 5) = 2 ∧ e (s - 5) = 1","a (s - 5) = 18 ∧ b (s - 5) = 9 ∧ c (s - 5) = 4 ∧ e (s - 5) = 2","f (s - 6) = e (s - 5) + 9 * carry f (s - 5)","carry f (J - (s - 6)) = carry f (s - 5)","carry f (s - 4) ≤ carry f (s - 5)"])
    yes("outer.correlated."+token,outer.includes(token));
  same("F.actual.cell.calls",(FProof.match(/:= actual_growing_cell J f /g)||[]).length,6);
  for(const token of["folded_carry_transition f J (n - 1)","have actualPriorBack := prior.2","carry_bounded f J af.2.2.1","n - 1 + 1 = n","J - 1 - (n - 1) = J - n","f (n + 4) = 4 ∨ f (n + 4) = 9 ∨ f (n + 4) = 14"])
    yes("F.physical."+token,FProof.includes(token));
  for(const token of["e n = 0","e (n + 1) = 1","e (n + 2) = 1","e (n + 3) = 4","e (n + 4) = 14","e (n + 5) = 4","f (n + 2) = 0","f (n + 3) = 4","f (n + 4) = 9","f (n + 5) = 14","f n = 9 * carry f n","f (n - 1) = 9 * carry f n","carry f n ≤ carry f (n - 1)","carry f n ≤ carry f (n + 2)"])
    yes("F.window."+token,F.includes(token));
  yes("F.joint.prior.actual",outerProof.includes("folded_carry_transition f J (s - 6)"));
  const mask=R.maskLeanPreservingLength(source);
  yes("source.no.wrong.Q1.cast",!/\bEarlierQOneActualPorts\b/.test(mask));
  yes("source.no.new.traversal",!/\b(?:reversed_h_to_existing_exit|cluster_to_classified_terminal|high_direct_flat_to_existing_exit|one_ten_to_existing_exit)\b/.test(mask));
  yes("source.no.unavailable.tokens",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b|\bNat\.find\b|\bMathlib\b/.test(mask));
  same("source.single.import",[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage"]);
  yes("source.autoImplicit",source.includes("set_option autoImplicit false"));yes("source.async",source.includes("set_option Elab.async false"));
  same("history.source.immutable",obj("HISTORY").changes.source_after_selected_publication,0);
  same("history.counts",obj("HISTORY").count_labels.R456,{own:13,imported:241,total:254});
  same("argument.topics",obj("ARGUMENT").topics.length,35);
  for(const role of["API","SUPPLY","ARGUMENT","DEPENDENCIES","HISTORY"])for(const field of["native","host","provider","ref","enumeration"])same("scope."+role+"."+field,obj(role).execution[field],0);
  const peer=obj("R453_PEER_COMPLETE");
  for(const member of peer.members){const ident=H.ident(member.body);for(const f of["bytes","sha256","git_blob"])same("R453.member."+member.path+"."+f,ident[f],member.identity[f]);}
  same("R453.peer.members",peer.members.length,11);
  const dep=obj("DEPENDENCIES");
  same("R453.peer.identity",dep.later_R453_peer.complete,H.ident(req("R453_PEER_COMPLETE")));
  same("R453.peer.decision",dep.later_R453_peer.decision,H.ident(req("R453_PEER_DECISION")));
  same("R453.peer.receipt",dep.later_R453_peer.receipt,H.ident(req("R453_PEER_RECEIPT")));
  const failed=checks.filter(c=>!c.pass);
  return {schema:"R456_SOURCE_DATA_CHECK_REPORT_V1",status:failed.length?"CHECK_FAILURE":"PASS_SOURCE_DATA_ONLY",
    selection:{source:H.ident(source),public:H.ident(req("PUBLIC")),full:H.ident(req("FULL")),api:H.ident(req("API"))},
    input_manifest:H.ident(req("INPUTS")),counts:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length,
      own_contracts:13,imported_contracts:241,total_contracts:254,direct_owner_contracts:direct,direct_owners:18,inputs:manifest.inputs.length,
      topics:35,public:[7,118,4],full:[566,6076,330]},checks,failures:failed,
    execution:{javascript:"executed source/text/API/hash comparisons",lean_parser:0,lean_compiler:0,native:0,host:0,provider:0,ref:0,enumeration:0},
    scope:"SOURCE/API evidence only. Both outer modes and every untouched branch remain. No actual196 realization, branch exclusion, global graph closure or native admission."};
};