"use strict";
return function check(I) {
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
 const obj=k=>JSON.parse(req(k)),helpers=obj("HELPERS");
 const H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl,binderArgs};")();
 const R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const clean=x=>typeof x==="string"?x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd():x;
 const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});};
 const yes=(id,a)=>same(id,Boolean(a),true);
 const must=(xs,p,label)=>{const f=xs.filter(p);if(f.length!==1)throw Error("Expected one "+label+"; got "+f.length);return f[0];};
 const manifest=obj("INPUTS");for(const x of manifest.inputs){const a=H.ident(req(x.role));for(const f of ["bytes","sha256","git_blob"])same("identity."+x.role+"."+f,a[f],x.identity[f]);}
 const source=req("SOURCE"),api=obj("API"),parent=obj("PARENT_API"),own=api.declarations,used=api.used_contracts;
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 const ownFields=[...fields,"offset","opens"];
 const ownNamed=n=>must(own,d=>d.name===n,"own "+n),usedNamed=n=>must(used,d=>d.name===n,"used "+n);
 same("counts.own",own.length,4);same("counts.used",used.length,279);same("counts.total",own.length+used.length,283);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,283);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const originalUsed=[...parent.used_contracts,...parent.declarations];
 same("parent.complete_contracts",originalUsed.length,277);
 for(let i=0;i<originalUsed.length;i++)for(const f of fields)same("inherited."+i+"."+f,used[i][f],originalUsed[i][f]);
 for(const d of own){
  const a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);
  for(const f of ownFields)same("own."+d.name+"."+f,d[f],a[f]);
 }
 let directCount=0;
 for(const role of manifest.direct_owner_roles){
  const body=req(role),sha=H.ident(body).git_blob,ds=used.filter(d=>d.owner===sha);
  yes("owner.used."+role,ds.length>0);
  for(const d of ds){directCount++;const a=E.apiDecl(body,d.name,sha,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);
   for(const f of fields)same("owner."+role+"."+d.name+"."+f,d[f],a[f]);
  }
 }
 same("owner.count",directCount,140);same("owner.files",manifest.direct_owner_roles.length,26);
 const additions=[["Q1_STATE_OWNER","HighNineU11EarlierQOneAt"],["CORE","earlier_q_one_from_before_flat"]];
 for(let n=0;n<additions.length;n++){const [role,name]=additions[n],d=used[277+n],a=E.apiDecl(req(role),name,H.ident(req(role)).git_blob);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("added."+name+"."+f,d[f],a[f]);}
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL")),core=P.blocks(req("CORE_PUBLIC"));
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,75,2]);
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[587,6436,340]);same("full.partition",[tr,rec,con],[334,5,1]);
 same("full.parent",old.length,581);same("full.unique",new Set(fb.map(b=>b.query)).size,587);
 for(let n=0;n<old.length;n++){same("parent.assertion."+n+".query",fb[n].query,old[n].query);same("parent.assertion."+n+".whole",fb[n].block,old[n].block);}
 same("core.public_count",core.length,1);same("core.full_literal",fb[582].block,core[0].block);
 for(let n=0;n<own.length;n++){const d=own[n],b=pb[n];
  same("public."+d.name+".query",b.query,d.qualified);same("public."+d.name+".binders",b.binders,d.binders);same("public."+d.name+".args",b.args,d.args);
  same("public."+d.name+".type",b.type,d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type);
  same("public."+d.name+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
  same("full."+d.name+".literal",fb[583+n].block,b.block);yes("namespace."+d.name,b.opens.includes(d.namespace));
  same("axioms.public."+d.name,[...req("PUBLIC").matchAll(/^#print axioms (.+)$/gm)].filter(m=>m[1]===d.qualified).length,1);
  same("axioms.full."+d.name,[...req("FULL").matchAll(/^#print axioms (.+)$/gm)].filter(m=>m[1]===d.qualified).length,1);
 }
 for(const [_,name]of additions){const d=usedNamed(name),b=must(fb,x=>x.query===d.qualified,d.qualified);
  same("import.audit."+name+".binders",b.binders,d.binders);same("import.audit."+name+".args",b.args,d.args);
  if(d.kind==="def"){const at=b.type.indexOf("↔");same("import.audit."+name+".body",b.type.slice(at+1).trim().slice(1,-1),d.body);}
  else same("import.audit."+name+".type",b.type,d.type);
 }
 const generated=Function(req("GENERATOR"))()(I);same("generator.public",generated.public,req("PUBLIC"));same("generator.full",generated.full,req("FULL"));
 const inv=obj("INVERSE");let restoredFull=req("FULL");
 for(const op of [...inv.audits.operations].reverse()){if(op.op==="append_exact"){yes("inverse.suffix."+restoredFull.length,restoredFull.endsWith(op.text));restoredFull=restoredFull.slice(0,-op.text.length);}else{yes("inverse.import",restoredFull.startsWith(op.after));restoredFull=op.before+restoredFull.slice(op.after.length);}}
 same("inverse.full",restoredFull,req("PARENT_FULL"));same("inverse.source",inv.source.base+inv.source.operations[0].text,source);
 const restored=Object.fromEntries(inv.api.parent_key_order.map(k=>[k,k==="declarations"?used.slice(271,277):k==="used_contracts"?used.slice(0,271):inv.api.original_metadata[k]]));same("inverse.api",restored,parent);
 same("forward.api",{...parent,...inv.api.selected_metadata,declarations:inv.api.own,used_contracts:[...parent.used_contracts,...parent.declarations,...inv.api.additional_imported]},api);
 const endpoint=ownNamed("seventeen_high_eighteen_prior_eight_one_flat"),prior=usedNamed("seventeen_high_eighteen_prior_eight_one"),local=ownNamed("actual_prior_eight_one_flat"),state=ownNamed("EighteenPriorEightOneFlatAt"),data=ownNamed("SeventeenHighEighteenPriorEightOneFlatData"),supply=obj("SUPPLY");
 same("original17.binders",endpoint.binders,prior.binders);same("original17.arguments",endpoint.args,prior.args);same("original17.arity",endpoint.arity,17);
 same("original17.whole_first",endpoint.type,"("+prior.type+") ∧\n    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f");
 same("supply.binders",supply.original17.binders,endpoint.binders);same("supply.arguments",supply.original17.arguments,endpoint.args);same("supply.whole_parent",supply.original17.whole_parent_type,prior.type);
 same("supply.quantified",supply.quantified_endpoint.complete_body,data.body);same("supply.state",supply.endpoint.complete_body,state.body);
 same("supply.core_contract",supply.generic_consumer,usedNamed("earlier_q_one_from_before_flat"));
 same("core.arguments",usedNamed("earlier_q_one_from_before_flat").args,["W","P","q","h","p","g","k","n","before","inside","qOne","flat"]);
 same("raw.parent_call",endpoint.body.split("seventeen_high_eighteen_prior_eight_one\n").length-1,1);
 same("raw.consumer_call",endpoint.body.split("actual_prior_eight_one_flat\n").length-1,1);
 yes("raw.old_first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 yes("raw.same_record",endpoint.body.includes("have transported := earlier.2 qTen hNine"));
 yes("raw.original_clock_before",endpoint.body.includes("transported rfl before"));
 same("local.core_call",local.body.split("earlier_q_one_from_before_flat W P").length-1,1);
 yes("local.exact_substitution",local.body.includes("W P q h p g k (s - 8)\n    before inside"));
 yes("local.room_before_call",local.body.indexOf("have inside : s - 8 + 2 < k")<local.body.indexOf("have supplied := earlier_q_one_from_before_flat"));
 yes("local.current_index",local.body.includes("have currentIndex : 4 + (s - 8) = s - 4"));
 yes("local.following_index",local.body.includes("have nextIndex : 5 + (s - 8) = s - 3"));
 yes("local.same_following_flat",local.body.includes("have nextFlat : FlatNineAt P h p g (s - 3) := middle.2.2.1"));
 yes("local.prior_eight",local.body.includes("have priorQ : q (s - 5) = 8 := entry.2.1"));
 yes("local.actual_next_seventeen",local.body.includes("have nextQ : q (s - 3) = 17 := precursor.2.2.2.1"));
 yes("local.full_core_record",local.body.includes("have record : HighNineU11EarlierQOneAt W P q h p g (s - 4)"));
 yes("local.prior_at_actual_index",local.body.includes("have priorAt : q ((s - 4) - 1) = 8"));
 yes("local.h4_guarded_elimination",local.body.includes("rcases four with ⟨_h, _p, _hl, _hb, _pl, _pb, priorModes⟩\n      omega"));
 yes("local.full_flat_used",local.body.includes("⟨hNine, pNine, hLow, hBack, pLow, pBack, flat, _priorModes⟩"));
 yes("local.full_old_and_record_first",local.body.includes("exact ⟨old, record, priorAt, followingAt, flat,"));
 const middle=usedNamed("HighDirectFlatUVMiddleAt"),precursor=usedNamed("HighEighteenEntryPrecursorAt");
 yes("projection.middle.third",middle.body.startsWith("carry u i ≤ 1 ∧ carry v i ≤ 1 ∧\n  FlatNineAt P h p g i ∧"));
 yes("projection.precursor.current_one",precursor.body.includes("q (s - 3) = 17 ∧ r (s - 3) = 8 ∧\n  q (s - 4) = 1"));
 yes("projection.entry.prior_eight",usedNamed("EighteenPriorEightEntryAt").body.startsWith("HighEighteenEntryPrecursorAt L W P a r u v q h p g s ∧\n  q (s - 5) = 8 ∧"));
 yes("projection.state.full_alternatives",usedNamed("HighNineU11EarlierQOneAt").body.includes("(q (w - 1) = 3 ∨ q (w - 1) = 12)"));
 for(const d of obj("CONSUMERS").contracts)same("consumer.full."+d.name,d,usedNamed(d.name));
 same("consumer.calls",obj("CONSUMERS").calls,{generic_q1:1,variable_transport:0,count_selection:0});
 const dep=obj("DEPENDENCIES");same("dependency.parent.source",dep.parent.source,H.ident(req("PARENT_SOURCE")));same("dependency.parent.api",dep.parent.api,H.ident(req("PARENT_API")));
 same("dependency.core.source",dep.core.source,H.ident(req("CORE")));same("dependency.core.public",dep.core.public,H.ident(req("CORE_PUBLIC")));same("dependency.state.owner",dep.state_owner,H.ident(req("Q1_STATE_OWNER")));
 const masked=R.maskLeanPreservingLength(source);
 yes("scope.no_new_transport",!masked.includes("one_ten_to_existing_exit")&&!masked.includes("high_to_existing_exit"));
 yes("scope.no_new_selection",!masked.includes("Classical.choose")&&!masked.includes("select_existing_one_ten_first_departure"));
 yes("scope.no_scalar_classifier",!/^private (def|theorem)/m.test(masked));
 yes("scope.no_unavailable_tactics",!masked.includes("by_contra")&&!masked.includes("Nat.find")&&!masked.includes("native_decide"));
 yes("scope.no_sorry_axiom",!/(^|\n)\s*(sorry|axiom)\b/.test(masked));
 for(const role of ["API","SUPPLY","CONSUMERS","ARGUMENT","DEPENDENCIES","INVERSE"])for(const field of ["native","host","provider","ref","enumeration"])same("execution."+role+"."+field,obj(role).execution[field],0);
 const topics=[
 "Original17 caller binders remain literal and the complete R458 theorem is first.",
 "The same selected OneTen walk/count/lastStep/exit stays inside the retained parent.",
 "No second transport or existential selection occurs.",
 "All original ten guards and Q8/Q10/H9 implications remain scoped.",
 "The new local clock premise is supplied by rfl in the original17 endpoint.",
 "Retained10<=s gives the actual n=s-8 substitution without Nat-subtraction ambiguity.",
 "Originalj=3+k=s+1 derives n+2<k before the generic call.",
 "The actual before corridor is passed unchanged.",
 "The actual following HighDirectFlatUVMiddleAt supplies full FlatNineAt as its third conjunct.",
 "The actual following Q17 is retained; no nextQ8 premise is invented.",
 "The replacement7d036 theorem has exactly12 inputs.",
 "The generic replacement is called exactly once.",
 "The full HighNineU11EarlierQOneAt result is retained.",
 "The actual index equalities identify prior/current/following Q8/1/17.",
 "Only the generic H4 alternative is removed using the SAME prior Q8.",
 "The surviving actual FlatNineAt is reused from the generic record.",
 "All four incoming H/P cuts are the same physical carry functions.",
 "The existing U/V ordinary1/0 and reflected1/0 remain in the whole parent.",
 "No ordinary0/0 phase or R14/R9 cast occurs.",
 "The two original R modes and every guard failure remain in the parent.",
 "This local flat record does not prove a Q10 restart, cycle or global safety claim.",
 "All581 preceding audit assertions remain literal.",
 "The imported Q1 state has a complete body assertion and axiom query.",
 "The exact public core theorem assertion is copied literally.",
 "All four new public types and definition bodies are complete.",
 "The full587/6436/340 inventory includes334 terminal-rfl, five recursive and one constructor bodies.",
 "All283 complete API contracts preserve their defining source owners.",
 "The additive source, full-audit and API inverses reconstruct the parent.",
 "The saved generator reproduces both selected audits exactly.",
 "Pending core and parent source-peer custody remains explicitly qualified.",
 "No native, Lean parser/compiler, provider, host, ref or enumeration action occurred."
 ];
 return{schema:"R459_SOURCE_DATA_CHECK_REPORT_V1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_ONLY_UNCOMPILED":"FAIL_SOURCE_DATA",selection:{source:H.ident(source),public:H.ident(req("PUBLIC")),full:H.ident(req("FULL")),api:H.ident(req("API"))},counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,own_contracts:4,imported_contracts:279,total_contracts:283,direct_owner_contracts:directCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[4,75,2],full:[587,6436,340]},topics,checks,failures:checks.filter(c=>!c.pass),execution:{javascript:"source/API/text/identity comparisons",lean_parser:0,lean_compiler:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope:"One exact supplied Q1 consumer and its actual flat refinement; no new traversal or global cycle closure."};
};