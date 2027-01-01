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
 same("counts.own",own.length,6);same("counts.used",used.length,271);same("counts.total",own.length+used.length,277);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,277);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const originalUsed=[...parent.used_contracts,...parent.declarations];
 same("parent.complete_contracts",originalUsed.length,266);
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
 same("owner.count",directCount,132);same("owner.files",manifest.direct_owner_roles.length,23);
 const additions=[["ONE_TEN_OWNER","OneTenReturnAt"],["ONE_TEN_OWNER","OneTenTwoStepData"],["ONE_TEN_TRANSPORT_OWNER","OneTenCanonicalWalk"],["ONE_TEN_TRANSPORT_OWNER","OneTenExitData"],["ONE_TEN_TRANSPORT_OWNER","one_ten_to_existing_exit"]];
 for(let i=0;i<additions.length;i++){const [role,n]=additions[i],d=used[266+i],a=E.apiDecl(req(role),n,H.ident(req(role)).git_blob);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("added."+n+"."+f,d[f],a[f]);}
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),ob=P.blocks(req("PARENT_FULL")),db=P.blocks(req("ONE_TEN_TRANSPORT_FULL"));
 same("public.inventory",[pb.length,pb.reduce((a,b)=>a+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length],[6,101,3]);
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,recursive=fb.filter(b=>b.proof.startsWith("funext ")).length,constructor=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("full.inventory",[fb.length,fb.reduce((a,b)=>a+b.args.length,0),tr+recursive+constructor],[581,6342,337]);
 same("full.body.partition",[tr,recursive,constructor],[331,5,1]);same("full.query.unique",new Set(fb.map(b=>b.query)).size,581);
 same("full.parent.blocks",ob.length,572);
 for(let n=0;n<ob.length;n++){same("audit.parent."+n+".query",fb[n].query,ob[n].query);same("audit.parent."+n+".block",fb[n].block,ob[n].block);}
 const addedQueries=additions.slice(2).map(([_,n])=>"Direct196Nongrowth.TwoEntryTenOneVariableTransport."+n);
 for(let n=0;n<addedQueries.length;n++){const d=must(db,b=>b.query===addedQueries[n],addedQueries[n]),b=fb[572+n];same("audit.transport."+n+".query",b.query,d.query);same("audit.transport."+n+".block",b.block,d.block);}
 for(const [_,n]of additions.slice(0,2)){const q="Direct196Nongrowth.TwoEntryTenOneTwoStepReturn."+n,a=must(ob,b=>b.query===q,q),b=must(db,b=>b.query===q,q);same("audit.shared."+n,a.block,b.block);}
 for(let n=0;n<own.length;n++){const d=own[n],b=pb[n],f=fb[575+n];
  same("audit.public."+d.name+".query",b.query,d.qualified);same("audit.public."+d.name+".binders",b.binders,d.binders);same("audit.public."+d.name+".args",b.args,d.args);
  same("audit.public."+d.name+".type",b.type,d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type);
  same("audit.public."+d.name+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
  same("audit.full."+d.name+".block",f.block,b.block);
  yes("audit.namespace."+d.name,b.opens.includes(d.namespace));
  same("audit.public.query_count."+d.name,[...req("PUBLIC").matchAll(/^#print axioms (.+)$/gm)].filter(m=>m[1]===d.qualified).length,1);
  same("audit.full.query_count."+d.name,[...req("FULL").matchAll(/^#print axioms (.+)$/gm)].filter(m=>m[1]===d.qualified).length,1);
 }
 for(const [_,n]of additions){const d=usedNamed(n),b=must(fb,b=>b.query===d.qualified,d.qualified);same("audit.used."+n+".args",b.args,d.args);same("audit.used."+n+".binders",b.binders,d.binders);
  if(d.kind==="def"){const at=b.type.indexOf("↔");same("audit.used."+n+".body",b.type.slice(at+1).trim().slice(1,-1),d.body);}
  else same("audit.used."+n+".type",b.type,d.type);
 }
 const generated=Function(req("GENERATOR"))()(I);same("generator.public",generated.public,req("PUBLIC"));same("generator.full",generated.full,req("FULL"));
 const inv=obj("INVERSE");let reverse=req("FULL");
 for(const op of [...inv.full.operations].reverse()){if(op.op==="append_exact"){yes("inverse.full.suffix."+reverse.length,reverse.endsWith(op.text));reverse=reverse.slice(0,-op.text.length);}else{yes("inverse.full.import",reverse.startsWith(op.after));reverse=op.before+reverse.slice(op.after.length);}}
 same("inverse.full",reverse,req("PARENT_FULL"));
 same("inverse.source.add",inv.source.base+inv.source.operations[0].text,source);same("inverse.source.base",inv.source.base,"");
 const restored=Object.fromEntries(inv.api.parent_key_order.map(k=>[k,k==="declarations"?used.slice(254,266):k==="used_contracts"?used.slice(0,254):inv.api.original_metadata[k]]));
 same("inverse.api",restored,parent);
 const forwarded={...parent,...inv.api.selected_metadata,declarations:inv.api.own,used_contracts:[...parent.used_contracts,...parent.declarations,...inv.api.additional_imported]};
 same("forward.api",forwarded,api);
 const endpoint=ownNamed("seventeen_high_eighteen_prior_eight_one"),parentEndpoint=usedNamed("seventeen_high_eighteen_prior_eight_band");
 same("original17.binders",endpoint.binders,parentEndpoint.binders);same("original17.args",endpoint.args,parentEndpoint.args);same("original17.arity",endpoint.arity,17);
 same("original17.whole_parent_first",endpoint.type,"("+parentEndpoint.type+") ∧\n    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f");
 const supply=obj("SUPPLY");same("supply.original17",supply.original17.binders,endpoint.binders);same("supply.original17.args",supply.original17.arguments,endpoint.args);same("supply.parent_type",supply.original17.whole_parent_type,parentEndpoint.type);
 same("supply.quantified.body",supply.quantified_endpoint.complete_body,ownNamed("SeventeenHighEighteenPriorEightOneData").body);
 same("supply.selected.body",supply.selected_record.complete_body,ownNamed("PriorEightOneTenSelectedAt").body);
 same("supply.state.body",supply.endpoint.complete_body,ownNamed("EighteenPriorEightOneTransportAt").body);
 same("supply.local.header",supply.local_inputs.complete_header,ownNamed("actual_prior_eight_one_transport").header);
 const oldExit=usedNamed("OneTenExitData").body,marker="∃ count, ";
 yes("selection.existential_marker",oldExit.includes(marker));same("selection.literal_full_witness",ownNamed("PriorEightOneTenSelectedAt").body,oldExit.slice(oldExit.indexOf(marker)+marker.length).replace(/\bcount\b/g,"selected"));
 const select=ownNamed("select_existing_one_ten_first_departure").body,local=ownNamed("actual_prior_eight_one_transport").body;
 yes("selection.same_witness",select.includes("rcases old with\n    ⟨_exit, _before, selected, positive, bounded, notLastTen, walk, lastStep, outcome⟩"));
 yes("selection.whole_record",select.includes("⟨positive, bounded, notLastTen, walk, lastStep, outcome⟩"));
 yes("selection.true_zero_step",select.includes("(walk 0 (by omega)).2 (by omega)"));
 same("selection.both_return_modes",select.split("exact False.elim (notTen qTen)").length-1,2);
 same("transport.calls",local.split("one_ten_to_existing_exit W P").length-1,1);
 yes("transport.exact_original_inputs",local.includes("ctx au av endU endV mapU mapV later room state exited sameBefore"));
 yes("transport.room_before_call",local.indexOf("have room : j < W")<local.indexOf("have kept := one_ten_to_existing_exit"));
 yes("transport.before_before_call",local.indexOf("have sameBefore")<local.indexOf("have kept := one_ten_to_existing_exit"));
 yes("transport.phase_only_supplied",local.includes("exact supplied qTen"));
 yes("transport.no_new_traversal",!local.includes("high_to_existing_exit")&&!local.includes("Classical.choose"));
 yes("transport.select_once",local.split("select_existing_one_ten_first_departure").length-1===1);
 yes("transport.actual_not10",local.includes("rw [twoIndex, qEntry]"));
 yes("transport.actual_band_from_outcome",local.includes("rcases outcome with terminal | growing"));
 yes("transport.keeps_last_step",ownNamed("PriorEightOneTenSelectedAt").body.includes("OneTenTwoStepData W P q h p g u v (i + 2 * (selected - 1)) j"));
 yes("transport.keeps_middle",local.includes("kept.1.2.2.2.2.2.1"));
 yes("transport.high_middle_same",local.includes("simpa only [middleIndex] using middle"));
 yes("transport.high_state_same",local.includes("simpa only [highIndex] using high"));
 same("raw.parent_calls",endpoint.body.split("seventeen_high_eighteen_prior_eight_band").length-1,1);
 same("raw.local_calls",endpoint.body.split("actual_prior_eight_one_transport").length-1,1);
 yes("raw.whole_first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 yes("raw.parent_q8_retained",endpoint.body.includes("refine ⟨earlier, ?_⟩"));
 yes("raw.only_conditional",endpoint.body.includes("intro qTen hNine"));
 yes("raw.same_before",endpoint.body.includes("have original := before (n - 3) (by omega)"));
 yes("raw.same_high_count",endpoint.body.includes("earlier (by omega) sameExit exited fullBefore qTen hNine"));
 const consumers=obj("CONSUMERS");
 for(const d of [...consumers.transport,...consumers.phase,...consumers.parent_suppliers])same("consumer.full."+d.name,d,usedNamed(d.name));
 same("consumer.one_call",consumers.calls,1);
 const dep=obj("DEPENDENCIES");
 same("dependency.parent.source",dep.selected_parent.source,H.ident(req("PARENT_SOURCE")));
 same("dependency.parent.api",dep.selected_parent.api,H.ident(req("PARENT_API")));
 same("dependency.repair.complete",dep.selected_parent.correction_complete,H.ident(req("PARENT_CORRECTION_COMPLETE")));
 const correction=obj("PARENT_CORRECTION_COMPLETE");for(const m of correction.members)same("repair.member."+m.role,H.ident(m.body),m.identity);
 same("dependency.repair.source",correction.selected.source,H.ident(req("PARENT_SOURCE")));
 same("dependency.repair.api",correction.selected.api,H.ident(req("PARENT_API")));
 yes("dependency.repaired_projection",req("PARENT_SOURCE").includes("refine ⟨nine, pNine, currentBand.1.1, ?_, ?_, ?_, ?_⟩"));
 same("dependency.no_old_own_owner",used.filter(d=>d.namespace===parentEndpoint.namespace&&d.owner==="2399fbaa88dc6e6bb545b005a3d26d071159fc1b").length,0);
 const d0=obj("ONE_TEN_TRANSPORT_PEER_FIRST"),r456=obj("R456_PEER_COMPLETE");
 for(const [label,carrier]of [["d0",d0],["r456",r456]])for(const m of carrier.members)same("peer."+label+"."+m.path,H.ident(m.body),m.identity);
 same("d0.selected.source",d0.selected.source,H.ident(req("ONE_TEN_TRANSPORT_OWNER")));
 same("d0.selected.public",d0.selected.public_audit,H.ident(req("ONE_TEN_TRANSPORT_PUBLIC")));
 same("d0.selected.full",d0.selected.full_audit,H.ident(req("ONE_TEN_TRANSPORT_FULL")));
 same("d0.receipt.complete",obj("ONE_TEN_TRANSPORT_PEER_SECOND").complete,H.ident(req("ONE_TEN_TRANSPORT_PEER_FIRST")));
 same("r456.receipt.complete",obj("R456_PEER_RECEIPT").complete,H.ident(req("R456_PEER_COMPLETE")));
 for(const role of ["API","SUPPLY","CONSUMERS","ARGUMENT","DEPENDENCIES","HISTORY","INVERSE"])for(const field of ["native","host","provider","ref","enumeration"])same("execution."+role+"."+field,obj(role).execution[field],0);
 const masked=R.maskLeanPreservingLength(source);
 yes("scope.no_sorry_axiom",!/(^|\n)\s*(sorry|axiom)\b/.test(masked));yes("scope.no_native_decide",!masked.includes("native_decide"));yes("scope.no_unavailable_tactics",!masked.includes("by_contra")&&!masked.includes("Nat.find"));
 same("scope.source.public_names",[...masked.matchAll(/^(?:def|theorem) (\S+)/gm)].map(m=>m[1]),own.map(d=>d.name));
 const topics=[
 "Literal original17 inputs and whole repaired R457 conclusion are retained first.",
 "R457's projection repair is explicitly selected; rejected2399 remains history only.",
 "All ten terminal/outer guards and the Q(s-5)=8 conditional remain scoped.",
 "The new qTen/hNine conditions are only local/endpoint implications, not original caller inputs.",
 "The H4 and Q1-flat alternatives remain in the whole parent.",
 "OneTenPhaseAt0/1/0 is obtained only from the supplied flat/Q10 branch.",
 "The same actual EightEntrySystem supplies the context, admissibility, terminals and full U/V maps.",
 "J+1=L, W=L+1 and s+1<J derive j<W before transport.",
 "10<=s derives the start at least3 before restricting original before.",
 "Exactly one existing d0c51 transport is called.",
 "The original j and all row functions remain unchanged.",
 "Both complete OneTenTwoStepData and OneTenExitData are retained.",
 "The selected existential witness is extracted once from that supplied result.",
 "PriorEightOneTenSelectedAt is the complete literal witness body, not a shortened walk.",
 "Count>=2 would use the true walk0 successor-return record.",
 "Both OneTenReturnAt alternatives contain actual q=10.",
 "Original precursor q(s-4)=1 supplies the count contradiction.",
 "The selected count is exactly1 by positivity.",
 "Original high count and selected OneTen count remain distinct records.",
 "The phase start is i-4; middle is i-3; departure is i-2.",
 "The departure lies strictly before original high entry i and original j.",
 "The growing endpoint is extracted from that selected outcome, not a second traversal.",
 "All departure Q/R/U/V values and ordinary/reflected cuts use the same original precursor.",
 "The original high middle Q17 and high phase at i remain explicit.",
 "The complete selected lastStep and its low/continued outcome remain in the specification.",
 "An earlier physical index does not establish a repeated guarded state.",
 "Q1 at departure cannot be recast as a Q10 phase.",
 "No global cycle, phase closure, realized occurrence or actual196 exclusion follows.",
 "572 parent assertions remain byte-for-byte literal.",
 "Three missing OneTen assertions are copied literally; two shared definitions already match.",
 "The six new public contracts and all six axiom queries are complete.",
 "All277 complete contracts are retained with source owners.",
 "Full581/6342/337 inventory distinguishes331 terminal-rfl from recursive/constructor bodies.",
 "Exact source/addition, full-audit and API inverses reconstruct the prior selection.",
 "Saved generator reproduces both selected audits byte-for-byte.",
 "R456 and d0c51 later source peers are authenticated additively.",
 "No Lean parser/compiler, native, host, provider, ref or enumeration action occurred."
 ];
 return {schema:"R458_SOURCE_DATA_CHECK_REPORT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY_UNCOMPILED":"FAIL_SOURCE_DATA",selection:{source:H.ident(source),api:H.ident(req("API")),public:H.ident(req("PUBLIC")),full:H.ident(req("FULL"))},counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,own_contracts:6,imported_contracts:271,total_contracts:277,direct_owner_contracts:directCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[6,101,3],full:[581,6342,337]},topics,checks,failures:checks.filter(x=>!x.pass),execution:{javascript:"executed exact source/API/text/hash comparisons",lean_parser:0,lean_compiler:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope:"Source/API evidence only. One selected OneTen count1 at earlier physical indices; no repeated occurrence or global cycle closure."};
};