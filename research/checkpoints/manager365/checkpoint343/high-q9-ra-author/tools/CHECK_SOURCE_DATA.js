function check(input,manifest){
 const {H,P}=Function(input.helper)();
 const parser=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
 const {P:AP,A}=Function(parser+";return {P,A};")();
 const checks=[],ok=(id,pass)=>checks.push({id,pass:!!pass}),eq=(id,a,b)=>ok(id,JSON.stringify(a)===JSON.stringify(b));
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),raw=s=>s.replace(/\s+/g," ").trim();
 const byId=new Map();
 for(const x of manifest.inputs){eq("input."+x.key,H.ident(input[x.key]),x.identity);byId.set(x.identity.git_blob,input[x.key]);}
 eq("input.count",Object.keys(input).length,manifest.input_count);
 eq("parser.boundary",input.parser_carrier.indexOf("\nfunction "),7452);
 const api=JSON.parse(input.api),inv=JSON.parse(input.inverse),sup=JSON.parse(input.supply),topics=JSON.parse(input.topics);
 const g=Function("return "+input.generator)()({source:input.source,source_identity:H.ident(input.source),helper:input.helper,parser,high_full:input.high_full,old_a_full:input.old_a_full});
 eq("generated.public",g.publicBody,input.public);eq("generated.full",g.fullBody,input.full);
 eq("public.counts",g.public_counts,{assertions:5,arguments:50,complete_body_assertions:3,terminal_exact_rfl_subset:3});
 eq("full.counts",g.full_counts,{assertions:403,arguments:3808,complete_body_assertions:230,terminal_exact_rfl_subset:224});
 eq("api.public.counts",api.counts.public,g.public_counts);eq("api.full.counts",api.counts.full,g.full_counts);
 for(const key of ["source","public","full"])eq("selection."+key,api.selected[key],H.ident(input[key]));
 const names=[...P.scanLean(input.source).matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
 eq("own.count",names.length,18);eq("own.names",api.own_declarations.map(d=>d.name),names);
 const fields=["header","binders","type","args","arity","body","declaration","qualified"];
 for(const d of api.own_declarations){const a=P.apiDecl(input.source,d.name,H.ident(input.source).git_blob);for(const k of fields)eq("own."+d.name+"."+k,d[k],a[k]);}
 for(const d of api.supplied_and_used_contracts){const a=P.apiDecl(byId.get(d.owner),d.name,d.owner);for(const k of fields)eq("used."+d.name+"."+k,d[k],a[k]);}
 const own=Object.fromEntries(api.own_declarations.map(d=>[d.name,d]));
 const pub=A(input.public,AP),full=A(input.full,AP),high=A(input.high_full,AP),old=A(input.old_a_full,AP);
 const fm=new Map(full.map(x=>[x.query,x])),hm=new Map(high.map(x=>[x.query,x]));
 const publicNames=["HighNineRProfiles","HighNineZeroRAProfile","HighNineRAData","high_nine_ra_from_older_history","high_nine_prior_digit"];
 eq("source.queries",[...input.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),publicNames);
 eq("public.order",pub.map(x=>x.query),publicNames.map(n=>own[n].qualified));
 eq("full.query.uniqueness",new Set(full.map(x=>x.query)).size,403);
 for(const n of publicNames){const d=own[n],expected=A(P.publicExample(d)+"\n\n#print axioms "+d.qualified+"\n",AP)[0];
  for(const [where,x]of [["public",pub.find(x=>x.query===d.qualified)],["full",fm.get(d.qualified)]])
   for(const k of ["binders","type","proof"])eq(n+"."+where+"."+k,norm(x[k]),norm(expected[k]));
 }
 ok("primary.literal",input.full.startsWith(inv.audits.new_import+input.high_full));
 for(const x of high)eq("primary.assertion."+x.query,fm.get(x.query).block,x.block);
 const missing=old.filter(x=>!hm.has(x.query));
 eq("matched.count",old.length-missing.length,303);eq("added.count",missing.length,24);
 eq("added.queries",missing.map(x=>x.query),api.inherited_audit_union.added_queries);
 for(const x of old){const y=hm.get(x.query);if(y){for(const k of ["binders","type","proof"])eq("shared."+x.query+"."+k,raw(x[k]),raw(y[k]));}
  else eq("secondary.assertion."+x.query,fm.get(x.query).block,x.block);
 }
 for(const d of api.supplied_and_used_contracts){
  const got=fm.get(d.qualified);ok("contract."+d.name+".present",!!got);
  if(d.name==="carry"){
   eq("carry.owner",d.qualified,"DecimalDigits.carry");
   eq("carry.complete.declaration",d.declaration,"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
   eq("carry.audit.equation",raw(got.type),raw("DecimalDigits.carry q = (fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10)"));
   eq("carry.audit.proof",raw(got.proof),"funext n cases n <;> rfl");
  }else{
   const e=A(P.publicExample(d)+"\n\n#print axioms "+d.qualified+"\n",AP)[0];
   for(const k of ["binders","type","proof"])eq("contract."+d.name+"."+k,norm(got[k]),norm(e[k]));
  }
 }
 const extra=full.filter(x=>!new RegExp("^exact @?"+x.query.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"(?:\\s|$)").test(x.proof)&&!/exact (?:Iff\.)?rfl\s*$/.test(x.proof));
 eq("body.nonterminal.six",extra.map(x=>x.query),["DecimalDigits.carry","Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits","SevenColumnProjection.segment","OverflowCarryNormalization.iterPairs","Agent124.CodeCert.lookupC","Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.IntervalSum"]);
 let forward=inv.source.template,backward=input.source;
 eq("copy.count",inv.source.copies.length,8);
 for(const c of inv.source.copies){
  const d=P.apiDecl(byId.get(c.owner.git_blob),c.name,c.owner.git_blob);
  eq("copy."+c.name+".owner",c.declaration,d.declaration);eq("copy."+c.name+".hash",H.ident(c.declaration),c.expected);
  eq("copy."+c.name+".selected",own[c.name].declaration,c.declaration);
  eq("copy."+c.name+".unique.token",forward.split(c.token).length,2);eq("copy."+c.name+".unique.source",backward.split(c.declaration).length,2);
  forward=forward.replace(c.token,()=>c.declaration);backward=backward.replace(c.declaration,()=>c.token);
 }
 eq("inverse.source.forward",forward,input.source);eq("inverse.source.backward",backward,inv.source.template);
 const suffix=inv.audits.old_a_addendum+"\n/- Current complete public contracts. -/\n"+inv.audits.own_section;
 eq("inverse.audit.forward",inv.audits.new_import+input.high_full+suffix,input.full);
 eq("inverse.audit.backward",input.full.slice(inv.audits.new_import.length,input.full.length-suffix.length),input.high_full);
 for(const where of ["public","full"]){
  for(const line of input.source.match(/^open .+$/gm)||[])ok(where+".open."+line,input[where].includes(line+"\n"));
  const ns="open Direct196Nongrowth.TwoEntryDirectFlatHighNineRACompatibility";
  ok(where+".own.namespace",input[where].indexOf(ns)<input[where].lastIndexOf("example "));
 }
 eq("source.imports",input.source.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineGate","import P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate"]);
 eq("public.import",input.public.split("\n")[0],"import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRACompatibility");
 const ep=own.high_nine_ra_from_older_history;
 eq("endpoint.original17",ep.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
 eq("endpoint.original.binders",ep.binders,P.apiDecl(input.old_a_source,"seventeen_fifteen_nine_a_gate",H.ident(input.old_a_source).git_blob).binders);
 const requirements=[
 ["endpoint.parent.first",ep.type,"EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧"],
 ["endpoint.high.record",ep.type,"(HighDirectFlatExitData W P q h p g u v i (3 + k) ∧"],
 ["endpoint.same.count",ep.body,"retained.2 count positive bounded walk nine"],
 ["endpoint.same.system",ep.body,"have system := old.1.1.1"],
 ["record.history.first",own.HighNineRAData.body,"HighNineHistoryData W P q h p g u v s ∧"],
 ["record.RUV.previous",own.HighNineRAData.body,"TrueUVAt W r u v (s - 1)"],
 ["record.RUV.current",own.HighNineRAData.body,"TrueUVAt W r u v s"],
 ["record.RUV.following",own.HighNineRAData.body,"TrueUVAt W r u v (s + 1)"],
 ["record.actual.A",own.HighNineRAData.body,"ActualAGrowingWindow L W a r s"],
 ["record.zero.trigger",own.HighNineRAData.body,"(u s = 1 → r s = 0 → HighNineZeroRAProfile L a r s)"],
 ["profile.C.free",own.HighNineRProfiles.body,"r s = 10 * carry r (s + 1)"],
 ["profile.second",own.HighNineRProfiles.body,"u (s - 1) = 16 ∧ u s = 11 ∧ u (s + 1) = 9"],
 ["profile.nine.alias",own.HighNineRProfiles.body,"(r (s + 1) = 9 ∧ carry r (s + 1) = carry r s"],
 ["profile.actual.inner",own.HighNineZeroRAProfile.body,"a (s + 1) = 4 + 9 * carry a (L - (s + 1))"],
 ["actual.shared.previous",own.actual_high_nine_ra.body,"rw [previousIndex] at pc"],
 ["actual.shared.following",own.actual_high_nine_ra.body,"rw [nextIndex] at nc"],
 ["actual.original.profile",own.actual_high_nine_ra.body,"rcases gate.2.2.2.2.2"],
 ["actual.conditional",own.actual_high_nine_ra.body,"intro one zero"],
 ["prior.actual.map",own.actual_prior_digit_bounds.body,"actual_growing_eq L a (s - 1)"],
 ["prior.actual.reflection",own.actual_prior_digit_bounds.body,"folded_carry_transition a L (s - 2)"],
 ["zero.exact.remainders",own.zero_r_a_window.body,"zero_output_remainders y x l back out outer"],
 ["zero.rho.bit",own.zero_r_a_window.binders,"(rhoBound : rho ≤ 1)"],
 ["zero.prior.upper",own.zero_r_a_window.binders,"(upper : rp + 10 * l ≤ x + d + 9)"],
 ["zero.prior.lower",own.zero_r_a_window.binders,"(lower : x + d ≤ rp + 10 * l)"]
 ];
 for(const [name,text,needle]of requirements)ok(name,text.includes(needle));
 eq("endpoint.one.refiner",(ep.body.match(/refine_high_exit_with_nine_gate/g)||[]).length,1);
 ok("endpoint.center.before.cells",ep.body.indexOf("have center")<ep.body.indexOf("actual_high_nine_ra"));
 ok("endpoint.room.before.cells",ep.body.indexOf("have nextRoom")<ep.body.indexOf("actual_high_nine_ra"));
 eq("actual.three.trueUV.calls",(own.actual_high_nine_ra.body.match(/true_uv_at W r u v/g)||[]).length,3);
 ok("zero.extreme.cut.free",!own.HighNineZeroRAProfile.body.includes("L - (s + 2)"));
 ok("zero.first.previous.cut.free",!own.HighNineZeroRAProfile.body.split(") ∨")[0].includes("carry a (s - 1) ="));
 const code=P.scanLean(input.source);
 for(const t of ["sorry","admit","native_decide","by_contra","axiom","two_r_cells"])ok("source.no."+t,!new RegExp("\\b"+t+"\\b").test(code));
 eq("supply.incoming.projection",sup.exact_next_history_consumer.projection,"old.1.1.2.2.1");
 eq("supply.incoming.owner",sup.exact_next_history_consumer.owner,H.ident(input.incoming_source));
 eq("supply.exclusions",sup.joint_result.exclusions,[]);
 for(const key of ["new_caller_room","occurrence","new_exit_choice"])eq("supply."+key,sup.selected_exit[key],false);
 eq("topics.count",topics.topics.length,36);eq("topics.source",topics.source,H.ident(input.source));
 const peer=JSON.parse(input.high_peer_complete),receipt=JSON.parse(input.high_peer_receipt);
 eq("parent.peer.source",peer.selected.source,H.ident(input.high_source));eq("parent.peer.receipt",receipt.complete,H.ident(input.high_peer_complete));
 eq("parent.peer.decision",peer.decision.git_blob,"9e18f4b81519dba627b7a56dcf08748bf6cb5ff6");
 for(const r of peer.records)eq("parent.peer.member."+r.path,H.ident(r.body),r.identity);

 const extension=JSON.parse(input.source_extension);
 let forwardExtension=input.predecessor_source,reverseExtension=input.source;
 for(const o of extension.operations){eq("extension.forward.unique."+o.before.slice(0,30),forwardExtension.split(o.before).length,2);forwardExtension=forwardExtension.replace(o.before,()=>o.after);}
 for(const o of [...extension.operations].reverse()){eq("extension.reverse.unique."+o.before.slice(0,30),reverseExtension.split(o.after).length,2);reverseExtension=reverseExtension.replace(o.after,()=>o.before);}
 eq("extension.forward.exact",forwardExtension,input.source);eq("extension.reverse.exact",reverseExtension,input.predecessor_source);
 eq("extension.selected",extension.selected,H.ident(input.source));eq("extension.predecessor",extension.predecessor,H.ident(input.predecessor_source));
 const oldNames=[...P.scanLean(input.predecessor_source).matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
 eq("extension.old.declaration.count",oldNames.length,17);
 for(const name of oldNames)eq("extension.literal."+name,own[name].declaration,P.apiDecl(input.predecessor_source,name,H.ident(input.predecessor_source).git_blob).declaration);
 for(const oldAudit of [input.predecessor_public,input.predecessor_full])for(const a of A(oldAudit,AP))
   eq("extension.audit.retained."+a.query,fm.get(a.query).block,a.block);
 const prior=own.high_nine_prior_digit;
 eq("prior.endpoint.args",prior.args,["L","W","P","a","r","u","v","q","h","p","g","s","data"]);
 ok("prior.endpoint.whole.first",prior.type.startsWith("HighNineRAData L W P a r u v q h p g s ∧"));
 ok("prior.endpoint.conditional",prior.type.includes("(u s = 1 → r s = 0 →"));
 ok("prior.endpoint.rho0",prior.type.includes("a (s - 2) = 7 + 9 * carry a (s - 1)"));
 ok("prior.endpoint.rho1",prior.type.includes("carry r s = 1 ∧ a (s - 2) = 8"));
 ok("prior.endpoint.quotient",prior.body.includes("folded_carry_transition a L (s - 2)"));
 ok("prior.endpoint.emission",prior.body.includes("actual_growing_eq L a (s - 1)"));
 ok("prior.endpoint.shared.R",prior.body.includes("have previousR : r (s - 1) = 8 + 10 * carry r s"));
 ok("prior.endpoint.original.guard",prior.body.indexOf("positive, room")<prior.body.indexOf("folded_carry_transition"));
 ok("prior.endpoint.ordinary.index",prior.body.includes("s - 2 + 1 = s - 1"));
 ok("prior.endpoint.reflected.index",prior.body.includes("L - 1 - (s - 2) = L - (s - 1)"));
 const consumer=JSON.parse(input.ancestor_consumer);
 eq("consumer.predecessor.source",consumer.selected_source,H.ident(input.predecessor_source));
 for(const c of consumer.contracts){
  const d=P.apiDecl(byId.get(c.owner.git_blob),c.contract.name,c.owner.git_blob),a=fm.get(d.qualified);
  for(const key of ["header","type","declaration"])eq("consumer.owner."+d.name+"."+key,c.contract[key],d[key]);
  const expected=A(P.publicExample(d)+"\n\n#print axioms "+d.qualified+"\n",AP)[0];
  for(const key of ["binders","type","proof"])eq("consumer.audit."+d.name+"."+key,norm(a[key]),norm(expected[key]));
 }
 eq("consumer.map.roles",consumer.fields.map(x=>x.map),["B_to_A","C_to_B","E_to_C","F_to_E"]);
 eq("consumer.map.B",consumer.fields[0].record_projection,"old.1.1.2.2.1");
 eq("consumer.map.C",consumer.fields[1].record_projection,"old.2.1");
 eq("consumer.map.EF",consumer.fields[2].record_projection,"old.2.2.1");
 eq("consumer.F.width",consumer.fields[3].width,"J + 1 = L");
 eq("consumer.F.terminal",consumer.fields[3].end,"carry f J = 1");
 eq("consumer.F.true.shift",consumer.fields[3].growing_outer_cut_at_t,"carry f (J - (t - 1))");
 eq("consumer.no.exclusion",consumer.exclusion_claim,false);
 eq("consumer.stop.expansion",consumer.local_expansion_stopped,true);
 const base=JSON.parse(input.predecessor_complete);
 eq("predecessor.carrier.source",base.selected.source,H.ident(input.predecessor_source));
 eq("predecessor.carrier.member.count",base.records.length,14);
 for(const r of base.records)eq("predecessor.carrier.member."+r.path,H.ident(r.body),r.identity);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196.source_data_author_report.v1",status:failed.length?"CHANGES_REQUIRED_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",
 source:H.ident(input.source),public:H.ident(input.public),full:H.ident(input.full),input_manifest:H.ident(JSON.stringify(manifest,null,2)+"\n"),
 counts:{total:checks.length,passed:checks.length-failed.length,failed:failed.length},audit_counts:{public:g.public_counts,full:g.full_counts},
 mathematical_topics:36,checks,failed,execution:{javascript_source_data_only:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
 limitations:["Source/API comparison is not Lean elaboration or kernel replay.","No high-Q9 profile or actual196 branch is excluded.","No whole import-cone readiness claim."]};
}