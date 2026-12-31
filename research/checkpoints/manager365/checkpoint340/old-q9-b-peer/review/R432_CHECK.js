function check432(I,pins) {
 const helper=JSON.parse(I.HELPERS),H=Function(helper.H)(),E=Function(helper.E+";return {apiDecl,binderArgs};")(),R=Function(helper.R+";return {topBoundary,maskLeanPreservingLength};")(),X=Function(helper.X+";return assertionBlocks;")();
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const ok=(id,pass,detail)=>rows.push({id,pass:!!pass,...(!pass?{detail}:{} )}),eq=(id,a,b)=>ok(id,same(a,b),{actual:a,expected:b});
 const api=JSON.parse(I.API),cs=JSON.parse(I.CONTRACTS),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY),deps=JSON.parse(I.DEPENDENCIES);
 for(const[k,p]of Object.entries(pins))eq("input."+k,H.ident(I[k]),p);
 const masked=R.maskLeanPreservingLength(I.SOURCE),names=[...masked.matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]);
 const own=names.map(n=>E.apiDecl(I.SOURCE,n,pins.SOURCE.git_blob)),publicOwn=own.filter(d=>!d.header.startsWith("private ")),privateOwn=own.filter(d=>d.header.startsWith("private "));
 const d=n=>own.find(x=>x.name===n),parentEndpoint=E.apiDecl(I.PARENT_SOURCE,"seventeen_fifteen_nine_a_gate",pins.PARENT_SOURCE.git_blob);
 eq("source.counts",[own.length,publicOwn.length,privateOwn.length],[13,7,6]);
 eq("source.namespace",I.SOURCE.match(/^namespace (.+)$/m)[1],"Direct196Nongrowth.TwoEntryTenNineBIncomingGate");
 eq("source.imports",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate","import P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts"]);
 eq("source.options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("source.print-inventory",[...I.SOURCE.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),publicOwn.map(x=>x.name));
 ok("source.no-hole-new-axiom",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(masked));
 ok("source.no-native-or-unavailable-tactic",!/\b(?:native_decide|by_contra|Nat\.find|fin_cases|interval_cases|decide)\b/.test(masked));
 for(const actual of own){
  const metadata=[...api.public,...api.private].find(x=>x.name===actual.name),independent=cs.own.find(x=>x.name===actual.name);
  ok("own."+actual.name+".two-records",!!metadata&&!!independent);
  for(const field of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset"]){
   eq("api."+actual.name+"."+field,metadata[field],actual[field]);eq("contract."+actual.name+"."+field,independent[field],actual[field]);
  }
 }
 function audit(text,label){
  const blocks=X(text),queries=[...text.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);eq(label+".paired",blocks.length,queries.length);
  return blocks.map((block,i)=>{let t=block.slice(7).trim(),p=R.topBoundary(t,"colon");const binders=t.slice(0,p).trim();t=t.slice(p+1).trim();p=R.topBoundary(t,"assign");return {block,query:queries[i],binders,args:E.binderArgs(binders),type:t.slice(0,p).trim(),proof:t.slice(p+2).trim()};});
 }
 const pub=audit(I.PUBLIC,"public"),full=audit(I.FULL,"full"),parent=audit(I.PARENT_FULL,"parent"),counts=a=>({declarations:a.length,arguments:a.reduce((n,b)=>n+b.args.length,0),bodies:a.filter(b=>/\brfl\b|\bconstructor\b/.test(b.proof)).length});
 eq("public.inventory",counts(pub),{declarations:7,arguments:81,bodies:5});eq("full.inventory",counts(full),{declarations:334,arguments:2886,bodies:190});eq("parent.inventory",counts(parent),{declarations:327,arguments:2805,bodies:185});
 eq("api.inventory",api.counts,{public:counts(pub),full:counts(full)});eq("full.query-unique",new Set(full.map(x=>x.query)).size,334);
 for(let i=0;i<parent.length;i++)for(const field of ["block","query","binders","args","type","proof"])eq("inherited."+i+"."+field,full[i][field],parent[i][field]);
 for(let i=0;i<publicOwn.length;i++){
  const own=publicOwn[i],b=pub[i],tail=full[parent.length+i],definition=own.kind==="def";
  eq("public."+own.name+".query",b.query,own.qualified);eq("public."+own.name+".binders",b.binders,own.binders);eq("public."+own.name+".args",b.args,own.args);
  eq("public."+own.name+".type",b.type,definition?own.qualified+" "+own.args.join(" ")+" ↔\n    ("+own.body+")":own.type);
  eq("public."+own.name+".proof",b.proof,definition?"by\n  exact Iff.rfl":"by\n  exact "+own.qualified+" "+own.args.join(" "));
  ok("public."+own.name+".namespace",I.PUBLIC.slice(0,I.PUBLIC.indexOf(b.block)).includes("open "+own.namespace));
  for(const field of ["block","query","binders","args","type","proof"])eq("full-own."+own.name+"."+field,tail[field],b[field]);
 }
 eq("owners.count",api.used_public.length,23);
 for(const recorded of api.used_public){
  const actual=E.apiDecl(I[recorded.input],recorded.name,pins[recorded.input].git_blob),independent=cs.used.find(x=>x.qualified===actual.qualified);
  eq("owner."+actual.qualified+".identity",recorded.source_identity,pins[recorded.input]);
  for(const field of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset"]){
   eq("owner-api."+actual.qualified+"."+field,recorded[field],actual[field]);eq("owner-review."+actual.qualified+"."+field,independent[field],actual[field]);
  }
  const b=parent.find(x=>x.query===actual.qualified);ok("imported."+actual.qualified+".present",!!b);
  if(b){
   eq("imported."+actual.qualified+".binders",norm(b.binders),norm(actual.binders));eq("imported."+actual.qualified+".args",b.args,actual.args);
   const type=actual.kind==="def"?actual.qualified+" "+actual.args.join(" ")+(actual.type==="Prop"?" ↔ ":" = ")+"("+actual.body+")":actual.type;
   eq("imported."+actual.qualified+".type",norm(b.type),norm(type));
   const proof=actual.kind==="def"?(actual.type==="Prop"?"by exact Iff.rfl":"by exact rfl"):"by exact "+actual.qualified+" "+actual.args.join(" ");
   eq("imported."+actual.qualified+".proof",norm(b.proof),proof);
  }
 }
 for(const copied of api.copied_private){
  const role=copied.owner===pins.ACCEPTED_OWNER.git_blob?"ACCEPTED_OWNER":"PARENT_SOURCE",donor=E.apiDecl(I[role],copied.name,pins[role].git_blob);
  eq("copy."+copied.name+".donor",copied.declaration,donor.declaration);eq("copy."+copied.name+".selected",d(copied.name).declaration,donor.declaration);
  eq("copy."+copied.name+".identity",H.ident(copied.declaration),copied.identity);
  const inverse=inv.copied_private.find(x=>x.name===copied.name);eq("copy."+copied.name+".inverse",inverse,copied);
 }
 const carry=api.primitive_carry;eq("carry.owner",carry.source,pins.FOUNDATION);eq("carry.qualified",carry.qualified,"DecimalDigits.carry");
 eq("carry.full-span",I.FOUNDATION.slice(carry.offset,carry.offset+carry.declaration.length),carry.declaration);eq("carry.identity",H.ident(carry.declaration),carry.identity);
 eq("carry.review-span",cs.primitive_carry,carry);ok("carry.true-recursion",carry.declaration.includes("| 0 => 0")&&carry.declaration.includes("| i + 1 => (q i + carry q i) / 10"));
 const completeCell="x ≤ 18 ∧ l ≤ 1 ∧ h ≤ 1 ∧ lo ≤ 1 ∧ bi ≤ 1 ∧ lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧ y + 10 * (lo + h) = 2 * x + l + bi";
 eq("cell.complete",norm(d("Cell").body),completeCell);
 ok("inverse.whole-cell-first",norm(d("NongrowingBInverse").body).startsWith(completeCell+" ∧"));
 for(const exact of ["bi = (y + l) % 2","lo = h ∧ x + l = (y + l) / 2 + 10 * h","y = 9 ∧ x = 9 ∧ l + h = 1 ∧ lo = l ∧ bi = h"])ok("inverse."+exact,d("NongrowingBInverse").body.includes(exact));
 const local=d("actual_b_inverse_window").body;
 for(const exact of ["have hb := incoming.1","have endB := incoming.2.1","have mapB := incoming.2.2.1","actual_ng_cell L b (s - 1)","s - 1 + 1 = s","mapB (s - 1)","actual_ng_cell L b s","mapB s","actual_ng_cell L b (s + 1) hb endB room","s + 1 + 1 = s + 2","mapB (s + 1) room"])ok("physical."+exact,local.includes(exact));
 eq("physical.exact-three-cells",(local.match(/actual_ng_cell L b/g)||[]).length,3);
 const window="0 < s ∧ s + 1 < L ∧ EightAcceptedIncoming L a b ∧ NongrowingBInverse (b (s - 1)) (a (s - 1)) (carry b (s - 1)) (carry b (L - (s - 1))) (carry b s) (carry b (L - s)) ∧ NongrowingBInverse (b s) (a s) (carry b s) (carry b (L - s)) (carry b (s + 1)) (carry b (L - (s + 1))) ∧ NongrowingBInverse (b (s + 1)) (a (s + 1)) (carry b (s + 1)) (carry b (L - (s + 1))) (carry b (s + 2)) (carry b (L - (s + 2)))";
 eq("window.full-shared-cuts",norm(d("ActualBInverseWindow").body),window);
 const older=E.apiDecl(I.OLDER_OWNER,"EightSeventeenOlderData"),data=E.apiDecl(I.CARRY_OWNER,"EightSeventeenCarryData"),incoming=E.apiDecl(I.ACCEPTED_OWNER,"EightAcceptedIncoming");
 ok("supply.older-first",norm(older.body).startsWith("(EightSeventeenCarryData L W P a r u v q h p g b ∧ EightSeventeenBPorts L a b) ∧"));
 ok("supply.carry-third",norm(data.body).startsWith("EightEntrySystem L W P a r u v q h p g ∧ GrowingTenJoin L 0 a r u ∧ EightAcceptedIncoming L a b ∧"));
 ok("supply.incoming-first-three",norm(incoming.body).startsWith("Admissible L b ∧ carry b L = 0 ∧ (∀ i, i < L → nextColumns b L i = a i) ∧"));
 eq("supply.actual-projection",supply.physical_supply.incoming_projection,"old.1.1.2.2.1");ok("source.actual-projection",d("seventeen_fifteen_nine_b_gate").body.includes("have incoming : EightAcceptedIncoming L a b := old.1.1.2.2.1"));
 for(const[n,role]of [["older","OLDER_OWNER"],["carry","CARRY_OWNER"],["incoming","ACCEPTED_OWNER"]])eq("supply.complete-"+n,cs.same_supplier[n].declaration,E.apiDecl(I[role],cs.same_supplier[n].name).declaration);
 const ag=E.apiDecl(I.PARENT_SOURCE,"NineZeroAIncomingData"),aw=E.apiDecl(I.PARENT_SOURCE,"ActualAGrowingWindow");
 ok("room.actual-second-field",norm(ag.body).startsWith("NineZeroRIncomingData W P r u v q h p g s ∧ ActualAGrowingWindow L W a r s ∧"));
 ok("room.positive-strict-first",norm(aw.body).startsWith("0 < s ∧ s + 1 < L ∧"));
 for(const text of ["have actual := old.2.1","have positive := actual.1","have room := actual.2.1","⟨old, actual_b_inverse_window L a b s incoming positive room⟩"])ok("room.join."+text,d("nine_a_actual_b_window").body.includes(text));
 eq("data.whole-A-first",norm(d("NineZeroBIncomingData").body),"NineZeroAIncomingData L W P a r u v q h p g s ∧ ActualBInverseWindow L a b s");
 eq("raw17.binders",d("seventeen_fifteen_nine_b_gate").binders,parentEndpoint.binders);eq("raw17.args",d("seventeen_fifteen_nine_b_gate").args,parentEndpoint.args);
 eq("raw17.arity",d("seventeen_fifteen_nine_b_gate").arity,17);
 ok("raw17.whole-parent-first",d("seventeen_fifteen_nine_b_gate").type.startsWith("("+parentEndpoint.type+") ∧"));
 eq("raw17.single-parent-call",(d("seventeen_fifteen_nine_b_gate").body.match(/seventeen_fifteen_nine_a_gate/g)||[]).length,1);
 ok("raw17.full-parent-object",d("seventeen_fifteen_nine_b_gate").body.includes("refine ⟨retained, ?_⟩"));
 ok("raw17.guard",d("seventeen_fifteen_nine_b_gate").body.includes("intro seventeen fifteen"));
 const restriction="∀ count, 0 < count → i + 2 * count ≤ j → TenPhaseWalk W P q h p g u v i count → q (i + 2 * count) = 9 → j = i + 2 * count + 1 ∧ NineZeroBIncomingData L W P a r u v q h p g b (i + 2 * count)";
 eq("restriction.complete",norm(d("NineZeroBRestriction").body),restriction);
 ok("restriction.same-count-forward",d("refine_supplied_nine_b_gate").body.includes("old count positive bounded walk nine"));
 ok("restriction.same-exit",d("refine_supplied_nine_b_gate").body.includes("⟨sameExit, nine_a_actual_b_window"));
 eq("data.forall-k-whole",norm(d("SeventeenFifteenNineBData").body),"SeventeenFifteenNineAData L W P a r u v q h p g ∧ ∀ k, 6 ≤ k → GrowingCoupledLowExit W P q h p g (3 + k) → (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) → q 7 = 10 → NineZeroBRestriction L W P a r u v q h p g b 7 (3 + k)");
 eq("supply.raw17",supply.raw17.binders,parentEndpoint.binders);eq("supply.parent-result",supply.raw17.parent_result_first,parentEndpoint.type);
 for(const x of supply.public_arguments){const actual=d(x.name);for(const k of ["binders","args","arity","type"])eq("supply.public."+x.name+"."+k,x[k],actual[k]);}
 for(const key of ["new_caller_width_age_occurrence_premises","new_words","new_exit_choices"])eq("supply."+key,supply[key],0);
 eq("supply.R-pairs",supply.retained.r_pairs,[[1,0],[10,9],[0,10]]);
 const generator=Function(I.GENERATOR+";return generateBIncomingAudits;")(),P={apiDecl:E.apiDecl,publicExample:x=>x.kind==="def"?"example "+x.binders+" :\n    "+x.qualified+" "+x.args.join(" ")+" ↔\n    ("+x.body+") := by\n  exact Iff.rfl":"example\n    "+x.binders+" :\n    "+x.type+" := by\n  exact "+x.qualified+" "+x.args.join(" ")},g=generator(P,I.SOURCE,I.PARENT_FULL);
 eq("generator.public",g.public,I.PUBLIC);eq("generator.full",g.full,I.FULL);
 eq("inverse.source-body",inv.source_creation.body,I.SOURCE);eq("inverse.source-before",inv.source_creation.before,"ABSENT_NEW_MODULE");eq("inverse.source-after",inv.source_creation.after,pins.SOURCE);
 eq("inverse.public-body",inv.public_creation.body,I.PUBLIC);eq("inverse.public-after",inv.public_creation.after,pins.PUBLIC);
 eq("inverse.full-forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);eq("inverse.full-reverse",I.FULL.slice(inv.full_audit.prefix.length,-inv.full_audit.suffix.length),I.PARENT_FULL);
 eq("inverse.full-before",inv.full_audit.before,pins.PARENT_FULL);eq("inverse.full-after",inv.full_audit.after,pins.FULL);
 eq("inverse.original-header",inv.raw17.before_header,parentEndpoint.header);eq("inverse.new-header",inv.raw17.after_header,d("seventeen_fifteen_nine_b_gate").header);
 eq("inverse.old-result-first",inv.raw17.parent_result_first,parentEndpoint.type);
 const ac=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);eq("custody.member-count",ac.records.length,16);eq("receipt.member-count",receipt.member_count,16);
 for(const rec of ac.records){eq("custody."+rec.role,H.ident(rec.body),rec.identity);const rr=receipt.members.find(x=>x.role===rec.role);ok("receipt."+rec.role,!!rr&&same(rr.identity,rec.identity)&&rr.exact);}
 for(const[k,r]of Object.entries({source:"SOURCE",public_audit:"PUBLIC",full_audit:"FULL",api:"API",inverse:"INVERSE",supply:"SUPPLY"}))eq("custody.selected."+k,ac.selected[k],pins[r]);
 eq("receipt.complete",receipt.complete,pins.AUTHOR_COMPLETE);
 eq("author.report-byte-exact",I.AUTHOR_REPRODUCED,I.AUTHOR_REPORT);
 const report=JSON.parse(I.AUTHOR_REPRODUCED);eq("author.count",[report.checks,report.passed,report.failed],[696,696,0]);eq("author.report-identity",receipt.report_identity,pins.AUTHOR_REPORT);
 eq("construction.pending-preserved",deps.direct_imports[0].independent_peer,"PENDING_AGENT392_AT_CONSTRUCTION");eq("construction.complete-pending",ac.parent_peer,"PENDING_AGENT392_AT_CONSTRUCTION");
 const pd=JSON.parse(I.PARENT_PEER_DECISION),pc=JSON.parse(I.PARENT_PEER_COMPLETE),pr=JSON.parse(I.PARENT_PEER_RECEIPT),add=JSON.parse(I.PARENT_DISPOSITION);
 for(const[k,r]of Object.entries({source:"PARENT_SOURCE",public:"PARENT_PUBLIC",full:"PARENT_FULL",api:"PARENT_API"}))eq("parent-peer.selected."+k,pd.selected[k],pins[r]);
 eq("parent-peer.receipt-complete",pr.complete,pins.PARENT_PEER_COMPLETE);eq("parent-peer.receipt-decision",pr.decision,pins.PARENT_PEER_DECISION);
 eq("parent-peer.scope",pd.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 for(const rec of pc.records)eq("parent-peer.member."+rec.path,H.ident(rec.body),rec.identity);
 eq("parent-disposition.original-decision",add.original_peer.decision,pins.PARENT_PEER_DECISION);eq("parent-disposition.current-source",add.binding.current95fe_source,pins.PARENT_SOURCE);
 eq("parent-disposition.source-unchanged",add.original_peer.unchanged,true);eq("parent-disposition.recovered-source",add.binding.source,pins.R_OWNER);
 for(const[k,r]of Object.entries({decision:"RGATE_PEER_DECISION",complete:"RGATE_PEER_COMPLETE",receipt:"RGATE_PEER_RECEIPT"}))eq("parent-disposition."+k,add.recovered_peer[k],pins[r]);
 const rgc=JSON.parse(I.RGATE_PEER_COMPLETE);for(const rec of rgc.members)eq("rgate-peer.member."+rec.path,H.ident(rec.body),rec.identity);
 eq("parent-disposition.new-math",add.recovered_peer.newly_rerun_source_math,false);
 const math=JSON.parse(I.MATH);eq("math.topic-count",math.topics.length,31);ok("math.all-source-only",math.topics.every(t=>t.result==="SOURCE_INSPECTION_PASS"));eq("math.no-exclusion",math.scope.profile_exclusions,[]);
 const failed=rows.filter(x=>!x.pass);
 return {schema:"P196.R432.IndependentCheckReport.v1",status:failed.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",checks:rows.length,passed:rows.length-failed.length,failed:failed.length,failures:failed,results:rows,mathematical_topics:31,execution:{javascript_data:1,lean_parser:0,elaboration:0,kernel:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return check432;
