function check433(I,pins) {
 const helper=JSON.parse(I.HELPERS),H=Function(helper.H)(),E=Function(helper.E+";return {apiDecl,binderArgs};")(),R=Function(helper.R+";return {topBoundary,maskLeanPreservingLength};")(),X=Function(helper.X+";return assertionBlocks;")();
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const ok=(id,pass,detail)=>rows.push({id,pass:!!pass,...(!pass?{detail}:{} )}),eq=(id,a,b)=>ok(id,same(a,b),{actual:a,expected:b});
 const api=JSON.parse(I.API),cs=JSON.parse(I.CONTRACTS),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
 for(const[k,p]of Object.entries(pins))eq("input."+k,H.ident(I[k]),p);
 const masked=R.maskLeanPreservingLength(I.SOURCE),names=[...masked.matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),own=names.map(n=>E.apiDecl(I.SOURCE,n,pins.SOURCE.git_blob)),pubOwn=own.filter(d=>!d.header.startsWith("private "));
 const d=n=>own.find(x=>x.name===n),p=E.apiDecl(I.PARENT_SOURCE,"seventeen_fifteen_nine_b_gate",pins.PARENT_SOURCE.git_blob);
 eq("source.counts",[own.length,pubOwn.length],[18,7]);eq("source.imports",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenNineBIncomingGate","import P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor"]);
 eq("source.options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("source.namespace",I.SOURCE.match(/^namespace (.+)$/m)[1],"Direct196Nongrowth.TwoEntryTenNineCoupledCefGate");
 eq("source.query-inventory",[...I.SOURCE.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),pubOwn.map(x=>x.name));
 ok("source.no-new-axiom-or-hole",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(masked));
 ok("source.no-native-or-enumeration",!/\b(?:native_decide|by_contra|Nat\.find|interval_cases|fin_cases|decide)\b/.test(masked));
 for(const actual of own){
  const recorded=[...api.public,...api.private].find(x=>x.name===actual.name),review=cs.own.find(x=>x.name===actual.name);
  ok("own."+actual.name+".records",!!recorded&&!!review);
  for(const field of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","offset"]){eq("api."+actual.name+"."+field,recorded[field],actual[field]);eq("contract."+actual.name+"."+field,review[field],actual[field]);}
  eq("api."+actual.name+".role",recorded.owner,"SOURCE");eq("contract."+actual.name+".owner",review.owner,pins.SOURCE.git_blob);
 }
 function audit(text,label){const blocks=X(text),queries=[...text.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);eq(label+".paired",blocks.length,queries.length);return blocks.map((block,i)=>{let t=block.slice(7).trim(),n=R.topBoundary(t,"colon");const binders=t.slice(0,n).trim();t=t.slice(n+1).trim();n=R.topBoundary(t,"assign");return{block,query:queries[i],binders,args:E.binderArgs(binders),type:t.slice(0,n).trim(),proof:t.slice(n+2).trim()};});}
 const pub=audit(I.PUBLIC,"public"),full=audit(I.FULL,"full"),parent=audit(I.PARENT_FULL,"parent"),count=a=>({declarations:a.length,arguments:a.reduce((n,b)=>n+b.args.length,0),bodies:a.filter(b=>/\brfl\b|\bconstructor\b/.test(b.proof)).length});
 eq("public.inventory",count(pub),{declarations:7,arguments:86,bodies:6});eq("parent.inventory",count(parent),{declarations:334,arguments:2886,bodies:190});eq("full.inventory",count(full),{declarations:341,arguments:2972,bodies:196});eq("api.inventory",api.counts,{public:count(pub),full:count(full)});eq("full.unique-query",new Set(full.map(x=>x.query)).size,341);
 for(let i=0;i<parent.length;i++)for(const f of ["block","query","binders","args","type","proof"])eq("inherited."+i+"."+f,full[i][f],parent[i][f]);
 for(let i=0;i<pubOwn.length;i++){const actual=pubOwn[i],b=pub[i],tail=full[parent.length+i],isDef=actual.kind==="def",isProp=actual.type==="Prop",type=isDef?actual.qualified+" "+actual.args.join(" ")+(isProp?" ↔\n    (":" =\n    (")+actual.body+")":actual.type,proof=isDef?(isProp?"by\n  exact Iff.rfl":"by\n  exact rfl"):"by\n  exact "+actual.qualified+" "+actual.args.join(" ");
  eq("public."+actual.name+".query",b.query,actual.qualified);eq("public."+actual.name+".binders",b.binders,actual.binders);eq("public."+actual.name+".args",b.args,actual.args);eq("public."+actual.name+".type",b.type,type);eq("public."+actual.name+".proof",b.proof,proof);
  ok("public."+actual.name+".namespace",I.PUBLIC.slice(0,I.PUBLIC.indexOf(b.block)).includes("open "+actual.namespace));
  for(const f of ["block","query","binders","args","type","proof"])eq("full-own."+actual.name+"."+f,tail[f],b[f]);
 }
 eq("used.count",api.used_public.length,23);
 for(const recorded of api.used_public){const actual=E.apiDecl(I[recorded.owner],recorded.name,pins[recorded.owner].git_blob),review=cs.used.find(x=>x.qualified===actual.qualified);eq("used."+actual.qualified+".identity",recorded.owner_identity,pins[recorded.owner]);
  for(const f of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","offset"]){eq("used-api."+actual.qualified+"."+f,recorded[f],actual[f]);eq("used-review."+actual.qualified+"."+f,review[f],actual[f]);}
  eq("used-review."+actual.qualified+".owner",review.owner,pins[recorded.owner].git_blob);
  const b=parent.find(x=>x.query===actual.qualified);ok("imported."+actual.qualified+".present",!!b);if(b){eq("imported."+actual.qualified+".binders",norm(b.binders),norm(actual.binders));eq("imported."+actual.qualified+".args",b.args,actual.args);
   const isDef=actual.kind==="def",isProp=actual.type==="Prop",type=isDef?actual.qualified+" "+actual.args.join(" ")+(isProp?" ↔ ":" = ")+"("+actual.body+")":actual.type,proof=isDef?(isProp?"by exact Iff.rfl":"by exact rfl"):"by exact "+actual.qualified+" "+actual.args.join(" ");
   eq("imported."+actual.qualified+".type",norm(b.type),norm(type));eq("imported."+actual.qualified+".proof",norm(b.proof),proof);}
 }
 eq("copy.count",api.copied_private.length,5);
 for(const copy of api.copied_private){const role=copy.owner===pins.PARENT_SOURCE.git_blob?"PARENT_SOURCE":"A_OWNER",donor=E.apiDecl(I[role],copy.name),inverse=inv.literal_private_reuse.find(x=>x.name===copy.name);
  eq("copy."+copy.name+".donor",copy.declaration,donor.declaration);eq("copy."+copy.name+".selected",d(copy.name).declaration,donor.declaration);eq("copy."+copy.name+".inverse",inverse.declaration,donor.declaration);eq("copy."+copy.name+".identity",H.ident(donor.declaration),inverse.identity);}
 const parentApi=JSON.parse(I.PARENT_API),carry=parentApi.primitive_carry;eq("carry.owner",carry.source,pins.FOUNDATION);eq("carry.qualified",carry.qualified,"DecimalDigits.carry");eq("carry.span",I.FOUNDATION.slice(carry.offset,carry.offset+carry.declaration.length),carry.declaration);eq("carry.review",cs.primitive_carry,carry);
 const carryAudit=full.find(x=>x.query==="DecimalDigits.carry");ok("carry.audit-owner",!!carryAudit&&!carryAudit.type.includes("FoldedDecimal.carry"));
 const ngExpected="y0 + 10 * y1 + 100 * a2 + 10 * b0 + 99 * b1 = 2 * (x0 + 10 * x1) + a0 + 10 * b2",gExpected="y0 + 10 * y1 + 100 * a2 + 10 * outer + 99 * b0 = previous + 11 * x0 + 10 * x1 + a0 + 10 * b1";
 eq("pair.NG",norm(d("nongrowing_pair_balance").type),ngExpected);eq("pair.G",norm(d("growing_pair_balance").type),gExpected);
 eq("pair.NG.arity",d("nongrowing_pair_balance").arity,12);eq("pair.G.arity",d("growing_pair_balance").arity,13);
 ok("pair.NG.actual-overlap",norm(d("nongrowing_pair_balance").binders).includes("(first : y0 + 10 * (a1 + b0) = 2 * x0 + a0 + b1) (second : y1 + 10 * (a2 + b1) = 2 * x1 + a1 + b2)"));
 ok("pair.G.actual-overlap",norm(d("growing_pair_balance").binders).includes("(first : y0 + 10 * (a1 + outer) = x0 + previous + a0 + b0) (second : y1 + 10 * (a2 + b0) = x1 + x0 + a1 + b1)"));
 eq("triple.body",norm(d("CarryTriple").body),"carry b i + 2 * carry c i + 4 * carry e i");
 const residue="(3 * (8 + (CarryTriple b c e s + 2 * CarryTriple b c e (L - (s + 2))) % 8 - (a s + 10 * a (s + 1) + 4 * CarryTriple b c e (s + 2) + 2 * CarryTriple b c e (L - s)) % 8)) % 8";
 eq("residue.full-body",norm(d("CefBoundaryResidue").body),residue);
 const sig=d("unique_binary_signature");
 eq("signature.arity",sig.arity,8);
 ok("signature.bound",sig.binders.includes("(bounded : v1 ≤ 7)"));ok("signature.actual-congruence",norm(sig.binders).includes("(congruent : (x + 4 * u2 + 2 * v0 + 3 * v1) % 8 = (u0 + 2 * v2) % 8)"));
 eq("signature.type",norm(sig.type),"v1 = (3 * (8 + (u0 + 2 * v2) % 8 - (x + 4 * u2 + 2 * v0) % 8)) % 8");
 eq("decode.type",norm(d("decode_three_bits").type),"b = (b + 2 * c + 4 * e) % 2 ∧ c = ((b + 2 * c + 4 * e) / 2) % 2 ∧ e = (b + 2 * c + 4 * e) / 4");
 for(const text of ["(bb : b ≤ 1)","(cb : c ≤ 1)","(eb : e ≤ 1)"])ok("decode.bound."+text,d("decode_three_bits").binders.includes(text));
 const actual=d("actual_coupled_balance").body,roomAt=actual.indexOf("have room : s + 1 < J"),firstC=actual.indexOf("actual_ng_cell L c"),firstE=actual.indexOf("actual_ng_cell L e"),firstF=actual.indexOf("actual_growing_cell J f");
 ok("room.before-all-new-cells",roomAt>=0&&roomAt<firstC&&roomAt<firstE&&roomAt<firstF);
 for(const text of ["have width : W = L + 1 := aWindow.2.2.1","have aWindow := old.1.2.1","have bWindow := old.2","have bCurrent := bWindow.2.2.2.2.1","have bFollowing := bWindow.2.2.2.2.2","have adjacent : s + 1 + 1 = s + 2","have previous : s + 1 - 1 = s","rw [mapF (s + 1) (by omega), previous, adjacent] at fFollowing"])ok("actual."+text,actual.includes(text));
 eq("actual.no-B-cell-reproof",(actual.match(/actual_ng_cell L b/g)||[]).length,0);eq("actual.C-cells",(actual.match(/actual_ng_cell L c/g)||[]).length,2);eq("actual.E-cells",(actual.match(/actual_ng_cell L e/g)||[]).length,2);eq("actual.F-cells",(actual.match(/actual_growing_cell J f/g)||[]).length,2);
 ok("actual.following-F-room",actual.includes("actual_growing_cell J f (s + 1) af endF (by omega) room"));
 for(const pair of ["pairB","pairC","pairE","pairF"])ok("actual."+pair,actual.includes("have "+pair+" :="));
 for(const bound of ["boundU0","boundU2","boundV0","boundV1","boundV2"])ok("actual."+bound,actual.includes("have "+bound+" : CarryTriple"));
 ok("actual.same-bits",actual.includes("(carry e (L - (s + 1))) bb1 cb1 eb1"));ok("actual.signature-rewrite",actual.includes("rw [signature] at decoded balanced"));
 const balance="a s + 10 * a (s + 1) + 100 * CarryTriple b c e (s + 2) + 10 * CarryTriple b c e (L - s) + 99 * CarryTriple b c e (L - (s + 1)) + 800 * carry f (s + 2) + 80 * carry f (J - (s - 1)) + 792 * carry f (J - s) = 8 * f (s - 1) + 88 * f s + 80 * f (s + 1) + 8 * carry f s + 80 * carry f (J - (s + 1)) + CarryTriple b c e s + 10 * CarryTriple b c e (L - (s + 2))";
 const balancedSource=actual.split("have balanced :")[1].split(":= by")[0];eq("balance.pre-signature",norm(balancedSource),balance);
 const finalBalance=balance.replace("99 * CarryTriple b c e (L - (s + 1))","99 * CefBoundaryResidue L a b c e s");
 ok("balance.public-exact-final",norm(d("CefCoupledBalance").body).endsWith(finalBalance));
 ok("balance.shift-retained",d("CefCoupledBalance").body.includes("80 * carry f (J - (s - 1))"));
 ok("balance.no-intermediate-ordinary",!/\bcarry [bcef] \(s \+ 1\)/.test(d("CefCoupledBalance").body));
 ok("balance.complete-suppliers-first",norm(d("CefCoupledBalance").body).startsWith("2 < s ∧ s + 1 < J ∧ EightSevenSecondIncoming L b c ∧ EightSevenOuterIncoming L J c e f ∧"));
 const ng=(X,Y,a,b,t)=>({[Y+t]:1,[a+(t+1)]:10,[b+t]:10,[X+t]:-2,[a+t]:-1,[b+(t+1)]:-1});
 const symbolicRows={B0:ng("B","A","ba","bb",0),B1:ng("B","A","ba","bb",1),C0:ng("C","B","ca","cb",0),C1:ng("C","B","ca","cb",1),E0:ng("E","C","ea","eb",0),E1:ng("E","C","ea","eb",1),F0:{E0:1,fa1:10,fbOuter:10,F0:-1,Fprevious:-1,fa0:-1,fb0:-1},F1:{E1:1,fa2:10,fb0:10,F1:-1,F0:-1,fa1:-1,fb1:-1}};
 const weights={B0:1,B1:10,C0:2,C1:20,E0:4,E1:40,F0:8,F1:80},sum={},sorted=o=>Object.fromEntries(Object.entries(o).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
 for(const[k,row]of Object.entries(symbolicRows))for(const[v,c]of Object.entries(row))sum[v]=(sum[v]||0)+weights[k]*c;
 const symbolic=JSON.parse(I.SYMBOLIC),authorSymbolic=JSON.parse(I.COEFFICIENTS);
 for(const[k,row]of Object.entries(symbolicRows)){eq("symbolic.row."+k,sorted(row),sorted(authorSymbolic.rows[k]));eq("symbolic.review-row."+k,sorted(row),sorted(symbolic.rows[k]));}
 eq("symbolic.weights",weights,authorSymbolic.weights);eq("symbolic.review-weights",weights,symbolic.weights);eq("symbolic.sum-author",sorted(sum),sorted(authorSymbolic.expected));eq("symbolic.sum-review",sorted(sum),sorted(symbolic.expected));eq("symbolic.author-computed",sorted(sum),sorted(authorSymbolic.computed));
 for(const v of ["ba1","ca1","ea1","fa1","B0","B1","C0","C1","E0","E1"])eq("symbolic.cancel."+v,sum[v]||0,0);
 for(const c of [800,80,792,8,88,80,8,80])eq("mod8.F."+c,c%8,0);eq("mod8.100",100%8,4);eq("mod8.10",10%8,2);eq("mod8.99",99%8,3);eq("mod8.inverse",3*3%8,1);
 eq("symbolic.outer-term",symbolic.actual_terms.fbOuter,"carry f (J-(s-1))");eq("symbolic.no-port-assignment",symbolic.execution.numeric_port_assignment,0);
 const restriction="∀ count, 0 < count → i + 2 * count ≤ j → TenPhaseWalk W P q h p g u v i count → q (i + 2 * count) = 9 → j = i + 2 * count + 1 ∧ NineZeroCefIncomingData L W P J a r u v q h p g b c e f (i + 2 * count)";
 eq("restriction.full",norm(d("NineZeroCefRestriction").body),restriction);
 const refiner=d("refine_supplied_nine_cef_gate").body;ok("restriction.same-count",refiner.includes("old count positive bounded walk nine"));ok("restriction.same-j",refiner.includes("⟨sameExit, gate, selectedCenter, actual_coupled_balance"));ok("restriction.selected-room-before-call",refiner.indexOf("have selectedCenter")<refiner.indexOf("actual_coupled_balance"));
 eq("incoming.parent-first",norm(d("NineZeroCefIncomingData").body),"NineZeroBIncomingData L W P a r u v q h p g b s ∧ s + 1 ≤ W / 2 ∧ CefCoupledBalance L J a b c e f s");
 const endpoint=d("seventeen_fifteen_nine_cef_gate");eq("raw17.binders",endpoint.binders,p.binders);eq("raw17.args",endpoint.args,p.args);eq("raw17.arity",endpoint.arity,17);ok("raw17.parent-first",endpoint.type.startsWith("("+p.type+") ∧"));eq("raw17.one-parent-call",(endpoint.body.match(/seventeen_fifteen_nine_b_gate/g)||[]).length,1);
 for(const exact of ["refine ⟨retained, ?_⟩","intro seventeen fifteen","have allBGates := retained.2 seventeen fifteen","refine ⟨allBGates, ?_⟩","allBGates.2 k hk exited before ten","(allBGates.1.1 k hk exited before ten).1.1.1.1","have second : EightSevenSecondIncoming L b c := old.2.1","have outer : EightSevenOuterIncoming L J c e f := old.2.2.1","7 (3 + k) second outer (by omega) center supplied"])ok("raw17."+exact,endpoint.body.includes(exact));
 const rdata=E.apiDecl(I.R_OWNER,"SeventeenFifteenNineRData"),adata=E.apiDecl(I.A_OWNER,"SeventeenFifteenNineAData"),bdata=E.apiDecl(I.PARENT_SOURCE,"SeventeenFifteenNineBData");
 ok("center.R-supplier",norm(rdata.body).includes("(((3 + k ≤ W / 2 ∧ TenPhaseExitData"));ok("center.A-first",adata.body.startsWith("SeventeenFifteenNineRData"));ok("center.B-first",bdata.body.startsWith("SeventeenFifteenNineAData"));
 const outer=E.apiDecl(I.OUTER_OWNER,"EightSevenOuterIncoming");ok("width.J-plus-one",outer.body.startsWith("J + 1 = L ∧"));ok("width.F-map",outer.body.includes("(∀ i, i < L → nextColumns f J i = e i)"));
 eq("supply.original17",supply.original_inputs,endpoint.binders);eq("supply.single-call",supply.parent_call.calls,1);eq("supply.same-arguments",supply.parent_call.arguments,endpoint.args.join(" "));eq("supply.same-count",supply.selected_count.forwarded,"count positive bounded walk nine");eq("supply.same-j",supply.selected_count.same_exit,"j = i + 2 * count + 1");
 const suppliedCenter=supply.suppliers.find(x=>x.contract==="SeventeenFifteenNineRData");eq("supply.center-projection",suppliedCenter.projection,"(allBGates.1.1 k hk exited before ten).1.1.1.1");
 eq("supply.removed-ordinary-count",supply.eliminated.ordinary_shared_cuts.length,4);eq("supply.removed-coefficient-count",supply.eliminated.intermediate_coefficients.length,6);eq("supply.recovered-bit-count",supply.eliminated.reconstructed_reflected_cuts.length,3);
 eq("inverse.source-before",inv.source_creation.before,"ABSENT_NEW_MODULE");eq("inverse.source",inv.source_creation.body,I.SOURCE);eq("inverse.source-identity",inv.source_creation.after,pins.SOURCE);eq("inverse.public-before",inv.public_creation.before,"ABSENT_NEW_AUDIT");eq("inverse.public",inv.public_creation.body,I.PUBLIC);eq("inverse.public-identity",inv.public_creation.after,pins.PUBLIC);
 eq("inverse.full-forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);eq("inverse.full-reverse",I.FULL.slice(inv.full_audit.prefix.length,-inv.full_audit.suffix.length),I.PARENT_FULL);eq("inverse.full-old",inv.full_audit.before,pins.PARENT_FULL);eq("inverse.full-new",inv.full_audit.after,pins.FULL);eq("inverse.original17",inv.original_seventeen,endpoint.binders);eq("inverse.parent",inv.parent_result,p.type);eq("inverse.endpoint",inv.own_endpoint,endpoint.type);
 const ac=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);eq("custody.count",ac.records.length,17);eq("receipt.count",receipt.member_count,17);
 for(const rec of ac.records){eq("custody."+rec.role,H.ident(rec.body),rec.identity);const rr=receipt.members.find(x=>x.role===rec.role);ok("receipt."+rec.role,!!rr&&same(rr.identity,rec.identity)&&rr.exact);}
 for(const[k,r]of Object.entries({source:"SOURCE",public_audit:"PUBLIC",full_audit:"FULL",api:"API",inverse:"INVERSE",supply:"SUPPLY"}))eq("selected."+k,ac.selected[k],pins[r]);eq("receipt.complete",receipt.complete,pins.AUTHOR_COMPLETE);
 eq("author.byte-exact",I.AUTHOR_REPRODUCED,I.AUTHOR_REPORT);const authorReport=JSON.parse(I.AUTHOR_REPORT);eq("author.count",[authorReport.checks,authorReport.passed,authorReport.failed],[794,794,0]);
 const pd=JSON.parse(I.PARENT_PEER_DECISION),pc=JSON.parse(I.PARENT_PEER_COMPLETE),pr=JSON.parse(I.PARENT_PEER_RECEIPT),add=JSON.parse(I.PARENT_ADDENDUM);
 for(const[k,r]of Object.entries({source:"PARENT_SOURCE",public:"PARENT_PUBLIC",full:"PARENT_FULL",api:"PARENT_API"}))eq("parent-peer."+k,pd.selected[k],pins[r]);eq("parent-peer.receipt-complete",pr.complete,pins.PARENT_PEER_COMPLETE);eq("parent-peer.receipt-decision",pr.decision,pins.PARENT_PEER_DECISION);
 for(const rec of pc.records)eq("parent-peer.member."+rec.path,H.ident(rec.body),rec.identity);
 eq("parent-addendum.source",add.parent_source,pins.PARENT_SOURCE);eq("parent-addendum.candidate-complete",add.coupled_complete,pins.AUTHOR_COMPLETE);eq("parent-addendum.candidate-receipt",add.coupled_receipt,pins.AUTHOR_RECEIPT);
 for(const[k,r]of Object.entries({decision:"PARENT_PEER_DECISION",complete:"PARENT_PEER_COMPLETE",receipt:"PARENT_PEER_RECEIPT"}))eq("parent-addendum."+k,add.later_parent_peer[k],pins[r]);
 eq("parent.pending-preserved",api.parent.independent_peer,"NOT_YET_BOUND_AT_CONSTRUCTION");eq("entry.current-owner",api.current_entry_owner,pins.ENTRY_OWNER);
 const math=JSON.parse(I.MATH);eq("math.topics",math.topics.length,38);ok("math.scope-only",math.topics.every(x=>x.result==="SOURCE_INSPECTION_PASS"));eq("math.no-exclusion",math.remaining.profile_exclusions,[]);
 const failed=rows.filter(x=>!x.pass);return{schema:"P196.R433.IndependentCheckReport.v1",status:failed.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",checks:rows.length,passed:rows.length-failed.length,failed:failed.length,failures:failed,results:rows,mathematical_topics:38,execution:{javascript_data:1,symbolic_linear_identity:1,lean_parser:0,elaboration:0,kernel:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return check433;
