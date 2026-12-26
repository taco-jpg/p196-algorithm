function reviewTenSeventeenNine(input,hashText){
 const checks=[],I=input.inputs;
 function check(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [key,f] of Object.entries(I)){const h=hashText(f.content);check("actual complete text pin "+key,h.bytes===f.pin.bytes&&h.sha256===f.pin.sha256&&h.git_blob===f.pin.git_blob&&(!f.reported_git||f.reported_git===h.git_blob));}
 const publication=JSON.parse(I["PUBLICATION_READBACK.json"].content);
 check("author receipt paired source and documentary snapshot",publication.source_pair===input.identity.pair&&publication.documentary_commit===input.identity.docs);
 check("author receipt has no claimed native acceptance",publication.native_acceptance===false&&publication.original_endpoint_calls===0&&publication.ref_mutations===0);
 check("author pending peer is historical, not inferred approval",publication.independent_source_review==="PENDING");
 const src=I.source.content,audit=I.audit.content,api=JSON.parse(I["API_BINDINGS.json"].content),reuse=JSON.parse(I["REUSE_AND_DEPENDENCY_BINDINGS.json"].content),assembly=JSON.parse(I["SOURCE_ASSEMBLY.json"].content),checkpoint=JSON.parse(I["CHECKPOINT.json"].content);
 const module=input.identity.module;
 const names=["actual196_ten_seventeen_nine_first_incoming_profile","actual196_ten_seventeen_nine_selected_growth"],endpoints=names.map(n=>module+"."+n);
 check("paired origin both roles",I.source.commit===input.identity.pair&&I.audit.commit===input.identity.pair);
 check("actual module namespace",eq([...src.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[module])&&eq([...src.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[module]));
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 check("exact direct imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 check("complete audit imported module",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]));
 const opts=[...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);
 check("unchanged permitted source options",eq(opts,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 check("audit source options equal",eq([...audit.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),opts));
 check("no forbidden proof constructs",!/\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by)\b/.test(src));
 const declared=[...src.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z_0-9]*)\b/gm)];
 check("complete declaration inventory",declared.length===35&&declared.filter(x=>x[1]).length===33&&eq(declared.filter(x=>!x[1]).map(x=>x[3]),names));
 function span(name){const i=declared.findIndex(x=>x[3]===name),m=declared[i];if(!m)throw Error("missing "+name);return src.slice(m.index,i+1<declared.length?declared[i+1].index:src.indexOf("\n#print axioms",m.index));}
 const pub={},rawPub={},expanded={},rawExpanded={},argOrder={},argCounts={},applications={};
 function argumentsOf(raw){
   const args=[];let pos=0;while(/\s/.test(raw[pos]||""))pos++;
   while(raw[pos]==="("||raw[pos]==="{"){
     const open=raw[pos],close=open==="("?")":"}";let depth=1,start=++pos;
     while(pos<raw.length&&depth){if(raw[pos]===open)depth++;if(raw[pos]===close)depth--;pos++;}
     if(depth)throw Error("unbalanced binder");
     const group=raw.slice(start,pos-1),colon=group.indexOf(":");if(colon<0)throw Error("binder type missing");
     args.push(...group.slice(0,colon).trim().split(/\s+/));
     while(/\s/.test(raw[pos]||""))pos++;
   }
   if(raw[pos]!==":")throw Error("result separator missing");
   return args;
 }
 const examples=[...audit.matchAll(/^example\b/gm)];
 check("full2 audit cardinality",examples.length===2);
 for(let i=0;i<names.length;i++){
   const name=names[i],fqn=endpoints[i],m=declared.find(x=>x[3]===name),start=m.index+m[0].length,end=src.indexOf(":=",start);
   rawPub[fqn]=src.slice(start,end);pub[fqn]=rawPub[fqn].trim();
   const e=examples[i],es=e.index+e[0].length,ee=audit.indexOf(":=",es);rawExpanded[fqn]=audit.slice(es,ee);expanded[fqn]=rawExpanded[fqn].trim();
   argOrder[fqn]=argumentsOf(rawPub[fqn]);argCounts[fqn]=argOrder[fqn].length;
   check("full literal public audit type "+name,pub[fqn]===expanded[fqn]&&rawPub[fqn]===rawExpanded[fqn]);
   check("nine callers "+name,eq(argOrder[fqn],["k","W","d","hk","hc","hW","h0","h1","h2"]));
   const proofEnd=i+1<examples.length?examples[i+1].index:audit.indexOf("\n#print axioms",ee);
   applications[fqn]=audit.slice(ee+2,proofEnd).trim();
   check("audit exact theorem application "+name,applications[fqn]==="by\n  exact "+fqn+" k W d hk hc hW h0 h1 h2");
   check("API full type "+name,api.full_public_types[fqn]===pub[fqn]&&api.full_expanded_types[fqn]===expanded[fqn]);
   check("API raw type "+name,api.raw_public_types[fqn]===rawPub[fqn]&&api.raw_expanded_types[fqn]===rawExpanded[fqn]);
   check("API caller count "+name,api.explicit_argument_counts[fqn]===9&&eq(api.argument_order[fqn],argOrder[fqn]));
 }
 check("first caller guards",pub[endpoints[0]].includes("(hk : 0 < k)")&&pub[endpoints[0]].includes("(hW : 4 ≤ W)")&&pub[endpoints[0]].includes("6 ≤ W ∧"));
 check("second caller guards",pub[endpoints[1]].includes("(hk : 3 ≤ k)")&&pub[endpoints[1]].includes("(hW : 4 ≤ W)")&&pub[endpoints[1]].includes("6 ≤ W ∧"));
 check("whole first columns witness",pub[endpoints[0]].includes("∀ i : Nat, i < W →\n        nextColumns (columnSum a W) W i = columnSum d W i"));
 check("whole two actual joins",pub[endpoints[1]].includes("nextColumns (columnSum p W) W i = columnSum d W i")&&pub[endpoints[1]].includes("nextColumns (columnSum r (W-1)) (W-1) i = columnSum p W i"));
 check("SAME canonical predecessor times",pub[endpoints[1]].includes("Canonical (orbit 196 (k-1)) p W")&&pub[endpoints[1]].includes("Canonical (orbit 196 (k-2)) r (W-1)"));
 check("actual selected widths",pub[endpoints[1]].includes("nextWidth (columnSum p W) W = W")&&pub[endpoints[1]].includes("nextWidth (columnSum r (W-1)) (W-1) = W"));
 check("all three remaining actual bits",pub[endpoints[1]].includes("a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1"));
 check("first wrap bit retained",pub[endpoints[0]].includes("[5,8,9+5*b]")&&pub[endpoints[0]].includes("[0,0,0,b]")&&pub[endpoints[0]].includes("[0,0,1,1]"));
 check("selected remaining prefix",pub[endpoints[1]].includes("[14,3+9*a,6+9*c]"));
 check("all selected cut arrays",["[0,0,0,0]","[0,0,1,1]","[0,1,a,c]","[1,a,c,h]"].every(t=>pub[endpoints[1]].includes(t)));
 const commands=[...src.matchAll(/^#print axioms (.+)$/gm)],auditCommands=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 check("all source axiom commands",eq(commands.map(x=>x[1]),endpoints));
 check("all audit axiom commands",eq(auditCommands,endpoints));
 check("source commands inside namespace",commands.every(x=>x.index>src.indexOf("namespace "+module)&&x.index<src.lastIndexOf("end "+module)));
 check("literal helper count",reuse.literal_helpers.length===21);
 const copied=[];
 for(const h of reuse.literal_helpers){
   const donor=Object.values(I).find(x=>x.commit===h.origin.commit&&x.path===h.origin.path);
   check("actual donor present "+h.name,!!donor);
   check("actual donor whole source pin "+h.name,donor.pin.bytes===h.origin.bytes&&donor.pin.sha256===h.origin.sha256&&donor.pin.git_blob===(h.origin.git_blob_sha1||h.origin.git_blob));
   check("literal copied declaration "+h.name,span(h.name)===h.full_declaration&&donor.content.includes(h.full_declaration));
   const pin=hashText(h.full_declaration);
   check("documented donor span pin "+h.name,pin.bytes===h.bytes&&pin.sha256===h.sha256&&pin.git_blob===h.git_blob_sha1);
   copied.push({name:h.name,origin:{commit:donor.commit,path:donor.path,...donor.pin},span:pin,following_declaration_comment_excluded:h.following_declaration_comment_excluded});
 }
 check("whole source assembly",assembly.parts.map(p=>p.text).join("")===src&&assembly.whole_forward_exact===true&&assembly.whole_inverse_exact===true);
 for(const part of assembly.parts){const h=hashText(part.text);check("assembly part exact "+part.name,h.bytes===part.bytes&&h.sha256===part.sha256&&h.git_blob===part.git_blob_sha1);}
 const donorPeer=JSON.parse(I.ten_four_peer.content),correctedPeer=JSON.parse(I.four_seventeen_peer.content);
 check("independent earlier R134 donor peer",donorPeer.schema==="p196-independent-source-api-review-v1"&&donorPeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&donorPeer.source.commit===I.donor_ten_four.commit&&donorPeer.source.git_blob===I.donor_ten_four.pin.git_blob&&donorPeer.checks_failed===0&&donorPeer.blockers.length===0&&donorPeer.independent_of_source_author===true);
 check("corrected wrap donor genuine peer",correctedPeer.schema==="p196-independent-source-api-review-v1"&&correctedPeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&correctedPeer.source.commit===I.donor_four_seventeen.commit&&correctedPeer.source.git_blob===I.donor_four_seventeen.pin.git_blob&&correctedPeer.checks_failed===0&&correctedPeer.blockers.length===0);
 check("own six donor helpers credited",copied.filter(h=>h.origin.commit===I.donor_ten_four.commit).length===6);
 check("rejected old cover retained as rejected",reuse.rejected_old_cover.still_rejected===true&&reuse.rejected_old_cover.status==="SOURCE_API_BLOCKED_MATHEMATICAL_COUNTEREXAMPLE");
 check("correct x9 wrap in actual new proof",span("ng_1_0_9").includes("x = 4+5*a ∧ b = 0 ∧ a ≤ 1")&&span("ng_nine_fourteen_after_ten").includes("b+c ≤ 1")&&span("ng_small_affine_third").includes("hbc : b+c ≤ 1"));
 const foundation=I.foundation.content;
 const foundationNames=["carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","columnSum_symmetric","canonical_exists","canonical_admissible","representation_next","value_injective","decimalLength_of_canonical"];
 const interfaces={};
 for(const name of foundationNames){const re=new RegExp("^theorem "+name+"\\b","m"),m=foundation.match(re);check("actual Foundation interface "+name,!!m);const end=foundation.indexOf(":=",m.index);interfaces[name]=foundation.slice(m.index,end);}
 check("carry recursive identity present",foundation.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
 check("symmetric index interface",interfaces.columnSum_symmetric.includes("columnSum d L i = columnSum d L (L - 1 - i)"));
 check("full actual next representation interface",interfaces.representation_next.includes("Canonical (Lychrel196.step n) e (nextWidth q L)")&&interfaces.representation_next.includes("∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i"));
 const gm=I.global.content.match(/^theorem actual196_outer_one_tail\b/m),gend=I.global.content.indexOf(":=",gm.index),globalType=I.global.content.slice(gm.index+"theorem actual196_outer_one_tail".length,gend).trim();
 check("exact Global positive-second consequence",globalType.includes("(hc : Canonical (orbit 196 t) d W)")&&globalType.includes("(hzero : columnSum d W 0 = 1)")&&globalType.includes("columnSum d W 1 ≤ columnSum d W 2 + 2")&&!globalType.includes("0 < t"));
 check("Global uses SAME predecessor",span("actual_two_fourteen_small_impossible").includes("Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) a W hac ha0")&&span("actual_two_fourteen_small_impossible").includes("(hglobal.2.2.2 hpositive).1"));
 check("positive second established",span("actual_two_fourteen_small_impossible").includes("have hpositive : 0 < columnSum a W 1 := by omega"));
 check("two distinct reflection width checks",span("ten_seventeen_nine_width").includes("W = 4")&&span("ten_seventeen_nine_width").includes("W = 5")&&span("ten_seventeen_nine_width").includes("columnSum_symmetric")&&span("ten_seventeen_nine_width").includes("[columnSum,reflected,hfive,Nat.reduceSub]"));
 check("first growing alternative fully rejected",span("admissible_ten_seventeen_nine_predecessor").includes("growing_head_ten")&&span("admissible_ten_seventeen_nine_predecessor").includes("Nat.mod_lt (p 1)")&&span("admissible_ten_seventeen_nine_predecessor").includes("carry_bounded"));
 check("second nongrowth rejected through actual third row",span(names[1]).includes("nongrowing_five_eight_affine_profile")&&span(names[1]).includes("actual_two_fourteen_small_impossible\n        (k-2) L b c r (by omega) hrc"));
 check("no free growing clock premise",span(names[1]).includes("have hrg : carry (columnSum r L) L = 1 := by")&&!pub[endpoints[1]].slice(0,pub[endpoints[1]].indexOf(":")-1).includes("hg"));
 check("subtraction time transport exact",span(names[1]).includes("have htime : (k-1)-1 = k-2 := by omega")&&span(names[1]).includes("rw [htime] at hrc"));
 check("selected b zero supplied from actual growth",span(names[1]).includes("growing_five_eight_affine_profile (columnSum r L) L b")&&span(names[1]).includes("subst b"));
 check("actual width growth retained",span(names[1]).includes("have hLW : L+1 = W")&&span(names[1]).includes("have hLW1 : L = W-1"));
 check("new second scalar correct formula",span("growing_five_eight_second").includes("x = 3+9*a ∧ (x+1)/10 = a"));
 check("new third scalar correct formula",span("growing_five_eight_affine_third").includes("b = 0 ∧ x = 6+9*c ∧ (x+a)/10 = c"));
 check("all four second/third bit cases retained",span("growing_five_eight_affine_third").includes("rcases hab with rfl | rfl <;> rcases hcb with rfl | rfl"));
 check("typed scalar endpoints supplied by SAME cuts",span("growing_five_eight_affine_profile").includes("(high_transition p L 1 ha (by omega)) he1.symm")&&span("growing_five_eight_affine_profile").includes("(high_transition p L 2 ha (by omega)) he2.symm"));
 const preliminary=JSON.parse(I["PRELIMINARY_CORRECTION.json"].content);
 check("preliminary correction preserved",preliminary.status==="REJECTED_BEFORE_SOURCE"&&preliminary.discarded_prefix==="[14,3+8*a,6+a+9*c]"&&preliminary.correct_prefix==="[14,3+9*a,6+9*c]");
 check("rejected formula absent from Lean",!src.includes("3+8*a")&&!src.includes("6+a+9*c"));
 check("author scalar result only attributed",checkpoint.new_scalar_diagnostic.assignments===532&&checkpoint.new_scalar_diagnostic.antecedents===14&&checkpoint.new_scalar_diagnostic.failures===0);
 check("actual source native pending",api.native_acceptance===false&&checkpoint.native_acceptance===false);
 check("source no stronger occurrence claim",!src.includes("firstPalindrome")&&!src.includes("∃ k"));
 check("two public maps complete",eq(Object.keys(pub),endpoints)&&eq(api.endpoints,endpoints));
 return {checks,module,endpoints,imports,options:opts,full_public_types:pub,full_expanded_types:expanded,raw_public_types:rawPub,raw_expanded_types:rawExpanded,argument_order:argOrder,explicit_argument_counts:argCounts,audit_applications:applications,source_axiom_commands:commands.map(m=>m[1]),audit_axiom_commands:auditCommands,copied_helpers:copied,foundation_interfaces:interfaces,global_full_public_type:globalType,source_declarations:declared.map(m=>({name:m[3],private:!!m[1],kind:m[2],pin:hashText(span(m[3]))}))};
}
