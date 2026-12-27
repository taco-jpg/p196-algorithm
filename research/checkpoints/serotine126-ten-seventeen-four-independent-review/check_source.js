function checkTenSeventeenFourIndependent(C,U,H){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b);
 const F=C.files,I=JSON.parse(F["SOURCE_INPUTS.json"]),K=JSON.parse(F["SOURCE_CONTRACT.json"]),reuse=JSON.parse(F["REUSE.json"]);
 const source=F["sources/TenSeventeenFourIncomingProfile.lean.txt"],audit=F["sources/ImportedAudit.lean.txt"];
 const module="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile",name="actual196_ten_seventeen_four_incoming_profile",fqn=module+"."+name,commit="45679a7764e4958d70657375b9a877d7c5215218";
 const imports=["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"],args=["k","W","d","hcanon","h0","h1","h2"];
 const ds=U.declarations(source),pub=ds.filter(x=>!x.private),examples=U.audit(audit),d=Object.fromEntries(ds.map(x=>[x.name,x])),raw=pub[0].raw_type;
 const actualPin={source:{bytes:20465,sha256:"d327fb37ded0f80f31eb936d839f538d701a4320af387d3ea39d8b0f8e8f4252",git_blob:"37dbb3b96b14148cde0e12950880b70e4a8210e7"},audit:{bytes:2152,sha256:"cc75de40d965e7132f081ce668f482cf2336423240f08de43245ec7915e28912",git_blob:"ebb2f4b98d01979211981cf4f5f59e6378bc20f7"}};
 add("actual source/document core metadata",C.source_commit===commit&&C.author_metadata.sha===commit&&C.author_metadata.tree.sha==="25bc0b7792ccf325d4ab152f4b6e64e0e9f025e6");
 add("actual sole reviewed donor final parent",eq(C.author_metadata.parents.map(x=>x.sha),["aa92eb1b1793a771a96a84fe8ffb57ae162d6b3d"])&&C.parent_metadata.sha===C.author_metadata.parents[0].sha);
 add("exact nine added source/document paths",C.actual_delta.length===9&&C.actual_delta.every(x=>x.status==="added"&&x.path.startsWith(C.prefix+"/"))&&eq(C.actual_delta.map(x=>x.path.slice(C.prefix.length+1)).sort(),Object.keys(F).sort()));
 add("all nine actual whole reads bound",Object.keys(F).length===9&&C.actual_bindings.length===9);
 for(const x of C.actual_bindings){const h=H(F[x.name]),b=x.binding;add("complete source/document "+x.name,b.commit===commit&&b.path===C.prefix+"/"+x.name&&b.entry.sha===h.git_blob&&b.entry.size===h.bytes&&b.entry.mode==="100644"&&b.parents[0].tree===C.author_metadata.tree.sha);}
 add("source exact20465-byte identity",eq(H(source),actualPin.source));
 add("audit exact2152-byte identity",eq(H(audit),actualPin.audit));
 add("author fullinput source/audit exact",I.source===source&&I.audit===audit);
 add("contract source/audit identities exact",eq({bytes:K.source.bytes,sha256:K.source.sha256,git_blob:K.source.git_blob},actualPin.source)&&eq({bytes:K.audit.bytes,sha256:K.audit.sha256,git_blob:K.audit.git_blob},actualPin.audit));
 add("exact three accepted direct imports",eq(source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),imports)&&eq(K.imports,imports)&&eq(I.imports,imports));
 add("audit imports exactly selected module",eq(audit.split("\n").filter(x=>x.startsWith("import ")),["import "+module]));
 add("namespace and closing namespace exact",source.includes("namespace "+module+"\n")&&source.trimEnd().endsWith("end "+module));
 for(const [role,text]of [["source",source],["audit",audit]]){
  add(role+" exact required namespace opens",text.includes("\nopen DecimalDigits FoldedDecimal Lychrel196\n"));
  add(role+" strict autoImplicit false",text.includes("set_option autoImplicit false"));
  add(role+" strict asynchronous elaboration off",text.includes("set_option Elab.async false"));
  add(role+" exact single public axiom command",eq(text.split("\n").filter(x=>x.startsWith("#print axioms ")),["#print axioms "+fqn]));
  add(role+" no proof-escape declarations or placeholders",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(text));
 }
 add("23 complete declarations",ds.length===23&&ds.every(x=>x.body.trim().length>3));
 add("22 private declarations and one public endpoint",ds.filter(x=>x.private).length===22&&pub.length===1&&pub[0].name===name);
 add("exact seven public callers",eq(U.argumentsOf(raw),args)&&eq(K.interface.arguments,args));
 add("one literal imported example",examples.length===1&&examples[0].raw_type===raw);
 add("full1695 and trimmed1689 byte type",H(raw).bytes===1695&&H(raw.trim()).bytes===1689);
 add("public and audit type pins match author contract",eq(H(raw),K.interface.raw_type_pin)&&eq(H(raw.trim()),K.interface.trimmed_type_pin)&&raw===K.interface.raw_type&&raw===I.raw_type);
 add("all declaration and audit headers balanced",ds.every(x=>U.balanced(x.raw_type))&&U.balanced(examples[0].raw_type));
 add("direct term audit preserves all seven callers",examples[0].body.trim()==="by\n  exact "+fqn+" "+args.join(" "));
 add("no caller clock or width premise added",!args.includes("hk")&&!args.includes("hW")&&K.interface.supplied_clock===false&&K.interface.supplied_width===false);
 add("source-only uncompiled author status explicit",K.status==="COMPLETE_UNCOMPILED_SOURCE"&&K.verification.native_invocations===0&&K.verification.native_accepted===false&&K.original196_status==="UNDECIDED");

 const donor=C.external.point_donor_source,donorReport=JSON.parse(C.external.point_donor_review.content),donorDs=Object.fromEntries(U.declarations(donor.content).map(x=>[x.name,x]));
 const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","ng_0_0_10","growing_head_ten","high_transition","ng_s_second","growing_s_second","growing_head_small","ng_zero_zero","ng_zero_one_up_to_eight","previous_wide"];
 add("exact14 donor names",eq(I.literal_donors,donorNames)&&eq(reuse.declarations.map(x=>x.name),donorNames));
 for(const n of donorNames){const r=reuse.declarations.find(x=>x.name===n);add("literal private donor "+n,d[n]?.private===true&&donorDs[n]?.private===true&&d[n].whole===donorDs[n].whole&&r.whole===d[n].whole&&eq(r.pin,H(d[n].whole)));}
 add("actual complete donor source matches full author input",donor.content===I.dependencies.point_donor.content&&donor.binding.commit==="33a40c0a00da279772fc32e5c001ca40ba50eee4"&&donor.binding.entry.sha===H(donor.content).git_blob&&donor.binding.entry.size===H(donor.content).bytes);
 add("prior donor genuinely reviewed native pending",donorReport.schema==="p196-independent-source-api-review-v1"&&donorReport.status==="SOURCE_API_PASS_NATIVE_PENDING"&&donorReport.reviewed_commit===donor.binding.commit&&donorReport.source.git_blob_sha1===H(donor.content).git_blob&&donorReport.native_acceptance===false&&donorReport.checks_failed===0&&eq(donorReport.blockers,[]));
 add("pending donor public endpoint not imported",!imports.some(x=>x.endsWith("TenSeventeenThirteenObstruction"))&&!source.includes("actual196_ten_seventeen_thirteen_impossible"));
 add("author pending template provenance exact",K.source_donor.status==="REVIEWED_NATIVE_PENDING_PRIVATE_TEMPLATE_ONLY"&&K.source_donor.literal_private_declarations===14&&K.source_donor.public_endpoint_imported===false&&K.source_donor.independent_report==="8e4a0d9fb101ddca8e5341487982bdba9600f04c");
 for(const [key,v]of Object.entries(C.external)){const h=H(v.content);add("complete prior source-review custody "+key,v.binding.entry.sha===h.git_blob&&v.binding.entry.size===h.bytes&&v.binding.path===v.path&&v.binding.commit===v.commit);}
 for(const [role,v]of Object.entries(C.dependency_sources)){const body=I.dependencies[role].content,h=H(body);add("complete accepted source binding "+role,eq(h,v.pin)&&eq(h,I.dependencies[role].pin)&&v.binding.entry.sha===h.git_blob&&v.binding.entry.size===h.bytes);add("contract complete accepted source pin "+role,eq(K.direct_dependency_sources[role],h));}
 const newPrivate=["ten_seventeen_four_predecessor","two_fourteen_five_predecessor","actual_two_fourteen_five_impossible","ng_one_zero_twelve","five_eight_twelve_nongrowing","growing_five_eight_second","growing_five_eight_twelve_third","growing_five_eight_twelve_profile"];
 add("exact eight genuinely new private declarations",eq(ds.filter(x=>x.private&&!donorNames.includes(x.name)).map(x=>x.name),newPrivate));
 for(const n of newPrivate)add("new private proof is complete "+n,d[n].private===true&&d[n].body.trim().startsWith("by")&&d[n].body.trim()!=="by");
 const providers=C.prior_interfaces;
 for(const [role,record]of Object.entries(providers)){
  const body=I.dependencies[role==="previous_columns_source"?"previous_columns":role==="global_source"?"global":role].content;
  for(const p of record.declarations){const actual=U.header(body,p.name);add("accepted public interface "+p.name,actual===p.raw_type&&eq(H(actual),p.pin)&&eq(U.argumentsOf(actual),p.arguments));}
 }
 const center=U.header(I.dependencies.foundation.content,"odd_center_input");
 add("accepted odd-center literal interface",center===" (d : Nat → Nat) (k : Nat) :\n    columnSum d (2 * k + 1) k = 2 * d k "&&eq(U.argumentsOf(center),["d","k"]));
 const priorGlobal=providers.global_source.declarations[0];
 add("Global has only actual row and outer-one callers",eq(priorGlobal.arguments,["t","d","W","hc","hzero"])&&!priorGlobal.arguments.includes("ht")&&priorGlobal.raw_type.includes("columnSum d W 1 ≤ columnSum d W 2 + 2"));

 const first=d.ten_seventeen_four_predecessor.body,small=d.two_fourteen_five_predecessor.body,obstruction=d.actual_two_fourteen_five_impossible.body,ng=d.five_eight_twelve_nongrowing.body,g2=d.growing_five_eight_second.body,g3=d.growing_five_eight_twelve_third.body,profile=d.growing_five_eight_twelve_profile.body,main=d[name].body;
 const has=(text,fragments)=>fragments.every(x=>text.includes(x));
 add("first profile retains NG/G exhaustive split",has(first,["by_cases hng : carry p L = 0","have hg : carry p L = 1","carry_bounded p L ha.2.2.1 L"]));
 add("first NG head10 uses exact existing cell",first.includes("(ng_cell p L 0 0 0 10")&&first.includes("ng_0_0_10"));
 add("first NG second17 specializes accepted affine cell at1",has(first,["ng_s_second _ _ _ 1 (by decide)","(ng_cell p L 1 0 0 (8+9*1)","have hp18 : p 1 = 8"]));
 add("first NG third4 uses SAME high1 and low0",first.includes("ng_cell p L 2 0 1 4 ha (by omega) hng hl2 hh2 h2"));
 add("first NG exact complete cut conclusions",has(d.ten_seventeen_four_predecessor.raw_type,["carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 8 ∧ p 2 = 12","carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1","carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0"]));
 add("first G outer10 and delayed second quotient remain correlated",has(first,["growing_head_ten","rw [hh1] at hback","rw [h1,hp0,hl1,hh1] at he","growing_s_second (p 1) 1 (carry p (L-2))"]));
 add("private2145 both modes are retained",has(small,["by_cases hng : carry p L = 0","have hg : carry p L = 1","growing_head_small"]));
 add("private2145 NG applies accepted zero-zero cells2/14/5",has(small,["ng_zero_zero _ 2 _ _","ng_zero_zero _ 14 _ _","ng_zero_zero _ 5 _ _","exact ⟨hng,hp01,hp17,hp22⟩"]));
 add("private2145 G bound retains actual head11 and second14",has(small,["have hp011 : p 0 = 11","rw [h1,hp011,hl1] at he1","(11+carry p (L-1))%10 ≤ 2","(p 1+1)%10 < 10"]));
 add("private2145 all-times caller type has no clock or width premise",eq(U.argumentsOf(d.actual_two_fourteen_five_impossible.raw_type),args)&&d.actual_two_fourteen_five_impossible.raw_type.includes("(h0 : columnSum d W 0 = 2)")&&d.actual_two_fourteen_five_impossible.raw_type.includes("(h1 : columnSum d W 1 = 14)")&&d.actual_two_fourteen_five_impossible.raw_type.includes("(h2 : columnSum d W 2 = 5)"));
 for(const [label,body]of [["main",main],["private2145",obstruction]]){
  add(label+" accepted numeric bound and canonical width identity",has(body,["DecimalWidthGrowth.numeric196_width_bounds k","have hWV : W = V","decimalLength_of_canonical (orbit 196 k) d W hcanon","have hW3 : 3 ≤ W"]));
  add(label+" width3 and width4 exact reflected-index contradictions",has(body,["by_cases hthree : W = 3","columnSum_symmetric d W 0","have hi : W-1-0 = 2","rw [hi,h0,h2] at hs","by_cases hfour : W = 4","columnSum_symmetric d W 1","have hi : W-1-1 = 2","rw [hi,h1,h2] at hs"]));
 }
 add("private2145 derives positive clock internally",has(obstruction,["have hk : 0 < k := by omega","previous_wide k W d hk hcanon hW5"]));
 add("private2145 Global on SAME k-1 outer-one row",has(obstruction,["have hLW : L = W","subst L","actual196_outer_one_tail","(k-1) r W hr hr0","(htail.2.2.2 hpositive).1","rw [hr1,hr2] at hbound"]));
 add("private NgCell1/0/12 exact bounded definition",has(d.ng_one_zero_twelve.raw_type,["NgCell x 1 0 12 a b","x = 5 ∧ a = 0 ∧ b = 1"])&&d.ng_one_zero_twelve.body.includes("rcases hn"));
 add("5812 NG uses correct SAME reflected carries",has(ng,["ng_zero_zero _ 5 _ _","ng_zero_one_up_to_eight _ 8 _ _","(ng_cell p L 1 0 1 8","ng_one_zero_twelve","(ng_cell p L 2 1 0 12","exact ⟨hp02,hp114,hp2⟩"]));
 add("growing second exact quotient and remainder premise",has(d.growing_five_eight_second.raw_type,["(hx : x ≤ 18)","(ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)","a = (x+1)/10","b = (x+c)/10","8 = (x+1)%10+(14+b)%10","x = 3+9*a ∧ b = a"]));
 add("growing second splits actual reflected bit",has(g2,["have hbCases : b = 0 ∨ b = 1","rcases hbCases with rfl | rfl","simp only","exact ⟨by omega,by omega⟩"]));
 add("growing third exact correlated quotient/remainder premises",has(d.growing_five_eight_twelve_third.raw_type,["(hx : x ≤ 18)","(hz : z ≤ 1) (ht : t ≤ 1) (hh : h ≤ 1) (hw : w ≤ 1)","t = (x+z)/10","h = (x+w)/10","12 = (x+z)%10+(3+9*z+h)%10"]));
 add("growing third complete correlated conclusion",d.growing_five_eight_twelve_third.raw_type.includes("x = 9+9*t ∧ h = t ∧ z ≤ t ∧ (t = 0 → w = 0)"));
 add("growing third both selected binary splits and implication retained",has(g3,["have hzCases : z = 0 ∨ z = 1","have hhCases : h = 0 ∨ h = 1","rcases hzCases with rfl | rfl","rcases hhCases with rfl | rfl","all_goals","intro hzero"]));
 add("growing profile chooses actual low2/low3 and reflected3 witnesses",profile.includes("exact ⟨carry p 2,carry p 3,carry p (L-3),hz,ht,hh,hzt"));
 add("growing profile SAME second and third equations",has(profile,["rw [h1,hp014,hl1] at he1","rw [h2,hp1] at he2","(p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))","(p 2) (carry p 2) (carry p 3) (carry p (L-2)) (carry p (L-3))"]));
 add("main derives k>=3 before both actual predecessor choices",has(main,["have hk3 : 3 ≤ k := by omega","previous_wide k W d (by omega) hcanon hW5","previous_wide (k-1) W p (by omega) hp hW5"]));
 add("first exact SAME row width substitution",has(main,["ten_seventeen_four_predecessor (columnSum p L) L hap","have hLW : L = W","simpa only [nextWidth,if_pos hngp] using hwidthP","subst L"]));
 add("second NG exclusion applies private theorem on selected q",has(main,["intro hngq","five_eight_twelve_nongrowing (columnSum q M) M haq","actual_two_fourteen_five_impossible ((k-1)-1) M q hq hq0 hq1 hq2"]));
 add("second G mode derives from actual bounded final carry",has(main,["have hgq : carry (columnSum q M) M = 1","carry_bounded (columnSum q M) M haq.2.2.1 M","have hMWg : M+1 = W","have hMW : M = W-1","subst M"]));
 add("q width4 is excluded by its own reflected columns",has(main,["have hqWide : 5 ≤ W-1","have heq : W-1 = 4","columnSum_symmetric q (W-1) 1","have hi : (W-1)-1-1 = 2","rw [hi,hq1,hq2] at hs"]));
 add("q width5 keeps parity and same-index correlation",has(main,["have hfive : W-1 = 5 → t = 1 ∧ h = z","columnSum q (W-1) 2 = 2*q 2","using odd_center_input q 2","have hi : (W-1)-3 = 2","rw [hi,hql2] at hsame","exact ⟨by omega,hsame.symm⟩"]));
 add("q width6 keeps reflected3/low3 overlap",has(main,["have hsix : W-1 = 6 → h = t","have hi : (W-1)-3 = 3","rw [hi,hql3] at hsame","exact hsame.symm"]));
 add("exact second clock normalization on SAME q",has(main,["have htime : (k-1)-1 = k-2","have hqcanon : Canonical (orbit 196 (k-2)) q (W-1)","simpa only [htime] using hq"]));
 const publicFields=[
 "6 ≤ W","∃ p q : Nat → Nat, ∃ z t h : Nat","z ≤ 1 ∧ t ≤ 1 ∧ h ≤ 1 ∧ z ≤ t",
 "Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 (k-2)) q (W-1)",
 "Admissible W (columnSum p W)","Admissible (W-1) (columnSum q (W-1)) ∧ 5 ≤ W-1",
 "carry (columnSum p W) W = 0","carry (columnSum q (W-1)) (W-1) = 1",
 "nextWidth (columnSum p W) W = W","nextColumns (columnSum p W) W i = columnSum d W i",
 "nextWidth (columnSum q (W-1)) (W-1) = W","nextColumns (columnSum q (W-1)) (W-1) i = columnSum p W i",
 "= [5,8,12]","= [0,0,0,1]","= [0,0,1,0]","[14,3+9*z,9+9*t]","= [0,1,z,t]","= [1,z,t,h]",
 "(t = 0 → h = 0)","(W-1 = 5 → t = 1 ∧ h = z)","(W-1 = 6 → h = t)"
 ];
 for(const p of publicFields)add("public SAME-history field "+p,raw.includes(p));
 add("both complete all-column quantifiers preserved",raw.split("(∀ i : Nat, i < W →").length-1===2);
 add("main final constructor keeps both rows and full joins",main.includes("⟨hW6,p,q,z,t,h,hz,ht,hh,hzt,hp,hqcanon,hap,haq,hqWide,")&&main.includes("hngp,hgq,hwidthP,hcolsP,hwidthQ,hcolsQ,")&&main.includes("hzero,hfive,hsix⟩"));

 const foundationAcceptance=JSON.parse(C.foundation_acceptance.content),globalAcceptance=JSON.parse(C.global_acceptance.content),manifest=JSON.parse(C.dependency_manifest.content);
 const coverage=foundationAcceptance.coverage,byModule=new Map(manifest.accepted_modules.map(x=>[x.module,x]));
 add("whole prior accepted-context evidence hash/path",C.foundation_acceptance.binding.entry.sha===H(C.foundation_acceptance.content).git_blob&&C.foundation_acceptance.binding.entry.size===H(C.foundation_acceptance.content).bytes);
 for(const [role,m]of [["foundation",imports[0]],["previous_columns",imports[1]]]){
  const record=coverage.find(x=>x.module===m),entry=byModule.get(m),body=I.dependencies[role].content,h=H(body);
  add("accepted public-provider source record "+role,!!record&&!!entry&&record.accepted_kernel_key===entry.acceptance.accepted_key&&record.files.some(x=>x.path.endsWith(".lean")&&x.bytes===h.bytes&&x.sha256===h.sha256)&&entry.source.git_blob===h.git_blob);
 }
 add("accepted Global complete saved receipt",eq(H(C.global_acceptance.content),C.global_acceptance.pin)&&C.global_acceptance.binding.entry.sha===C.global_acceptance.pin.git_blob&&globalAcceptance.module===imports[2]&&globalAcceptance.status==="STANDALONE_ACCEPTED_MODULE"&&globalAcceptance.source_bytes===3700&&globalAcceptance.source_sha256===H(I.dependencies.global.content).sha256);
 add("Global original three PASS stages remain historical",globalAcceptance.stage_receipts.length===3&&globalAcceptance.stage_receipts.every(x=>x.status==="PASS")&&globalAcceptance.old_module_builds===0&&globalAcceptance.old_module_replays===0);
 add("accepted closure manifest actual complete body/path",C.dependency_manifest.binding.commit==="20f23fa2f043506f7563d6814bf015e07cac728d"&&C.dependency_manifest.binding.entry.sha===H(C.dependency_manifest.content).git_blob&&C.dependency_manifest.binding.entry.size===H(C.dependency_manifest.content).bytes);
 const closure=manifest.target_accepted_closures.TenSeventeenThirteenObstruction;
 add("same three direct accepted roots as101713",eq(closure.roots,imports)&&closure.count===85&&closure.order.length===85&&new Set(closure.order).size===85);
 add("accepted import closure topological and external Std only",eq(closure.external,["Std"])&&closure.edges.every(([m,dep])=>dep==="Std"||closure.order.indexOf(dep)<closure.order.indexOf(m)));
 add("additional carrier85 distinguished from required85 closure",manifest.counts.selected_carrier_modules===85&&manifest.target_accepted_closures.TenEightFourObstruction.count===87&&manifest.counts.carrier_union_entire_existing_six===90&&manifest.status==="COMPLETE_TEXT_METADATA_CHECKPOINT_NO_RESTORATION_OR_NATIVE_APPROVAL");
 add("current source imports no selected pending profile",imports.every(x=>!x.includes("TenSeventeenThirteenObstruction"))&&K.deduplication.current_sixteen_membership===false);
 add("author42 consistency checks remain separate",C.author_reproduction.checks_passed===42&&C.author_reproduction.checks_failed===0&&eq(C.author_reproduction,JSON.parse(F["SOURCE_CHECKS.json"])));
 add("exact immutable source publication assist, no authorship transfer",C.source_publication_assist.request.parent_sha===C.author_metadata.parents[0].sha&&C.source_publication_assist.request.tree_sha===C.author_metadata.tree.sha&&C.source_publication_assist.response.structuredContent.sha===commit&&C.source_publication_assist.authorship_transfer===false);
 const interfaces={
  module,endpoints:[fqn],argument_order:{[fqn]:args},explicit_argument_counts:{[fqn]:7},
  raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:examples[0].raw_type},
  full_public_types:{[fqn]:raw.trim()},full_expanded_types:{[fqn]:examples[0].raw_type.trim()},
  raw_type_bytes:H(raw).bytes,trimmed_type_bytes:H(raw.trim()).bytes,
  source_pin:H(source),audit_pin:H(audit),imports,
  declaration_inventory:ds.map(x=>({name:x.name,kind:x.kind,private:x.private,header_pin:H(x.raw_type),whole_pin:H(x.whole)})),
  literal_donors:donorNames,new_private:newPrivate,
  odd_center_public_header:center,accepted_direct_closure_count:85
 };
 return{schema:"p196-r126-ten-seventeen-four-independent-source-checks-v1",status:"SOURCE_API_STATIC_CHECKS_COMPLETE_NATIVE_PENDING",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,interfaces,native_execution:false,proof_execution:false,scalar_census:false,original_acquisition:false};
}
