function reviewThirteenSixteenNineThreePredecessor(I,U,G,P){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const H=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=t=>t.replace(/\s/g,"");
 const source=I.candidate.source.text,audit=I.candidate.audit.text,D=P.declarations(source),A=P.auditExamples(audit),raw=D[0].raw_type,body=D[0].body,api=I.author.api.endpoints[0];
 test("complete source6609 pin",samePin(H(source),I.candidate.source.pin)&&H(source).bytes===6609&&H(source).git_blob==="4c6992171bce12c14cea268e40aa380e18d10682");
 test("complete audit2635 pin",samePin(H(audit),I.candidate.audit.pin)&&H(audit).bytes===2635&&H(audit).git_blob==="02baf1625b9ea3f33ee40de8613f166b2765453c");
 test("actual combined draft origin",I.candidate.origin==="1c025ff01f7734ff7ea5130867304be8f4d13e36");
 test("one public declaration and no private copies",D.length===1&&D[0].private===false&&D[0].name==="actual196_thirteen_sixteen_nine_three_predecessor_profile");
 test("exact four direct providers and Foundation",eq(I.candidate.imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ThirteenSixteenNineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeNineTwoSixEighteenFourIncomingProfile","P196.Actual196NongrowthAdjacency.SixEighteenNineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeNineFourIncomingProfile"]));
 test("separate width-only theorem not imported",!I.candidate.imports.some(x=>x.endsWith("ThirteenSixteenNineWidthSeven")));
 test("source namespace matched",source.includes("namespace P196.Actual196NongrowthAdjacency.ThirteenSixteenNineThreePredecessorProfile")&&source.trimEnd().endsWith("end P196.Actual196NongrowthAdjacency.ThirteenSixteenNineThreePredecessorProfile"));
 test("source and audit namespaces opened",[source,audit].every(x=>x.includes("open DecimalDigits FoldedDecimal Lychrel196")));
 test("strict source and audit options",[source,audit].every(x=>x.includes("set_option autoImplicit false")&&x.includes("set_option Elab.async false")));
 test("standalone audit exact module import",audit.startsWith("import P196.Actual196NongrowthAdjacency.ThirteenSixteenNineThreePredecessorProfile\n"));
 test("one full literal imported type",A.length===1&&A[0].raw_type===raw&&raw===I.candidate.raw_type);
 test("raw2121 trim2115 exact",H(raw).bytes===2121&&H(raw.trim()).bytes===2115);
 test("all nine callers exact",eq(P.explicitArguments(raw),["k","W","d","hk","hcanon","hW","h0","h1","h2"])&&eq(I.candidate.caller_order,P.explicitArguments(raw)));
 test("audit exact nine-argument application",A[0].body.trim()==="P196.Actual196NongrowthAdjacency.ThirteenSixteenNineThreePredecessorProfile.actual196_thirteen_sixteen_nine_three_predecessor_profile\n    k W d hk hcanon hW h0 h1 h2");
 test("one source and audit axiom-print target",(source.match(/^#print axioms /gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
 test("no proof escape or unsupported tactic",!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(body)&&!/^axiom\s/m.test(source));
 {let stack=[],ok=true;const pairs={")":"(","]":"[","}":"{"};for(const c of raw){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==pairs[c])ok=false;}test("full type delimiters balanced",ok&&stack.length===0);}
 test("positive current clock and width-four caller",raw.includes("(hk : 0 < k)")&&raw.includes("(hW : 4 ≤ W)"));
 test("exact current three sums",raw.includes("(h0 : columnSum d W 0 = 13)")&&raw.includes("(h1 : columnSum d W 1 = 16)")&&raw.includes("(h2 : columnSum d W 2 = 9)"));
 test("no extra fourth/clock/First228 premise",!raw.includes("(h3 :")&&!raw.includes("First228")&&!raw.includes("Entry"));
 test("author raw public and audit maps match actual",api.raw_public_type===raw&&api.raw_audit_type===raw&&eq(api.arguments,I.candidate.caller_order));
 test("author source declaration exact",source.includes(api.source_declaration));
 test("historical author API origins remain unbound",I.author.api.source_origin===null&&I.author.api.audit_origin===null&&I.author.api.publication_self_identity_unbound===true);
 test("historical author checkpoint remains incomplete",I.author.checkpoint.status==="INCOMPLETE_AUTHOR_CHECKPOINT_NATIVE_AND_GENUINE_PENDING"&&I.author.author_final===null);
 test("historical26 checks attributed only",I.author.checks.checks_passed===26&&I.author.checks.checks_failed===0&&I.author.checks.status==="INCOMPLETE_SOURCE_CHECKPOINT"&&I.author.author_check_reproduction_performed===false);
 for(const [name,t]of Object.entries(I.author.documents))test("complete draft document "+name,samePin(H(t),I.author.document_pins[name]));
 test("exact seven documents plus source/audit",Object.keys(I.author.documents).length===7);
 for(const[k,E]of Object.entries(I.evidence)){
   test("complete external text pin "+k,samePin(H(E.text),E.pin));
   if(I.author.provider_inputs[k]){
    const old=I.author.provider_inputs[k];
    test("embedded provider exact "+k,E.text===old.content&&E.origin.commit===old.commit&&E.origin.path===old.path&&E.pin.bytes===old.bytes&&E.pin.git_blob===old.git_blob&&E.pin.sha256===old.sha256);
   }
 }
 const keys=["thirteen","residual","six_eighteen","three_nine_four"];
 const names=["actual196_thirteen_sixteen_nine_incoming_profile","actual196_six_eighteen_four_two_predecessor_profile","actual196_six_eighteen_nine_incoming_profile","actual196_three_nine_four_incoming_profile"];
 const PT={};
 keys.forEach((k,i)=>{
  const decl=P.declarations(I.evidence[k+"_source"].text).find(x=>x.name===names[i]),examples=P.auditExamples(I.evidence[k+"_audit"].text);
  PT[k+"_source"]=decl.raw_type;
  const peer=JSON.parse(I.evidence[k+"_peer"].text);
  test("provider exact raw audit "+k,examples.some(x=>x.raw_type===decl.raw_type));
  test("provider exact nine callers "+k,eq(P.explicitArguments(decl.raw_type),["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
  test("provider genuine source pin "+k,peer.source.commit===I.evidence[k+"_source"].origin.commit&&peer.source.bytes===I.evidence[k+"_source"].pin.bytes&&peer.source.sha256===I.evidence[k+"_source"].pin.sha256&&(peer.source.git_blob||peer.source.git_blob_sha1)===I.evidence[k+"_source"].pin.git_blob);
  test("provider genuine audit pin "+k,peer.audit.commit===I.evidence[k+"_audit"].origin.commit&&peer.audit.bytes===I.evidence[k+"_audit"].pin.bytes&&peer.audit.sha256===I.evidence[k+"_audit"].pin.sha256&&(peer.audit.git_blob||peer.audit.git_blob_sha1)===I.evidence[k+"_audit"].pin.git_blob);
  test("provider genuine remains native pending "+k,peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.native_acceptance===false&&peer.checks_failed===0);
 });
 test("later394 genuine exact report",I.evidence.three_nine_four_peer.origin.commit==="f39b2b263f22aafc76ff2cc596e4325706a1702e"&&I.evidence.three_nine_four_peer.pin.git_blob==="28f1db9a18d43d35e64c943c822cf7098ed2b89c"&&I.evidence.three_nine_four_peer.pin.sha256==="c7db2be63bb25d842e8102dc217770b64ea389cd2ccfd816ff09c162ec04207a");
 test("later394 actual receipt-final metadata",I.metadata.three_nine_four_final.sha==="febf3cdc86e1cdf754eb44af58f2bdb551559f0b"&&eq(I.metadata.three_nine_four_final.parents.map(x=>x.sha),["f39b2b263f22aafc76ff2cc596e4325706a1702e"]));
 test("historical394 pending pointer not silently overwritten",I.author.providers.three_nine_four_genuine_review===null&&I.documentary_completion_items.some(x=>x.id==="current-394-genuine"));
 test("Foundation public width bound exact",I.evidence.foundation.text.includes(I.foundation_interfaces.numeric196_width_bounds.trim())&&I.foundation_interfaces.numeric196_width_bounds.includes("2*W ≤ K+7"));
 test("Foundation decimal length uniqueness exact",I.evidence.foundation.text.includes(I.foundation_interfaces.decimalLength_of_canonical.trim())&&I.foundation_interfaces.decimalLength_of_canonical.includes("decimalLength n = L"));
 test("first provider same current callers",body.includes("ThirteenSixteenNineIncomingProfile.actual196_thirteen_sixteen_nine_incoming_profile\n      k W d hk hcanon hW h0 h1 h2"));
 test("first width rewritten through all retained fields",body.includes("rw [hLW] at hr har hngR hstepR hcolsR hprefixR hlowR hhighR hcornerR"));
 test("clock uses current canonical row and numeric bound",body.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&body.includes("(orbit 196 k) d W hcanon).symm.trans")&&body.includes("(orbit 196 k) e Q he)")&&body.includes("have hclock : 5 ≤ k := by"));
 test("all three earlier positive clocks explicit",["have hk1 : 0 < k-1 := by omega","have hk2 : 0 < k-2 := by omega","have hk3 : 0 < k-3 := by omega"].every(x=>body.includes(x)));
 test("all exact nested-time normalizations",["have htime2 : (k-1)-1 = k-2 := by omega","have htime3a : (k-1)-2 = k-3 := by omega","have htime3b : (k-2)-1 = k-3 := by omega"].every(x=>body.includes(x)));
 test("same shared bit exhaustive split",body.includes("by_cases hz0 : z = 0")&&body.includes("have hz1 : z = 1 := by omega"));
 test("zero branch exact r caller",body.includes("ThreeNineTwoSixEighteenFourIncomingProfile.actual196_six_eighteen_four_two_predecessor_profile\n        (k-1) W r hk1 hr (by omega) hr0 hr1 hr4"));
 test("zero branch same s/t canonical rewrites",body.includes("rw [htime2] at hs\n    rw [htime3a] at ht"));
 test("one branch exact r caller",body.includes("SixEighteenNineIncomingProfile.actual196_six_eighteen_nine_incoming_profile\n        (k-1) W r hk1 hr (by omega) hr0 hr1 hr9"));
 test("one branch M=W applied to every retained field",body.includes("rw [hMW] at hs has hngS hstepS hcolsS hprefixS hlowS hhighS"));
 test("one branch exact s caller",body.includes("ThreeNineFourIncomingProfile.actual196_three_nine_four_incoming_profile\n        (k-2) W s hk2 hs (by omega) hs0 hs1 hs2"));
 test("one branch final canonical rewrite",body.includes("rw [htime3b] at ht"));
 test("original394 width5 retained by supplier",PT.three_nine_four_source.includes("5 ≤ W ∧ W ≠ 6")&&!PT.three_nine_four_source.includes("7 ≤ W"));
 test("both branch complete witness assemblies",(body.match(/refine ⟨hW7,hk1,hk2,hk3,z,r,s,t,hz,/g)||[]).length===2);
 test("three exact list projections for each actual row",(body.match(/congrArg \(fun xs : List Nat => xs\[[012]\]!\)/g)||[]).length===6);
 for(const [row,fields]of Object.entries(I.field_mapping.conclusion_rows))for(const f of fields)test("conclusion field "+row+"/"+f.field,norm(raw).includes(norm(f.type)));
 const providerKey=k=>k==="r"?"thirteen_source":k.startsWith("zero")?"residual_source":k==="one_s"?"six_eighteen_source":"three_nine_four_source";
 for(const [row,fields]of Object.entries(I.field_mapping.providers))for(const f of fields)test("provider field "+row+"/"+f.field,norm(PT[providerKey(row)]).includes(norm(f.type)));
 const tokens=(str,map)=>str.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,t=>map[t]??t);
 const special=(type,z)=>z===undefined?type:type.replaceAll("4+5*z",String(4+5*z)).replaceAll("2+2*z",String(2+2*z)).replaceAll("11+z",String(11+z)).replace(/\bz\b/g,String(z));
 for(const T of I.field_mapping.transforms)for(let i=0;i<8;i++){
  const field=I.field_mapping.providers[T.key][i];let actual=tokens(field.type,T.map);
  for(const[a,b]of Object.entries(T.time||{}))actual=actual.replaceAll(a,b);
  const expected=special(I.field_mapping.conclusion_rows[T.target][i].type,T.z);
  test("exact field transport "+T.key+"/"+field.field,norm(actual)===norm(expected));
 }
 test("first corner retained",norm(raw).includes(norm("(W = 6 → z = 0)")));
 test("current width7 and three positive clocks returned",raw.includes("7 ≤ W ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3"));
 test("all three same rows existentially returned",raw.includes("∃ z : Nat, ∃ r s t : Nat → Nat, z ≤ 1"));
 test("actual core metadata exact",I.metadata.core.sha===I.candidate.origin&&I.metadata.core.tree.sha==="64566ab5d70d76ce32fad4a915be4f0ce702ef03");
 test("actual four ordered parents",eq(I.metadata.core.parents.map(x=>x.sha),["cabd35a457c856629a641c2a20fca816a72987ae","e7da1e6d0211a0778d484a528591741fa580f3a0","a322be01ed320a565b704352c5088f99a7529d33","2f517de7b4879afcd8ea6f532cbe89cea7b0df36"]));
 test("actual primary parent root authenticated",I.metadata.baseline.sha===I.metadata.core.parents[0].sha&&I.metadata.baseline.tree.sha===I.metadata.baseline_trees.root.sha);
 const diff=(a,b)=>{const A=Object.fromEntries(a.tree.map(x=>[x.path,x])),B=Object.fromEntries(b.tree.map(x=>[x.path,x]));return [...new Set([...Object.keys(A),...Object.keys(B)])].filter(k=>A[k]?.sha!==B[k]?.sha).sort();};
 test("actual root changes only research",eq(diff(I.metadata.baseline_trees.root,I.metadata.core_trees.root),["research"]));
 test("actual research changes only checkpoints",eq(diff(I.metadata.baseline_trees.research,I.metadata.core_trees.research),["checkpoints"]));
 test("actual checkpoint changes only new draft",eq(diff(I.metadata.baseline_trees.checkpoints,I.metadata.core_trees.checkpoints),["serotine95-thirteen-sixteen-nine-three-predecessor"]));
 test("draft prefix absent from primary baseline",!I.metadata.baseline_trees.checkpoints.tree.some(x=>x.path==="serotine95-thirteen-sixteen-nine-three-predecessor"));
 for(const[name,pin]of Object.entries(I.author.document_pins))test("actual author document tree "+name,I.metadata.core_trees.packet.tree.some(x=>x.path===name&&x.type==="blob"&&x.sha===pin.git_blob&&x.size===pin.bytes));
 test("actual complete source path",I.metadata.core_trees.sources.tree.some(x=>x.path==="ThirteenSixteenNineThreePredecessorProfile.lean.txt"&&x.sha===I.candidate.source.pin.git_blob));
 test("actual complete audit path",I.metadata.core_trees.sources.tree.some(x=>x.path==="ImportedAudit.lean.txt"&&x.sha===I.candidate.audit.pin.git_blob));
 test("five-step first provider audit path authenticated",I.thirteen_audit_path_binding.exact===true&&I.thirteen_audit_path_binding.commit==="50fc9bf59baa6b81347a5f41f3a4d98e6c09ae23"&&I.thirteen_audit_path_binding.actual_audit_entry.path==="ImportedAudit.lean.txt"&&I.thirteen_audit_path_binding.actual_audit_entry.sha===I.evidence.thirteen_audit.pin.git_blob);
 test("six exact documentary completion items",I.documentary_completion_items.length===6&&I.documentary_completion_items.every(x=>x.source_change_required===false));
 test("reviewer provider authorship disclosed",I.independence.includes("R134 previously authored the ThreeNineFour")&&I.independence.includes("R126")&&I.independence.includes("did not author this composite"));
 test("source native pending and196 undecided",I.native_acceptance===false&&I.original196_status==="UNDECIDED");
 test("no scalar proof or operational execution",Object.values(I.operations).every(x=>x===0));
 const blockers=checks.filter(x=>!x.pass).map(x=>x.name);
 return {schema:"p196-thirteen-sixteen-nine-three-predecessor-independent-checks-v1",status:blockers.length?"BLOCKED":"PASS",checks_passed:checks.length-blockers.length,checks_failed:blockers.length,checks,blockers,author_checks_reproduced:false,documentary_completion_items:I.documentary_completion_items.map(x=>x.id),native_acceptance:false,operations:I.operations};
}
