function checkNineFourteenIncomingPacket(input, hash, parser) {
 const checks=[], C=(id,passed)=>checks.push({id,passed:!!passed}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const scan=text=>{const stack=[],bad=[],match={")":"(","]":"[","}":"{"};for(let i=0;i<text.length;i++){const c=text[i];if("([{".includes(c))stack.push({c,i});else if(")]}".includes(c)){const p=stack.pop();if(!p||p.c!==match[c])bad.push({c,i,p});}}return{open:stack,bad};};
 C("paired-source-origin",/^[0-9a-f]{40}$/.test(input.source.commit||"")&&input.source.commit===input.audit.commit);
 C("source-content-pin",eq(hash(input.source.content),input.source.pin));
 C("audit-content-pin",eq(hash(input.audit.content),input.audit.pin));
 C("foundation-only-import",eq(input.source.content.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
 C("exact-standard-options",eq(input.source.content.split("\n").filter(x=>x.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 C("no-source-holes-or-extra-axioms",!/^\s*(?:axiom|opaque)\s/m.test(input.source.content)&&!/\b(?:sorry|admit|native_decide)\b/.test(input.source.content));
 const ds=parser.declarations(input.source.content),as=parser.auditExamples(input.audit.content),pub=ds.filter(x=>!x.private),byName=Object.fromEntries(ds.map(x=>[x.name,x]));
 C("twenty-three-declarations",ds.length===23); C("two-public-endpoints",eq(pub.map(x=>x.name),input.endpoints)); C("exact-two-audit-examples",as.length===2);
 for(const d of ds){const b=scan(d.raw_type);C("balanced-declaration-header:"+d.name,b.open.length===0&&b.bad.length===0);}
 for(const [i,d]of pub.entries()){
  C("literal-full-audit:"+d.name,d.raw_type===as[i].raw_type);
  C("declared-full-type:"+d.name,d.raw_type===input.public_types[i]);
  C("nine-caller-order:"+d.name,eq(parser.explicitArguments(d.raw_type),["k","W","d","hk","hc","hW","h0","h1","h2"]));
  C("positive-time-width-four-callers:"+d.name,d.raw_type.includes("(hk : 0 < k)")&&d.raw_type.includes("(hW : 4 ≤ W)"));
  C("one-same-predecessor-choice:"+d.name,d.body.split("actual_predecessor k W d hk hc hW5").length-1===1);
  C("complete-column-join-retained:"+d.name,d.raw_type.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum r L) L i = columnSum d W i)")&&d.body.includes("hstep,hcols"));
  C("exact-direct-audit-application:"+d.name,as[i].body.includes(input.module+"."+d.name+" k W d hk hc hW h0 h1 h2"));
  C("new-public-no-width-substitution:"+d.name,!/\bsubst\b/.test(d.body));
  const b=scan(as[i].raw_type);C("balanced-audit-header:"+d.name,b.open.length===0&&b.bad.length===0);
 }
 C("fourteen-reused-donors",input.donors.length===14);
 for(const d of input.donors){
  const src=input.donor_sources.find(x=>x.commit===d.origin.commit&&x.path===d.origin.path);
  const actual=src&&parser.declarations(src.content).find(x=>x.name===d.name);
  C("actual-donor-source-pin:"+d.name,!!src&&eq(hash(src.content),d.origin.source_pin));
  C("literal-private-donor:"+d.name,!!actual&&actual.private&&byName[d.name]?.private&&actual.whole===d.whole&&byName[d.name].whole===d.whole);
  C("donor-block-pin:"+d.name,eq(hash(d.whole),d.pin));
 }
 const src1=parser.declarations(input.donor_sources[0].content).find(x=>x.name==="NgCell"),src2=parser.declarations(input.donor_sources[1].content).find(x=>x.name==="NgCell");
 C("same-ng-definition-for-wrap",src1.whole===src2.whole);
 const old=input.returned_acceptance,fa=JSON.parse(input.fourth_acceptance.content),fr=fa.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoFourthPredecessorProfile");
 C("returned-native-source-pin",old.original_source.sha256===input.donor_sources[0].pin.sha256&&old.original_source.bytes===input.donor_sources[0].pin.bytes);
 C("returned-original-object-pin",old.original_object.sha256==="655d9c4f5c4d5dfd6edd13c7cd5e2e5363be98295dfd1f6afcb6c364d8fa225a");
 C("fourth-native-record-accepted",fr?.status==="STANDALONE_ACCEPTED_MODULE"&&fr.stage_receipts.length===3&&fa.checks_failed===0);
 C("fourth-native-source-pin",fr.source_sha256===input.donor_sources[1].pin.sha256&&fr.source_bytes===input.donor_sources[1].pin.bytes);
 C("saved-fourth-receipt-pin",eq(hash(input.fourth_acceptance.content),input.fourth_acceptance.pin));
 C("source-complete-assembly",input.assembly.map(x=>x.content).join("")===input.source.content);
 C("three-new-scalar-names",["ng_one_zero_eighteen","growing_nine_third","growing_eighteen_third_impossible"].every(n=>byName[n]?.private));
 C("retained-nine-both-modes",pub[0].raw_type.includes("((carry (columnSum r L) L = 0")&&pub[0].raw_type.includes("(carry (columnSum r L) L = 1"));
 C("retained-nine-wrap",pub[0].raw_type.includes("[4,17,4+5*z]")&&pub[0].body.includes("nongrowing_nine_fourteen_nine_profile"));
 C("accepted-wrap-direct-private-application",byName.nongrowing_nine_fourteen_nine_profile.body.includes("ng_nine_with_wrap"));
 C("nine-current-width-six-derived",pub[0].raw_type.includes("6 ≤ W ∧")&&pub[0].body.includes("change d 2 + d 2 = 9 at hcenter"));
 C("nine-overlap-corners-retained",["(L = 6 → z = 0)","(L = 5 → c = 0 ∧ h = b)","(L = 6 → h = c)"].every(x=>pub[0].raw_type.includes(x)));
 C("eighteen-growing-excluded-in-proof",pub[1].body.includes("False.elim (growing_nine_fourteen_eighteen_impossible")&&byName.growing_nine_fourteen_eighteen_impossible.body.includes("growing_eighteen_third_impossible"));
 C("eighteen-current-width-five-and-not-six",pub[1].raw_type.includes("5 ≤ W ∧ W ≠ 6")&&pub[1].body.includes("have hfalse : (0 : Nat) = 1 := hl3.symm.trans hn"));
 C("eighteen-actual-source-cut-profile",pub[1].raw_type.includes("[4,17,8]")&&pub[1].raw_type.includes("[0,0,1,0]")&&pub[1].raw_type.includes("[0,1,0,1]"));
 C("bounded-new-only-diagnostic",input.scalar_result.assignments===304&&input.scalar_result.antecedents===9&&input.scalar_result.failures.length===0&&input.scalar_result.old_scalar_or_proof_executions===0);
 C("all-prints-inside-source-namespace",input.endpoints.every(n=>input.source.content.includes("#print axioms "+n+"\n"))&&input.source.content.endsWith("end "+input.module+"\n"));
 C("audit-full-qualified-prints",input.endpoints.every(n=>input.audit.content.includes("#print axioms "+input.module+"."+n)));
 C("no-new-production-or-original-actions",Object.values(input.prohibited_operations).every(x=>x===0));
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-nine-fourteen-nine-eighteen-author-static-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,module:input.module,source_commit:input.source.commit,source_pin:hash(input.source.content),audit_pin:hash(input.audit.content),full_public_types:Object.fromEntries(pub.map(d=>[input.module+"."+d.name,d.raw_type.trim()])),raw_public_types:Object.fromEntries(pub.map(d=>[input.module+"."+d.name,d.raw_type])),full_expanded_types:Object.fromEntries(as.map((a,i)=>[input.module+"."+input.endpoints[i],a.raw_type.trim()])),raw_expanded_types:Object.fromEntries(as.map((a,i)=>[input.module+"."+input.endpoints[i],a.raw_type])),argument_order:Object.fromEntries(pub.map(d=>[input.module+"."+d.name,parser.explicitArguments(d.raw_type)])),native_execution:false,lean_parser_execution:false,old_scalar_or_proof_executions:0};
}
