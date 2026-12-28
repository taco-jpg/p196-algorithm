function verifyQ15NextSource(input,U){
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const identity=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const eqr=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const w=role=>{const x=input.pool[input.roles[role]];if(!x)throw Error("Missing complete body "+role);return x;};
 const j=role=>JSON.parse(w(role).body);
 for(const[g,x]of Object.entries(input.pool))add("whole body "+g,g===x.record.computed_git_blob&&eqr(identity(x.body),x.record));
 add("whole body count",Object.keys(input.pool).length===input.whole_body_count);
 const D=Function(w("parser").body+";return parseDH16Declaration;")();
 const{unwrap,topParts}=Function(w("shape").body+";return {unwrap,topParts};")();
 const flat=s=>norm(unwrap(s));
 const source=w("source").body,audit=w("audit").body,p=D(w("parent_source").body,input.parent_endpoint),n=D(source,input.endpoint);
 const m=j("map"),inv=j("inverse"),hist=j("history"),first=j("first_complete");
 add("fixed source49fa4d71",w("source").record.computed_git_blob==="49fa4d71d1cd79b90e83fe72649baa1b861953b2");
 add("fixed audit550e9732",w("audit").record.computed_git_blob==="550e9732c580640a7b7e53cb0da79550fe6e1c86");
 add("literal original63 header",n.header===p.header&&n.header===m.original_header);
 add("literal ordered63 operands",n.args.length===63&&same(n.args,p.args)&&same(n.args,m.ordered_original_arguments));
 add("only Q17 Lean import",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+input.parent_module);
 const outer=topParts(n.result,"∧");
 add("complete dd67 first conjunct",outer.length===2&&unwrap(outer[0])===p.result);
 add("exact selected result",n.result===m.selected_public_result&&p.result===m.whole_parent_result);
 add("exact new conditional",unwrap(outer[1])===m.exact_new_conditional);
 const cond=topParts(m.exact_new_conditional,"→").map(unwrap);
 const guardT="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))";
 add("four returned conditions",cond.length===5&&cond[0]==="d (i+7)=17"&&cond[1]==="r (i+7)=8"&&norm(cond[2])===guardT&&cond[3]==="q (i+8)=15");
 const profile=topParts(cond[4],"∧").map(unwrap);
 add("thirteen complete profile conjuncts",profile.length===13&&same(profile,m.profile_conjuncts)&&m.profile_conjunct_count===13);
 add("weak room only",profile[0]==="i+9≤L"&&!profile.some(x=>/^i\+9<L$/.test(x)));
 add("incoming low001111",flat(profile[1])==="carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧ carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=1");
 add("correct reflected101 and outgoing U0/R1",flat(profile[2])==="backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=0 ∧ backCarry r (L+3) (i+9)=1 ∧ carry u (i+10)=0 ∧ carry r (i+10)=1");
 const expectedRows=[[9,9,18,17,14],[9,9,18,18,15],[12,4,9,0,6],[12,5,10,1,7],[12,5,10,2,8],[12,5,11,3,9],[12,5,11,4,10]];
 const rows=topParts(profile[3],"∨").map(flat);
 add("seven rows literal",same(rows,expectedRows.map(row=>row.map((x,k)=>["d","u","r","q","s"][k]+" (i+9)="+x).join(" ∧ "))));
 add("seven rows metadata",same(m.correlated_rows,expectedRows.map(x=>({D:x[0],U:x[1],R:x[2],Q:x[3],S:x[4]}))));
 const ep=topParts(profile[4],"∧");
 add("incoming E low1",flat(ep[0])==="carry e (i+9)=1");
 add("three D/E alternatives literal",same(topParts(ep[1],"∨").map(flat),[
 "d (i+9)=9 ∧ e (i+9)=5 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0",
 "d (i+9)=9 ∧ e (i+9)=14 ∧ carry e (i+10)=1 ∧ backCarry e (L+2) (i+9)=1",
 "d (i+9)=12 ∧ e (i+9)=8 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0"]));
 add("exact three next D port alternatives",same(topParts(profile[5],"∨").map(flat),[
 "d (i+9)=9 ∧ carry d (i+10)=0 ∧ backCarry d (L+3) (i+10)=1",
 "d (i+9)=12 ∧ u (i+9)=4 ∧ carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=0",
 "d (i+9)=12 ∧ u (i+9)=5 ∧ carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=1"]));
 add("current Q reflection is distinguished from next",flat(profile[6])==="(q (i+9)≤4 ∧ carry q (i+10)=0 ∧ backCarry q (L+3) (i+9)=0) ∨ ((q (i+9)=17 ∨ q (i+9)=18) ∧ carry q (i+10)=1 ∧ backCarry q (L+3) (i+9)=1)");
 add("next Q reflection not chosen",!profile.slice(0,10).join("\n").includes("backCarry q (L+3) (i+10)="));
 add("predecessor V retains current S bit",flat(profile[7])==="v (i+8)=10+backCarry s (L+4) (i+9)");
 add("six S/V cases",topParts(profile[8],"∨").length===6);
 add("three V port cases",topParts(profile[9],"∨").length===3);
 add("all six next reflected bit bounds",same(topParts(profile[10],"∧").map(flat),["d","u","r","q","s","v"].map(x=>"backCarry "+x+" (L+"+("sv".includes(x)?4:3)+") (i+10)≤1")));
 const balances=topParts(profile[11],"∧").map(flat);
 add("seven exact SAME balances",balances.length===7);
 add("A common offset5",balances[0]==="e (i+9)+10*carry a (i+10)=a (i+9)+5+backCarry a (L+1) (i+9)");
 add("E predecessor offset14",balances[1]==="d (i+9)+10*(carry e (i+10)+1)=e (i+9)+14+backCarry e (L+2) (i+9)");
 add("D current reflected1",balances[2]==="u (i+9)+10*(carry d (i+10)+1)=2*d (i+9)+backCarry d (L+3) (i+10)");
 add("U current reflected0",balances[3]==="r (i+9)=2*u (i+9)+backCarry u (L+3) (i+10)");
 add("R current reflected1",balances[4]==="q (i+9)+10*(carry r (i+10)+1)=2*r (i+9)+1+backCarry r (L+3) (i+10)");
 add("Q predecessor15 and current reflected bit",balances[5]==="s (i+9)+10*(carry q (i+10)+1)=q (i+9)+16+backCarry q (L+3) (i+9)");
 add("S current and next reflection separated",balances[6]==="v (i+9)+10*(carry s (i+10)+backCarry s (L+4) (i+9))= 2*s (i+9)+1+backCarry s (L+4) (i+10)");
 add("exact returned guardY iff",flat(profile[12])==="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9)) (carry s (i+9)+backCarry s (L+4) (i+10)) (carry v (i+9)+backCarry v (L+4) (i+10)) ↔ (s (i+9)=9 ∨ s (i+9)=10 ∨ s (i+9)=14 ∨ s (i+9)=15) ∨ (s (i+9)=6 ∧ 2*backCarry s (L+4) (i+10)+backCarry v (L+4) (i+10)≤2)");
 add("guard remains returned only",m.guardY_is_not_a_premise&&m.no_new_caller_premise&&n.header===p.header);
 add("exact public proof held",n.proof===m.exact_public_proof);
 add("no public solver",!/\b(omega|decide|native_decide|aesop|linarith|nlinarith)\b/.test(n.proof));
 add("no hole or new axiom",!/\b(sorry|admit|axiom|unsafe)\b/.test(source));
 add("no file or native hooks",!/(#eval|#reduce|run_tac|IO\.|Lean\.Environment|import.*QSixteen)/.test(source));
 const parentCall=n.proof.split("have hWhole := ")[1]?.split("  refine")[0]?.trim()||"";
 add("exact whole parent call",norm(parentCall)===input.parent_module+"."+input.parent_endpoint+" "+p.args.join(" "));
 add("exact common projection",n.proof.includes("have hCommon := "+m.nested_common_path));
 add("explicit E predecessor projection",n.proof.includes("hUpstream.2.2.2.1.2.2.2"));
 add("explicit Y=L compatible index bundle",n.proof.includes("⟨hX3,hYRoom,hYPos,hY1,hY2,hY3,hY4,hYPred⟩"));
 add("A map uses exact L+1 range",n.proof.includes("growing_balance a (L+1) (i+9) ha hYPos hY1 hAG")&&n.proof.includes("rw [hAE (i+9) hY1] at h"));
 add("E map uses exact L+2 range",n.proof.includes("growing_balance e (L+2) (i+9) he hYPos hY2 hEG")&&n.proof.includes("rw [hED (i+9) hY2] at h"));
 add("Q predecessor identity used",n.proof.includes("simpa only [hYPred,hQX,hQPorts.1,hQPorts.2,Nat.add_assoc] using h"));
 add("no F atY range inference",!n.proof.includes("growing_balance f")&&!n.proof.includes("hFA (i+9)"));
 for(const x of m.copied_declarations){
  const a=D(source,x.name),b=D(w("parent_source").body,x.name);
  add("literal copied "+x.name,a.declaration===b.declaration&&a.declaration===x.declaration);
 }
 add("eleven literal copied declarations",m.copied_declarations.length===11);
 const helpers=[...source.matchAll(/private theorem (q15_\w+)/g)].map(x=>x[1]);
 add("twenty-four new helpers",helpers.length===24&&same(helpers,m.new_helpers.map(x=>x.name)));
 let maxNat=0;
 for(const x of m.new_helpers){
  const h=D(source,x.name),nat=h.args.filter(v=>!v.startsWith("h")&&!v.startsWith("_h"));
  maxNat=Math.max(maxNat,nat.length);
  add("full helper "+x.name,h.declaration===x.declaration&&h.header===x.header&&h.result===x.result&&h.proof===x.proof);
  add("bounded helper "+x.name,nat.length<=5&&same(nat,x.nat_parameters)&&typeof x.manual_assessment==="string"&&x.manual_assessment.length>40);
 }
 add("new helper max5 Nat",maxNat===5);
 const uX=D(source,"q15_u_x_ports"),de=D(source,"q15_de_profiles"),qS=D(source,"q15_qs_cases");
 add("correct R17 reflectedU0 inlet",uX.header.includes("17+10*c=2*8+1+b")&&uX.result==="c=0 ∧ b=0");
 add("D13 exclusion uses both E windows",de.header.includes("hCap : e≤15")&&de.header.includes("ScalarColumn e 1 c b n")&&de.proof.includes("hLow,hUpper,hBack,hBackUpper"));
 add("Q next bit retained in scalar inlet",qS.header.includes("ScalarColumn q 1 c b n")&&!/n=/.test(qS.result));
 add("A cap explicitly used in E cases",n.proof.includes("hDUPre.1 hECap"));
 add("both A phases used",n.proof.includes("rcases hAPhase with hLow | hHigh")&&n.proof.includes("q15_a_high_normalize"));
 add("exact DoubleLowGuard definition retained",w("guard_source").body.includes("def DoubleLowGuard"));
 const chunks=audit.split("\nexample\n").slice(1),audits=[];
 add("five imported full audits",chunks.length===5);
 for(let k=0;k<chunks.length;k++){
  const body=chunks[k].split("\n#print axioms ")[0];
  const ad=D("theorem audit_"+k+"\n"+body,"audit_"+k);
  const expectedHeader=p.header+(k?"\n    "+m.returned_condition_headers.slice(0,k).join("\n    "):"");
  const expectedResult=k===0?n.result:(k===4?cond[4]:cond.slice(k).map(x=>"("+x+") →").slice(0,-1).join("\n    ")+"\n    "+cond[4]);
  const tail=k===0?"":").2 "+m.audit_condition_arguments.slice(0,k).join(" ");
  const call=input.module+"."+input.endpoint+" "+p.args.join(" ");
  const expectedProof=k===0?call:"("+call+tail;
  add("audit header"+(63+k),ad.header===expectedHeader&&ad.args.length===63+k);
  add("audit result"+(63+k),norm(ad.result)===norm(expectedResult));
  add("audit exact call"+(63+k),norm(ad.proof)===expectedProof);
  audits.push({arity:ad.args.length,args:ad.args,result:ad.result,proof:ad.proof});
 }
 add("audit sole selected import",audit.startsWith("import "+input.module+"\n"));
 add("exact public axiom print request",audit.trimEnd().endsWith("#print axioms "+input.module+"."+input.endpoint));
 add("audit has no proof solver",!/\b(omega|decide|native_decide|aesop|sorry|admit)\b/.test(audit));
 let stages=0,positions=0;
 for(const [g,x]of Object.entries(inv.pool))add("inverse full body "+g,g===x.record.computed_git_blob&&eqr(identity(x.body),x.record));
 for(const pair of inv.pairs){
  let current=inv.pool[pair.before.computed_git_blob].body;
  for(const stage of pair.stages){
   stages++;positions+=stage.spans.length;
   add("inverse stage start "+pair.role,eqr(identity(current),stage.before));
   let after=current;
   for(const s of [...stage.spans].sort((a,b)=>b.before_start-a.before_start)){
    add("inverse removed exact "+pair.role,current.slice(s.before_start,s.before_start+s.removed.length)===s.removed);
    after=after.slice(0,s.before_start)+s.inserted+after.slice(s.before_start+s.removed.length);
   }
   add("inverse forward exact "+pair.role,eqr(identity(after),stage.after)&&after===inv.pool[stage.after.computed_git_blob].body);
   let back=after;
   for(const s of [...stage.spans].sort((a,b)=>b.after_start-a.after_start)){
    add("inverse inserted exact "+pair.role,back.slice(s.after_start,s.after_start+s.inserted.length)===s.inserted);
    back=back.slice(0,s.after_start)+s.removed+back.slice(s.after_start+s.inserted.length);
   }
   add("inverse reverse exact "+pair.role,back===current);
   current=after;
  }
  add("inverse selected end "+pair.role,eqr(identity(current),w(pair.role).record)&&current===w(pair.role).body);
 }
 add("complete two-pair creation inverse",inv.pairs.length===2&&stages===2&&positions===2&&Object.keys(inv.pool).length===3&&same(inv.counts,{pairs:2,stages:2,positions:2,complete_bodies:3}));
 add("first complete exact pair",first.selected.source.body===source&&first.selected.audit.body===audit&&eqr(first.selected.source.record,w("source").record)&&eqr(first.selected.audit.record,w("audit").record));
 add("initial all-nine claim withdrawn before source",hist.actual_preparation.withdrawn_preliminary.lean_source_created===false&&hist.actual_preparation.withdrawn_preliminary.root_correction_sent===true&&hist.actual_preparation.withdrawn_preliminary.defect.includes("backU_Y0"));
 add("one actual source and audit version",hist.versions.complete_source===1&&hist.versions.complete_audit===1&&hist.versions.Lean_source_from_withdrawn_argument===0);
 add("original Q16 donor bytes retained",w("construction_donor_source").record.computed_git_blob==="cca26a7353e3a39979c17f6c5a93ea8585cbc731");
 add("fixed Q17 source closure identities",w("parent_source").record.computed_git_blob==="dd67b21adab12fca71a76ac8dc7e11e112d256d1"&&w("parent_author_index").record.computed_git_blob==="63c22e4cabd00e0aa086d0cd556f5cb8d6ddbc21"&&w("parent_peer_index").record.computed_git_blob==="ae31c963ef4d1f9387a7931a6478b46669c78a68");
 add("parent165 and peer198 only reused",first.parent.source_author_comparisons===165&&first.parent.peer_comparisons===198&&input.operations.old_gates===0);
 add("exact Root relay scope",input.ownership.task==="p196-r179-436-one-zero-t17-r8-qx15-successor63"&&input.ownership.fence===1&&input.ownership.scope_event===13603);
 add("manual24 helper assessments18 topics",input.helper_assessments.length===24&&input.manual_topics.length===18);
 add("source-only no admission",input.operations.native===0&&input.operations.finite_fixture===0&&input.operations.old_gates===0&&input.operations.provider_original===0&&input.operations.ref_mutations===0&&input.native_result===null&&input.object===null&&input.observed_axioms===null);
 const passed=checks.filter(x=>x.pass).length,failed=checks.length-passed;
 return{schema:"p196-r179-stripstates436-q15-next-source-checks-v1",status:failed?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_NATIVE_PENDING",check_count:checks.length,passed,failed,checks,selected:input.selected,whole_body_count:input.whole_body_count,full_audit_arities:audits.map(x=>x.arity),audits,inverse:inv.counts,new_helpers:24,max_new_nat_values:maxNat,literal_copied_declarations:11,manual_topics:18,source_comparison_invocations:1,operations:input.operations,native_result:null,object:null,observed_axioms:null};
}