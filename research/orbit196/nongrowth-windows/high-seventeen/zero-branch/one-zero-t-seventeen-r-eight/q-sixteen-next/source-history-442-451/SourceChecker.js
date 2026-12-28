function verifyQ16NextSource(input,U){
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const rec=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const eqr=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const w=role=>{const v=input.pool[input.roles[role]];if(!v)throw Error("Missing body "+role);return v;};
 const j=role=>JSON.parse(w(role).body);
 for(const[g,v]of Object.entries(input.pool))add("whole body "+g,g===v.record.computed_git_blob&&eqr(rec(v.body),v.record));
 add("whole body count",Object.keys(input.pool).length===input.whole_body_count);
 const D=Function(w("parser").body+";return parseDH16Declaration;")();
 const {unwrap,topParts}=Function(w("shape").body+";return {unwrap,topParts};")();
 const flat=s=>norm(unwrap(s));
 const source=w("source").body,audit=w("audit").body,p=D(w("parent_source").body,input.parent_endpoint),n=D(source,input.endpoint);
 const map=j("map"),inv=j("inverse"),history=j("history"),first=j("first_complete");
 add("fixed selected source cca26",w("source").record.computed_git_blob==="cca26a7353e3a39979c17f6c5a93ea8585cbc731");
 add("fixed selected audit7dc9",w("audit").record.computed_git_blob==="7dc91438903b4b4c6c0dcf14234b14a2cf0d1eb9");
 add("literal original63 header",n.header===p.header&&n.header===map.original_header);
 add("ordered original63 operands",n.args.length===63&&same(n.args,p.args)&&same(n.args,map.ordered_original_arguments));
 const outer=topParts(n.result,"∧"),cond=topParts(map.exact_new_conditional,"→"),profile=topParts(cond[cond.length-1],"∧");
 add("complete dd67 result first",outer.length===2&&unwrap(outer[0])===p.result);
 add("exact new conditional",unwrap(outer[1])===map.exact_new_conditional);
 add("whole result in map",map.selected_public_result===n.result&&map.whole_parent_result===p.result);
 const guardT="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))";
 add("four returned conditions",cond.length===5&&cond[0]==="d (i+7)=17"&&cond[1]==="r (i+7)=8"&&norm(cond[2])===guardT&&cond[3]==="q (i+8)=16");
 add("no additional caller premise",map.no_new_caller_premise===true&&n.header===p.header);
 add("eleven complete profile conjuncts",profile.length===11&&same(profile,map.profile_conjuncts));
 add("weak room retained",profile[0]==="i+9≤L"&&!profile.some(x=>/^i\+9<L$/.test(x)));
 add("four Y nine values",flat(profile[1])==="d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=9 ∧ q (i+9)=9");
 add("free Q and S bits in exact Y values",flat(profile[2])==="s (i+9)=6+backCarry q (L+3) (i+9) ∧ v (i+9)=13+2*backCarry q (L+3) (i+9)+backCarry s (L+4) (i+10) ∧ v (i+8)=12");
 add("incoming Y low tuple001111",flat(profile[3])==="carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧ carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=1");
 add("incoming Y reflected tuple110b01",flat(profile[4])==="backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=1 ∧ backCarry r (L+3) (i+9)=0 ∧ backCarry s (L+4) (i+9)=0 ∧ backCarry v (L+4) (i+9)=1");
 add("outgoing Z low tuple001101",flat(profile[5])==="carry d (i+10)=0 ∧ carry u (i+10)=0 ∧ carry r (i+10)=1 ∧ carry q (i+10)=1 ∧ carry s (i+10)=0 ∧ carry v (i+10)=1");
 add("reflected Q preserved into Z",flat(profile[6])==="backCarry d (L+3) (i+10)=1 ∧ backCarry u (L+3) (i+10)=1 ∧ backCarry r (L+3) (i+10)=0 ∧ backCarry q (L+3) (i+10)=backCarry q (L+3) (i+9)");
 add("three free-bit bounds",flat(profile[7])==="backCarry q (L+3) (i+9)≤1 ∧ backCarry s (L+4) (i+10)≤1 ∧ backCarry v (L+4) (i+10)≤1");
 add("free next S and V bits not fixed",!/backCarry [sv] \(L\+4\) \(i\+10\)=[01](?:\D|$)/.test(cond[4]));
 const ep=topParts(profile[8],"∧");
 add("E incoming low1",ep[0]==="carry e (i+9)=1");
 const ealts=topParts(ep[1],"∨");
 add("both E phases exact",ealts.length===2&&flat(ealts[0])==="e (i+9)=5 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0"&&flat(ealts[1])==="e (i+9)=14 ∧ carry e (i+10)=1 ∧ backCarry e (L+2) (i+9)=1");
 add("six SAME Y balances retained",topParts(profile[9],"∧").length===6&&flat(profile[9]).includes("s (i+9)+10*(carry q (i+10)+1)=26+backCarry q (L+3) (i+9)")&&flat(profile[9]).includes("v (i+9)=2*s (i+9)+1+backCarry s (L+4) (i+10)"));
 const guardY="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9)) (carry s (i+9)+backCarry s (L+4) (i+10)) (carry v (i+9)+backCarry v (L+4) (i+10)) ↔ backCarry q (L+3) (i+9)=0 ∧ 2*backCarry s (L+4) (i+10)+backCarry v (L+4) (i+10)≤2";
 add("guardY exact returned equivalence",flat(profile[10])===guardY&&map.guardY_is_not_a_premise===true);
 add("one exact parent import",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[input.parent_module]));
 add("unchanged three source options",same([...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false","maxHeartbeats 4000000"]));
 add("single public endpoint",same([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[input.endpoint]));
 add("no proof holes or unsafe axioms",!/\b(sorry|admit|axiom|unsafe)\b/.test(source));
 add("public broad solver absent",!/\b(omega|aesop|decide|native_decide)\b/.test(n.proof));
 const copies=map.copied_declarations;
 add("fourteen literal copied declarations",copies.length===14);
 for(const c of copies)add("literal copy "+c.name,D(source,c.name).declaration===D(w("parent_source").body,c.name).declaration&&D(source,c.name).declaration===c.declaration&&eqr(c.donor,w("parent_source").record));
 const newNames=["q16_indices","q16_row","q16_r_ports","q16_q_ports","q16_sixteen_phase","q16_r_y_ports","q16_q_y_ports","q16_s_value","q16_s_ports","q16_v_value","q16_v_bounds","q16_v_ports","q16_e_profiles","q16_guard_iff"];
 add("fourteen new helper names",same(map.new_helpers.map(x=>x.name),newNames));
 for(const h of map.new_helpers){
  const d=D(source,h.name);
  add("new declaration "+h.name,d.declaration===h.declaration&&d.header===h.header&&d.result===h.result);
  const nat=[...d.header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);
  add("small Nat scope "+h.name,nat===h.nat_values&&nat<=5);
 }
 add("private declaration inventory",same([...source.matchAll(/^private (?:theorem|def) (\w+)/gm)].map(x=>x[1]),[...copies.map(x=>x.name),...newNames]));
 const oldRow=D(w("parent_source").body,"q17_row"),newRow=D(source,"q16_row");
 add("literal13-row premise with Q16 inlet",newRow.header===oldRow.header.replace("(hQ : q=17)","(hQ : q=16)")&&newRow.result==="d=3 ∧ u=8 ∧ r=18 ∧ s=16");
 add("exact index ranges no strictY",norm(D(source,"q16_indices").result)==="i+8<L+3 ∧ i+9≤L ∧ 0<i+9 ∧ i+9<L+2 ∧ i+9<L+3 ∧ i+9<L+4 ∧ (i+9)-1=i+8");
 add("R_X16 constant balance",norm(D(source,"q16_r_ports").header)==="(c b : Nat) (hR : ScalarColumn 18 0 c 1 b) (hMap : 16+10*(c+1)=2*18+b)"&&D(source,"q16_r_ports").result==="c=1 ∧ b=0");
 add("Q_X16 predecessor bit balance",norm(D(source,"q16_q_ports").header)==="(c b n : Nat) (hQ : ScalarColumn 16 1 c b n) (hMap : 16+10*(c+1)=16+18+1+b)"&&D(source,"q16_q_ports").result==="c=1 ∧ b=1");
 add("Q_Y9 free current bit equality",norm(D(source,"q16_q_y_ports").header)==="(c b n : Nat) (hQ : ScalarColumn 9 1 c b n)"&&D(source,"q16_q_y_ports").result==="c=1 ∧ n=b");
 add("exact S six-plus-bit implication",norm(D(source,"q16_s_value").header)==="(s b : Nat) (hMap : s+20=26+b)"&&D(source,"q16_s_value").result==="s=6+b");
 add("S scalar free-bit premise retained",norm(D(source,"q16_s_ports").header)==="(s t c b n : Nat) (ht : t≤1) (hValue : s=6+t) (hS : ScalarColumn s 1 c b n)");
 add("guard helper literal bounds and equivalence",norm(D(source,"q16_guard_iff").header)==="(b c d : Nat) (hb : b≤1) (_hc : c≤1) (_hd : d≤1)"&&norm(D(source,"q16_guard_iff").result)==="_root_.Direct196Nongrowth.DoubleLowGuard (6+b) (1+c) (1+d) ↔ b=0 ∧ 2*c+d≤2");
 add("guard private proof fixed definition",norm(D(source,"q16_guard_iff").proof)==="by unfold _root_.Direct196Nongrowth.DoubleLowGuard omega"&&w("guard_source").record.computed_git_blob==="a10df83304707039c299ff7737d31a057e5f1749");
 const parentCall=input.parent_module+"."+input.parent_endpoint;
 const section=n.proof.slice(n.proof.indexOf(parentCall)+parentCall.length,n.proof.indexOf("  refine "));
 add("exact parent63 application",same(section.trim().split(/\s+/),p.args));
 add("whole parent preserved before returned inlets",n.proof.includes("refine ⟨hWhole, ?_⟩")&&n.proof.includes("intro hDT hRT hGuardT hQX"));
 add("correct nested 3b66 base",n.proof.includes("have hBase := hWhole.1")&&n.proof.includes("(((hBase.1.1.2 hDT).2 hRT).2 hGuardT)"));
 add("correct upstream E port",n.proof.includes("have hUpstream := hBase.1.1.1.2 hDT")&&n.proof.includes("hUpstream.2.2.2.1.2.2.2"));
 add("literal complete public proof mapped",n.proof===map.exact_public_proof);
 add("all Y width operands explicit",n.proof.includes("column_constraints e (L+2) (i+9) he hY2")&&n.proof.includes("column_constraints q (L+3) (i+9) hq hY3")&&n.proof.includes("column_constraints s (L+4) (i+9) hs hY4")&&n.proof.includes("column_constraints v (L+4) (i+9) hv hY4"));
 add("E bound drives copied D/U lock",n.proof.includes("hEc.2.2.2.1")&&n.proof.includes("hEc.2.2.2.2.2.2.1")&&n.proof.includes("hDCap hULower hDMap"));
 add("predecessor Q bit kept distinct",n.proof.includes("[hYPred,hQX,hRYPorts.1,hQPorts.1,hQPorts.2,Nat.add_assoc]")&&n.proof.includes("s (i+9)+10*(carry q (i+10)+1)=\n      26+backCarry q (L+3) (i+9)"));
 add("free reflected Q controls S",n.proof.includes("q16_s_value (s (i+9)) (backCarry q (L+3) (i+9))")&&n.proof.includes("hQc.2.2.2.1 hSValue"));
 add("literal S16 branch selected",n.proof.includes("have hSixteen := q16_sixteen_phase (s (i+8)) hRow.2.2.2")&&n.proof.includes("exact hSixteenRow.2"));
 add("V equation uses actual S low and reflected ports",n.proof.includes("[hSPorts.1,hSPorts.2.1,hSVInput.2.1,")&&n.proof.includes("rw [hSV (i+9) hY4] at h"));
 add("guard equivalence receives three observed bit bounds",n.proof.includes("hQc.2.2.2.1 hSc.2.2.2.2.1 hVc.2.2.2.2.1"));
 add("all profile witnesses assembled",n.proof.includes("⟨hDYPorts.2.2,hUYPorts.2.2,hRYPorts.2.2,hQYPorts.2⟩")&&n.proof.includes("⟨hECase.2,hEY⟩,⟨hEMap,hDMap,hUMap,hRMap,hQMap,hVMap⟩,hGuard⟩"));
 const starts=[...audit.matchAll(/^example\b/gm)].map(x=>x.index),fq=input.module+"."+input.endpoint,audits=[];
 add("five full imported audits",starts.length===5&&same([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[input.module]));
 for(let k=0;k<starts.length;k++){
  const end=k+1<starts.length?starts[k+1]:audit.indexOf("#print axioms",starts[k]);
  const d=D(audit.slice(starts[k],end).trim().replace(/^example\b/,"theorem audit_"+k),"audit_"+k);
  const extra=["hDT","hRT","hGuardT","hQX"].slice(0,k),header=p.header+(k?"\n    "+map.returned_condition_headers.slice(0,k).join("\n    "):"");
  const call=fq+" "+p.args.join(" "),proof=k?"("+call+").2 "+extra.join(" "):call;
  add("audit "+(63+k)+" full header",norm(d.header)===norm(header)&&d.args.length===63+k&&same(d.args,[...p.args,...extra]));
  add("audit "+(63+k)+" full result",norm(d.result)===norm(k?cond.slice(k).join(" → "):n.result));
  add("audit "+(63+k)+" exact application",norm(d.proof)===norm(proof));
  audits.push({arity:d.args.length,header:d.header,result:d.result,proof:d.proof});
 }
 add("single public axiom query",same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[fq]));
 const parentIndex=j("parent_author_index"),peerIndex=j("parent_peer_index"),peerReview=j("parent_peer_review");
 add("closed parent source identities",eqr(parentIndex.selected.source,w("parent_source").record)&&eqr(parentIndex.selected.audit,w("parent_audit").record)&&eqr(peerIndex.selected.source,w("parent_source").record));
 add("closed Q17 peer198 retained",peerIndex.status==="PASS_INDEPENDENT_SOURCE198_MANUAL14_NATIVE_PENDING"&&peerReview.status===peerIndex.status&&peerIndex.native_result===null);
 let stages=0,positions=0;
 for(const pair of inv.pairs){
  let b=inv.pool[pair.before.computed_git_blob].body;
  for(const stage of pair.stages){
   stages++;positions+=stage.positions.length;const old=b;
   add("inverse before "+stage.name,eqr(rec(b),stage.before));
   for(const pos of [...stage.positions].sort((a,b)=>b.before_start-a.before_start)){
    if(b.slice(pos.before_start,pos.before_start+pos.removed.length)!==pos.removed)throw Error("forward span "+stage.name);
    b=b.slice(0,pos.before_start)+pos.inserted+b.slice(pos.before_start+pos.removed.length);
   }
   add("inverse forward "+stage.name,b===inv.pool[stage.after.computed_git_blob].body&&eqr(rec(b),stage.after));
   let reverse=b;
   for(const pos of [...stage.positions].sort((a,b)=>b.after_start-a.after_start)){
    if(reverse.slice(pos.after_start,pos.after_start+pos.inserted.length)!==pos.inserted)throw Error("reverse span "+stage.name);
    reverse=reverse.slice(0,pos.after_start)+pos.removed+reverse.slice(pos.after_start+pos.inserted.length);
   }
   add("inverse reverse "+stage.name,reverse===old);
  }
  add("whole pair "+pair.role,eqr(rec(b),pair.after));
 }
 for(const[g,v]of Object.entries(inv.pool))add("inverse pooled identity "+g,g===v.record.computed_git_blob&&eqr(rec(v.body),v.record));
 add("whole2/3/4/4 inverse",inv.pairs.length===2&&stages===3&&positions===4&&Object.keys(inv.pool).length===4&&same(inv.counts,{pairs:2,stages:3,positions:4,whole_bodies:4}));
 const old=w("source_before_private_binder_marking").body;
 add("exact two private markers only",old.replace("(hb : b≤1) (hc : c≤1) (hd : d≤1)","(hb : b≤1) (_hc : c≤1) (_hd : d≤1)")===source);
 add("all public text unchanged by private markers",D(old,input.endpoint).declaration===n.declaration);
 add("two correction spans retained",history.source_construction.private_binder_correction.positions.length===2&&history.source_construction.private_binder_correction.positions.every(x=>x.removed===""&&x.inserted==="_"));
 add("first complete matches selected pair",eqr(first.selected.source.record,w("source").record)&&eqr(first.selected.audit.record,w("audit").record));
 add("three before-dispatch interruptions preserved",history.pre_dispatch_history.length===3&&history.pre_dispatch_history.every(x=>x.status.startsWith("ABORTED_BEFORE_DISPATCH")));
 add("exact Root relay claim",input.ownership.task==="p196-r179-436-one-zero-t17-r8-qx16-successor63"&&input.ownership.fence===1&&input.ownership.scope_event===13574);
 add("manual14 helpers16 topics retained",input.helper_assessments.length===14&&input.manual_topics.length===16);
 add("no forbidden execution or admission",input.operations.native===0&&input.operations.finite_fixture===0&&input.operations.old_gates===0&&input.operations.provider_original===0&&input.operations.ref_mutations===0&&input.native_result===null&&input.object===null&&input.observed_axioms===null);
 const passed=checks.filter(x=>x.pass).length,failed=checks.length-passed;
 return{schema:"p196-r179-stripstates436-q16-next-source-checks-v1",status:failed?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_NATIVE_PENDING",check_count:checks.length,passed,failed,checks,selected:input.selected,whole_body_count:input.whole_body_count,full_audit_arities:audits.map(x=>x.arity),audits,inverse:inv.counts,new_helpers:14,max_new_nat_values:5,literal_copied_declarations:14,manual_topics:16,source_comparison_invocations:1,operations:input.operations,native_result:null,object:null,observed_axioms:null};
}
