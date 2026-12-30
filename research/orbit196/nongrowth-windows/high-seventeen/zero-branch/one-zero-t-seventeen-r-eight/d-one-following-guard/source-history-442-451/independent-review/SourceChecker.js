function reviewD1FollowingSource433(P,U){
 "use strict";
 const checks=[],ok=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const same=(a,b)=>JSON.stringify(pin(a))===JSON.stringify(pin(b));
 const norm=s=>String(s).replace(/\s+/g,"").trim();
 function authenticate(w,label){if(!w||typeof w.body!=="string")throw Error("missing "+label);const v=id(w.body);ok("whole "+label,same(v,w.record),v);return w.body;}
 const A=JSON.parse(authenticate(P.author_input,"author input"));
 const AI=JSON.parse(authenticate(P.author_index,"author index"));
 const AR=JSON.parse(authenticate(P.author_review,"author review"));
 authenticate(P.author_checker,"author checker DATA only");
 const AC=JSON.parse(authenticate(P.author_checks,"author result DATA only"));
 authenticate(P.author_intent,"author intent DATA only");
 authenticate(P.reviewer_checker,"independent checker source");
 const get=r=>{const w=A.pool[A.roles[r]];if(!w)throw Error("missing complete role "+r);return w.body;};
 for(const [sha,w] of Object.entries(A.pool)){const observed=id(w.body);ok("author pooled body "+sha,observed.computed_git_blob===sha&&same(observed,w.record),observed);}
 ok("author complete25-body pool",Object.keys(A.pool).length===25);
 const parse=Function(get("parser")+";return parseDH16Declaration;")();
 const L=Function(get("lexical")+";return q14ThreeLexical437;")()();
 const S=get("source"),audit=get("audit");
 const D=parse(S,A.endpoint);
 const parent=parse(get("parent_source"),"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_d_one_strict_room");
 const baseline=parse(get("baseline_source"),"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_d_one_successor");
 const lead=parse(get("leading_source"),"three_growing_leading_columns");
 const out=L.split(D.result,"∧"),conds=L.split(out.at(-1),"→"),profile=L.split(conds.at(-1),"∧");
 ok("selected source identity",id(S).computed_git_blob==="21b076e232f2a96681e16bb64b69149b360102d9");
 ok("selected audit identity",id(audit).computed_git_blob==="cad6497da7c026bfe6ce4b1d411c764d35eac4c3");
 ok("literal original63 header",D.header===parent.header&&D.header===baseline.header&&D.args.length===63);
 ok("literal63 ordered names",JSON.stringify(D.args)===JSON.stringify(parent.args)&&JSON.stringify(D.args)===JSON.stringify(baseline.args));
 ok("whole parent first conjunct",out.length===2&&norm(L.strip(out[0]))===norm(parent.result));
 const conditionTypes=[
 "d (i+7)=17","r (i+7)=8",
 "_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))",
 "d (i+8)=1",
 "_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10)) (carry s (i+10)+backCarry s (L+4) (i+11)) (carry v (i+10)+backCarry v (L+4) (i+11))"
 ];
 const names=["hDT","hRT","hGuardT","hDX","hGuardZ"];
 ok("exact five returned conditions",conds.length===6);
 conditionTypes.forEach((x,j)=>ok("returned condition "+(j+1),norm(L.strip(conds[j]))===norm(x)));
 ok("ten complete new profile groups",profile.length===10);
 P.expected_profile.forEach((x,j)=>ok("complete profile group "+(j+1),norm(L.strip(profile[j]))===norm(x)));
 const parentFQ="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8DOneStrictRoom."+parent.name;
 const terms=L.call(D.proof,parentFQ,"  refine ⟨hWhole");
 ok("one parent63 application",D.proof.split(parentFQ).length-1===1&&terms.length===63);
 D.args.forEach((x,j)=>ok("parent argument "+(j+1)+" "+x,terms[j]===x));
 ok("whole parent supplied directly",D.proof.includes("refine ⟨hWhole, ?_⟩"));
 ok("exact returned introduction",D.proof.includes("intro hDT hRT hGuardT hDX hGuardZ"));
 ok("strict Y-room projection",D.proof.includes("have hYRoom := hWhole.2 hDT hRT hGuardT hDX"));
 ok("baseline profile projection",D.proof.includes("have hProfile := hWhole.1.2 hDT hRT hGuardT hDX"));
 const baseGroups=L.split(L.split(L.split(baseline.result,"∧").at(-1),"→").at(-1),"∧");
 ok("baseline13 groups",baseGroups.length===13);
 ok("Q_Y9 exact fourth nine",norm(L.split(baseGroups[6],"∧")[3])===norm("q (i+9)=9")&&D.proof.includes("hYNines.2.2.2.1"));
 ok("backQ_Y0 exact fourth reflected bit",norm(L.split(baseGroups[5],"∧")[3])===norm("backCarry q (L+3) (i+9)=0")&&D.proof.includes("hYBack.2.2.2.1"));
 ok("E_Y7 current lowZ0 reflectedY0",norm(L.strip(baseGroups[7]))===norm("e (i+9)=7 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0"));
 ok("both A_Y predecessor phases",norm(L.strip(baseGroups[8]))===norm("(a (i+9)=4 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨ (a (i+9)=13 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1)"));
 const rows=["d","u","r","q","s","v"],low=[0,0,1,0,0,0],back=[1,1,0,0,1,1];
 const lows=L.split(baseGroups[9],"∧"),backs=L.split(baseGroups[10],"∧");
 rows.forEach((r,j)=>{ok("incoming low "+r,norm(lows[j])===norm("carry "+r+" (i+10)="+low[j]));ok("incoming reflected "+r,norm(backs[j])===norm("backCarry "+r+" (L+"+(j<4?3:4)+") (i+10)="+back[j]));});
 ok("wider bounds obtained before columns",D.proof.indexOf("rcases d1_follow_indices L i hYRoom")<D.proof.indexOf("have hAc := column_constraints"));
 const expectedColumns=[["a","L+1","ha","hZ1"],["e","L+2","he","hZ2"],["d","L+3","hd","hZ3"],["u","L+3","hu","hZ3"],["r","L+3","hr","hZ3"],["q","L+3","hq","hZ3"],["s","L+4","hs","hZ4"],["v","L+4","hv","hZ4"]];
 expectedColumns.forEach(([r,w,h,room])=>ok("exact widened column "+r,norm(D.proof).includes(norm("column_constraints "+r+" ("+w+") (i+10) "+h+" "+room))));
 const balanceCalls=[
 ["D","nongrowing_balance d (L+3) (i+10) hd hZ3 hDNG","hDU (i+10) hZ3","[hLDZ,hBDZ,Nat.add_zero,Nat.add_assoc]"],
 ["U","nongrowing_balance u (L+3) (i+10) hu hZ3 hUNG","hUR (i+10) hZ3","[hLUZ,hBUZ,Nat.add_zero,Nat.add_assoc]"],
 ["R","nongrowing_balance r (L+3) (i+10) hr hZ3 hRNG","hRQ (i+10) hZ3","[hLRZ,hBRZ,Nat.add_zero,Nat.add_assoc]"],
 ["Q","growing_balance q (L+3) (i+10) hq hZPos hZ3 hQG","hQS (i+10) hZ3","[hZPred,hQY,hLQZ,hBQY,hBQZ,Nat.add_zero,Nat.add_assoc]"],
 ["S","nongrowing_balance s (L+4) (i+10) hs hZ4 hSNG","hSV (i+10) hZ4","[hLSZ,hBSZ,Nat.add_zero,Nat.add_assoc]"],
 ["E","growing_balance e (L+2) (i+10) he hZPos hZ2 hEG","hED (i+10) hZ2","[hZPred,hEY7,hLEZ,hBEY,Nat.add_zero,Nat.add_assoc]"]
 ];
 balanceCalls.forEach(([label,call,map,simpa])=>ok("SAME "+label+" map and current bits",norm(D.proof).includes(norm(call))&&norm(D.proof).includes(norm("rw ["+map+"] at h"))&&norm(D.proof).includes(norm("simpa only "+simpa+" using h"))));
 ok("R positive inlet is used before S lower bound",D.proof.indexOf("have hQPositive")<D.proof.indexOf("have hSTen")&&D.proof.indexOf("have hSTen")<D.proof.indexOf("have hSBase")&&norm(D.proof).includes(norm("d1_follow_s_from_q (q (i+10)) (s (i+10)) hQPositive hQSmall.2.1")));
 ok("guardZ normalized with both current zero lows",norm(D.proof).includes(norm("simpa only [hLSZ,hLVZ,Nat.zero_add] using hGuardZ")));
 ok("A growing map retains both predecessor phases",D.proof.includes("rcases hAY with hLow | hHigh")&&norm(D.proof).includes(norm("[hZPred,hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero,Nat.add_assoc]"))&&norm(D.proof).includes(norm("[hZPred,hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc]"))&&D.proof.includes("apply d1_follow_a_cancel"));
 ok("E upper bound uses full ordinary A upper window",norm(D.proof).includes(norm("hAc.2.2.2.1 hAc.2.2.2.2.2.2.1 hAMap")));
 ok("E window remains complete",norm(D.proof).includes(norm("(by simpa only [ScalarColumn,hLEZ,Nat.add_assoc] using hEc) hECap")));
 const leadFQ="P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns";
 const leadTerms=L.call(D.proof,leadFQ,"  have hANotNine");
 ok("leading supplier exact12",lead.args.length===12&&JSON.stringify(leadTerms)===JSON.stringify(["f","a","e","L","hf","ha","he","hFG","hAG","hEG","hFA","hAE"]));
 ok("leading A0=9 projection",norm(L.split(lead.result,"∧")[1])===norm("a 0=9")&&D.proof.includes("hLeading.2.1"));
 ok("symmetry boundary composition literal",norm(D.proof).includes(norm("exact hANotNine ((congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1))")));
 ok("strict Z derives from le and boundary inequality",norm(D.proof).includes(norm("small_strict_room (i+10) L hZLe hZNotLast")));
 ok("no premature F column",!D.proof.includes("column_constraints f")&&!D.proof.includes("growing_balance f"));
 ok("no added following guard",!D.header.includes("hGuardZ")&&!D.proof.includes("hGuardNext")&&!D.proof.includes("hGuardFollowing"));
 const copied=A.copied_declarations;
 ok("eleven declared literal copies",copied.length===11);
 copied.forEach(x=>{const donor=A.pool[x.donor.computed_git_blob];if(!donor)throw Error("copy donor");const a=parse(S,x.name),b=parse(donor.body,x.name);ok("literal copy "+x.name,a.declaration===b.declaration&&a.declaration===x.body);});
 ok("sixteen independent scalar assessments",P.helper_assessments.length===16);
 P.helper_assessments.forEach(x=>{const h=parse(S,x.name);const names=[...h.header.matchAll(/\(([^:()]+):\s*Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/));ok("new helper complete body "+x.name,h.declaration===x.complete_declaration&&h.header===x.header&&h.result===x.result);ok("new helper exact Nat values "+x.name,names.length===x.Nat_values&&names.length<=5);});
 ok("exact27 private declarations",[...S.matchAll(/^private (?:theorem|def) (\w+)/gm)].length===27);
 ok("public no solver or unfold",!/\b(?:omega|unfold|aesop|native_decide)\b/.test(D.proof));
 const stripComments=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 ok("source and audit no admitted proof",![S,audit].some(s=>/\b(?:sorry|admit)\b|^\s*axiom\b/m.test(stripComments(s))));
 ok("source exact two imports",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8DOneStrictRoom","P196.Direct196Nongrowth.GrowingLeadingColumns"]));
 ok("audit sole selected import",JSON.stringify([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([A.module]));
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 ok("source/audit exact options",options.every(x=>S.includes(x)&&audit.includes(x)));
 ok("source queries0 audit exact query1",!S.includes("#print axioms")&&(audit.match(/#print axioms/g)||[]).length===1&&audit.includes("#print axioms "+A.module+"."+A.endpoint));
 const markers=[...audit.matchAll(/^example\b/gm)];
 const ex=markers.map((m,j)=>{let s=audit.slice(m.index,j+1<markers.length?markers[j+1].index:audit.length);const stop=s.search(/^(?:\/--|#print)/m);if(stop>=0)s=s.slice(0,stop);return parse(s.replace(/^example\b/,"theorem reviewed_audit_"+j),"reviewed_audit_"+j);});
 ok("six explicit full audits",ex.length===6);
 const fq=A.module+"."+A.endpoint;
 ex.forEach((e,j)=>{
  ok("audit "+(63+j)+" original63 header prefix",e.header.startsWith(D.header));
  ok("audit "+(63+j)+" ordered full arguments",JSON.stringify(e.args)===JSON.stringify([...D.args,...names.slice(0,j)]));
  const suffix=e.header.slice(D.header.length).trim(),extra=suffix?L.atoms(suffix):[];
  ok("audit "+(63+j)+" extra binder count",extra.length===j);
  extra.forEach((b,k)=>{const inner=L.strip(b),colon=inner.indexOf(":");ok("audit "+(63+j)+" returned binder "+names[k],inner.slice(0,colon).trim()===names[k]&&norm(inner.slice(colon+1))===norm(conditionTypes[k]));});
  const result=j===0?D.result:conds.slice(j).join(" → ");
  ok("audit "+(63+j)+" complete result",norm(L.strip(e.result))===norm(L.strip(result)));
  const call=fq+" "+D.args.join(" ");
  const proof=j===0?"by exact "+call:"by exact ("+call+").2 "+names.slice(0,j).join(" ");
  ok("audit "+(63+j)+" complete call",norm(e.proof)===norm(proof));
 });
 const V=JSON.parse(get("inverse")),bp=new Map();
 V.pool.forEach(w=>{const r=id(w.body);ok("inverse body "+r.computed_git_blob,same(r,w.record));bp.set(r.computed_git_blob,w.body);});
 let stageCount=0,positions=0;
 V.pairs.forEach(p=>{
  ok("inverse additive absent before "+p.id,p.before_exists===false&&p.after_exists===true&&p.before==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  let cur=bp.get(p.before);
  p.stages.forEach(st=>{
   stageCount++;ok("inverse stage before "+p.id,id(cur).computed_git_blob===st.before);
   const original=cur;
   for(const sp of st.spans){positions++;ok("inverse removed span "+p.id,cur.slice(sp.position,sp.position+sp.remove.length)===sp.remove);cur=cur.slice(0,sp.position)+sp.insert+cur.slice(sp.position+sp.remove.length);}
   ok("inverse complete forward "+p.id,cur===bp.get(st.after)&&id(cur).computed_git_blob===st.after);
   let back=cur;for(const sp of [...st.spans].reverse()){if(back.slice(sp.position,sp.position+sp.insert.length)!==sp.insert)throw Error("inverse insertion");back=back.slice(0,sp.position)+sp.remove+back.slice(sp.position+sp.insert.length);}
   ok("inverse complete backward "+p.id,back===original);
  });
  ok("inverse selected after "+p.id,cur===bp.get(p.after)&&[S,audit].includes(cur));
  ok("inverse restores absence "+p.id,p.inverse.remove_complete_after_body===true&&p.inverse.restore_absence===true);
 });
 ok("exact2/2/2/3 inverse",V.pairs.length===2&&stageCount===2&&positions===2&&V.pool.length===3);
 const FC=JSON.parse(get("first_complete")),M=JSON.parse(get("map"));
 ok("first complete selected bytes unchanged",FC.source.body===S&&FC.audit.body===audit&&same(FC.source.record,id(S))&&same(FC.audit.record,id(audit)));
 ok("map original header and names",M.original_header===D.header&&JSON.stringify(M.original_arguments)===JSON.stringify(D.args));
 ok("map next index and explicit guard",M.current_index==="Z=i+10"&&M.previous_index==="Y=i+9"&&M.next_index==="Z+1=i+11"&&M.new_caller_hypotheses===0);
 ok("author229 data reused unchanged",AC.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&AC.check_count===229&&AC.passed===229&&AC.failed.length===0&&AR.status==="AUTHOR229_FIRST_PASS_SOURCE_ONLY_NATIVE_PENDING");
 ok("strict peer227 closed",JSON.parse(get("strict_peer_review")).status==="PASS_INDEPENDENT_SOURCE227_MANUAL10_NATIVE_PENDING");
 ok("baseline peer240 closed",JSON.parse(get("baseline_peer_review")).status==="PASS_INDEPENDENT_SOURCE240_MANUAL15_NATIVE_PENDING");
 const H=JSON.parse(get("preparation_history")),CH=JSON.parse(get("checker_preparation_history"));
 ok("precomparison metadata history retained",H.comparison_invocations===0&&H.selected_source_change===false);
 ok("precomparison checker history retained",CH.comparison_invocations===0&&CH.selected_source_change===false);
 ok("sixteen independent manual topics",P.manual_topics.length===16);
 ok("precise relay and no old gate",P.ownership.task==="p196-r179-433-d1-following-original63-independent-source-review"&&P.ownership.fence===1&&P.ownership.scope_event===13737&&Object.values(P.operations).every(x=>x===0));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-d1-following-independent433-source-checks-v1",status:failures.length?"FAIL_INDEPENDENT_SOURCE":"PASS_INDEPENDENT_SOURCE_NATIVE_PENDING",
 count:checks.length,passed:checks.length-failures.length,failures,checks,selected:A.selected,original_arguments:63,full_audit_arities:[63,64,65,66,67,68],manual_topics:16,new_helper_assessments:16,max_new_Nat_values:5,literal_copies:11,inverse:{pairs:2,stages:2,positions:2,bodies:3},source_corrections:0,
 operations:{new_independent_source_comparison:1,author_gate_replay:0,ancestor_gate_replay:0,native:0,finite_search:0,fixture:0,provider_original:0},native_result:null,object:null,observed_axioms:null};
}
