function verifyActualQ15Q16Source436(input,U){
 const checks=[];
 const norm=s=>s.replace(/\s+/g," ").trim();
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});};
 check("complete source-input whole identity",same(id(input.body),input.record));
 const A=JSON.parse(input.body),pool=A.pool,roles=A.roles;
 check("source-only input schema",A.schema==="p196-436-actual13-q15-q16-complete-source-input-v1");
 check("complete pool count",Object.keys(pool).length===A.whole_body_count);
 for(const [pin,w]of Object.entries(pool))check("whole body "+pin,typeof w.body==="string"&&same(id(w.body),w.record)&&w.record.computed_git_blob===pin);
 const get=role=>{const w=pool[roles[role]];if(!w)throw Error("missing role "+role);return w;};
 const source=get("source").body,audit=get("audit").body,parent=get("parent_source").body,parentAudit=get("parent_audit").body;
 const m=JSON.parse(get("map").body),first=JSON.parse(get("first_complete").body),history=JSON.parse(get("history").body);
 const declaration=Function(get("actual_parser").body+";return declaration;")();
 const raw=Function(get("raw_parser").body+";return parseDH16Declaration;")();
 const lex=Function(get("lexical").body+";return q14ThreeLexical437;")()();
 const P=declaration(parent,A.parent_endpoint),S=declaration(source,A.endpoint);
 const R15=raw(get("q15_source").body,A.q15_endpoint),R16=raw(get("q16_source").body,A.q16_endpoint);
 const payload=result=>{const mark="v 11=9 → q 14=9 →\n    ",k=result.indexOf(mark);if(k<0||result.indexOf(mark,k+1)>=0)throw Error("actual payload boundary");return{prefix:result.slice(0,k+mark.length),body:result.slice(k+mark.length)};};
 const PP=payload(P.result),SP=payload(S.result);
 const newTop=lex.split(SP.body,"∧");
 check("literal original seven named binders",S.header===P.header&&S.args.length===7);
 check("literal original six branch arrows and SAME let frame",SP.prefix===PP.prefix&&SP.prefix===m.original_actual_result_prefix);
 check("whole c216 literal first conjunct",SP.body.startsWith("("+PP.body+") ∧\n    ")&&newTop.length===2);
 check("entire c216 payload map",m.whole_actual_parent_payload===PP.body);
 check("full selected public result map",m.new_public_result===S.result);
 check("selected proof map",norm(m.exact_public_proof.replace(/^by\s*/,""))===norm(S.proof));
 check("no added original caller premise",m.actual_guard_added_to_caller===false);
 check("source imports exactly selected parent and two raw suppliers",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")===["import "+A.parent_module,"import "+A.q15_module,"import "+A.q16_module].join("\n"));
 check("audit imports only selected module",audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+A.module);
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
  check("source option "+option,source.includes("set_option "+option));
  check("audit option "+option,audit.includes("set_option "+option));
 }
 check("no admitted placeholder",!/\b(?:sorry|admit|native_decide|unsafe|run_tac)\b/.test(source));
 check("public solver absent",!/\b(?:omega|linarith|nlinarith|simp_all)\b/.test(S.proof));
 check("public endpoint is sole new theorem",[...source.matchAll(/^theorem /gm)].length===1);
 check("seven literal private copies",m.copied_helpers.length===7);
 for(const h of m.copied_helpers){
  const before=raw(parent,h.name).declaration,after=raw(source,h.name).declaration;
  check("literal adapter "+h.name,before===after&&after===h.declaration);
 }
 const helper=raw(source,m.new_helper.name);
 check("one new five-Nat disjunction filter",helper.args.join(",")==="D,U,R,Q,S,hRows,hAllowed"&&m.new_helper.Nat_values===5&&helper.declaration===m.new_helper.declaration);
 check("only eight private declarations",[...source.matchAll(/^private theorem /gm)].length===8);
 check("filter handles seven rows and removes only S7/S8",helper.proof.includes("rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7")&&helper.proof.includes("hSeven := h4.2.2.2.2")&&helper.proof.includes("hEight := h5.2.2.2.2")&&helper.proof.includes("Or.inr (Or.inr (Or.inr (Or.inr h7)))"));
 const pFrame=P.proof.slice(0,P.proof.indexOf("  have hWholeActual :=")),sFrame=S.proof.slice(0,S.proof.indexOf("  have hWholeActual :="));
 check("whole SAME actual proof prefix literal",pFrame===sFrame&&norm(m.common_actual_frame.replace(/^by\s*/,""))===norm(sFrame));
 const tail=S.proof.slice(sFrame.length),parentFq=A.parent_module+"."+A.parent_endpoint;
 check("one complete actual parent application",tail.split(parentFq).length-1===1&&tail.includes("t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional"));
 check("whole actual parent returned before new branches",tail.includes("refine ⟨hWholeActual, ?_⟩\n  intro hSHOne hSKZero"));
 const fq15=A.q15_module+"."+A.q15_endpoint,fq16=A.q16_module+"."+A.q16_endpoint;
 const args15=lex.call(S.proof,fq15,"\n  have hQSixteen :="),args16=lex.call(S.proof,fq16,"\n  intro hDT hRT");
 check("exact two new original63 calls",tail.split(fq15).length-1===1&&tail.split(fq16).length-1===1&&args15.length===63&&args16.length===63);
 check("both raw full headers literal",R15.header===R16.header&&R15.args.length===63&&R16.args.length===63);
 check("same source functions and widths in ordered map",m.raw_operands.length===63);
 const donorMap=JSON.parse(get("parent_map").body);
 for(let i=0;i<63;i++){
  const expected=donorMap.raw_operands[i],row=m.raw_operands[i];
  check("raw operand "+(i+1)+" "+expected.name,row.position===i+1&&row.name===R15.args[i]&&row.name===R16.args[i]&&row.term===expected.term&&norm(args15[i])===norm(row.term)&&norm(args16[i])===norm(row.term));
 }
 check("no additional Q17 D1 or Q14 supplier call",!tail.includes("R8QSeventeenNext.")&&!tail.includes("R8DOneStrictRoom.")&&!tail.includes("R8QFourteenNext."));
 check("existing18<W returned room projection",tail.includes("have hParentBranch := hWholeActual.1.2 hSHOne hSKZero\n  have hRoom18 : 18<W := (hParentBranch.1.1.2 hDT).1"));
 const parentGuard=P.proof.slice(P.proof.indexOf("  rcases scalar_actual_guard_seventeen"),P.proof.indexOf("  rcases scalar_actual_guard_nineteen"));
 check("literal guard17 construction and correct index",tail.includes(parentGuard)&&parentGuard===m.literal_guard17_block);
 check("actual guard19 obtained from retained c216",tail.includes("have hGuardY : _root_.Direct196Nongrowth.DoubleLowGuard (s 19)\n      (carry s 19+backCarry s (N+1) 20)\n      (carry v 19+backCarry v (N+1) 20) :=\n    (hWholeActual.2 hSHOne hSKZero hDT hRT).1"));
 const outer=lex.split(newTop[1],"→");
 check("only four appended returned selections",outer.length===5&&outer.slice(0,4).map(norm).join("|")==="s 14=1|s 15=0|d 17=17|r 17=8");
 const two=lex.split(outer[4],"∧"),b15=lex.split(two[0],"→"),b16=lex.split(two[1],"→");
 check("Q18 branches separate and literal",two.length===2&&b15.length===2&&b16.length===2&&norm(b15[0])==="q 18=15"&&norm(b16[0])==="q 18=16");
 const p15=lex.split(b15[1],"∧"),p16=lex.split(b16[1],"∧");
 check("Q15 retains whole profile then rows then guard class",p15.length===3);
 check("Q16 retains whole profile then five consequences",p16.length===6);
 function actual(s){return s.replace(/\(L\+4\)/g,"(N+1)").replace(/\(L\+3\)/g,"N").replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\(i\+(\d+)\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\+(\d+)\b/g,(_,n)=>String(10+Number(n)));}
 function rawProfile(R){const t=lex.split(R.result,"∧");if(t.length!==2)throw Error("raw parent/profile split");const q=lex.split(t[1],"→");if(q.length!==5)throw Error("raw returned four conditions");return q[4];}
 const raw15=rawProfile(R15),raw16=rawProfile(R16),actual15=actual(raw15),actual16=actual(raw16);
 check("literal full Q15 profile substitution",norm(lex.strip(p15[0]))===norm(lex.strip(actual15))&&norm(m.profiles.q15)===norm(lex.strip(actual15)));
 check("literal full Q16 profile substitution",norm(lex.strip(p16[0]))===norm(lex.strip(actual16))&&norm(m.profiles.q16)===norm(lex.strip(actual16)));
 const c15=lex.split(actual15,"∧"),c16=lex.split(actual16,"∧");
 check("raw profile group counts",c15.length===13&&c16.length===11);
 const rows7=lex.split(c15[3],"∨"),rows5=lex.split(p15[1],"∨"),retained=rows7.filter((_,i)=>i!==3&&i!==4);
 check("seven-to-five rows exact",rows7.length===7&&rows5.length===5&&rows5.every((r,i)=>norm(lex.strip(r))===norm(lex.strip(retained[i]))));
 check("only raw S7 and S8 rows removed",norm(rows7[3]).includes("s 19=7")&&norm(rows7[4]).includes("s 19=8"));
 const guard15=lex.split(c15[12],"↔");
 check("guard15 exact RHS returned",guard15.length===2&&norm(lex.strip(p15[2]))===norm(lex.strip(guard15[1])));
 check("Q15 projection count and filter inlet",tail.includes("h15"+".2".repeat(12)+".mp hGuardY")&&tail.includes("h15.2.2.2.1 hAllowed")&&tail.includes("Or.imp (fun h => h) (fun h => h.1) hClass"));
 check("Q15 full raw result preserved",tail.includes("exact ⟨h15,")&&tail.includes("hClass⟩"));
 check("Q16 guard iff precise location",tail.includes("h16"+".2".repeat(10)+".mp hGuardY"));
 check("Q16 current reflected Q zero from iff",tail.includes("have hBQ : backCarry q N 19=0 := hGuardClass.1"));
 check("Q16 next Q equality has right orientation",lex.split(c16[6],"∧").at(-1).replace(/\s/g,"")==="backCarryqN20=backCarryqN19"&&tail.includes("h16"+".2".repeat(6)+".1.2.2.2.trans hBQ"));
 check("Q16 S and V exact source values",lex.split(c16[2],"∧")[0].replace(/\s/g,"")==="s19=6+backCarryqN19"&&lex.split(c16[2],"∧")[1].replace(/\s/g,"")==="v19=13+2*backCarryqN19+backCarrys(N+1)20");
 check("Q16 simplifications preserve natural arithmetic",tail.includes("simpa only [hBQ,Nat.add_zero] using h16.2.2.1.1")&&tail.includes("simpa only [hBQ,Nat.mul_zero,Nat.add_zero] using h16.2.2.1.2.1"));
 const bonus=["backCarry q N 19=0","backCarry q N 20=0","s 19=6","v 19=13+backCarry s (N+1) 20","2*backCarry s (N+1) 20+backCarry v (N+1) 20≤2"];
 for(let i=0;i<bonus.length;i++)check("Q16 explicit consequence "+(i+1),norm(p16[i+1])===norm(bonus[i]));
 check("both Q16 E phases retained",norm(c16[8]).includes("e 19=5")&&norm(c16[8]).includes("e 19=14")&&norm(c16[8]).includes("backCarry e (W+2) 19=0")&&norm(c16[8]).includes("backCarry e (W+2) 19=1"));
 check("Q15 all E phases and free Q/S/V groups retained",norm(c15[4]).includes("e 19=5")&&norm(c15[4]).includes("e 19=14")&&norm(c15[4]).includes("e 19=8")&&norm(c15[10]).includes("backCarry q N 20≤1")&&norm(c15[10]).includes("backCarry v (N+1) 20≤1"));
 const positions=[...audit.matchAll(/^example\n/gm)].map(x=>x.index),parsed=[];
 for(let i=0;i<positions.length;i++){
  const segment=audit.slice(positions[i],i+1<positions.length?positions[i+1]:audit.indexOf("\n#print axioms",positions[i]));
  const sep=segment.indexOf(" := by"),cut=segment.indexOf(":\n    Palindrome");
  if(sep<0||cut<0)throw Error("literal audit example boundary");
  parsed.push({header:segment.slice("example\n".length,cut).trim(),result:segment.slice(cut+2,sep).trim(),proof:segment.slice(sep+7).trim()});
 }
 const condition="s 14=1 → s 15=0 → d 17=17 → r 17=8 →\n    ";
 const expected=[S.result,S.result,SP.prefix+condition+lex.strip(outer[4]),SP.prefix+condition+lex.strip(outer[4]),SP.prefix+condition+"q 18=15 →\n    "+lex.strip(b15[1]),SP.prefix+condition+"q 18=16 →\n    "+lex.strip(b16[1])];
 check("six full literal imported examples",parsed.length===6&&m.full_audit_arities.join(",")==="13,15,17,19,20,20");
 const fq=A.module+"."+A.endpoint,call=fq+"\n      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11";
 for(let i=0;i<parsed.length;i++){
  check("audit "+i+" exact original header",parsed[i].header===S.header);
  check("audit "+i+" exact complete result",norm(parsed[i].result)===norm(expected[i]));
  check("audit "+i+" selected endpoint and all13 original arguments",parsed[i].proof.includes(call));
 }
 check("audit applied15",parsed[1].proof.includes("intro hVNine hQExceptional")&&parsed[1].proof.includes(call+" hVNine hQExceptional"));
 check("audit applied17",parsed[2].proof.includes("exact hActual.2 hSHOne hSKZero"));
 check("audit applied19",parsed[3].proof.includes("exact hActual.2 hSHOne hSKZero hDT hRT"));
 check("audit Q15 applied20",parsed[4].proof.includes("exact (hActual.2 hSHOne hSKZero hDT hRT).1 hQX"));
 check("audit Q16 applied20",parsed[5].proof.includes("exact (hActual.2 hSHOne hSKZero hDT hRT).2 hQX"));
 check("sole full endpoint axiom query",audit.trimEnd().endsWith("#print axioms "+fq)&&[...audit.matchAll(/^#print axioms /gm)].length===1);
 function inverse(role,wantStages,wantBodies){
  const V=JSON.parse(get(role).body);let stageCount=0,spans=0;
  check(role+" pairs and complete body count",V.pairs.length===2&&Object.keys(V.pool).length===wantBodies);
  for(const pair of V.pairs){
   let cur=V.pool[pair.before.computed_git_blob].body;
   for(const st of pair.stages){
    stageCount++;check(role+" "+st.name+" exact before",cur===V.pool[st.before.computed_git_blob].body);
    let next=cur;
    for(const span of [...st.spans].sort((a,b)=>b.before_start-a.before_start)){spans++;check(role+" "+st.name+" removed bytes",next.slice(span.before_start,span.before_start+span.removed.length)===span.removed);next=next.slice(0,span.before_start)+span.inserted+next.slice(span.before_start+span.removed.length);}
    check(role+" "+st.name+" exact after",next===V.pool[st.after.computed_git_blob].body);
    let reverse=next;for(const span of [...st.spans].sort((a,b)=>b.after_start-a.after_start)){check(role+" "+st.name+" inserted bytes",reverse.slice(span.after_start,span.after_start+span.inserted.length)===span.inserted);reverse=reverse.slice(0,span.after_start)+span.removed+reverse.slice(span.after_start+span.inserted.length);}
    check(role+" "+st.name+" complete reverse",reverse===cur);cur=next;
   }
   check(role+" "+pair.role+" selected endpoint",cur===get(pair.role).body);
  }
  check(role+" exact total spans",stageCount===wantStages&&spans===wantStages&&V.counts.stages===wantStages&&V.counts.positions===wantStages);
 }
 inverse("creation",2,3);inverse("donor_inverse",6,8);
 check("FirstComplete exact selected whole bodies",first.source.body===source&&first.audit.body===audit&&same(first.selected.source,get("source").record)&&same(first.selected.audit,get("audit").record));
 check("FirstComplete pending labels historical",first.qualification.parent_c216_peer==="PENDING_AT_FIRST_COMPLETE"&&first.qualification.q15_peer==="PENDING_AT_FIRST_COMPLETE");
 check("late Q15 peer exact source joins",get("q15_peer_review").body.includes(roles.q15_source)&&get("q15_peer_index").body.includes(roles.q15_source));
 check("Q16 peer exact source joins",get("q16_peer_review").body.includes(roles.q16_source)&&get("q16_peer_index").body.includes(roles.q16_source));
 check("all preparation history retained",history.preparation.length===2&&history.source_versions===1&&history.audit_versions===1&&history.source_edits_after_firstcomplete===0);
 check("complete donor assembly qualification",history.current_successful_recovery.all18_original_parts_authenticated===true&&history.current_successful_recovery.parent_complete_input.computed_git_blob==="6990ba718241cc8ed038c9999fd89e20962686e0");
 check("manual source topics complete",Array.isArray(A.manual_topics)&&A.manual_topics.length===14&&A.manual_topics.every(x=>typeof x.topic==="string"&&typeof x.finding==="string"));
 check("source-only no native admission",A.native_result===null&&A.object===null&&A.observed_axioms===null&&Object.values(A.operations).every(x=>x===0));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-436-actual13-q15-q16-source-checks-v1",status:failures.length?"FAIL_SOURCE_COMPARISON_PRESERVE_HISTORY":"PASS_SOURCE_ONLY_UNCOMPILED",input:input.record,selected:A.selected,checks,check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,manual_topics:A.manual_topics,whole_body_count:Object.keys(pool).length,qualification:"Source/data comparison only; no Lean elaboration, finite search, native or ancestor gate invocation.",operations:A.operations,native_result:null,object:null,observed_axioms:null};
}
