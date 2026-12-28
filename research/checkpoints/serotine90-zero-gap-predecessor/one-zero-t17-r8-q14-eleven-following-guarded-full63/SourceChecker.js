function checkQ14ElevenFollowingSource452(input,U,D){
  const observations=[]; const check=(name,pass,detail="")=>observations.push({name,pass:!!pass,detail});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const sha=r=>r.computed_git_blob??r.git_blob??r.git_blob_sha1;
  const body=role=>input.pool[input.refs[role]].body;
  const unparen=s=>{s=norm(s);for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}};
  function uncomment(s){let out="",depth=0;for(let i=0;i<s.length;){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(depth&&s.slice(i,i+2)==="-/"){depth--;i+=2;}else if(depth){i++;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}else{out+=s[i++];}}if(depth)throw Error("Unclosed comment");return out;}
  try{
    check("Current scope is source-only",input.status==="SOURCE_ONLY_UNCOMPILED");
    check("No ancestor/native replay declared",input.operations.ancestor_gate_replays===0&&input.operations.native===0);
    for(const [id,x] of Object.entries(input.pool)){const got=U.rawIdentity(U.utf8Encode(x.body));check("Whole input body "+id,got.computed_git_blob===id&&got.bytes===x.record.bytes&&got.sha256===x.record.sha256);}
    const source=body("source"),audit=body("audit"),first=JSON.parse(body("first_complete")),map=JSON.parse(body("map")),inv=JSON.parse(body("inverse"));
    const current=D(source,input.endpoint),parent=D(body("parent_source"),input.parent_endpoint);
    check("First-complete exact source",first.source_body===source);
    check("First-complete exact audit",first.audit_body===audit);
    check("First-complete pair identities",sha(first.selected.source)===input.refs.source&&sha(first.selected.audit)===input.refs.audit);
    check("Original63 literal header",current.header===parent.header&&current.args.length===63);
    check("Original63 ordered arguments",JSON.stringify(current.args)===JSON.stringify(parent.args));
    check("One public endpoint",Array.from(source.matchAll(/^theorem /gm)).length===1);
    check("Exactly parent module import",JSON.stringify(Array.from(source.matchAll(/^import (.+)$/gm),m=>m[1]))===JSON.stringify([input.parent_module]));
    check("Exact namespace",source.includes("namespace "+input.module+"\n")&&source.endsWith("end "+input.module+"\n"));
    check("Whole parent is first conjunct",norm(current.result).startsWith("("+norm(parent.result)+") ∧"));
    check("Mapped complete result",current.result===map.complete_result);
    check("Mapped complete public proof",current.proof===map.complete_public_proof);
    check("Mapped literal original header",map.literal_header===current.header&&map.original_arity===63);
    check("Exact whole parent record",map.whole_parent_result===parent.result);
    check("One ordered parent application",norm(current.proof).includes(norm(map.exact_parent_application))&&current.proof.split(input.parent_module+"."+input.parent_endpoint).length-1===1);
    check("Parent retained before new result",current.proof.includes("refine ⟨hWhole, ?_⟩"));
    function splitTop(s,sep){s=unparen(s);const out=[];let depth=0,from=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(depth===0&&s[i]===sep){out.push(s.slice(from,i).trim());from=i+1;}}out.push(s.slice(from).trim());return out;}
    const parentChain=splitTop(splitTop(parent.result,"∧").at(-1),"→"),newChain=splitTop(map.conditional,"→");
    const labels=["DT17","RT8","guardT","QX14","guardZ","guardK","S_K11","guardM"];
    check("Eight returned-condition labels",JSON.stringify(first.returned_conditions)===JSON.stringify(labels));
    check("Same six inherited conditions",parentChain.length===8&&newChain.length===9&&map.returned_conditions.length===8&&map.returned_conditions.slice(0,6).every((x,i)=>unparen(x)===unparen(parentChain[i])&&unparen(x)===unparen(newChain[i])));
    check("Parent S6 consequence remains distinct",unparen(parentChain[6])==="s (i+11)=6");
    check("New S11 is a returned condition",unparen(map.returned_conditions[6])==="s (i+11)=11"&&unparen(newChain[6])==="s (i+11)=11");
    const exactGuard="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12)) (carry s (i+12)+backCarry s (L+4) (i+13)) (carry v (i+12)+backCarry v (L+4) (i+13))";
    check("New guardM exact width and ports",unparen(map.returned_conditions[7])===norm(exactGuard)&&unparen(newChain[7])===norm(exactGuard));
    check("Returned introduction preserves order",current.proof.includes("intro hDT hRT hGuardT hQX hGuardZ hGuardK hSK11 hGuardM"));
    check("New conditional is unchanged",norm(current.result).endsWith("("+norm(map.conditional)+")"));
    check("No new caller hypotheses",map.new_caller_hypotheses.length===0);
    check("20 new helpers",map.new_scalar_helpers.length===20);
    for(const h of map.new_scalar_helpers){const got=D(source,h.name);const count=Array.from(got.header.matchAll(/\(([^():]+)\s*:\s*Nat\s*\)/g)).reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);check("New helper exact "+h.name,got.declaration===h.body);check("New helper bounded "+h.name,count===h.nat_argument_count&&count<=5);check("New helper assessment "+h.name,typeof h.assessment==="string"&&h.assessment.length>0);}
    check("15 copied declarations",map.copied_declarations.length===15);
    for(const c of map.copied_declarations){const donor=input.pool[sha(c.donor)];const found=D(source,c.name).declaration;check("Copied whole donor held "+c.name,!!donor);check("Copied literal declaration "+c.name,found===c.body&&D(donor.body,c.name).declaration===c.body);}
    check("18 interface topics",map.manual_topics.length===18);
    check("Fourteen complete profile groups",map.result_groups.length===14&&splitTop(map.new_output,"∧").length===14);
    check("Exact nested retained profile",current.proof.includes("hWhole.1.1.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK"));
    check("Exact retained four-row projection",current.proof.includes("(hWhole.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK).2.1"));
    check("Following room derived",current.proof.includes("q14_no_fourteen_indices L i hKRoom")&&current.proof.includes("⟨hMLe,hMPos,hM1,hM2,hM3,hM4,hMPred⟩"));
    check("Every selected column domain",["a (L+1) (i+12) ha hM1","e (L+2) (i+12) he hM2","d (L+3) (i+12) hd hM3","u (L+3) (i+12) hu hM3","r (L+3) (i+12) hr hM3","q (L+3) (i+12) hq hM3","s (L+4) (i+12) hs hM4","v (L+4) (i+12) hv hM4"].every(x=>current.proof.includes("column_constraints "+x)));
    check("K row uses S11",current.proof.includes("(q (i+11)) (s (i+11)) hFour hSK11"));
    check("Exact D U K port join",current.proof.includes("hKRow.1 hKRow.2.1 hKRow.2.2.1 hDUR.1 hDUR.2"));
    check("Both A predecessor phases",current.proof.includes("rcases hAK with hLow | hHigh")&&current.proof.includes("q14_no_fourteen_a_cancel"));
    check("A ordinary upper projection",current.proof.includes("hAc.2.2.2.1 hAc.2.2.2.2.2.2.1 hAMap"));
    check("E current and previous reflected inlets",current.proof.includes("hE9.2.2.2.trans hKRow.1")&&current.proof.includes("hE9.2.2.1,hE9.2.2.2,hKRow.1"));
    check("Exact E D relation",current.proof.includes("q14_eleven_e_d")&&current.proof.includes("[ScalarColumn,hE9.2.1,hEBackM] using hEc")&&current.proof.includes("hEUpper hEMap"));
    check("D low map preserves current zero",current.proof.includes("[hNextLow.1,hDP.1,Nat.add_zero,Nat.zero_add,Nat.add_assoc]"));
    check("U R upper bounds use reflected upper",current.proof.includes("hUc.2.2.2.2.2.2.2.2")&&current.proof.includes("hRc.2.2.2.2.2.2.2.2"));
    check("U R next-low bounds use ordinary lower",current.proof.includes("[hNextLow.2,Nat.add_zero] using hUc.2.2.2.2.2.1")&&current.proof.includes("[hRP.1,Nat.add_zero] using hRc.2.2.2.2.2.1"));
    check("Doubling chain retains next bits",current.proof.includes("hDc.2.2.2.2.1 hDM.2")&&current.proof.includes("hUc.2.2.2.2.1 hURExact")&&current.proof.includes("hRc.2.2.2.2.1 hRQExact"));
    check("D2 U4 bounds from exact maps",current.proof.includes("(backCarry u (L+3) (i+13)) hRUpper hURExact")&&current.proof.includes("(backCarry d (L+3) (i+13)) hUFour hDM.2"));
    check("Growing Q exact previous and current ports",current.proof.includes("[hMPred,hKRow.2.2.2,hQP.1,hQP.2,Nat.add_assoc]"));
    check("Guard normalized with current S1 V0",current.proof.includes("[hSP.2.1,hVLow.1,Nat.zero_add] using hGuardM"));
    check("Q S range precedes guard cut",current.proof.indexOf("have hQSProfile")<current.proof.indexOf("have hGuardM'")&&current.proof.indexOf("have hGuardM'")<current.proof.indexOf("have hSValues"));
    check("Twelve exact necessary rows",JSON.stringify(map.surviving_rows)===JSON.stringify([[0,0,0,0,4],[0,0,0,1,5],[0,0,1,2,6],[0,1,2,5,9],[0,1,3,6,10],[0,1,3,7,11],[1,2,4,9,4],[1,2,5,10,5],[1,2,5,11,6],[1,3,7,14,9],[1,3,7,15,10],[2,4,8,16,11]]));
    check("A phases use exact reflected windows",current.proof.includes("hAc.2.2.2.2.2.2.2.1 hAc.2.2.2.2.2.2.2.2")&&current.proof.includes("[hEDValues.2.1] using hAMap"));
    const sv=D(source,"q14_eleven_s_v"),v9=D(source,"q14_eleven_v_nine_source");
    check("S9 corrected current-inlet phase",norm(sv.result).includes("s=9 ∧ v=9 ∧ c=1 ∧ b=0 ∧ n=0")&&!norm(sv.result).includes("s=9 ∧ v=8"));
    check("V9 retains both S4 and S9",norm(v9.result)==="(s=4 ∨ s=9) ∧ n=0");
    check("V9 port join uses complete guard disjunction",current.proof.includes("(hGuardSpecial hSource.1) hSource.2"));
    check("Inherited S11 tail retained",current.proof.includes("hGuardTail (Or.inr hSK11)"));
    check("Only M weak room in new output",map.new_output.startsWith("i+12≤L ∧")&&map.positions.strict_M_room==="NOT_ASSUMED_OR_DERIVED");
    check("Seven actual row maps",map.actual_maps.length===7&&map.actual_maps.every(x=>norm(current.result).includes(norm(x))));
    check("Current S inlet retained in exact map",norm(current.proof).includes("2*s (i+12)+1+backCarry s (L+4) (i+13)"));
    check("No public automation",!/\b(?:omega|aesop|decide|native_decide)\b/.test(current.proof));
    check("No unproved source terms",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(uncomment(source)));
    check("No unproved audit terms",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(uncomment(audit)));
    check("Audit imports only new module",JSON.stringify(Array.from(audit.matchAll(/^import (.+)$/gm),m=>m[1]))===JSON.stringify([input.module]));
    const numbered=audit.replace(/^example\b/gm,(()=>{let n=0;return()=>"theorem audit"+n++;})());
    check("Nine full audit applications",Array.from(audit.matchAll(/^example\b/gm)).length===9&&map.full_audit_applications.length===9);
    for(let i=0;i<9;i++){const actual=D(numbered,"audit"+i),expected=map.full_audit_applications[i];check("Audit full header "+(63+i),actual.header===expected.header&&actual.args.length===63+i);check("Audit full result "+(63+i),actual.result===expected.result);check("Audit ordered application "+(63+i),norm(actual.proof)===norm("by exact "+expected.call));}
    check("Public source query present",source.includes("#print axioms "+input.endpoint));
    check("Audit public query present",audit.includes("#print axioms "+input.module+"."+input.endpoint));
    check("Creation inverse exact counts",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.pooled_bodies===3);
    for(const pair of inv.pairs){let running=inv.pool[sha(pair.before)].body;const original=running;for(const stage of pair.stages){check("Creation stage input "+pair.role,sha(pair.before)===stage.before&&inv.pool[stage.before].body===running);for(const p of [...stage.positions].sort((a,b)=>b.before_start-a.before_start)){check("Creation removed bytes "+pair.role,running.slice(p.before_start,p.before_start+p.removed.length)===p.removed);running=running.slice(0,p.before_start)+p.inserted+running.slice(p.before_start+p.removed.length);}check("Creation forward "+pair.role,running===inv.pool[stage.after].body);let reverse=running;for(const p of [...stage.positions].sort((a,b)=>b.after_start-a.after_start)){check("Creation inserted bytes "+pair.role,reverse.slice(p.after_start,p.after_start+p.inserted.length)===p.inserted);reverse=reverse.slice(0,p.after_start)+p.removed+reverse.slice(p.after_start+p.inserted.length);}check("Creation reverse "+pair.role,reverse===original);}check("Selected inverse endpoint "+pair.role,running===body(pair.role)&&sha(pair.after)===input.refs[pair.role]);}
    check("Closed parent receipts reused",input.closed_ancestor_reuse.native_replays===0&&input.closed_ancestor_reuse.source_gate_replays===0);
    check("Late parent author externally bound",sha(map.parent.author_index)===input.refs.parent_author_index&&sha(map.parent.author_review)===input.refs.parent_author_review&&first.parent.author.includes("pending at creation")&&map.late_parent_author_binding.preserve_first_annotation===true);
    const prep=JSON.parse(body("helper_correction")),prepBefore=prep.pool[sha(prep.before)].body,prepAfter=prep.pool[sha(prep.after)].body;
    check("Manual correction precedes first pair",prep.first_complete_pair_created===false&&prep.source_comparison_invocations===0&&prep.native_invocations===0);
    check("Manual correction one exact position",prep.positions.length===1);
    for(const [id,x]of Object.entries(prep.pool)){const got=U.rawIdentity(U.utf8Encode(x.body));check("Whole semantic correction body "+id,got.computed_git_blob===id&&got.bytes===x.record.bytes&&got.sha256===x.record.sha256);}
    let changed=prepBefore;for(const p of [...prep.positions].sort((a,b)=>b.before_start-a.before_start)){check("Semantic correction removed span",changed.slice(p.before_start,p.before_start+p.removed.length)===p.removed);changed=changed.slice(0,p.before_start)+p.inserted+changed.slice(p.before_start+p.removed.length);}check("Semantic correction forward",changed===prepAfter);
    let reversed=prepAfter;for(const p of [...prep.positions].sort((a,b)=>b.after_start-a.after_start)){check("Semantic correction inserted span",reversed.slice(p.after_start,p.after_start+p.inserted.length)===p.inserted);reversed=reversed.slice(0,p.after_start)+p.removed+reversed.slice(p.after_start+p.inserted.length);}check("Semantic correction reverse",reversed===prepBefore);
    check("Original incorrect phase preserved",norm(D(prepBefore,"q14_eleven_s_v").result).includes("s=9 ∧ v=8"));
    for(const h of map.new_scalar_helpers)check("Selected helper equals corrected preparation "+h.name,D(source,h.name).declaration===D(prepAfter,h.name).declaration);
    check("No selected correction after first complete",map.source_corrections_after_first_complete===0);
    return{schema:"p196-q14-eleven-following-source-check-result-v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,source_only:true,lean_invocations:0,native_invocations:0,ancestor_gate_replays:0};
  }catch(error){return{schema:"p196-q14-eleven-following-source-check-result-v1",status:"ERROR",error:String(error),count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,prefix_returned:true,source_only:true,lean_invocations:0,native_invocations:0,ancestor_gate_replays:0};}
}
