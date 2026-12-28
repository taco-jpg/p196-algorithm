function checkQ14RNotNineSource451(input,U,D){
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
    check("Same six returned conditions",(function noFourteenConditionsAgree(first,map,parentResult){
  const norm=s=>s.replace(/\s+/g," ").trim();
  function bare(s){s=norm(s);for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
  function split(s,sep){s=bare(s);const out=[];let depth=0,start=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(depth===0&&s[i]===sep){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;}
  const names=["DT17","RT8","guardT","QX14","guardZ","guardK"],outer=split(parentResult,"∧"),chain=split(outer.at(-1),"→"),actual=split(map.conditional,"→");
  return{names,recorded_names:first.returned_conditions,literal_types:map.returned_conditions,parent_conditions:chain.slice(0,6),new_conditions:actual.slice(0,6),parent_chain_length:chain.length,new_chain_length:actual.length,matches:JSON.stringify(first.returned_conditions)===JSON.stringify(names)&&map.returned_conditions.length===6&&chain.length===7&&actual.length===7&&map.returned_conditions.every((c,i)=>bare(c)===bare(chain[i])&&bare(c)===bare(actual[i]))};
})(first,map,parent.result).matches);
    check("Returned introduction preserves order",current.proof.includes("intro hDT hRT hGuardT hQX hGuardZ hGuardK"));
    check("New conditional is unchanged",norm(current.result).endsWith("("+norm(map.conditional)+")"));
    check("No new caller hypotheses",map.new_caller_hypotheses.length===0);
    check("4 new helpers",map.new_scalar_helpers.length===4);
    for(const h of map.new_scalar_helpers){const got=D(source,h.name);const count=Array.from(got.header.matchAll(/\(([^():]+)\s*:\s*Nat\s*\)/g)).reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);check("New helper exact "+h.name,got.declaration===h.body);check("New helper bounded "+h.name,count===h.nat_argument_count&&count<=5);check("New helper assessment "+h.name,typeof h.assessment==="string"&&h.assessment.length>0);}
    check("10 copied declarations",map.copied_declarations.length===10);
    for(const c of map.copied_declarations){const donor=input.pool[sha(c.donor)];const found=D(source,c.name).declaration;check("Copied whole donor held "+c.name,!!donor);check("Copied literal declaration "+c.name,found===c.body&&D(donor.body,c.name).declaration===c.body);}
    check("12 interface topics",map.manual_topics.length===12);
    check("Following domains derived",current.proof.includes("q14_no_fourteen_indices L i hKRoom")&&current.proof.includes("(i+12) ha hM1")&&current.proof.includes("(i+12) he hM2")&&current.proof.includes("(i+12) hd hM3"));
    check("Both A phases retained",current.proof.includes("rcases hAK with hLow | hHigh")&&current.proof.includes("q14_no_fourteen_a_cancel"));
    check("A ordinary upper projection",current.proof.includes("hAc.2.2.2.1 hAc.2.2.2.2.2.2.1 hAMap"));
    check("E current low and reflected phase",current.proof.includes("hE9.2.1,hE9.2.2.1,hE9.2.2.2")&&current.proof.includes("e (i+12)+10+d (i+11)"));
    check("Whole Q14third profile projection",current.proof.includes("hWhole.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK"));
    check("Whole five-row result projection",current.proof.includes("(hWhole.2 hDT hRT hGuardT hQX hGuardZ hGuardK).2.1"));
    check("Exact assumed R9 branch",current.proof.includes("have hRNotNine : r (i+11)≠9 := by")&&current.proof.includes("intro hR9")&&current.proof.includes("hFive hR9"));
    check("D1 U4 reflected-back join",current.proof.includes("(backCarry d (L+3) (i+12)) hRow.1 hRow.2 hDUR.1"));
    check("Exact E reflected-one constraint",current.proof.includes("[ScalarColumn,hE9.2.1,hE9.2.2.2,hRow.1,Nat.add_assoc] using hEc"));
    check("D small copied lemma and map",current.proof.includes("q14_no_fourteen_e_one_d_small")&&current.proof.includes("hEUpper (by simpa only [hRow.1,Nat.add_assoc] using hEMap)"));
    check("Exact D reflected lower projection",current.proof.includes("simpa only [hBD,Nat.mul_one] using hDc.2.2.2.2.2.2.2.1"));
    check("Exact D next-reflected bit projection",current.proof.includes("hDSmall hDc.2.2.2.2.1 hDLower"));
    check("Complete contradiction helper",current.proof.includes("exact q14_no_r_nine_small_conflict (d (i+12))")&&current.proof.includes("(backCarry d (L+3) (i+13))"));
    check("Four exact surviving rows",JSON.stringify(map.surviving_rows)===JSON.stringify([[0,2,4,9,6],[0,2,5,11,9],[0,2,5,12,10],[1,3,6,13,11]]));
    check("New R-not-nine conclusion",map.new_output.startsWith("r (i+11)≠9 ∧")&&current.proof.includes("exact ⟨hRNotNine,hFour⟩"));
    check("S6 uniquely selects first row",map.new_output.includes("s (i+11)=6 → d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9"));
    check("No new guardM in conditional",!map.returned_conditions.join(" ").includes("DoubleLowGuard (s (i+12))"));
    check("No public automation",!/\b(?:omega|aesop|decide|native_decide)\b/.test(current.proof));
    check("No unproved source terms",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(uncomment(source)));
    check("No unproved audit terms",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(uncomment(audit)));
    check("Audit imports only new module",JSON.stringify(Array.from(audit.matchAll(/^import (.+)$/gm),m=>m[1]))===JSON.stringify([input.module]));
    const numbered=audit.replace(/^example\b/gm,(()=>{let n=0;return()=>"theorem audit"+n++;})());
    check("Seven full audit applications",Array.from(audit.matchAll(/^example\b/gm)).length===7&&map.full_audit_applications.length===7);
    for(let i=0;i<7;i++){const actual=D(numbered,"audit"+i),expected=map.full_audit_applications[i];check("Audit full header "+(63+i),actual.header===expected.header&&actual.args.length===63+i);check("Audit full result "+(63+i),actual.result===expected.result);check("Audit ordered application "+(63+i),norm(actual.proof)===norm("by exact "+expected.call));}
    check("Public source query present",source.includes("#print axioms "+input.endpoint));
    check("Audit public query present",audit.includes("#print axioms "+input.module+"."+input.endpoint));
    check("Creation inverse exact counts",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.pooled_bodies===3);
    for(const pair of inv.pairs){let running=inv.pool[sha(pair.before)].body;const original=running;for(const stage of pair.stages){check("Creation stage input "+pair.role,sha(pair.before)===stage.before&&inv.pool[stage.before].body===running);for(const p of [...stage.positions].sort((a,b)=>b.before_start-a.before_start)){check("Creation removed bytes "+pair.role,running.slice(p.before_start,p.before_start+p.removed.length)===p.removed);running=running.slice(0,p.before_start)+p.inserted+running.slice(p.before_start+p.removed.length);}check("Creation forward "+pair.role,running===inv.pool[stage.after].body);let reverse=running;for(const p of [...stage.positions].sort((a,b)=>b.after_start-a.after_start)){check("Creation inserted bytes "+pair.role,reverse.slice(p.after_start,p.after_start+p.inserted.length)===p.inserted);reverse=reverse.slice(0,p.after_start)+p.removed+reverse.slice(p.after_start+p.inserted.length);}check("Creation reverse "+pair.role,reverse===original);}check("Selected inverse endpoint "+pair.role,running===body(pair.role)&&sha(pair.after)===input.refs[pair.role]);}
    check("Closed parent receipts reused",input.closed_ancestor_reuse.native_replays===0&&input.closed_ancestor_reuse.source_gate_replays===0);
    check("Late peer externally bound",sha(map.parent.peer_index)===input.refs.parent_peer_index&&sha(map.parent.peer_review)===input.refs.parent_peer_review&&first.parent.peer.includes("in progress")&&map.late_parent_peer_binding.preserve_first_annotation===true);
    return{schema:"p196-q14-r-not-nine-source-check-result-v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,source_only:true,lean_invocations:0,native_invocations:0,ancestor_gate_replays:0};
  }catch(error){return{schema:"p196-q14-r-not-nine-source-check-result-v1",status:"ERROR",error:String(error),count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,prefix_returned:true,source_only:true,lean_invocations:0,native_invocations:0,ancestor_gate_replays:0};}
}
