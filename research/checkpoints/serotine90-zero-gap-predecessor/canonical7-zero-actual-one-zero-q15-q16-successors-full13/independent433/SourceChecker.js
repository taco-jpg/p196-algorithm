function checkActualQ15Q16Independent433(J,U){
 const checks=[];
 const check=(label,ok,detail=null)=>{checks.push({label,pass:!!ok,detail});return !!ok;};
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const I=J.author_input;
 check("independent input schema",J.schema==="p196-433-actual13-q15-q16-independent-source-input-v1");
 check("exact whole authored input",same(identity(JSON.stringify(I,null,2)+"\n"),J.author_input_record));
 check("307 complete source bodies",Object.keys(I.pool).length===307);
 for(const [sha,w]of Object.entries(I.pool))check("whole source body "+sha,typeof w.body==="string"&&sha===w.record.computed_git_blob&&same(identity(w.body),w.record));
 for(const [role,w]of Object.entries(J.external))check("whole external body "+role,same(identity(w.body),w.record));
 const get=role=>I.pool[I.roles[role]].body;
 const obj=role=>JSON.parse(get(role));
 const ext=role=>JSON.parse(J.external[role].body);
 const A=ext("author_index"),AR=ext("author_review"),AC=ext("author_checks"),PI=ext("parent_peer_index"),PR=ext("parent_peer_review");
 check("selected source pin",I.roles.source==="a4fcebefdc18d47ccc851a794c20f2037465d500");
 check("selected audit pin",I.roles.audit==="0417fce2aa87ffcd7f36aa9de83f7c41f01138cb");
 check("author source and audit unchanged",same(A.selected.source,I.pool[I.roles.source].record)&&same(A.selected.audit,I.pool[I.roles.audit].record));
 check("read-only author519 result",AC.check_count===519&&AC.passed===519&&AC.failed===0&&AR.comparison.entry_invocations===1&&AR.comparison.source_changes===0);
 check("late parent peer598",PR.status==="PASS_INDEPENDENT_SOURCE598_MANUAL15_NATIVE_PENDING");
 check("late parent source binding",same(PR.selected.source,I.pool[I.roles.parent_source].record)&&same(PR.selected.audit,I.pool[I.roles.parent_audit].record));
 check("late parent index binds report",same(PI.review,J.external.parent_peer_review.record));
 check("frozen parent annotation retained",AR.dependencies.actual_parent.independent_review.includes("before this packet freeze")&&get("source").includes("pending at this\ncreation boundary"));
 check("author pending labels remain historical",A.first_complete_pending_labels_preserved===true&&AR.history_qualification.first_complete_Q15_pending_retained===true);
 for(const q of ["q15","q16"]){
  const peer=obj(q+"_peer_review"),ind=obj(q+"_peer_index");
  check(q+" closed source peer retained",typeof peer.status==="string"&&/PASS/.test(peer.status));
  check(q+" complete selected source join",JSON.stringify(peer).includes(I.roles[q+"_source"])&&JSON.stringify(ind).includes(I.roles[q+"_source"]));
 }
 const ap=Function(get("actual_parser")+";return declaration;")();
 const rp=Function(get("raw_parser")+";return parseDH16Declaration;")();
 const L=Function(get("lexical")+";return q14ThreeLexical437;")()();
 const canon=s=>L.strip(s).replace(/\s+/g,"");
 const equal=(a,b)=>canon(a)===canon(b);
 const a=ap(get("source"),I.endpoint),p=ap(get("parent_source"),I.parent_endpoint);
 const q15=rp(get("q15_source"),I.q15_endpoint),q16=rp(get("q16_source"),I.q16_endpoint);
 const M=obj("map"),PM=obj("parent_map");
 const marker="v 11=9 → q 14=9 →";
 function payload(s){const k=s.indexOf(marker);if(k<0||s.indexOf(marker,k+marker.length)>=0)throw Error("actual result marker");return{prefix:s.slice(0,k+marker.length),body:s.slice(k+marker.length).trim()};}
 function proj(s,path){for(const k of path){const v=L.split(s,"∧");if(v.length<2)throw Error("invalid conjunction projection");s=k===1?v[0]:v.slice(1).join(" ∧ ");}return L.strip(s);}
 function applied(s,n){const v=L.split(s,"→");if(v.length<=n)throw Error("invalid implication projection");return{args:v.slice(0,n),result:v.slice(n).join(" → ")};}
 function converted(s){return s.replace(/\(L\+4\)/g,"(N+1)").replace(/\(L\+3\)/g,"N").replace(/\(L\+2\)/g,"(W+2)").replace(/\(L\+1\)/g,"(W+1)").replace(/\(i\+(\d+)\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\+(\d+)\b/g,(_,n)=>String(10+Number(n))).replace(/\bL\b/g,"W").replace(/\bi\b/g,"10").replace(/\bf\b/g,"ff");}
 const aa=payload(a.result),pp=payload(p.result),outer=L.split(aa.body,"∧"),newBranch=L.strip(outer[1]),branch=applied(newBranch,4),both=L.split(branch.result,"∧");
 const b15=applied(both[0],1),b16=applied(both[1],1),g15=L.split(b15.result,"∧"),g16=L.split(b16.result,"∧");
 const raw15=applied(L.split(q15.result,"∧").at(-1),4),raw16=applied(L.split(q16.result,"∧").at(-1),4);
 const raw15actual=converted(raw15.result),raw16actual=converted(raw16.result);
 check("literal seven named caller binders",a.header===p.header&&JSON.stringify(a.args)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]));
 check("literal original six arrows and SAME let frame",aa.prefix===pp.prefix);
 check("exact two top-level result conjuncts",outer.length===2);
 check("entire c216 payload retained",equal(outer[0],pp.body));
 check("same original13 header map",M.original_actual_header===a.header);
 check("new returned conditions SH SK DT RT",JSON.stringify(branch.args.map(canon))===JSON.stringify(["s14=1","s15=0","d17=17","r17=8"]));
 check("two returned Q branches",both.length===2&&equal(b15.args[0],"q 18=15")&&equal(b16.args[0],"q 18=16"));
 check("Q15 raw63",q15.args.length===63);
 check("Q16 raw63",q16.args.length===63);
 check("literal two raw headers",q15.header===q16.header);
 check("raw Q15 returned inlet order",raw15.args.map(converted).map(canon).join("|")===["d17=17","r17=8",canon("_root_.Direct196Nongrowth.DoubleLowGuard (s 17) (carry s 17+backCarry s (N+1) 18) (carry v 17+backCarry v (N+1) 18)"),"q18=15"].join("|"));
 check("raw Q16 returned inlet order",raw16.args.map(converted).map(canon).join("|")===["d17=17","r17=8",canon("_root_.Direct196Nongrowth.DoubleLowGuard (s 17) (carry s 17+backCarry s (N+1) 18) (carry v 17+backCarry v (N+1) 18)"),"q18=16"].join("|"));
 check("whole Q15 profile retained",equal(g15[0],raw15actual));
 check("whole Q16 profile retained",equal(g16[0],raw16actual));
 const rawg15=L.split(raw15actual,"∧"),rawg16=L.split(raw16actual,"∧");
 check("Q15 thirteen whole groups",rawg15.length===13&&g15.length===3);
 check("Q16 eleven whole groups",rawg16.length===11&&g16.length===6);
 rawg15.forEach((x,k)=>check("Q15 complete group "+(k+1),equal(x,L.split(g15[0],"∧")[k])));
 rawg16.forEach((x,k)=>check("Q16 complete group "+(k+1),equal(x,L.split(g16[0],"∧")[k])));
 const rows="(d 19=9 ∧ u 19=9 ∧ r 19=18 ∧ q 19=17 ∧ s 19=14) ∨ (d 19=9 ∧ u 19=9 ∧ r 19=18 ∧ q 19=18 ∧ s 19=15) ∨ (d 19=12 ∧ u 19=4 ∧ r 19=9 ∧ q 19=0 ∧ s 19=6) ∨ (d 19=12 ∧ u 19=5 ∧ r 19=11 ∧ q 19=3 ∧ s 19=9) ∨ (d 19=12 ∧ u 19=5 ∧ r 19=11 ∧ q 19=4 ∧ s 19=10)";
 const guardClass="(s 19=9 ∨ s 19=10 ∨ s 19=14 ∨ s 19=15) ∨ (s 19=6 ∧ 2*backCarry s (N+1) 20+backCarry v (N+1) 20≤2)";
 const guard19="_root_.Direct196Nongrowth.DoubleLowGuard (s 19) (carry s 19+backCarry s (N+1) 20) (carry v 19+backCarry v (N+1) 20)";
 check("five exact Q15 rows",equal(g15[1],rows));
 check("Q15 full guarded classification",equal(g15[2],guardClass));
 check("Q15 iff applies exact SAME guard19",equal(L.split(rawg15[12],"↔")[0],guard19)&&equal(L.split(rawg15[12],"↔")[1],guardClass));
 const q16extra=["backCarry q N 19=0","backCarry q N 20=0","s 19=6","v 19=13+backCarry s (N+1) 20","2*backCarry s (N+1) 20+backCarry v (N+1) 20≤2"];
 q16extra.forEach((x,k)=>check("Q16 additional exact result "+(k+1),equal(g16[k+1],x)));
 check("Q16 iff applies exact SAME guard19",equal(L.split(rawg16[10],"↔")[0],guard19)&&equal(L.split(rawg16[10],"↔")[1],q16extra[0]+" ∧ "+q16extra[4]));
 check("Q16 reflected Q equality orientation",equal(proj(raw16actual,[2,2,2,2,2,2,1,2,2,2]),"backCarry q N 20=backCarry q N 19"));
 check("Q16 S value projection",equal(proj(raw16actual,[2,2,1,1]),"s 19=6+backCarry q N 19"));
 check("Q16 V value projection",equal(proj(raw16actual,[2,2,1,2,1]),"v 19=13+2*backCarry q N 19+backCarry s (N+1) 20"));
 check("Q16 both E phases retained",canon(rawg16[8]).includes("e19=5")&&canon(rawg16[8]).includes("e19=14"));
 check("Q15 three correlated E phases retained",[5,14,8].every(n=>canon(rawg15[4]).includes("e19="+n)));
 check("raw19<=W retained without new strict room",equal(rawg15[0],"19≤W")&&equal(rawg16[0],"19≤W"));
 const pBranch=applied(proj(pp.body,[1,2]),2),pRoom=applied(proj(pBranch.result,[1,1,2]),1),pGuard=applied(proj(pp.body,[2]),4);
 check("parent room branch inputs",pBranch.args.map(canon).join("|")==="s14=1|s15=0"&&equal(pRoom.args[0],"d 17=17"));
 check("parent room exact projection",equal(proj(pRoom.result,[1]),"18<W"));
 check("parent guard19 exact projection",pGuard.args.map(canon).join("|")==="s14=1|s15=0|d17=17|r17=8"&&equal(proj(pGuard.result,[1]),guard19));
 const frame=s=>s.slice(0,s.indexOf("  have hWholeActual")).trim();
 check("whole literal actual proof prefix",frame(a.proof)===frame(p.proof));
 const helpers=["scalar_actual_zero_room","scalar_guard_sixteen","scalar_guard_low_one","scalar_actual_guard_thirteen","scalar_actual_guards_fourteen_fifteen","scalar_nine_ten_eleven_low","scalar_actual_guard_seventeen"];
 for(const name of helpers)check("literal helper "+name,rp(get("source"),name).declaration===rp(get("parent_source"),name).declaration);
 check("exact eight private helpers",[...get("source").matchAll(/^private theorem /gm)].length===8);
 const nh=rp(get("source"),"scalar_q15_guarded_rows"),groups=L.atoms(nh.header),capital=s=>s.replace(/\bd 19\b/g,"D").replace(/\bu 19\b/g,"U").replace(/\br 19\b/g,"R").replace(/\bq 19\b/g,"Q").replace(/\bs 19\b/g,"S");
 check("new helper five Nat values",groups[0]==="(D U R Q S : Nat)"&&nh.args.length===7);
 check("new helper exact seven source rows",equal(L.strip(groups[1]).slice(L.strip(groups[1]).indexOf(":")+1),capital(rawg15[3])));
 check("new helper exact five target rows",equal(nh.result,capital(rows)));
 check("new helper explicit row split",nh.proof.includes("rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7"));
 check("new helper two private solver branches",(nh.proof.match(/\bomega\b/g)||[]).length===2&&nh.proof.includes("h4.2.2.2.2")&&nh.proof.includes("h5.2.2.2.2"));
 const fq15=I.q15_module+"."+I.q15_endpoint,fq16=I.q16_module+"."+I.q16_endpoint,parentfq=I.parent_module+"."+I.parent_endpoint;
 const operands15=L.call(a.proof,fq15,"  have hQSixteen"),operands16=L.call(a.proof,fq16,"  intro hDT");
 const parentOperands=L.call(a.proof,parentfq,"  refine");
 check("literal original15 parent call",parentOperands.join(" ")==="t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional");
 check("each new call has63 operands",operands15.length===63&&operands16.length===63&&PM.raw_operands.length===63);
 for(let k=0;k<63;k++){
  const old=PM.raw_operands[k],m=M.raw_operands[k];
  check("Q15 operand "+(k+1),q15.args[k]===old.name&&equal(operands15[k],old.term)&&m.name===old.name&&equal(m.term,old.term));
  check("Q16 operand "+(k+1),q16.args[k]===old.name&&equal(operands16[k],old.term));
 }
 check("exact selected imports",JSON.stringify(get("source").match(/^import .+$/gm))===JSON.stringify([I.parent_module,I.q15_module,I.q16_module].map(x=>"import "+x)));
 check("new supplier endpoint occurrence once each",a.proof.split(fq15).length===2&&a.proof.split(fq16).length===2);
 check("public proof has no solver or unfolding",!/\b(omega|simp_all|aesop|native_decide|unfold)\b/.test(a.proof));
 for(const [label,needle]of[
  ["room projection","have hParentBranch := hWholeActual.1.2 hSHOne hSKZero"],
  ["guard19 reuse","(hWholeActual.2 hSHOne hSKZero hDT hRT).1"],
  ["Q15 guard mp","h15.2.2.2.2.2.2.2.2.2.2.2.2.mp hGuardY"],
  ["Q15 row projection","h15.2.2.2.1 hAllowed"],
  ["Q15 classification retained","hClass⟩"],
  ["Q16 guard mp","h16.2.2.2.2.2.2.2.2.2.2.mp hGuardY"],
  ["Q16 equality trans","h16.2.2.2.2.2.2.1.2.2.2.trans hBQ"],
  ["Q16 output assembly","exact ⟨h16,hBQ,hNextBQ,hSY,hVY,hGuardClass.2⟩"]
 ])check(label+" proof join",a.proof.includes(needle));
 const audit=get("audit"),matches=[...audit.matchAll(/^example\b/gm)],examples=matches.map((m,k)=>{
  const end=matches[k+1]?.index??audit.indexOf("#print",m.index),segment=audit.slice(m.index,end).replace(/\/--[\s\S]*?-\//g,"");
  return ap(segment.replace(/^example\b/,"theorem peer_example_"+k),"peer_example_"+k);
 });
 check("six complete audit examples",examples.length===6);
 const expectedResults=[a.result,a.result,aa.prefix+"\n"+newBranch,aa.prefix+"\n"+newBranch,
 aa.prefix+"\n s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=15 → "+b15.result,
 aa.prefix+"\n s 14=1 → s 15=0 → d 17=17 → r 17=8 → q 18=16 → "+b16.result];
 const fq=I.module+"."+I.endpoint,arities=[13,15,17,19,20,20];
 for(let k=0;k<examples.length;k++){
  const ex=examples[k],at=ex.proof.indexOf(fq)+fq.length,tail=ex.proof.slice(at),end=tail.indexOf("\n  exact "),terms=L.atoms(end<0?tail:tail.slice(0,end));
  check("audit"+(k+1)+" original header",ex.header===a.header);
  check("audit"+(k+1)+" full literal result",equal(ex.result,expectedResults[k]));
  check("audit"+(k+1)+" original endpoint call",terms.join(" ")===(k===0?"t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11":"t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional"));
  const branchArgs=(ex.proof.match(/^\s*intro hVNine[^\n]*/m)||[""])[0].trim().split(/\s+/).slice(1);
  check("audit"+(k+1)+" full application arity",13+branchArgs.length===arities[k]);
 }
 check("audit17 exact projection",examples[2].proof.includes("exact hActual.2 hSHOne hSKZero"));
 check("audit19 exact projection",examples[3].proof.includes("exact hActual.2 hSHOne hSKZero hDT hRT"));
 check("audit Q15 exact projection",examples[4].proof.includes("exact (hActual.2 hSHOne hSKZero hDT hRT).1 hQX"));
 check("audit Q16 exact projection",examples[5].proof.includes("exact (hActual.2 hSHOne hSKZero hDT hRT).2 hQX"));
 check("audit imports selected module",audit.startsWith("import "+I.module+"\n"));
 check("one qualified audit axiom query",(audit.match(/^#print axioms /gm)||[]).length===1&&audit.trim().endsWith("#print axioms "+fq));
 check("source query status remains unobserved",!/^#print/m.test(get("source"))&&I.observed_axioms===null);
 check("no source placeholders",!/\b(sorry|admit|native_decide|axiom)\b/.test(get("source").replace(/\/-[\s\S]*?-\//g,"")));
 for(const role of ["creation","donor_inverse"]){
  const V=obj(role);for(const [sha,w]of Object.entries(V.pool))check(role+" complete inverse body "+sha,sha===w.record.computed_git_blob&&same(identity(w.body),w.record));
  let stages=0,positions=0;
  for(const pair of V.pairs){
   let body=V.pool[pair.before.computed_git_blob].body;
   for(const stage of pair.stages){
    const before=V.pool[stage.before.computed_git_blob].body,after=V.pool[stage.after.computed_git_blob].body;
    let forward=before,reverse=after,ok=body===before;stages++;
    for(const z of stage.spans){ok=ok&&before.slice(z.before_start,z.before_start+z.removed.length)===z.removed&&after.slice(z.after_start,z.after_start+z.inserted.length)===z.inserted;positions++;}
    for(const z of [...stage.spans].sort((a,b)=>b.before_start-a.before_start))forward=forward.slice(0,z.before_start)+z.inserted+forward.slice(z.before_start+z.removed.length);
    for(const z of [...stage.spans].sort((a,b)=>b.after_start-a.after_start))reverse=reverse.slice(0,z.after_start)+z.removed+reverse.slice(z.after_start+z.inserted.length);
    check(role+" reversible "+pair.role+"/"+stage.name,ok&&forward===after&&reverse===before);
    body=after;
   }
   check(role+" endpoint "+pair.role,body===V.pool[pair.after.computed_git_blob].body&&same(pair.after,I.selected[pair.role]));
  }
  const want=role==="creation"?{pairs:2,stages:2,positions:2,complete_bodies:3}:{pairs:2,stages:6,positions:6,complete_bodies:8};
  check(role+" exact counts",V.pairs.length===want.pairs&&stages===want.stages&&positions===want.positions&&Object.keys(V.pool).length===want.complete_bodies&&JSON.stringify(V.counts)===JSON.stringify(want));
 }
 check("whole author history retained",obj("history").source_versions===1&&obj("history").source_edits_after_firstcomplete===0);
 check("reset history has no source dispatch",obj("recovery").incident.source_comparison_invocations===0&&obj("recovery").recovered_metadata.length===5);
 check("independent source only",Object.values(J.operations).every(v=>v===0)&&J.new_comparison_invocations_before_intent===0);
 check("sixteen complete manual topics",J.manual_topics.length===16);
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196-433-actual13-q15-q16-independent-checks-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_NATIVE_PENDING",selected:I.selected,author_input:J.author_input_record,checks,check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,manual_topics:J.manual_topics.length,whole_body_count:Object.keys(I.pool).length,source_changes:0,qualification:"New independent text/byte/interface comparison only; manual mathematical findings accompany it. No Lean/native, author/ancestor gate, fixture or finite search.",operations:J.operations,native_result:null};
}
