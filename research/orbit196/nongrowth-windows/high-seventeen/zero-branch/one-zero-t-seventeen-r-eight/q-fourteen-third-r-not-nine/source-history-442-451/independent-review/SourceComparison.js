function reviewRNotNineSource436(I,U){
 const checks=[],facts={},ck=(name,pass,detail=null)=>{checks.push({name,pass:pass===true,detail});return pass===true;};
 const brief=x=>typeof x==="string"?x.slice(0,220):x;
 const eq=(name,a,b)=>ck(name,a===b,a===b?null:{actual:brief(a),expected:brief(b)});
 const must=(name,p)=>{if(!ck(name,p))throw Error(name);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const stripComments=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"").trim();
 try{
  must("independent input schema",I.schema==="p196-r-not-nine-independent-complete-input436-v1");
  must("whole author input",same(id(I.author_input.body),I.author_input.record));
  eq("fixed author input locator",I.author_input.record.computed_git_blob,I.expected.author_input);
  const A=JSON.parse(I.author_input.body),E={};
  eq("six complete external wrappers",Object.keys(I.external).length,6);
  for(const[k,w]of Object.entries(I.external)){ck("external whole identity "+k,same(id(w.body),w.record));E[k]=k==="lexical"?null:JSON.parse(w.body);}
  must("manual whole identity",same(id(I.manual_receipt.body),I.manual_receipt.record));
  const M=JSON.parse(I.manual_receipt.body);
  eq("manual topics15",M.topics.length,15);eq("four manual scalar assessments",M.new_helper_assessments.length,4);
  eq("author whole body count16",Object.keys(A.pool).length,16);
  for(const[pin,w]of Object.entries(A.pool)){must("complete body "+pin,typeof w.body==="string");ck("complete identity "+pin,same(id(w.body),w.record)&&w.record.computed_git_blob===pin);}
  const get=k=>{if(!A.pool[A.refs[k]])throw Error("Missing source role "+k);return A.pool[A.refs[k]].body;};
  eq("source selection",A.refs.source,I.expected.source);eq("audit selection",A.refs.audit,I.expected.audit);
  eq("parent selection",A.refs.parent_source,I.expected.parent_source);eq("closed parent peer selection",A.refs.parent_peer_review,I.expected.parent_peer);
  eq("fixed parser","b0fd4806d162a471dda75f282e739c6cc24b5cb8",A.refs.parser);
  eq("fixed lexical","251952b0ae14fbfcc69f52ffee8d84aa61a7220a",I.external.lexical.record.computed_git_blob);
  const parse=Function(get("parser")+";return parseDH16Declaration;")(),lex=Function(I.external.lexical.body+";return q14ThreeLexical437;")()(),{norm,strip,split,call}=lex;
  const S=get("source"),B=get("audit"),PS=get("parent_source"),D=parse(S,A.endpoint),P=parse(PS,A.parent_endpoint),map=JSON.parse(get("map"));
  const ns=s=>norm(strip(s));
  eq("one exact parent import",JSON.stringify([...S.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1])),JSON.stringify([A.parent_module]));
  eq("selected namespace",S.match(/^namespace\s+(\S+)/m)?.[1],A.module);
  eq("one public endpoint",JSON.stringify([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1])),JSON.stringify([A.endpoint]));
  eq("literal original63 header",D.header,P.header);eq("original63 arguments",D.args.length,63);
  eq("map63 names",JSON.stringify(map.ordered_arguments),JSON.stringify(D.args));
  const top=split(D.result,"∧"),pTop=split(P.result,"∧");
  eq("whole parent plus one conditional",top.length,2);eq("complete literal parent result",strip(top[0]),strip(P.result));
  const branch=split(top[1],"→"),pBranch=split(pTop[1],"→");
  eq("six returned conditions plus consequence",branch.length,7);eq("parent six returned conditions",pBranch.length,7);
  for(let j=0;j<6;j++){eq("unchanged returned condition"+(j+1),ns(branch[j]),ns(pBranch[j]));eq("literal map condition"+(j+1),ns(map.returned_conditions[j]),ns(branch[j]));}
  eq("map full63 header",map.literal_header,D.header);eq("map whole result",map.complete_result,D.result);eq("map public proof",norm(map.complete_public_proof),norm(D.proof));
  eq("map conditional consequence",ns(map.conditional),ns(top[1]));eq("map final output",ns(map.new_output),ns(branch[6]));
  const parentArgs=call(D.proof,A.parent_module+"."+A.parent_endpoint,"\n  refine");
  eq("one complete parent63 application",JSON.stringify(parentArgs.map(norm)),JSON.stringify(D.args));
  for(let j=0;j<63;j++)eq("parent ordered operand"+(j+1)+" "+D.args[j],norm(parentArgs[j]),D.args[j]);
  ck("whole parent returned unchanged",norm(D.proof).includes("refine ⟨hWhole, ?_⟩"));
  ck("no public solver",!/\b(?:omega|aesop|linarith|nlinarith|native_decide|simp_all|unfold)\b/.test(stripComments(D.proof)));
  ck("no holes/axiom/admission declaration",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(stripComments(S)));
  ck("no guard at M",!/DoubleLowGuard\s*\(s\s*\(i\+12\)\)/.test(D.header+" "+D.proof));
  ck("no strict M<L assumption or local claim",!/i\+12\s*<\s*L(?!\s*\+)/.test(D.header+" "+D.proof));
  const profile=split(split(pTop[0],"∧").at(-1),"→"),groups=split(profile.at(-1),"∧");
  eq("retained third-column profile13 groups",groups.length,13);eq("only K<L supplies following room",ns(groups[0]),"i+11<L");
  eq("E predecessor/current port quartet",ns(groups[2]),"e (i+11)=9 ∧ carry e (i+12)=1 ∧ backCarry e (L+2) (i+11)=d (i+11) ∧ backCarry e (L+2) (i+12)=d (i+11)");
  eq("both A phases literal",ns(groups[3]),"(a (i+11)=2 ∧ carry a (i+12)=0 ∧ backCarry a (L+1) (i+11)=0) ∨ (a (i+11)=11 ∧ carry a (i+12)=1 ∧ backCarry a (L+1) (i+11)=1)");
  eq("exact D-to-U inlet",ns(split(groups[5],"∧")[0]),"u (i+11)=2*d (i+11)+1+backCarry d (L+3) (i+12)");
  const five=split(split(pBranch.at(-1),"∧")[1],"∧")[0],fiveRows=split(five,"∨");
  eq("five inherited correlated rows",fiveRows.length,5);
  const names=["d","u","r","q","s"],tuple=(row,idx="(i+11)")=>row.map((v,j)=>names[j]+" "+idx+"="+v).join(" ∧ ");
  [...I.expected.rows,[1,4,9,9,6]].forEach((r,j)=>eq("inherited row"+(j+1),ns(fiveRows[j]),tuple(r)));
  const out=split(branch[6],"∧"),rest=split(out[1],"∧"),rows=split(rest[0],"∨");
  eq("new R exclusion",ns(out[0]),"r (i+11)≠9");eq("exact four rows",rows.length,4);
  I.expected.rows.forEach((r,j)=>eq("surviving tuple"+(j+1),ns(rows[j]),tuple(r)));
  eq("R four-five-six union",ns(rest[1]),"r (i+11)=4 ∨ r (i+11)=5 ∨ r (i+11)=6");
  eq("S6 unique complete D/U/R/Q tuple",ns(rest[2]),"s (i+11)=6 → d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9");
  eq("map exact surviving rows",JSON.stringify(map.surviving_rows),JSON.stringify(I.expected.rows));

  const privateNames=[...S.matchAll(/^private (?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]);
  eq("fourteen private declarations",privateNames.length,14);
  eq("exact copied/new declaration order",JSON.stringify(privateNames),JSON.stringify([...I.expected.copied_declarations,...I.expected.new_helpers]));
  eq("ten copied ledger declarations",map.copied_declarations.length,10);
  for(let j=0;j<10;j++){
   const name=I.expected.copied_declarations[j],sd=parse(S,name),pd=parse(PS,name),m=map.copied_declarations[j];
   eq("literal parent declaration "+name,sd.declaration,pd.declaration);
   ck("complete copy ledger "+name,m.name===name&&m.body===sd.declaration&&same(id(m.body),m.record)&&m.donor.computed_git_blob===A.refs.parent_source);
  }
  for(const h of M.new_helper_assessments){
   const actual=parse(S,h.name),natMatch=/^\(([\w\s]+)\s*:\s*Nat\)/.exec(actual.header),natCount=natMatch?natMatch[1].trim().split(/\s+/).length:-1;
   eq("manual scalar exact body "+h.name,actual.declaration,h.body);
   ck("manual scalar whole identity "+h.name,same(id(h.body),h.record));
   eq("new Nat binder count "+h.name,natCount,h.nat_arguments);
   ck("bounded new scalar context "+h.name,natCount<=5&&norm(actual.proof)==="by omega");
   const ledger=map.new_scalar_helpers.find(x=>x.name===h.name);
   ck("source helper ledger "+h.name,!!ledger&&ledger.body===h.body&&ledger.nat_argument_count===h.nat_arguments);
  }
  const c=split(parse(S,"column_constraints").result,"∧");
  eq("nine exact column constraint fields",c.length,9);
  eq("current reflected bit field4",ns(c[3]),"backCarry q L i≤1");
  eq("next reflected bit field5",ns(c[4]),"backCarry q L (i+1)≤1");
  eq("ordinary upper window field7",ns(c[6]),"q i+carry q i≤10*carry q (i+1)+9");
  eq("reflected lower window field8",ns(c[7]),"10*backCarry q L i≤q i+backCarry q L (i+1)");
  eq("following index helper complete result",norm(parse(S,"q14_no_fourteen_indices").result),"i+12≤L ∧ 0<i+12 ∧ i+12<L+1 ∧ i+12<L+2 ∧ i+12<L+3 ∧ i+12<L+4 ∧ i+12-1=i+11");
  const snippets=[
   ["profile projection","have hProfile := hWhole.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK"],
   ["five-row projection","have hFive := (hWhole.2 hDT hRT hGuardT hQX hGuardZ hGuardK).2.1"],
   ["complete profile destructuring","⟨hKRoom,_hRows,hE9,hAK,_hNextLow,hDUR,_hRQK,_hQSK, _hSVK,_hVPorts,_hFourteen,_hGuardTail,_hMaps⟩"],
   ["K room used once","rcases q14_no_fourteen_indices L i hKRoom with ⟨_hMLe,hMPos,hM1,hM2,hM3,_hM4,hMPred⟩"],
   ["A domain","column_constraints a (L+1) (i+12) ha hM1"],
   ["E domain","column_constraints e (L+2) (i+12) he hM2"],
   ["D domain","column_constraints d (L+3) (i+12) hd hM3"],
   ["both A phases","rcases hAK with hLow | hHigh"],
   ["A growing equation","growing_balance a (L+1) (i+12) ha hMPos hM1 hAG"],
   ["exact A map operand","rw [hAE (i+12) hM1] at h"],
   ["A low phase inlets","simpa only [hMPred,hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero,Nat.add_assoc] using h"],
   ["A high phase inlets","simpa only [hMPred,hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc] using h"],
   ["normalized A equation","e (i+12)+10*carry a (i+13)= a (i+12)+2+backCarry a (L+1) (i+12)"],
   ["E upper proper projections","hAc.2.2.2.1 hAc.2.2.2.2.2.2.1 hAMap"],
   ["exact E growing equation","growing_balance e (L+2) (i+12) he hMPos hM2 hEG"],
   ["exact E map operand","rw [hED (i+12) hM2] at h"],
   ["E current/predecessor quartet","simpa only [hMPred,hE9.1,hE9.2.1,hE9.2.2.1,hE9.2.2.2,Nat.add_assoc] using h"],
   ["normalized E equation","d (i+12)+10*(carry e (i+13)+d (i+11))= e (i+12)+10+d (i+11)"],
   ["row and D-to-U inlet","(backCarry d (L+3) (i+12)) hRow.1 hRow.2 hDUR.1"],
   ["E ScalarColumn current low/back specialization","simpa only [ScalarColumn,hE9.2.1,hE9.2.2.2,hRow.1,Nat.add_assoc] using hEc"],
   ["E bound and map passed together","hEUpper (by simpa only [hRow.1,Nat.add_assoc] using hEMap)"],
   ["D reflected lower exact projection","simpa only [hBD,Nat.mul_one] using hDc.2.2.2.2.2.2.2.1"],
   ["small/current/next contradiction operands","(backCarry d (L+3) (i+13)) hDSmall hDc.2.2.2.2.1 hDLower"],
   ["final four rows retain selected exclusion","(q (i+11)) (s (i+11)) hFive hRNotNine"],
   ["final exact paired conclusion","exact ⟨hRNotNine,hFour⟩"]
  ];
  snippets.forEach(([name,s])=>ck(name,norm(D.proof).includes(norm(s))));
  const F=get("foundation");
  eq("exact backCarry definition",norm(parse(F,"backCarry").proof),"carry q (L - i)");
  ck("Foundation ordinary equation interface",norm(parse(F,"column_equation").result)==="output q i + 10 * carry q (i + 1) = q i + carry q i");
  ck("Foundation reflected equation interface",norm(parse(F,"back_column_equation").result)==="backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
  ck("Foundation growing equation uses current low",norm(parse(F,"next_column_overflow_interior").result)==="nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)");
  eq("source axiom query",JSON.stringify([...S.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1])),JSON.stringify([A.endpoint]));
  eq("audit single selected import",JSON.stringify([...B.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1])),JSON.stringify([A.module]));
  let auditCount=0;const named=B.replace(/^example\b/gm,()=>"theorem IndependentAudit"+(++auditCount)),extra=["hDT","hRT","hGuardT","hQX","hGuardZ","hGuardK"],fq=A.module+"."+A.endpoint;
  eq("seven complete imported examples",auditCount,7);
  for(let j=0;j<7;j++){
   const Q=parse(named,"IndependentAudit"+(j+1)),arity=63+j,expectedHeader=D.header+(j?" "+extra.slice(0,j).map((n,k)=>"("+n+" : "+strip(branch[k])+")").join(" "):"");
   eq("full"+arity+" dependent header",norm(Q.header),norm(expectedHeader));
   eq("full"+arity+" complete remaining result",ns(Q.result),ns(j===0?D.result:branch.slice(j).join(" → ")));
   eq("full"+arity+" exact arity",Q.args.length,arity);
   const application=fq+" "+D.args.join(" "),proof=j===0?"by exact "+application:"by exact ("+application+").2 "+extra.slice(0,j).join(" ");
   eq("full"+arity+" exact ordered application",norm(Q.proof),proof);
   ck("full"+arity+" no solver or hole",!/\b(?:omega|aesop|native_decide|sorry|admit)\b/.test(Q.proof));
  }
  eq("audit full qualified axiom query",JSON.stringify([...B.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1])),JSON.stringify([fq]));

  const inv=JSON.parse(get("inverse"));eq("inverse two source/audit pairs",inv.pairs.length,2);
  eq("inverse three whole pool bodies",Object.keys(inv.pool).length,3);
  for(const[pin,w]of Object.entries(inv.pool))ck("inverse pooled whole identity "+pin,same(id(w.body),w.record)&&w.record.computed_git_blob===pin);
  let stages=0,positions=0;
  for(const pair of inv.pairs){
   let current=pair.before.computed_git_blob;
   must("inverse endpoints exist "+pair.role,!!inv.pool[current]&&!!inv.pool[pair.after.computed_git_blob]);
   eq("inverse begins empty "+pair.role,inv.pool[current].body,"");
   ck("inverse endpoint records "+pair.role,same(pair.before,inv.pool[current].record)&&same(pair.after,inv.pool[pair.after.computed_git_blob].record));
   for(const stage of pair.stages){
    stages++;eq("stage before chain "+pair.role,stage.before,current);
    must("literal stage keys "+pair.role,typeof stage.before==="string"&&typeof stage.after==="string"&&!!inv.pool[stage.before]&&!!inv.pool[stage.after]);
    const before=inv.pool[stage.before].body,after=inv.pool[stage.after].body;let made="",b=0;
    for(const x of stage.positions){
     positions++;must("ordered span coordinates "+pair.role,Number.isInteger(x.before_start)&&Number.isInteger(x.after_start)&&x.before_start>=b);
     eq("whole removed span "+pair.role,before.slice(x.before_start,x.before_start+x.removed.length),x.removed);
     made+=before.slice(b,x.before_start);eq("after coordinate "+pair.role,made.length,x.after_start);made+=x.inserted;b=x.before_start+x.removed.length;
    }
    made+=before.slice(b);eq("complete forward body "+pair.role,made,after);
    let undone="",a=0;for(const x of stage.positions){eq("whole inserted span "+pair.role,after.slice(x.after_start,x.after_start+x.inserted.length),x.inserted);undone+=after.slice(a,x.after_start)+x.removed;a=x.after_start+x.inserted.length;}
    undone+=after.slice(a);eq("complete reverse body "+pair.role,undone,before);current=stage.after;
   }
   eq("selected final inverse endpoint "+pair.role,current,pair.after.computed_git_blob);
   ck("selected exact pair only "+pair.role,[A.refs.source,A.refs.audit].includes(current));
  }
  eq("inverse two stages",stages,2);eq("inverse two positions",positions,2);
  const first=JSON.parse(get("first_complete")),pp=JSON.parse(get("parent_peer_review")),pi=JSON.parse(get("parent_author_index")),rec=E.ownership_recovery;
  eq("first full source bytes fixed",first.source_body,S);eq("first full audit bytes fixed",first.audit_body,B);
  eq("first pre-comparison count0",first.preparation.source_comparisons,0);
  ck("first selected identities preserved",same(first.selected.source,A.pool[A.refs.source].record)&&same(first.selected.audit,A.pool[A.refs.audit].record));
  eq("late parent peer status",pp.status,"PASS_INDEPENDENT_SOURCE332_MANUAL14_NATIVE_PENDING");
  ck("late peer exact parent pair",same(pp.selected.source,A.pool[A.refs.parent_source].record)&&same(pp.selected.audit,A.pool[A.refs.parent_audit].record));
  eq("late parent binding fixed",map.late_parent_peer_binding.review.computed_git_blob,A.refs.parent_peer_review);
  eq("creation-pending annotation retained",map.late_parent_peer_binding.preserve_first_annotation,true);
  ck("parent153 qualified history",pi.source_comparison.first_passed===152&&pi.source_comparison.first_failed===1&&pi.source_comparison.focused_passed===11&&pi.source_comparison.effective_original_observations===153);
  ck("author132 first outcome retained",E.author_checks.status==="PASS"&&E.author_checks.count===132&&E.author_checks.passed===132&&E.author_checks.failed===0);
  eq("author dispatch count1",E.author_review.comparison.dispatches,1);
  eq("author result exact",E.author_review.comparison.checks.computed_git_blob,I.external.author_checks.record.computed_git_blob);
  eq("author checker not invoked by this peer",A.refs.checker,"a2c296049f0ce8171afe17a96af708f14f73a503");
  ck("ownership recovery preserved",rec.historical_first_pair_fence===1&&rec.failed_renewal.error_code==="INVALID_ARGUMENT"&&rec.current.task.fence===2&&rec.operations_in_lease_gap.source_comparison===0&&rec.operations_in_lease_gap.native===0&&rec.selected_pair_changed===false);
  eq("historical first intent fence remains1",E.author_intent.fence,1);
  eq("selected source versions unchanged",map.source_corrections_after_first_complete,0);
  ck("all native result slots remain null",I.native_result===null&&I.object===null&&I.observed_axioms===null&&A.native_result===null&&first.native_result===null);
  const idx=E.author_index;
  eq("author index identity",I.external.author_index.record.computed_git_blob,I.expected.author_index);
  for(const[role,key]of[["source","source"],["audit","audit"],["first_complete","first_complete"],["creation_inverse","inverse"],["operand_map","map"],["checker","checker"]]){
   const row=idx.publication_files.find(x=>x.role===role);ck("author publication exact "+role,!!row&&same(row.record,A.pool[A.refs[key]].record));
  }
  Object.assign(facts,{source:A.selected.source,audit:A.selected.audit,original63_header:D.header,ordered_arguments:D.args,complete_public_result:D.result,complete_public_proof:D.proof,new_consequence:branch[6],surviving_rows:I.expected.rows,full_audit_arities:I.expected.audit_arities,manual_topics:M.topics.length,manual_helper_assessments:M.new_helper_assessments.length,copied_declarations:I.expected.copied_declarations.length,author_bodies:Object.keys(A.pool).length,author132_replayed:false,closed_parent153_332_replayed:false});
 }catch(e){
  return{schema:"p196-r-not-nine-independent-source-checks436-v1",status:"ERROR_PREFIX_RETAINED",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass),error:{name:e.name,message:e.message,stack:e.stack},facts,native_result:null};
 }
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-r-not-nine-independent-source-checks436-v1",status:failures.length?"FAIL_SOURCE_OBSERVATIONS":"PASS_INDEPENDENT_SOURCE_NATIVE_UNRUN",count:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,failures,error:null,facts,native_result:null};
}
