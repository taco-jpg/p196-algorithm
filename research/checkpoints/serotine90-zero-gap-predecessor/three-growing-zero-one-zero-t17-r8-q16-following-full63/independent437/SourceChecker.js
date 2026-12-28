function verifyQ16FollowingSource437(wrapper,U,P,X){
 const checks=[],check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const n=s=>s.replace(/\s+/g,"");
 function canonical(s){s=X.strip(s);for(const op of ["→","∨","∧"]){const ps=X.split(s,op);if(ps.length>1)return[op,...ps.map(canonical)];}return n(s);}
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),authenticated=new Map();
 const auth=(label,w)=>{const old=authenticated.get(w.record.computed_git_blob);const ok=old===undefined?same(id(w.body),w.record):old===w.body;if(ok)authenticated.set(w.record.computed_git_blob,w.body);check(label,ok);};
 let phase="whole input",I=null,A=null,error=null;
 try{
  auth("independent complete input",wrapper);I=JSON.parse(wrapper.body);
  check("independent schema",I.schema==="p196-437-q16-following-independent-source-input-v1");
  auth("complete author input",I.author_input);A=JSON.parse(I.author_input.body);
  check("author exact assembly identity",I.author_input.record.computed_git_blob==="e5a427fedf1fbf1d64e9d95863282dfd08cdfcb2");
  check("complete114 source bodies",A.whole_body_count===114&&Object.keys(A.pool).length===114);
  phase="whole source custody";
  for(const [sha,w]of Object.entries(A.pool)){auth("source body "+sha,w);check("body pool key "+sha,w.record.computed_git_blob===sha);}
  for(const [role,w]of Object.entries(I.external))auth("external "+role,w);
  const get=role=>{const sha=A.roles[role];if(!sha||!A.pool[sha])throw Error("Missing role "+role);return A.pool[sha];};
  const E=I.expected,source=get("source").body,audit=get("audit").body,parent=get("parent_source").body;
  for(const role of ["source","audit","parent_source","parent_audit","parent_peer_index","parent_peer_review"])check("fixed "+role,get(role).record.computed_git_blob===E[role]);
  for(const role of ["author_index","author_review"])check("fixed "+role,I.external[role].record.computed_git_blob===E[role]);
  const AI=JSON.parse(I.external.author_index.body),AR=JSON.parse(I.external.author_review.body),AC=JSON.parse(I.external.author_checks.body);
  check("author selected pair",same(AI.selected.source,get("source").record)&&same(AI.selected.audit,get("audit").record)&&same(AR.selected.source,get("source").record)&&same(AR.selected.audit,get("audit").record));
  check("author input exact assembly storage",same(AI.complete_input.record,I.author_input.record)&&AI.complete_input.storage==="ASSEMBLY_ONLY_NOT_STANDALONE"&&AI.complete_input.part_count===8);
  check("author355 firstPASS retained",AR.source_comparison.count===355&&AR.source_comparison.passed===355&&AR.source_comparison.failed===0&&AR.source_comparison.invocations===1&&AR.source_comparison.first_pass===true&&AC.count===355&&AC.failed===0);
  check("author comparison records",same(AR.source_comparison.checks,I.external.author_checks.record)&&same(AR.source_comparison.intent,I.external.author_intent.record)&&same(AR.source_comparison.checker,get("checker").record));
  const prep=JSON.parse(get("checker_preparation").body);auth("uninvoked precursor checker",prep.before);auth("selected author checker preparation",prep.after);
  check("four pre-entry lexical corrections preserved",prep.source_changes===0&&prep.source_comparison_invocations===0&&prep.changes.length===4&&prep.after.body===get("checker").body);
  const history=JSON.parse(get("history").body),first=JSON.parse(get("first_complete").body);
  check("selected first-complete bytes unchanged",history.selected_changes_after_first_complete===0&&first.source.body===source&&first.audit.body===audit);
  check("whole paused note retained",history.paused_note.body===get("paused_note").body&&history.paused_note.record.computed_git_blob===A.roles.paused_note);
  check("essential guarded narrowing history",history.mathematical_qualification.includes("U_Z10-or11")&&history.mathematical_qualification.includes("guardY")&&history.mathematical_qualification.includes("V_Z≤9"));
  check("closed qualified412 parent source peer",JSON.parse(get("parent_peer_review").body).status==="PASS_INDEPENDENT_SOURCE412_MANUAL16_NATIVE_PENDING"&&get("parent_peer_review").body.includes(A.roles.parent_source));
  phase="exact public interface";
  const D=P(source,A.endpoint),PD=P(parent,A.parent_endpoint),map=JSON.parse(get("map").body);
  check("unchanged original63 header",D.header===PD.header&&D.args.length===63&&JSON.stringify(D.args)===JSON.stringify(PD.args));
  check("one exact parent import",source.split("\n").filter(s=>s.startsWith("import ")).join("\n")==="import "+A.parent_module);
  check("one public theorem",source.match(/^theorem /gm)?.length===1);
  const result=X.split(D.result,"∧");check("two public conjuncts",result.length===2);
  check("whole parent literal first",D.result.startsWith("("+PD.result+") ∧")&&eq(result[0],PD.result));
  check("map complete selected declaration",map.original_header===D.header&&map.complete_result===D.result&&map.complete_public_proof===D.proof&&map.whole_parent_result===PD.result);
  const cond=X.split(result[1],"→");check("five returned conditions",cond.length===6&&E.returned_conditions.length===5);
  for(let k=0;k<5;k++)check("returned exact inlet "+(k+1),eq(cond[k],E.returned_conditions[k]));
  check("no guardY or Z caller premise",!D.args.includes("hGuardY")&&!D.header.includes("i+10"));
  const groups=X.split(cond[5],"∧");check("eight full new groups",groups.length===8);
  for(let k=0;k<8;k++)check("independently specified group "+(k+1),eq(groups[k],E.profile_groups[k]));
  const balances=X.split(groups[6],"∧");check("six SAME balances",balances.length===6);
  for(let k=0;k<6;k++)check("exact balance "+(k+1),eq(balances[k],E.balances[k]));
  const rows=X.split(groups[7],"∨");check("both nine and fifteen branches",rows.length===2);
  const nine=X.split(rows[0],"∧"),fifteen=X.split(rows[1],"∧");
  check("complete nine ports",nine.length===E.nine_parts.length);
  for(let k=0;k<E.nine_parts.length;k++)check("nine port "+(k+1),eq(nine[k],E.nine_parts[k]));
  check("complete fifteen ports",fifteen.length===E.fifteen_parts.length);
  for(let k=0;k<E.fifteen_parts.length;k++)check("fifteen port "+(k+1),eq(fifteen[k],E.fifteen_parts[k]));
  const sv=X.split(nine[nine.length-1],"∨");check("two S/V alternatives",sv.length===2);
  for(let k=0;k<2;k++)check("full S/V alternative "+(k+1),eq(sv[k],E.nine_sv_alternatives[k]));
  check("V18 future reflected bit free",!sv[0].includes("backCarry v (L+4) (i+11)"));
  check("D15 next V low not invented",!fifteen.some(s=>n(s).includes("carryv(i+11)=")));
  check("non-strict Z room only",eq(groups[0],"i+10≤L+1")&&!cond[5].includes("i+10<L"));
  phase="ordered parent and source ports";
  const fqParent=A.parent_module+"."+A.parent_endpoint;
  check("one parent call",D.proof.split(fqParent).length-1===1);
  const operands=X.call(D.proof,fqParent,"\n  refine ⟨hWhole");
  check("all63 parent operands",operands.length===63&&map.ordered_parent_operands.length===63);
  for(let k=0;k<63;k++)check("SAME operand "+(k+1)+" "+PD.args[k],n(operands[k])===PD.args[k]&&map.ordered_parent_operands[k].name===PD.args[k]&&map.ordered_parent_operands[k].term===PD.args[k]);
  const has=s=>n(D.proof).includes(n(s));
  check("whole proof retained before five inlets",has("refine ⟨hWhole, ?_⟩ intro hDT hRT hGuardT hQX hGuardY"));
  check("eleven-field parent projection",has("⟨hYRoom,hValues,hSV,_hYLow,_hYBack,hZLow,hZBack,_hBits,hEPhases,_hMaps,hGuardIff⟩"));
  check("guardY iff and exact Q back transport",has("have hGuardPorts := hGuardIff.mp hGuardY")&&has("hZBack.2.2.2.trans hGuardPorts.1"));
  const domains=[["d","L+3","hd","hZ3"],["u","L+3","hu","hZ3"],["r","L+3","hr","hZ3"],["q","L+3","hq","hZ3"],["s","L+4","hs","hZ4"],["v","L+4","hv","hZ4"],["e","L+2","he","hZ2"]];
  for(const [q,w,h,b]of domains)check("SAME "+q+" column domain",has("column_constraints "+q+" ("+w+") (i+10) "+h+" "+b));
  check("both E phases normalized explicitly",has("rcases hEPhases.2 with hFive | hFourteen")&&has("hFive.1,hFive.2.1,hFive.2.2")&&has("apply q16z_e_high_normal")&&has("hFourteen.1,hFourteen.2.1,hFourteen.2.2"));
  const arrow=[["e","L+2","he","hZPos hZ2 hEG","hED","hZ2","growing"],["d","L+3","hd","hZ3 hDNG","hDU","hZ3","nongrowing"],["u","L+3","hu","hZ3 hUNG","hUR","hZ3","nongrowing"],["r","L+3","hr","hZ3 hRNG","hRQ","hZ3","nongrowing"],["q","L+3","hq","hZPos hZ3 hQG","hQS","hZ3","growing"],["s","L+4","hs","hZ4 hSNG","hSV","hZ4","nongrowing"]];
  for(const [q,w,h,args,relation,b,kind]of arrow)check("SAME map "+relation,has(kind+"_balance "+q+" ("+w+") (i+10) "+h+" "+args)&&has("rw ["+relation+" (i+10) "+b+"] at h"));
  check("Q predecessor and reflected ports",has("hZPred,hValues.2.2.2,hGuardPorts.1,hBQZ,hZLow.2.2.2.1"));
  check("no unsupported A/F application at Z",!has("hAE (i+10)")&&!has("hFA (i+10)")&&!has("column_constraints a (L+1) (i+10)")&&!has("column_constraints f L (i+10)"));
  check("three exact D branches",has("rcases hDCases with hD9 | hD14 | hD15"));
  const tail=D.proof.slice(D.proof.indexOf("· have hUP := q16z_fifteen_r"));
  const chain=["have hUP := q16z_fifteen_r","have hRP := q16z_r_small","have hQP := q16z_q_small","have hSValue","have hSGe","have hSP := q16z_s_large","have hBV0 := q16z_guard_zero","have hVUpper := q16z_v_upper","have hSCap := q16z_s_cap","have hQCap := q16z_q_cap","have hRCap := q16z_r_cap","have hU10 := q16z_u_ten"];
  const order=chain.map(s=>tail.indexOf(s));
  check("guardY precedes U10 narrowing",order.every((x,k)=>x>=0&&(k===0||x>order[k-1])));
  check("D15 exact guarded S/V inlet",n(tail).includes(n("simpa only [hSP.2] using hGuardPorts.2"))&&n(tail).includes(n("simpa only [ScalarColumn,hBV0] using hVScalar")));
  check("E15 whole current/next window inlet",n(tail).includes(n("q16z_e_fifteen (e (i+10)) (carry e (i+10)) (carry e (i+11)) (backCarry e (L+2) (i+10)) (backCarry e (L+2) (i+11))")));
  check("E14 alternative explicitly contradicted",n(tail).includes(n("Nat.zero_ne_one (hE15.2.1.symm.trans hFourteen.2.1)")));
  check("next U reflected equality oriented",n(tail).includes(n("hUP.1,hU10.2.symm,hRP.1,hQP")));
  check("no guardZ or strict Z premise",!/\bhGuardZ\b|\bhZStrict\b/.test(D.proof));
  check("solver-free public composition",!/\b(?:omega|linarith|nlinarith|native_decide|sorry|admit|unsafe|run_tac|axiom)\b/.test(D.proof));
  phase="whole helper declarations";
  check("eight copy names",JSON.stringify(map.copied_declarations.map(x=>x.name))===JSON.stringify(E.copied_names));
  for(const name of E.copied_names){const actual=P(source,name),donor=P(parent,name),stated=map.copied_declarations.find(x=>x.name===name);check("literal full declaration "+name,actual.declaration===donor.declaration&&actual.declaration===stated.body);}
  const names=[...source.matchAll(/^private theorem (q16z_\w+)/gm)].map(x=>x[1]);
  check("all27 names and manual assessments",names.length===27&&JSON.stringify(names)===JSON.stringify(E.new_helper_names)&&I.manual_helpers.length===27);
  for(let k=0;k<names.length;k++){const h=P(source,names[k]),manual=I.manual_helpers[k],nat=[...h.header.matchAll(/\(([^:()]*) : Nat\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0);
   check("whole new helper "+names[k],h.declaration===manual.declaration&&h.declaration===map.new_helpers[k].declaration&&manual.name===names[k]&&same(id(h.declaration),manual.record));
   check("at most five Nat values "+names[k],nat>=1&&nat<=5);
   check("independent assessment "+names[k],manual.status==="MANUALLY_SUPPORTED_SOURCE_ONLY"&&typeof manual.assessment==="string"&&manual.assessment.length>0);
  }
  check("18 complete manual topics",I.manual_topics.length===18&&I.manual_topics.every(t=>typeof t.topic==="string"&&typeof t.finding==="string"));
  check("exact derived domain",eq(P(source,"q16z_indices").result,"i+10≤L+1 ∧ 0<i+10 ∧ i+10<L+2 ∧ i+10<L+3 ∧ i+10<L+4 ∧ (i+10)-1=i+9"));
  phase="six imported full audits";
  const fq=A.module+"."+A.endpoint,starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index),extra=["hDT","hRT","hGuardT","hQX","hGuardY"];
  check("six full examples",starts.length===6);
  check("single fully qualified axiom query",audit.match(/^#print axioms /gm)?.length===1&&audit.trimEnd().endsWith("#print axioms "+fq));
  check("source carries no query observation",!/^#print/m.test(source));
  for(let k=0;k<6;k++){
   const end=k+1<6?starts[k+1]:audit.indexOf("\n#print axioms",starts[k]),seg=audit.slice(starts[k],end).trim().replace(/^example\b/,"theorem Audit"+k),ex=P(seg,"Audit"+k);
   const er=k===0?D.result:cond.slice(k).join(" → "),eh=D.header+(k?" "+extra.slice(0,k).map((x,j)=>"("+x+" : "+E.returned_conditions[j]+")").join(" "):"");
   const call=fq+" "+D.args.join(" "),ep=k===0?call:"("+call+").2 "+extra.slice(0,k).join(" ");
   check("full audit arity "+(63+k),ex.args.length===63+k&&JSON.stringify(ex.args)===JSON.stringify([...D.args,...extra.slice(0,k)]));
   check("full audit binder types "+(63+k),n(ex.header)===n(eh));
   check("full audit result "+(63+k),eq(ex.result,er));
   check("full audit ordered call "+(63+k),n(ex.proof)===n(ep));
  }
  phase="reversible source histories";
  function inverse(role,count){
   const V=JSON.parse(get(role).body);
   check(role+" full2/2/2/"+count,V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&Object.keys(V.pool).length===count);
   for(const [sha,w]of Object.entries(V.pool)){auth(role+" whole "+sha,w);check(role+" body key "+sha,w.record.computed_git_blob===sha);}
   for(const pair of V.pairs){
    let cur=V.pool[pair.before.computed_git_blob].body;
    check(role+" whole pair record "+pair.role,same(V.pool[pair.before.computed_git_blob].record,pair.before)&&same(V.pool[pair.after.computed_git_blob].record,pair.after));
    for(const stage of pair.stages){
     check(role+" literal stage SHA keys "+pair.role,typeof stage.before==="string"&&typeof stage.after==="string");
     check(role+" whole stage before "+pair.role,cur===V.pool[stage.before].body);
     let next=cur;
     for(const pos of [...stage.positions].sort((a,b)=>b.before_start-a.before_start)){
      check(role+" whole removed span "+pair.role,next.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed);
      next=next.slice(0,pos.before_start)+pos.inserted+next.slice(pos.before_start+pos.removed.length);
     }
     check(role+" complete forward "+pair.role,next===V.pool[stage.after].body);
     let reverse=next;
     for(const pos of [...stage.positions].sort((a,b)=>b.after_start-a.after_start)){
      check(role+" whole inserted span "+pair.role,reverse.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted);
      reverse=reverse.slice(0,pos.after_start)+pos.removed+reverse.slice(pos.after_start+pos.inserted.length);
     }
     check(role+" complete reverse "+pair.role,reverse===cur);cur=next;
    }
    check(role+" complete selected result "+pair.role,cur===get(pair.role).body);
    check(role+" source donor or empty "+pair.role,role==="creation"?V.pool[pair.before.computed_git_blob].body==="":V.pool[pair.before.computed_git_blob].body===get("parent_"+pair.role).body);
   }
  }
  inverse("creation",3);inverse("donor_inverse",4);
  phase="scope and status";
  check("author proof operations zero",Object.values(A.operations).every(v=>v===0)&&A.native_result===null&&A.observed_axioms===null);
  check("first independent comparison intent boundary",I.comparison_invocations_before_intent===0);
  check("independent prohibited operations zero",Object.values(I.operations).every(v=>v===0)&&I.native_result===null&&I.observed_axioms===null);
  check("limited prior involvement disclosed",I.authorship_disclosure.includes("reviewed the immediate Q16 parent")&&I.authorship_disclosure.includes("did not author this selected source"));
  check("complete comparison returned",true);
 }catch(e){error={phase,message:String(e?.message||e),stack:String(e?.stack||"")};check("execution error; full returned prefix retained",false,error);}
 const failures=checks.filter(c=>!c.pass);
 return{schema:"p196-437-q16-following-independent-source-checks-v1",status:failures.length?"FAIL_OR_ERROR_PRESERVE_HISTORY":"PASS_INDEPENDENT_SOURCE_ONLY_NATIVE_PENDING",input:wrapper.record,selected:A?.selected||null,checks,passed:checks.length-failures.length,failed:failures.length,failures,execution_error:error,completed_phase:phase,authenticated_distinct_bodies:authenticated.size,manual_helper_count:I?.manual_helpers?.length||0,manual_topics:I?.manual_topics||null,authorship_disclosure:I?.authorship_disclosure||null,operations:I?.operations||null,native_result:null,observed_axioms:null,qualification:"New static source/interface and whole-byte inverse comparison only. Author355, qualified parent412, ancestors and Lean/native proofs are not rerun. Manual mathematical assessments are source review, not kernel acceptance.",count:checks.length};
}
