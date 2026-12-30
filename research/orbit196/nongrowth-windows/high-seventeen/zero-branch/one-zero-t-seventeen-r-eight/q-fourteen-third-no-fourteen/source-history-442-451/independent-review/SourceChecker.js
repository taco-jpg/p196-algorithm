function verifyQ14NoS14Source437(wrapper,U,P,X){
 const checks=[],errors=[],verified=new Map();let phase="initial",I=null;
 const note=(label,ok,details)=>{checks.push({label,status:ok?"PASS":"FAIL",details:details??null});return ok;};
 const norm=s=>String(s).replace(/\s+/g,"").trim();
 const rec=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const same=(a,b)=>JSON.stringify(rec(a))===JSON.stringify(rec(b));
 const pin=r=>(typeof r==="string"?r:r.computed_git_blob??r.git_blob);
 const canonical=s=>{s=X.strip(s);for(const op of ["→","∨","∧"]){const parts=X.split(s,op);if(parts.length>1)return[op,...parts.map(canonical)];}return norm(s);};
 const sameType=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const authenticate=(label,w)=>{if(!w||typeof w.body!=="string"||!w.record)throw Error("Incomplete body wrapper: "+label);const k=pin(w.record);if(!verified.has(k)){const got=U.rawIdentity(U.utf8Encode(w.body,33554432));note("whole identity "+label,same(got,w.record),{computed:got,expected:rec(w.record)});verified.set(k,w.body);}else note("duplicate whole body "+label,verified.get(k)===w.body);return w;};
 const artifact=role=>authenticate(role,I.artifacts[role]);
 const withoutComments=s=>{let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else i++;}else if(s.startsWith("/-",i)){depth=1;i+=2;}else if(s.startsWith("--",i)){const j=s.indexOf("\n",i);i=j<0?s.length:j;}else{out+=s[i++];}}if(depth)throw Error("Unclosed Lean comment");return out;};
 try{
  authenticate("independent complete input",wrapper);
  const B=JSON.parse(wrapper.body);
  note("independent complete input schema",B.schema==="p196-437-no-fourteen-independent-complete-source-input-v1");
  authenticate("final author input",B.author_input);
  const AuthorInput=JSON.parse(B.author_input.body);
  const pool={...AuthorInput.pool};
  for(const w of Object.values(B.external)){
   const k=pin(w.record);
   if(pool[k])note("external duplicate before binding "+k,pool[k].body===w.body);
   pool[k]=w;
  }
  const artifacts={};
  for(const [role,k]of Object.entries(B.artifacts_refs)){
   if(!pool[k])throw Error("Missing complete selected role "+role);
   artifacts[role]=pool[k];
  }
  for(const [role,w]of Object.entries(B.external))artifacts[role]=w;
  artifacts.author_input=B.author_input;
  I={...B,complete_body_pool:pool,artifacts};
  note("bounded18 direct author bodies",AuthorInput.whole_body_count===18&&Object.keys(AuthorInput.pool).length===18);
  note("first peer comparison boundary",B.comparison_invocations_before_intent===0&&B.fence===2);
  const E=I.expected;
  phase="complete body identities";
  for(const [k,w] of Object.entries(I.complete_body_pool)){authenticate(k,w);note("pool key "+k,k===pin(w.record));}
  for(const [role,w] of Object.entries(I.artifacts))authenticate(role,w);
  note("independent fixed source identity",same(I.artifacts.source.record,E.source));
  note("independent fixed audit identity",same(I.artifacts.audit.record,E.audit));
  const S=artifact("source"),A=artifact("audit"),PS=artifact("parent_source"),PA=artifact("parent_audit");
  const F=JSON.parse(artifact("first_complete").body);
  const source=P(S.body,E.endpoint),parent=P(PS.body,E.parent_endpoint);
  phase="public interface";
  note("one selected public theorem",[...S.body.matchAll(/^theorem\s+/gm)].length===1);
  note("exact original63 header",norm(source.header)===norm(parent.header));
  note("exact original63 argument order",JSON.stringify(source.args)===JSON.stringify(E.original_arguments)&&source.args.length===63);
  const resultParts=X.split(source.result,"∧"),parentParts=X.split(parent.result,"∧");
  note("two top-level result conjuncts",resultParts.length===2);
  note("whole parent retained",sameType(resultParts[0],parent.result));
  const conditions=X.split(resultParts[1],"→"),parentConditions=X.split(parentParts[1],"→");
  note("same six returned conditions",conditions.length===7&&parentConditions.length===7);
  for(let j=0;j<6;j++)note("returned condition "+j,sameType(conditions[j],E.conditions[j])&&sameType(conditions[j],parentConditions[j]));
  note("exact independent no-S14/five-row conclusion",sameType(conditions[6],E.new_result));
  note("only parent module imported",JSON.stringify([...S.body.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()))===JSON.stringify([E.parent_module]));
  note("selected namespace",S.body.includes("\nnamespace "+E.module+"\n")&&S.body.trimEnd().endsWith("end "+E.module));
  const parentFq=E.parent_module+"."+E.parent_endpoint;
  note("one exact full parent call",JSON.stringify(X.call(source.proof,parentFq,"\n  refine"))===JSON.stringify(E.original_arguments));
  note("whole parent first return",source.proof.includes("refine ⟨hWhole, ?_⟩"));
  note("same conditional introduction",source.proof.includes("intro "+E.condition_names.join(" ")));
  note("same parent application",source.proof.includes("have hProfile := hWhole.2 "+E.condition_names.join(" ")));
  note("public assembly has no solver",!/\b(?:omega|linarith|nlinarith|aesop|decide|native_decide)\b/.test(withoutComments(source.proof)));
  note("no unproved declaration or proof placeholder",!/^\s*(?:axiom|constant|unsafe|opaque)\b/m.test(withoutComments(S.body))&&!/\b(?:sorry|admit|sorryAx)\b/.test(withoutComments(S.body+A.body)));
  note("source axiom query literal",[...S.body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim()).join("\n")===E.endpoint);
  phase="new helper and copied declaration boundaries";
  const allPrivate=[...S.body.matchAll(/^private (?:theorem|def) ([^\s(]+)/gm)].map(m=>m[1]);
  note("exact private inventory",JSON.stringify(allPrivate)===JSON.stringify([...E.copy_names,...E.new_helper_names]));
  for(const name of E.copy_names){
   const selected=P(S.body,name).declaration;
   const donor=P(artifact(name==="q14_second_u_upper"?"scalar_donor":"column_donor").body,name).declaration;
   note("literal copy "+name,selected===donor);
  }
  for(const h of I.manual_helpers){
   const d=P(S.body,h.name);
   const natValues=[...d.header.matchAll(/\(([\w\s']+)\s*:\s*Nat\s*\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
   note("assessed whole helper "+h.name,d.declaration===h.declaration&&same(U.rawIdentity(U.utf8Encode(d.declaration,33554432)),h.record));
   note("bounded Nat helper "+h.name,natValues.length<=5&&natValues.length>=2,{nat_arguments:natValues});
   note("recorded mathematical assessment "+h.name,h.status==="MANUALLY_SUPPORTED_SOURCE_ONLY"&&typeof h.assessment==="string"&&h.assessment.length>0);
  }
  note("13 new helper assessments",I.manual_helpers.length===13&&JSON.stringify(I.manual_helpers.map(h=>h.name))===JSON.stringify(E.new_helper_names));
  note("14 manual interface topics",I.manual_topics.length===14&&I.manual_topics.every(x=>typeof x.finding==="string"&&x.finding.length>0));
  phase="exact parent ports and new assembly";
  const profile=X.split(parentConditions[6],"∧");
  note("13 retained parent profile members",profile.length===13);
  for(let j=0;j<E.parent_profiles.length;j++)note("required parent profile "+j,sameType(profile[j],E.parent_profiles[j]));
  note("full profile destructuring",norm(source.proof).includes(norm("⟨hKRoom,hRows,hE9,hAK,hNextLow,hDUR,hRQK,_hQSK,_hSVK,_hVPorts,_hFourteen,_hGuardTail,_hMaps⟩")));
  for(const [row,width,adm,domain] of [["a","L+1","ha","hM1"],["e","L+2","he","hM2"],["d","L+3","hd","hM3"],["u","L+3","hu","hM3"],["r","L+3","hr","hM3"]]){
   note("exact M column "+row,source.proof.includes("column_constraints "+row+" ("+width+") (i+12) "+adm+" "+domain));
  }
  note("room from parent K only",source.proof.includes("q14_no_fourteen_indices L i hKRoom")&&!source.proof.includes("have hMStrict"));
  note("both A predecessor phases",source.proof.includes("rcases hAK with hLow | hHigh")&&source.proof.includes("apply q14_no_fourteen_a_cancel"));
  for(const token of ["hAE (i+12) hM1","hED (i+12) hM2","hDU (i+12) hM3","hUR (i+12) hM3"])note("SAME map "+token,source.proof.includes(token));
  note("normalized A balance",norm(source.proof).includes(norm("have hAMap : e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)")));
  note("normalized E balance",norm(source.proof).includes(norm("have hEMap : d (i+12)+10*(carry e (i+13)+d (i+11))=e (i+12)+10+d (i+11)")));
  note("A ordinary upper projection",source.proof.includes("hAc.2.2.2.1 hAc.2.2.2.2.2.2.1 hAMap"));
  note("same two S14 cases",source.proof.includes("hRows.1 hS14 with hFirst | hSecond"));
  note("first bits from exact maps",source.proof.includes("(Or.inl ⟨hDK,hUK,hRK⟩) hDUR.1 hDUR.2"));
  note("second bits from exact maps",source.proof.includes("(Or.inr ⟨hDK,hUK,hRK⟩) hDUR.1 hDUR.2"));
  note("first reflected R from full parent port",source.proof.includes("hRK hQK hRQK.2"));
  note("first E/D nine call",source.proof.includes("have hED9 := q14_no_fourteen_e_d_nine"));
  note("first U eighteen call",source.proof.includes("have hU18 := q14_no_fourteen_d_nine_u_eighteen"));
  note("first contradiction exact",source.proof.includes("exact q14_no_fourteen_u_eighteen_conflict"));
  note("second D upper call",source.proof.includes("have hDSmall := q14_no_fourteen_e_one_d_small"));
  note("second U upper call",source.proof.includes("have hUSmall := q14_no_fourteen_d_small_u_small"));
  note("second contradiction exact",source.proof.includes("exact q14_no_fourteen_u_small_conflict"));
  note("final five-row return",source.proof.includes("hRows.1 hNoFourteen")&&source.proof.trimEnd().endsWith("exact ⟨hNoFourteen,hFive⟩"));
  note("no following guard assumption",!/\bhGuardM\b|\bDoubleLowGuard\b/.test(source.proof));
  phase="complete imported audits";
  const starts=[...A.body.matchAll(/^example\b/gm)].map(m=>m.index);
  note("seven full explicit imported examples",starts.length===7);
  const fq=E.module+"."+E.endpoint;
  for(let j=0;j<starts.length;j++){
   const end=j+1<starts.length?starts[j+1]:A.body.indexOf("#print",starts[j]);
   const block=A.body.slice(starts[j],end).trim();
   const ad=P(block.replace(/^example\b/,"theorem Audit"+j),"Audit"+j);
   const expectedArgs=E.original_arguments.concat(E.condition_names.slice(0,j));
   const expectedResult=j===0?source.result:conditions.slice(j).join(" → ");
   const expectedCall=j===0?fq+" "+E.original_arguments.join(" "):"("+fq+" "+E.original_arguments.join(" ")+").2 "+E.condition_names.slice(0,j).join(" ");
   note("full audit arity "+(63+j),ad.args.length===63+j&&JSON.stringify(ad.args)===JSON.stringify(expectedArgs));
   note("full audit result "+(63+j),sameType(ad.result,expectedResult));
   note("full audit exact application "+(63+j),norm(ad.proof)===norm("by exact "+expectedCall));
   note("first complete audit specification "+(63+j),norm(F.full_audit_applications[j].header)===norm(ad.header)&&sameType(F.full_audit_applications[j].result,ad.result)&&norm(F.full_audit_applications[j].call)===norm(expectedCall));
  }
  note("audit import exact",A.body.startsWith("import "+E.module+"\n"));
  note("audit full axiom query",[...A.body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim()).join("\n")===fq);
  phase="first complete evidence";
  note("first pair whole source",F.source_body===S.body);
  note("first pair whole audit",F.audit_body===A.body);
  note("first pair63 and63–69",F.original_arity===63&&JSON.stringify(F.audit_arities)===JSON.stringify(E.audit_arities));
  note("first pair same rows",JSON.stringify(F.mathematical_statement.rows_D_U_R_Q_S)===JSON.stringify(E.rows));
  note("first pair no additional caller or guard",F.mathematical_statement.new_caller_inputs.length===0&&F.mathematical_statement.new_forward_guards.length===0&&F.mathematical_statement.strict_next_room_assumed===false);
  phase="creation inverse";
  const inv=JSON.parse(artifact("inverse").body);
  for(const [k,w] of Object.entries(inv.pool)){authenticate("inverse/"+k,w);note("inverse pool key "+k,k===pin(w.record));}
  note("two complete creation pairs",inv.pairs.length===2);
  let stageCount=0,positionCount=0;
  for(const pair of inv.pairs){
   const target=pair.role==="source"?S:pair.role==="audit"?A:null;
   note("inverse selected role "+pair.role,!!target&&same(pair.after,target.record));
   const before=inv.pool[pin(pair.before)],after=inv.pool[pin(pair.after)];
   note("inverse full before/after "+pair.role,!!before&&!!after&&same(before.record,pair.before)&&same(after.record,pair.after));
   let current=before.body;
   for(const stage of pair.stages){
    stageCount++;const sw=inv.pool[stage.before],tw=inv.pool[stage.after];
    note("stage literal SHA keys "+pair.role,typeof stage.before==="string"&&typeof stage.after==="string"&&!!sw&&!!tw);
    note("stage contiguous "+pair.role,current===sw.body);
    let forward=sw.body,reverse=tw.body;
    const ps=stage.positions;positionCount+=ps.length;
    for(const p of ps){
     note("exact before span "+pair.role,sw.body.slice(p.before_start,p.before_start+p.removed.length)===p.removed);
     note("exact after span "+pair.role,tw.body.slice(p.after_start,p.after_start+p.inserted.length)===p.inserted);
    }
    for(const p of [...ps].sort((a,b)=>b.before_start-a.before_start))forward=forward.slice(0,p.before_start)+p.inserted+forward.slice(p.before_start+p.removed.length);
    for(const p of [...ps].sort((a,b)=>b.after_start-a.after_start))reverse=reverse.slice(0,p.after_start)+p.removed+reverse.slice(p.after_start+p.inserted.length);
    note("whole forward stage "+pair.role,forward===tw.body);
    note("whole reverse stage "+pair.role,reverse===sw.body);
    current=tw.body;
   }
   note("complete creation target "+pair.role,current===target.body&&after.body===target.body);
  }
  note("two-stage two-position creation",stageCount===2&&positionCount===2);
  phase="frozen author and late parent boundaries";
  const AI=JSON.parse(artifact("author_input").body),AR=JSON.parse(artifact("author_review").body),AX=JSON.parse(artifact("author_index").body);
  for(const role of ["source","audit","first_complete","inverse","map"]){
   const ref=AI.refs[role],w=AI.pool[pin(ref)];
   note("author exact role "+role,!!w&&w.body===I.artifacts[role].body&&same(w.record,I.artifacts[role].record));
  }
  note("author whole pool count",AI.whole_body_count===Object.keys(AI.pool).length);
  note("author selected endpoint",AI.endpoint===E.endpoint&&AI.module===E.module);
  note("author index source binding",JSON.stringify(AX).includes(E.source.computed_git_blob));
  note("author index audit binding",JSON.stringify(AX).includes(E.audit.computed_git_blob));
  note("author review current source binding",JSON.stringify(AR).includes(E.source.computed_git_blob)&&JSON.stringify(AR).includes(E.audit.computed_git_blob));
  note("external closed parent source binding",JSON.stringify(JSON.parse(artifact("parent_peer_review").body)).includes(pin(PS.record)));
  note("external parent peer pins unchanged",F.parent.peer_index===pin(I.artifacts.parent_peer_index.record)&&F.parent.peer_review===pin(I.artifacts.parent_peer_review.record));
  note("historical first-complete parent annotation retained",F.parent.peer_qualification.includes("not yet bound"));
  phase="qualified author153 plus focused11 history";
  const firstResult=JSON.parse(artifact("author_first_result").body),focus=JSON.parse(artifact("author_focused_result").body),correction=JSON.parse(artifact("author_correction_inverse").body);
  note("first author152PASS/1FAIL preserved",firstResult.count===153&&firstResult.passed===152&&firstResult.failed===1&&firstResult.observations.filter(x=>!x.pass).length===1);
  note("focused11PASS preserved",focus.count===11&&focus.passed===11&&focus.failed===0&&focus.original_observations_reused===152&&focus.effective_original_observations===153&&focus.whole_comparison_replays===0);
  note("author qualification not firstPASS",AR.comparison.first_pass_claim===false&&AR.comparison.effective_original_observations===153&&AR.comparison.corrected_main_invocations===0&&AR.comparison.whole_replays===0&&AR.comparison.selected_Lean_changes===0);
  note("exact author outcome records",same(AR.comparison.first_result,artifact("author_first_result").record)&&same(AR.comparison.focused_result,artifact("author_focused_result").record)&&same(AR.comparison.correction_inverse,artifact("author_correction_inverse").record));
  note("six semantic labels retained",JSON.stringify(F.returned_conditions)===JSON.stringify(["DT17","RT8","guardT","QX14","guardZ","guardK"]));
  const OM=JSON.parse(artifact("map").body);
  note("six full condition types retained",OM.returned_conditions.length===6&&OM.returned_conditions.every((x,j)=>sameType(x,E.conditions[j])));
  note("no selected source correction",correction.selected_source_changes===0&&correction.selected_audit_changes===0&&correction.corrected_whole_invocations===0);
  note("one author checker correction pair",correction.counts.pairs===1&&correction.counts.stages===1&&correction.counts.positions===1&&correction.pairs.length===1);
  for(const [sha,w]of Object.entries(correction.pool)){authenticate("whole author correction/"+sha,w);note("author correction pool key "+sha,sha===pin(w.record));}
  for(const pair of correction.pairs){
   const start=correction.pool[pin(pair.before)],end=correction.pool[pin(pair.after)];
   note("corrected main exact before/after",same(start.record,AR.comparison.first_checker)&&same(end.record,AR.comparison.corrected_main));
   let current=start.body;
   for(const stage of pair.stages){
    note("author correction literal stage keys",typeof stage.before==="string"&&typeof stage.after==="string");
    const a=correction.pool[stage.before].body,b=correction.pool[stage.after].body;
    note("author correction full initial body",current===a);
    let f=a,r=b;
    for(const q of stage.positions){
     note("author correction exact removed",a.slice(q.before_start,q.before_start+q.removed.length)===q.removed);
     note("author correction exact inserted",b.slice(q.after_start,q.after_start+q.inserted.length)===q.inserted);
    }
    for(const q of [...stage.positions].sort((a,b)=>b.before_start-a.before_start))f=f.slice(0,q.before_start)+q.inserted+f.slice(q.before_start+q.removed.length);
    for(const q of [...stage.positions].sort((a,b)=>b.after_start-a.after_start))r=r.slice(0,q.after_start)+q.removed+r.slice(q.after_start+q.inserted.length);
    note("author correction whole forward",f===b);note("author correction whole reverse",r===a);current=b;
   }
   note("complete corrected main retained uninvoked",current===end.body);
  }
  note("operations source-only",Object.values(I.operations).every(v=>v===0)&&I.native_result===null&&I.observed_axioms===null);
  note("limited prior involvement disclosed",I.authorship_disclosure.includes("immediate73f5 parent")&&I.authorship_disclosure.includes("Root179 authored this selected"));
  note("full comparison finished",true);
 }catch(e){errors.push({phase,name:e?.name??"Error",message:String(e?.message??e),stack:String(e?.stack??"")});}
 const failures=checks.filter(x=>x.status==="FAIL");
 return{input:wrapper.record,schema:"p196-r179-437-q14third-no-s14-independent-comparison-v1",status:errors.length?"ERROR_WITH_RETURNED_PREFIX":failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY",checks,failures,errors,whole_distinct_bodies:verified.size,native_invocations:0,finite_search_invocations:0,author_gate_invocations:0,parent_gate_invocations:0,phase,check_count:checks.length};
}
