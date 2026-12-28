function reviewActualQ14ThirdSource436(input,U){
 const checks=[],facts={},operations={author_comparison:0,ancestor_comparison:0,Lean:0,native:0,finite_search:0,actual_reader:0,decoder:0,fixture:0,provider_original:0,ref_mutation:0};
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const ck=(name,pass,detail=null)=>{checks.push({name,pass:pass===true,detail});return pass===true;};
 const eq=(name,a,b)=>ck(name,a===b,a===b?null:{expected:typeof b==="string"?b.slice(0,180):b,actual:typeof a==="string"?a.slice(0,180):a,expected_length:typeof b==="string"?b.length:null,actual_length:typeof a==="string"?a.length:null});
 const must=(name,pass)=>{if(!ck(name,pass))throw Error(name);};
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").trim();
 try{
  must("peer input schema",input.schema==="p196-actual13-q14-third-independent436-complete-input-v1");
  const A=input.author_input,E=input.contract.value.expected,P=A.pool;
  const auth=(w,label)=>{must(label+" complete body",!!w&&typeof w.body==="string"&&!!w.record);ck(label+" whole byte/Git/SHA identity",same(id(w.body),w.record));return w.body;};
  auth(input.contract,"independent contract");
  ck("whole declared author input52b640",same(id(JSON.stringify(A,null,2)+"\n"),input.author_input_record)&&same(input.author_input_record,E.author_input));
  eq("author body pool coverage",Object.keys(P).length,341);
  const used=["source","audit","first_complete","creation","donor_inverse","operand_map","history","late_closure","actual_parent_source","actual_parent_audit","actual_parent_map","actual_parent_author_index","actual_parent_author_review","actual_parent_peer_index","actual_parent_peer_review","raw_source","raw_audit","raw_map","raw_author_index","raw_author_review","actual_frame_source","actual_guard_source","actual_guard_audit","declaration_parser","raw_parser","lexical","utility"];
  for(const role of used){const pin=A.roles[role];must("complete role "+role,typeof pin==="string"&&!!P[pin]);auth(P[pin],"role "+role);eq("role key "+role,P[pin].record.computed_git_blob,pin);}
  for(const [role,w] of Object.entries(input.supplemental))auth(w,"supplement "+role);
  const get=role=>P[A.roles[role]].body,parse=Function(get("declaration_parser")+";return declaration;")(),raw=Function(get("raw_parser")+";return parseDH16Declaration;")(),lex=Function(get("lexical")+";return q14ThreeLexical437;")()();
  const {norm,strip,split,atoms,call}=lex;
  const src=get("source"),aud=get("audit"),parent=get("actual_parent_source"),D=parse(src,E.endpoint),PD=parse(parent,E.parent_endpoint),R=raw(get("raw_source"),E.raw_endpoint);
  ck("selected source exact identity",same(P[A.roles.source].record,E.source)&&A.roles.source==="773831035ca289ce723d349bc890066e84a3fdaf");
  ck("selected audit exact identity",same(P[A.roles.audit].record,E.audit)&&A.roles.audit==="2b07b01deb1e4af7979f1a041aedcbe7330d881c");
  eq("only exact two selected source imports",JSON.stringify([...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1])),JSON.stringify([E.parent_module,E.raw_module]));
  eq("selected namespace",src.match(/^namespace\s+(\S+)/m)?.[1],E.module);
  eq("single public theorem",JSON.stringify([...src.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1])),JSON.stringify([E.endpoint]));
  eq("literal original actual header",D.header,PD.header);
  eq("seven original named binders",JSON.stringify(D.args),JSON.stringify(E.named_actual_arguments));
  const marker="v 11=9 → q 14=9 →\n    ",di=D.result.indexOf(marker),pi=PD.result.indexOf(marker);
  must("unique actual returned-selector delimiter",di>=0&&pi>=0&&D.result.indexOf(marker,di+1)<0&&PD.result.indexOf(marker,pi+1)<0);
  const prefix=D.result.slice(0,di+marker.length),pprefix=PD.result.slice(0,pi+marker.length);
  eq("literal original arrows/let rows/outer selectors",prefix,pprefix);
  eq("six original actual arrows",JSON.stringify(split(prefix,"→").slice(0,6).map(norm)),JSON.stringify(E.original_arrows.map(norm)));
  const actualParts=split(D.result.slice(di+marker.length),"∧"),parentPayload=PD.result.slice(pi+marker.length);
  eq("new result has parent plus one branch",actualParts.length,2);
  eq("entire actual94a3 parent is literal first conjunct",strip(actualParts[0]),strip(parentPayload));
  const branchArrows=split(actualParts[1],"→");
  eq("five new returned selectors, no caller addition",branchArrows.length,6);
  for(let j=0;j<5;j++)eq("returned selector "+(j+1),norm(strip(branchArrows[j])),norm(E.returned_selectors[j]));
  const frameEnd="\n  have hWholeActual :=";
  must("actual frame endpoints exist",D.proof.includes(frameEnd)&&PD.proof.includes(frameEnd));
  const frame=D.proof.slice(0,D.proof.indexOf(frameEnd)),parentFrame=PD.proof.slice(0,PD.proof.indexOf(frameEnd));
  eq("entire SAME actual frame byte-identical",frame,parentFrame);
  const helpers=[...src.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]);
  eq("exact seven copied helpers and one new helper",JSON.stringify(helpers),JSON.stringify([...E.copied_helper_names,E.new_helper_name]));
  for(const n of E.copied_helper_names)eq("literal copied declaration "+n,raw(src,n).declaration,raw(parent,n).declaration);
  eq("new one-Nat helper literal type/proof",raw(src,E.new_helper_name).declaration,E.new_helper_declaration);
  eq("new helper only W and existing room",JSON.stringify(raw(src,E.new_helper_name).args),JSON.stringify(["W","hRoom"]));
  ck("public proof has no arithmetic solver",!/\b(?:omega|linarith|nlinarith|aesop|native_decide|simp_all|unfold)\b/.test(clean(D.proof)));
  ck("source has no proof hole or added axiom",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(clean(src)));
  const parentFQ=E.parent_module+"."+E.parent_endpoint,rawFQ=E.raw_module+"."+E.raw_endpoint;
  eq("single full actual parent15 call",JSON.stringify(call(D.proof,parentFQ,"\n  refine").map(norm)),JSON.stringify([...E.actual_arguments13,"hVNine","hQExceptional"].map(norm)));
  const rawCall=call(D.proof,rawFQ,"\n  intro hDT hRT hQX");
  eq("one raw call with63 terms",rawCall.length,63);
  eq("raw supplier original63 binder names",JSON.stringify(R.args),JSON.stringify(E.raw_argument_names));
  const map=JSON.parse(get("operand_map"));
  eq("map records one new raw call",map.new_original63_supplier_calls,1);eq("map has63 ordered operands",map.raw_operands.length,63);
  for(let j=0;j<63;j++){
   eq("raw operand "+(j+1)+" "+E.raw_argument_names[j],norm(rawCall[j]),norm(E.raw_arguments[j]));
   const row=map.raw_operands[j];ck("operand map row "+(j+1),row.position===j+1&&row.name===R.args[j]&&norm(row.term)===norm(rawCall[j]));
  }
  const rawParts=split(R.result,"∧"),rawBranch=split(rawParts.at(-1),"→");
  eq("raw result retains whole parent plus branch",rawParts.length,2);eq("raw returned selectors6 plus profile",rawBranch.length,7);
  const specialize=s=>s.replace(/\(i\+([0-9]+)\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\+([0-9]+)\b/g,(_,n)=>String(10+Number(n))).replace(/\(L\+4\)/g,"(N+1)").replace(/\(L\+3\)/g,"N").replace(/\(L\+2\)/g,"(W+2)").replace(/\(L\+1\)/g,"(W+1)").replace(/\bL\b/g,"W").replace(/\bf\b/g,"ff").replace(/\bi\b/g,"10");
  for(let j=0;j<6;j++)eq("raw returned condition "+(j+1)+" actual specialization",norm(strip(specialize(rawBranch[j]))),norm(strip(E.raw_returned_conditions_actual[j])));
  const payload=split(branchArrows.at(-1),"∧");eq("new payload guard21 plus full profile",payload.length,2);
  eq("guard21 exactly returned",norm(strip(payload[0])),norm(E.raw_returned_conditions_actual[5]));
  const actualGroups=split(payload[1],"∧"),rawGroups=split(rawBranch.at(-1),"∧");
  eq("thirteen actual profile groups",actualGroups.length,13);eq("thirteen raw profile groups",rawGroups.length,13);
  for(let j=0;j<13;j++)eq("profile group "+(j+1)+" "+E.profile_group_names[j],norm(strip(actualGroups[j])),norm(strip(specialize(rawGroups[j]))));
  const rowsAndRange=split(actualGroups[1],"∧"),rows=split(rowsAndRange[0],"∨");
  eq("seven correlated rows",rows.length,7);
  for(let j=0;j<7;j++)eq("complete row "+(j+1),norm(strip(rows[j])),norm(E.rows[j].map((v,k)=>["d","u","r","q","s"][k]+" 21="+v).join(" ∧ ")));
  eq("S21 union retains five values",norm(strip(rowsAndRange[1])),norm("s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11 ∨ s 21=14"));
  eq("both A21 phases retained",split(actualGroups[3],"∨").length,2);
  eq("six S/V alternatives retain both S9 phases",split(actualGroups[8],"∨").length,6);
  eq("seven complete SAME balances",split(actualGroups[12],"∧").length,7);
  ck("new result introduces no guard22",!/_root_\.Direct196Nongrowth\.DoubleLowGuard\s*\(s\s+22\)/.test(branchArrows.at(-1)));
  ck("free future Q/S/V reflected terms remain",["backCarry q N 22=backCarry q N 21","backCarry s (N+1) 22","backCarry v (N+1) 22"].every(x=>norm(branchArrows.at(-1)).includes(norm(x))));
  const tail=D.proof.slice(D.proof.indexOf(frameEnd));
  for(const [label,text] of [
   ["parent retained directly","refine ⟨hWholeActual, ?_⟩"],
   ["prior branch projection","have hSecond := hWholeActual.2 hSHOne hSKZero hDT hRT hQX"],
   ["guard20 projection","(carry v 20+backCarry v (N+1) 21) := hSecond.1"],
   ["strict20W projection","have hRoom20 : 20<W := hSecond.2.1"],
   ["one-Nat helper call","scalar_actual_guard_twenty_one W hRoom20"],
   ["helper domain/identity destructuring","⟨hRoom18,hGuardRoom21,hMirror21⟩"],
   ["guard17 source","have hGuardT := hGuards 17 hGuardRoom17"],
   ["guard21 source","have hGuardK := hGuards 21 hGuardRoom21"],
   ["guard21 mirror","rw [hMirror21] at hGuardK"],
   ["guard21 exact back index","(carry v 21+backCarry v (N+1) 22) at hGuardK"],
   ["raw final proof order","exact ⟨hGuardK,hQThird.2 hDT hRT hGuardT hQX hGuardZ hGuardK⟩"]
  ])ck(label,norm(tail).includes(norm(text)));
  const G=parse(get("actual_guard_source"),"actual_seven_step_guards_public");
  ck("all-column supplier domain j<W+4",norm(G.result).startsWith("∀ i, i<W+4 →"));
  ck("supplier reflected mirror exact",norm(G.result).includes("carry v (W+4-1-i)")&&norm(G.result).includes("carry (nextColumns v (W+4)) (W+4-1-i)"));
  ck("same guard supplier uses s",norm(frame).includes("t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal"));
  ck("width N=W+3 retained",norm(frame).includes("let N := W+3"));
  eq("map full original header",map.original_actual_header,D.header);
  eq("map full public result",map.complete_result,D.result);
  eq("map full proof modulo lexical whitespace",norm(map.complete_public_proof),norm(D.proof));
  eq("map literal raw header",map.raw_header,R.header);
  eq("map raw output profile",norm(strip(map.raw_profile)),norm(strip(rawBranch.at(-1))));
  eq("map actual output profile",norm(strip(map.actual_profile)),norm(strip(payload[1])));
  eq("map parent payload literal",strip(map.whole_actual_parent_payload),strip(parentPayload));
  eq("map room projection",map.room_projection.strict20W,"hSecond.2.1");
  ck("map guard21 derived, not caller premise",map.guard21.derived_from==="20<W"&&map.guard21.literal_domain==="21<W+4"&&map.guard21.back_index===22&&map.guard21.caller_premise===false&&map.guard21.returned===true);
  eq("audit imports selected module only",JSON.stringify([...aud.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1])),JSON.stringify([E.module]));
  let ec=0;const namedAud=aud.replace(/^example\b/gm,()=>"theorem IndependentAudit"+(++ec));
  eq("five complete imported examples",ec,5);
  const expectedAuditTail=prefix+strip(actualParts[1]);
  for(let j=0;j<5;j++){
   const q=parse(namedAud,"IndependentAudit"+(j+1)),proof=clean(q.proof),arity=E.audit_arities[j];
   eq("audit"+arity+" original header",q.header,D.header);
   eq("audit"+arity+" entire stated result",norm(q.result),norm(j<2?D.result:expectedAuditTail));
   const fq=E.module+"."+E.endpoint,pos=proof.indexOf(fq);
   ck("audit"+arity+" one qualified target",pos>=0&&proof.indexOf(fq,pos+fq.length)<0);
   const end=j<2?proof.length:proof.indexOf("\n  exact hActual.2",pos),terms=atoms(proof.slice(pos+fq.length,end));
   eq("audit"+arity+" complete actual call",JSON.stringify(terms.map(norm)),JSON.stringify((j===0?E.actual_arguments13:[...E.actual_arguments13,"hVNine","hQExceptional"]).map(norm)));
   if(j>=2){
    const extra=j===2?["hSHOne","hSKZero"]:j===3?["hSHOne","hSKZero","hDT","hRT"]:["hSHOne","hSKZero","hDT","hRT","hQX"];
    eq("audit"+arity+" exact returned projection",norm(proof.slice(proof.indexOf("exact hActual.2"))),norm("exact hActual.2 "+extra.join(" ")));
    eq("audit"+arity+" applied count",terms.length+extra.length,arity);
   }else eq("audit"+arity+" applied count",terms.length,arity);
   ck("audit"+arity+" no solver/hole",!/\b(?:omega|aesop|native_decide|sorry|admit)\b/.test(proof));
  }
  const queries=[...aud.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  eq("one qualified axiom query",JSON.stringify(queries),JSON.stringify([E.module+"."+E.endpoint]));
  eq("no source axiom query",([...src.matchAll(/^#print axioms\b/gm)]).length,0);
  function inverse(inv,label,expectedBefore){
   eq(label+" two pairs",inv.pairs.length,2);
   const pool=inv.pool;for(const [pin,w] of Object.entries(pool)){auth(w,label+" pool "+pin);eq(label+" pool key "+pin,w.record.computed_git_blob,pin);}
   let stages=0,positions=0;
   for(const pair of inv.pairs){
    const beforePin=pair.before.computed_git_blob,afterPin=pair.after.computed_git_blob;
    must(label+" pair endpoints held",!!pool[beforePin]&&!!pool[afterPin]);
    ck(label+" pair endpoint identities",same(pool[beforePin].record,pair.before)&&same(pool[afterPin].record,pair.after));
    let at=beforePin;
    for(const st of pair.stages){
     stages++;eq(label+" stage chain "+st.label,st.before,at);
     must(label+" literal string stage keys",typeof st.before==="string"&&typeof st.after==="string"&&!!pool[st.before]&&!!pool[st.after]);
     const before=pool[st.before].body,after=pool[st.after].body,ps=st.positions;
     let f="",bpos=0;for(const q of ps){
      positions++;must(label+" bounded position",Number.isInteger(q.before_start)&&Number.isInteger(q.after_start)&&q.before_start>=bpos&&q.before_start<=before.length);
      eq(label+" exact removed span",before.slice(q.before_start,q.before_start+q.removed.length),q.removed);
      f+=before.slice(bpos,q.before_start);eq(label+" after coordinate",f.length,q.after_start);f+=q.inserted;bpos=q.before_start+q.removed.length;
     }f+=before.slice(bpos);eq(label+" full forward stage",f,after);
     let b="",apos=0;for(const q of ps){eq(label+" exact inserted span",after.slice(q.after_start,q.after_start+q.inserted.length),q.inserted);b+=after.slice(apos,q.after_start)+q.removed;apos=q.after_start+q.inserted.length;}b+=after.slice(apos);eq(label+" full reverse stage",b,before);
     at=st.after;
    }
    eq(label+" complete stage endpoint",at,afterPin);
    ck(label+" exact selected source/audit endpoint",[E.source.computed_git_blob,E.audit.computed_git_blob].includes(afterPin));
    if(expectedBefore)ck(label+" exact donor endpoint",expectedBefore.includes(beforePin));else eq(label+" creation starts empty",pool[beforePin].body,"");
   }
   eq(label+" two stages",stages,2);eq(label+" two positions",positions,2);
   eq(label+" stated stage count",inv.counts.stages,stages);eq(label+" stated position count",inv.counts.positions,positions);
  }
  inverse(JSON.parse(get("creation")),"creation",null);
  inverse(JSON.parse(get("donor_inverse")),"donor",[A.roles.actual_parent_source,A.roles.actual_parent_audit]);
  const ownAuthor=JSON.parse(input.supplemental.author_review.body),history=JSON.parse(input.supplemental.comparison_history.body),first=JSON.parse(input.supplemental.first_checks.body),focused=JSON.parse(input.supplemental.focused_checks.body),corr=JSON.parse(input.supplemental.checker_inverse.body);
  ck("author first539 preserved537PASS2FAIL",history.first_comparison.observations===539&&history.first_comparison.passed===537&&history.first_comparison.failed===2);
  eq("two original author failure names",JSON.stringify(first.failures.map(x=>x.name)),JSON.stringify(["literal entire actual frame","map original header and complete result"]));
  ck("author focused13 retained",focused.count===13&&focused.passed===13&&focused.failures.length===0&&focused.effective_original_observations===539);
  ck("no author source edit or full checker replay",history.source_changes_after_first_complete===0&&history.correction.corrected_main_invocations===0&&history.whole_comparison_replays===0&&corr.selected_source_edits===0);
  ck("author has no firstPASS claim",history.first_pass_claim===false);
  const late=JSON.parse(input.supplemental.late_raw_peer.body),lr=JSON.parse(late.raw_peer.review.body);
  auth(late.raw_peer.review,"late raw peer review");auth(late.raw_peer.index,"late raw peer index");auth(late.raw_peer.recovery_evidence,"late raw peer recovery evidence");
  ck("late raw peer exact selected source/audit",same(lr.selected.source,P[A.roles.raw_source].record)&&same(lr.selected.audit,P[A.roles.raw_audit].record));
  eq("late raw peer exact index",late.raw_peer.index.record.computed_git_blob,"80406df708482d3c4de7de9c97481280007cd880");
  eq("late raw peer exact review",late.raw_peer.review.record.computed_git_blob,"18a6e5dbb6eeccfe882b9653b93a16712a5e71ec");
  ck("late raw ERROR/recovered508/focused51 retained",lr.comparison.first_error.prefix_pass_credit===null&&lr.comparison.prefix_recovery.passed===508&&lr.comparison.focused_tail.passed===51&&lr.comparison.first_pass_claim===false);
  ck("closed actual parent exact source retained",get("actual_parent_peer_review").includes(A.roles.actual_parent_source));
  ck("parent ERROR/recovered175/focused46 retained",get("actual_parent_peer_review").includes("5ef5f53acc06321319079292b9d2e4d939c1f486")&&get("actual_parent_peer_review").includes("6d6b59e0ff9c9ad02bbc4485d153ecfd2ffe5f57")&&get("actual_parent_peer_review").includes("be397059a4726075676188ddfae3b337dba3ea08"));
  ck("source pending-at-creation wording retained",src.includes("pending at this creation boundary; later exact closures must be separate."));
  ck("late raw status external and no selected edit",late.original_pending_annotations_preserved===true&&late.operations.source_edit===0);
  ck("no native/object/observed axioms",A.native_result===null&&A.object===null&&A.observed_axioms===null&&ownAuthor.native_result===null&&ownAuthor.object===null&&ownAuthor.observed_axioms===null&&lr.native_result===null);
  eq("sixteen independent manual topics",input.contract.value.manual_topics.length,16);
  facts.selected={source:E.source,audit:E.audit};facts.full_original_header=D.header;facts.full_result=D.result;facts.raw_arguments=rawCall;facts.profile_groups=actualGroups;facts.audit_arities=E.audit_arities;facts.qualified_query=queries[0];facts.helper_inventory=helpers;facts.used_body_roles=used;facts.custody_pool_bodies=Object.keys(P).length;
 }catch(error){
  return{schema:"p196-actual13-q14-third-independent436-checks-v1",status:"ERROR_WITH_ALL_COMPLETED_OBSERVATIONS_RETAINED",checks,count:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),error:{name:error.name,message:error.message,stack:error.stack},facts,operations,native_result:null};
 }
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-actual13-q14-third-independent436-checks-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_INDEPENDENT_SOURCE_COMPARISON_NATIVE_UNRUN",checks,count:checks.length,passed:checks.length-failures.length,failures,error:null,facts,operations,native_result:null};
}
