function checkActualQ14NoFourteenSource436(I,U){
 const checks=[],facts={},ck=(name,pass,detail=null)=>{checks.push({name,pass:pass===true,detail});return pass===true;},eq=(name,a,b)=>ck(name,a===b,a===b?null:{actual:typeof a==="string"?a.slice(0,150):a,expected:typeof b==="string"?b.slice(0,150):b}),must=(name,p)=>{if(!ck(name,p))throw Error(name);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256,clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").trim();
 try{
  must("direct source input schema",I.schema==="p196-actual13-q14-no-fourteen-complete-source-input436-v1");
  eq("33 direct whole bodies",Object.keys(I.pool).length,33);
  for(const[pin,w]of Object.entries(I.pool)){must("whole body "+pin,typeof w.body==="string");ck("whole identity "+pin,same(id(w.body),w.record)&&pin===w.record.computed_git_blob);}
  const get=k=>{const pin=I.roles[k];if(!I.pool[pin])throw Error("Missing role "+k);return I.pool[pin].body;};
  const parse=Function(get("actual_parser")+";return declaration;")(),raw=Function(get("raw_parser")+";return parseDH16Declaration;")(),lex=Function(get("lexical")+";return q14ThreeLexical437;")()(),{norm,strip,split,atoms,call}=lex;
  const S=get("source"),A=get("audit"),P=get("parent_source"),D=parse(S,I.endpoint),PD=parse(P,I.parent_endpoint),R=raw(get("raw_source"),I.raw_endpoint),map=JSON.parse(get("operand_map"));
  eq("source pin",I.roles.source,"25930cdea98c2ee5d5e44793074b4ddb7aba24fd");eq("audit pin",I.roles.audit,"403d32fa27ed4a0688e07af989e6441e8cb4232b");
  ck("selected full identities",same(I.selected.source,I.pool[I.roles.source].record)&&same(I.selected.audit,I.pool[I.roles.audit].record));
  eq("two exact imports",JSON.stringify([...S.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1])),JSON.stringify([I.parent_module,I.raw_module]));
  eq("namespace",S.match(/^namespace\s+(\S+)/m)?.[1],I.module);
  eq("one public endpoint",JSON.stringify([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1])),JSON.stringify([I.endpoint]));
  eq("literal original13 header",D.header,PD.header);eq("seven named arguments",JSON.stringify(D.args),JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]));
  const marker="v 11=9 → q 14=9 →\n    ",payload=d=>{const n=d.result.indexOf(marker);if(n<0)throw Error("Missing actual selector marker");return d.result.slice(n+marker.length);};
  const prefix=D.result.slice(0,D.result.indexOf(marker)+marker.length),parentPrefix=PD.result.slice(0,PD.result.indexOf(marker)+marker.length),parts=split(payload(D),"∧");
  eq("original six arrows/lets/outer selectors",prefix,parentPrefix);eq("parent plus one consequence",parts.length,2);eq("entire latest parent retained",strip(parts[0]),strip(payload(PD)));
  const branch=split(parts[1],"→"),selectors=["s 14=1","s 15=0","d 17=17","r 17=8","q 18=14"];
  eq("five returned selectors plus conclusion",branch.length,6);selectors.forEach((x,j)=>eq("returned selector"+(j+1),norm(strip(branch[j])),x));
  const boundary="\n  have hWholeActual :=";must("actual frame boundaries",D.proof.includes(boundary)&&PD.proof.includes(boundary));
  const frame=D.proof.slice(0,D.proof.indexOf(boundary));eq("whole SAME frame literal",frame,PD.proof.slice(0,PD.proof.indexOf(boundary)));
  const helpers=["scalar_actual_zero_room","scalar_guard_sixteen","scalar_guard_low_one","scalar_actual_guard_thirteen","scalar_actual_guards_fourteen_fifteen","scalar_nine_ten_eleven_low","scalar_actual_guard_seventeen","scalar_actual_guard_twenty_one"];
  eq("exact eight copied helpers",JSON.stringify([...S.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1])),JSON.stringify(helpers));
  helpers.forEach((n,j)=>eq("literal helper "+n,raw(S,n).declaration,raw(j===7?get("q14third_source"):P,n).declaration));
  ck("no public solver",!/\b(?:omega|aesop|linarith|nlinarith|native_decide|simp_all|unfold)\b/.test(clean(D.proof)));ck("no proof holes or new axioms",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(clean(S)));
  const args13=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"],args15=[...args13,"hVNine","hQExceptional"];
  eq("complete latest parent15 call",JSON.stringify(call(D.proof,I.parent_module+"."+I.parent_endpoint,"\n  refine").map(norm)),JSON.stringify(args15));
  const rawCall=call(D.proof,I.raw_module+"."+I.raw_endpoint,"\n  intro hDT hRT hQX");
  eq("raw63 call length",rawCall.length,63);eq("raw63 binder names",JSON.stringify(R.args),JSON.stringify(I.expected_raw_argument_names));
  const ancestorName=get("raw_third_source").match(/^theorem\s+(\w+)/m)[1];eq("full original63 type compatible",norm(R.header),norm(raw(get("raw_third_source"),ancestorName).header));
  for(let j=0;j<63;j++){const m=map.raw_operands[j];ck("ordered raw operand"+(j+1)+" "+R.args[j],norm(rawCall[j])===norm(I.expected_raw_arguments[j])&&m.position===j+1&&m.name===R.args[j]&&norm(m.term)===norm(rawCall[j]));}
  const thirdName=get("q14third_source").match(/^theorem\s+(\w+)/m)[1],secondName=get("q14second_source").match(/^theorem\s+(\w+)/m)[1],T=parse(get("q14third_source"),thirdName),B=parse(get("q14second_source"),secondName),parentTop=split(payload(PD),"∧"),thirdTop=split(payload(T),"∧");
  eq("parent .1 is wholeQ14third",norm(strip(parentTop[0])),norm(strip(payload(T))));eq("parent .1.1 is wholeQ14second",norm(strip(thirdTop[0])),norm(strip(payload(B))));
  const secondPayload=split(split(split(payload(B),"∧").at(-1),"→").at(-1),"∧"),thirdPayload=split(split(thirdTop.at(-1),"→").at(-1),"∧");
  const guard=n=>"_root_.Direct196Nongrowth.DoubleLowGuard (s "+n+") (carry s "+n+"+backCarry s (N+1) "+(n+1)+") (carry v "+n+"+backCarry v (N+1) "+(n+1)+")";
  eq("second .1 is guard20",norm(strip(secondPayload[0])),norm(guard(20)));eq("second .2.1 is20<W",norm(strip(split(secondPayload[1],"∧")[0])),"20<W");eq("third .1 is guard21",norm(strip(thirdPayload[0])),norm(guard(21)));
  const tail=D.proof.slice(D.proof.indexOf(boundary));
  for(const[label,needle]of[
   ["parent retained","refine ⟨hWholeActual, ?_⟩"],
   ["second projection","have hSecond := hWholeActual.1.1.2 hSHOne hSKZero hDT hRT hQX"],
   ["third projection","have hThird := hWholeActual.1.2 hSHOne hSKZero hDT hRT hQX"],
   ["guard20 source","(carry v 20+backCarry v (N+1) 21) := hSecond.1"],
   ["guard21 source","(carry v 21+backCarry v (N+1) 22) := hThird.1"],
   ["room source","have hRoom20 : 20<W := hSecond.2.1"],
   ["copied room helper","scalar_actual_guard_twenty_one W hRoom20"],
   ["guard17 helper","scalar_actual_guard_seventeen W hRoom18"],
   ["actual all-column guard17","have hGuardT := hGuards 17 hGuardRoom17"],
   ["mirror17","rw [hMirror17] at hGuardT"],
   ["six-condition final call","exact hNoFourteen.2 hDT hRT hGuardT hQX hGuardZ hGuardK"]
  ])ck(label,norm(tail).includes(norm(needle)));
  const returned=split(split(R.result,"∧").at(-1),"→");eq("six raw returned conditions",returned.length,7);
  const spec=s=>s.replace(/\(i\+([0-9]+)\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\+([0-9]+)\b/g,(_,n)=>String(10+Number(n))).replace(/\(L\+4\)/g,"(N+1)").replace(/\(L\+3\)/g,"N").replace(/\(L\+2\)/g,"(W+2)").replace(/\(L\+1\)/g,"(W+1)").replace(/\bL\b/g,"W").replace(/\bf\b/g,"ff").replace(/\bi\b/g,"10");
  ["d 17=17","r 17=8",guard(17),"q 18=14",guard(20),guard(21)].forEach((x,j)=>eq("raw condition"+(j+1),norm(strip(spec(returned[j]))),norm(x)));
  eq("complete new consequence is exact specialization",norm(strip(branch.at(-1))),norm(strip(spec(returned.at(-1)))));
  const consequence=split(branch.at(-1),"∧");eq("no14 and exact classification",consequence.length,2);eq("S21 not14",norm(consequence[0]),"s 21≠14");
  const rowParts=split(consequence[1],"∧"),rows=split(rowParts[0],"∨");eq("five full correlated rows",rows.length,5);
  I.expected_rows.forEach((row,j)=>eq("row"+(j+1),norm(strip(rows[j])),norm(row.map((v,k)=>["d","u","r","q","s"][k]+" 21="+v).join(" ∧ "))));
  eq("exact four-value S21 union",norm(strip(rowParts[1])),"s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11");
  eq("map complete header",map.original_actual_header,D.header);eq("map complete result",map.complete_result,D.result);eq("map complete public proof",norm(map.complete_public_proof),norm(D.proof));
  eq("map full raw header",map.raw_header,R.header);eq("map actual consequence",norm(strip(map.actual_profile)),norm(strip(branch.at(-1))));
  ck("no added caller guard/room/helper/solver",map.new_caller_guard===0&&map.new_caller_room===0&&map.new_private_helpers===0&&map.new_public_solver===0);
  eq("audit imports selected module only",JSON.stringify([...A.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1])),JSON.stringify([I.module]));
  let count=0;const named=A.replace(/^example\b/gm,()=>"theorem FullAudit"+(++count)),arities=[13,15,16,17,18,19,20],extras=["hSHOne","hSKZero","hDT","hRT","hQX"];eq("seven complete audits",count,7);eq("exact applied arities",JSON.stringify(I.audit_arities),JSON.stringify(arities));
  for(let j=0;j<7;j++){
   const q=parse(named,"FullAudit"+(j+1)),proof=clean(q.proof),fq=I.module+"."+I.endpoint,pos=proof.indexOf(fq);
   eq("full"+arities[j]+" header",q.header,D.header);eq("full"+arities[j]+" complete result",norm(q.result),norm(j<2?D.result:prefix+strip(parts[1])));
   ck("full"+arities[j]+" one qualified call",pos>=0&&proof.indexOf(fq,pos+fq.length)<0);
   const end=j<2?proof.length:proof.indexOf("\n  exact hActual.2",pos),terms=atoms(proof.slice(pos+fq.length,end));
   eq("full"+arities[j]+" actual arguments",JSON.stringify(terms.map(norm)),JSON.stringify(j===0?args13:args15));
   if(j>=2){const x=extras.slice(0,j-1);eq("full"+arities[j]+" projection",norm(proof.slice(proof.indexOf("exact hActual.2"))),"exact hActual.2 "+x.join(" "));eq("full"+arities[j]+" applied count",terms.length+x.length,arities[j]);}
   else eq("full"+arities[j]+" applied count",terms.length,arities[j]);
   ck("full"+arities[j]+" no solver or hole",!/\b(?:omega|native_decide|aesop|sorry|admit)\b/.test(proof));
  }
  eq("one qualified axiom query",JSON.stringify([...A.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1])),JSON.stringify([I.module+"."+I.endpoint]));
  function inverse(role,creation){
   const inv=JSON.parse(get(role));eq(role+" pair count",inv.pairs.length,2);let stageCount=0,positionCount=0;
   for(const[pin,w]of Object.entries(inv.pool))ck(role+" whole pool "+pin,same(id(w.body),w.record)&&pin===w.record.computed_git_blob);
   for(const pair of inv.pairs){
    let current=pair.before.computed_git_blob;must(role+" endpoints",!!inv.pool[current]&&!!inv.pool[pair.after.computed_git_blob]);
    ck(role+" endpoint records",same(pair.before,inv.pool[current].record)&&same(pair.after,inv.pool[pair.after.computed_git_blob].record));
    for(const st of pair.stages){
     stageCount++;eq(role+" literal before key",st.before,current);must(role+" string stage keys",typeof st.before==="string"&&typeof st.after==="string"&&!!inv.pool[st.before]&&!!inv.pool[st.after]);
     const before=inv.pool[st.before].body,after=inv.pool[st.after].body;let made="",b=0;
     for(const x of st.positions){positionCount++;must(role+" bounded coordinates",Number.isInteger(x.before_start)&&Number.isInteger(x.after_start)&&x.before_start>=b);eq(role+" removed span",before.slice(x.before_start,x.before_start+x.removed.length),x.removed);made+=before.slice(b,x.before_start);eq(role+" after coordinate",made.length,x.after_start);made+=x.inserted;b=x.before_start+x.removed.length;}
     made+=before.slice(b);eq(role+" forward complete body",made,after);
     let undone="",a=0;for(const x of st.positions){eq(role+" inserted span",after.slice(x.after_start,x.after_start+x.inserted.length),x.inserted);undone+=after.slice(a,x.after_start)+x.removed;a=x.after_start+x.inserted.length;}undone+=after.slice(a);eq(role+" reverse complete body",undone,before);current=st.after;
    }
    eq(role+" final chain",current,pair.after.computed_git_blob);ck(role+" exact selected endpoint",[I.roles.source,I.roles.audit].includes(current));
    if(creation)eq(role+" starts empty",inv.pool[pair.before.computed_git_blob].body,"");else ck(role+" exact latest donor",[I.roles.parent_source,I.roles.parent_audit].includes(pair.before.computed_git_blob));
   }
   eq(role+" stages2",stageCount,2);eq(role+" positions2",positionCount,2);
  }
  inverse("creation_inverse",true);inverse("donor_inverse",false);
  const first=JSON.parse(get("first_complete")),late=JSON.parse(get("late_closure")),rawPeer=JSON.parse(get("raw_peer_review")),rawIndex=JSON.parse(get("raw_index")),parentReview=JSON.parse(get("parent_review"));
  eq("first complete source body unchanged",first.source_body,S);eq("first complete audit body unchanged",first.audit_body,A);eq("first complete source comparison0",first.source_comparison_invocations,0);
  ck("late raw332 exact selected pair",same(rawPeer.selected.source,I.pool[I.roles.raw_source].record)&&same(rawPeer.selected.audit,I.pool[I.roles.raw_audit].record)&&rawPeer.status==="PASS_INDEPENDENT_SOURCE332_MANUAL14_NATIVE_PENDING");
  ck("raw author152/1 plus focused11 retained",rawIndex.source_comparison.first_passed===152&&rawIndex.source_comparison.first_failed===1&&rawIndex.source_comparison.focused_passed===11&&rawIndex.source_comparison.effective_original_observations===153&&rawIndex.source_comparison.first_pass_claim===false);
  eq("parent author closure qualified315",parentReview.status,"PASS_EFFECTIVE_SOURCE315_AFTER_NARROW_RECOVERY_NATIVE_PENDING");
  ck("late closure leaves first bytes untouched",late.creation_pending_annotations_preserved===true&&late.selected_edits===0);
  ck("native/object/axioms remain null",I.native_result===null&&I.object===null&&I.observed_axioms===null&&first.native_result===null);
  eq("fifteen manual topics",I.manual_topics.length,15);
  Object.assign(facts,{selected:I.selected,full_header:D.header,full_result:D.result,raw_arguments:rawCall,new_consequence:branch.at(-1),rows:I.expected_rows,audit_arities:arities,copied_helpers:helpers,direct_bodies:Object.keys(I.pool).length});
 }catch(e){return{schema:"p196-actual13-q14-no-fourteen-source-checks436-v1",status:"ERROR_WITH_COMPLETED_OBSERVATIONS_RETAINED",checks,count:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),error:{name:e.name,message:e.message,stack:e.stack},facts,native_result:null};}
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-actual13-q14-no-fourteen-source-checks436-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_NATIVE_UNRUN",checks,count:checks.length,passed:checks.length-failures.length,failures,error:null,facts,native_result:null};
}
