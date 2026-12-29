function compare001Third436(I,U){
 const B=I.bodies,S=B.source.body,A=B.audit.body;
 const observations=[];
 const compact=x=>x.replace(/\s+/g,"");
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const identity=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));return r.bytes===w.record.bytes&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256;};
 const check=(name,f)=>{try{const detail=f();observations.push({name,pass:detail===true,detail:detail===true?"PASS":detail});}catch(e){observations.push({name,pass:false,error:String(e)});}};
 function parse(sig){
  let depth=0,start=-1,cut=-1;const args=[];
  for(let i=0;i<sig.length;i++){
   const c=sig[i];
   if(c===":"&&depth===0){cut=i;break;}
   if(c==="("){if(depth===0)start=i+1;depth++;}
   if(c===")"){depth--;if(depth<0)throw Error("Unbalanced public binder");if(depth===0){const t=sig.slice(start,i),col=t.indexOf(":");if(col<0)throw Error("Missing binder colon");args.push(...t.slice(0,col).trim().split(/\s+/));}}
  }
  if(cut<0||depth!==0)throw Error("Missing top-level result");
  return {args,binders:sig.slice(0,cut).trim(),result:sig.slice(cut+1).trim()};
 }
 function decl(s,n,priv=false){
  const tag=(priv?"private theorem ":"theorem ")+n;
  const at=s.indexOf(tag);if(at<0||s.indexOf(tag,at+tag.length)>=0)throw Error("Declaration custody "+n);
  const stop=s.indexOf(":= by",at);if(stop<0)throw Error("Complete proof separator "+n);
  const rest=s.slice(stop+5),m=/\n(?:private theorem |theorem |def |\/--|#print|end )/.exec(rest);
  const end=m?stop+5+m.index:s.length;
  return {...parse(s.slice(at+tag.length,stop)),proof:s.slice(stop+5,end).trim(),whole:s.slice(at,end).trim()};
 }
 function definition(s,n){
  const at=s.indexOf("def "+n+" ");if(at<0)throw Error("Definition "+n);
  const rest=s.slice(at),m=/\n(?:private theorem |theorem |def |\/--|#print|end )/.exec(rest);
  const whole=(m?rest.slice(0,m.index):rest).trim();
  const cut=/:\s*Prop\s*:=/.exec(whole);if(!cut)throw Error("Prop definition "+n);
  return {whole,body:whole.slice(cut.index+cut[0].length).trim()};
 }
 function afterLets(x){
  return x.replace(/^let v := nextColumns u L\s+let r := nextColumns v L\s+let g := nextColumns r L\s+/,"");
 }
 function firstParen(x){
  if(x[0]!=="(")throw Error("Expected retained conjunct");
  let d=0;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;else if(x[i]===")"){d--;if(d===0)return {inside:x.slice(1,i),tail:x.slice(i+1).trim()};}}
  throw Error("Unclosed retained conjunct");
 }
 function balanced(s){
  s=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const st=[],open={"(":")","[":"]","{":"}","⟨":"⟩"},close=new Set(Object.values(open));
  for(const c of s){if(open[c])st.push(open[c]);else if(close.has(c)&&st.pop()!==c)return false;}
  return st.length===0;
 }
 const names=["physical001_nine_third_profiles","physical001_nine_nine_third_profiles"];
 let D,N,audits;
 check("Complete direct-body identities, unchanged first pair and author packet binding",()=>{
  const F=JSON.parse(B.first.body);
  return I.body_count===24&&Object.keys(B).length===24&&Object.values(B).every(identity)&&
    same(I.selected,{source:B.source.record,audit:B.audit.record})&&F.source.body===S&&F.audit.body===A&&F.source_comparison_invocations===0;
 });
 check("Complete full10/full11 types and imported applications, including let results",()=>{
  D=decl(S,names[0]);N=decl(S,names[1]);
  const args=["u","L","hu","hL","hu0","hcU","hcV","hcR","hG0","hG1"];
  const marks=[...A.matchAll(/^example /gm)].map(m=>m.index);
  audits=marks.map((at,i)=>{const stop=A.indexOf(":= by",at),end=marks[i+1]??A.indexOf("\n#print",stop);return {...parse(A.slice(at+8,stop)),proof:A.slice(stop+5,end).trim()};});
  return balanced(S)&&balanced(A)&&same(D.args,args)&&same(N.args,[...args,"hG2"])&&
   compact(D.binders).includes("(hL:3≤L)")&&
   compact(N.binders)===compact(D.binders+"(hG2 : nextColumns (nextColumns (nextColumns u L) L) L 2=9)")&&
   audits.length===2&&[D,N].every((d,i)=>same(audits[i].args,d.args)&&compact(audits[i].binders)===compact(d.binders)&&compact(audits[i].result)===compact(d.result)&&compact(audits[i].proof)===compact("exact "+names[i]+" "+d.args.join(" ")));
 });
 check("Whole raw001 and whole third result retained, with exact one-call joins",()=>{
  const R=decl(B.raw_source.body,"physical001_second_profiles");
  const r=firstParen(afterLets(D.result)),n=firstParen(afterLets(N.result));
  return compact(r.inside)===compact(afterLets(R.result))&&compact(n.inside)===compact(afterLets(D.result))&&
   D.proof.includes("have hRetained := hFull")&&N.proof.includes("have hRetained := hWhole")&&
   compact(D.proof).includes(compact("physical001_second_profiles u L hu hRoom.1 hu0 hcU hcV hcR hG0"))&&
   compact(D.proof).includes(compact("nine_profile (u 1) (v 1) (r 1) (g 1) (carry u (L-2)) (carry v (L-2)) (carry r (L-2)) hSecond hG1"))&&
   compact(N.proof).includes(compact(names[0]+" u L hu hL hu0 hcU hcV hcR hG0 hG1"))&&
   (D.proof.match(/\bphysical001_second_profiles\b/g)||[]).length===1&&(D.proof.match(/\bnine_profile\b/g)||[]).length===1;
 });
 check("Six plus six complete factored groups and the four G2nine alternatives",()=>{
  const T=I.independent_expectations.tables;
  const row=r=>"("+["a="+r[0],"b="+r[1],"c="+r[2],"z="+r[3],"h="+r[4],...(r[5]==="free"?[]:["k="+r[5]]),...(r[6]==="free"?[]:["j="+r[6]])].join(" ∧ ")+")";
  const expected=rows=>"k≤1 ∧ j≤1 ∧ ("+rows.map(row).join(" ∨ ")+")";
  const nine="r 2=9 ∧ carry r (L-3)=1 ∧ ("+T.nine.map(x=>"(u 1="+x.U1+" ∧ u 2="+x.U2+" ∧ v 2="+x.V2+" ∧ carry u (L-3)="+x.h+" ∧ carry v (L-3)="+x.k+")").join(" ∨ ")+")";
  return T.four.length===6&&T.seven.length===6&&T.nine.length===4&&
   compact(definition(S,"FourThirdProfiles").body)===compact(expected(T.four))&&
   compact(definition(S,"SevenThirdProfiles").body)===compact(expected(T.seven))&&
   compact(firstParen(afterLets(N.result)).tail)===compact("∧ "+nine)&&
   T.nine.every(x=>x.R2===9&&x.j===1);
 });
 check("All eleven current/reflected equations, room and actual Foundation operands",()=>{
  const expected=I.independent_expectations.eleven_equations;
  const proof=compact(D.proof);
  const calls=[
   "next_column_no_overflow u L 2 hRoom.2.1 hu.2.2.2.1 hcU",
   "next_column_no_overflow v L 2 hRoom.2.1 hv.2.2.2.1 hcV",
   "next_column_overflow_interior r L 2 (by decide) hRoom.2.1 hr.2.2.2.1 hcR",
   ...["u","v","r"].map(q=>"folded_carry_transition "+q+" L 2 hRoom.2.1 h"+q+".2.2.2.1")
  ];
  return expected.length===11&&compact(definition(S,"ThirdEquations").body)===compact(expected.join(" ∧ "))&&
   compact(decl(S,"third_room",true).result)===compact("2 ≤ L ∧ 2 < L ∧ L-1-2=L-3 ∧ L-2+1=L-1")&&
   calls.every(c=>proof.includes(compact(c)))&&
   proof.includes(compact("hRoom.2.2.2,hrBackOne,hrOne,hrTwo,hRRefOne"))&&
   B.foundation.body.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10")&&
   proof.includes(compact("⟨huTwo,hrTwo,huThree,hvThree,hrThree,hURef,hVRef,hRRef,hUV,hVR,hRG⟩"));
 });
 check("Scalar hypotheses supplied from all coefficient and bit bounds; current V inlet retained",()=>{
  const proof=compact(D.proof);
  const coeff=["u","v","r"].every(q=>proof.includes(compact("have h"+q+"Bound := h"+q+".2.2.1 2 hRoom.2.1")));
  const bits=["u","v","r"].every(q=>proof.includes(compact("carry_bounded "+q+" L h"+q+".2.2.1 (L-3) (Nat.sub_le L 3)")));
  const tail="huBound hvBound hrBound hh hk hj hURef' hUV' hVRef hVR' hRRef hRGDiv";
  return coeff&&bits&&(D.proof.match(/huBound hvBound hrBound hh hk hj/g)||[]).length===2&&
   ["four","seven"].every(n=>proof.includes(compact("scalar_"+n+"_third (u 2) (v 2) (r 2) (g 2) (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) "+tail)))&&
   proof.includes(compact("have hvTwo : carry v 2=0"))&&proof.includes(compact("have hvTwo : carry v 2=1"))&&
   proof.includes(compact("r 2+10*((v 2+1)/10+1)=2*v 2+1+carry v (L-3)"))&&
   ["four","seven"].every(n=>{const d=decl(S,"scalar_"+n+"_third",true);return ["(ha:a≤18)","(hb:b≤18)","(_hc:c≤18)","(hh:h≤1)","(hk:k≤1)","(hj:j≤1)"].every(x=>compact(d.binders).includes(x))&&!/\bomega\b/.test(d.proof);});
 });
 check("Seventeen helper contracts, three exact donor copies and bounded tactic vocabulary",()=>{
  const helperNames=[...S.matchAll(/^private theorem (\S+)/gm)].map(m=>m[1]);
  const copies=[["bit_cases","bit_cases"],["solve_sum","solve_sum"],["middle_second_bound","middle_zero_bound"]];
  const original=B.raw_source.body,native=B.peer_raw_native_successor.body;
  return helperNames.length===17&&same(helperNames,I.manual.helper_assessments.map(x=>x[0]))&&
   copies.every(([old,n])=>{const a=decl(original,old,true).whole,b=decl(native,old,true).whole,c=decl(S,n,true).whole;return a===b&&a.replace("private theorem "+old,"private theorem "+n)===c;})&&
   helperNames.every(n=>{const d=decl(S,n,true);if(!/\bomega\b/.test(d.proof))return true;const m=[...d.binders.matchAll(/\(([^()]*) : Nat\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0);return m<=4;})&&
   !/\b(sorry|admit|norm_num|interval_cases|by_contra|native_decide)\b/.test(S)&&
   !/\bomega\b/.test(D.proof+N.proof)&&
   same(S.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.Earlier001SecondColumn"]);
 });
 check("Published raw001 successor binding preserves all four public contracts and the predicate",()=>{
  const old=B.raw_source.body,cur=B.peer_raw_native_successor.body,R=JSON.parse(B.peer_raw_native_result.body);
  const pubs=["physical001_second_profiles","profile_bounds","profile_after_head_exclusions","nine_profile"];
  return pubs.every(n=>{const a=decl(old,n),b=decl(cur,n);return a.binders===b.binders&&a.result===b.result;})&&
   definition(old,"SecondProfiles").whole===definition(cur,"SecondProfiles").whole&&
   R.source_git_blob===B.peer_raw_native_successor.record.computed_git_blob&&
   R.original_source_git_blob===B.raw_source.record.computed_git_blob&&R.audit_git_blob===B.raw_audit.record.computed_git_blob&&
   R.status==="COMPILE_SAME_OBJECT_REPLAY_FULL_AUDIT_PASS"&&
   ["06_compile","07_replay","08_audit"].every(k=>R.stages[k].returncode===0)&&
   ["01_compile","02_compile","03_compile","04_compile","05_compile"].every(k=>R.stages[k].object_sha256===null)&&
   R.stages["05_compile"].returncode===-9&&R.failed_attempts.length===5&&
   same(R.public_input_counts,[9,8,10,9])&&R.accepted_provider_recompiles===0&&R.accepted_provider_replays===0;
 });
 check("Complete creation text custody and original author outcome retained without execution",()=>{
  const V=JSON.parse(B.inverse.body),C=JSON.parse(B.peer_author_checks.body),H=JSON.parse(B.peer_author_history.body);
  return same(V.counts,{pairs:2,stages:2,positions:2,whole_bodies:3})&&V.bodies.every(identity)&&
   V.pairs.every((q,i)=>{const target=[B.source,B.audit][i],s=q.stages[0],x=s.spans[0];return q.before.bytes===0&&same(q.after,target.record)&&q.stages.length===1&&s.spans.length===1&&x.offset_utf16===0&&x.deleted===""&&x.inserted===target.body;})&&
   C.status==="PASS"&&C.total===19&&C.passed===19&&C.failed.length===0&&
   H.selected_source_corrections===0&&H.selected_audit_corrections===0&&
   H.checker_preparation.invocations_before===0&&H.checker_preparation.source_changes===0&&
   H.preparation.some(x=>x.status==="NOT_FOUND");
 });
 check("Complete axiom-query coverage and independently frozen mathematical review qualification",()=>{
  const all=["FourThirdProfiles","SevenThirdProfiles","ThirdEquations",...names];
  return all.every(n=>S.includes("#print axioms "+n)&&A.includes("#print axioms P196.Direct196Nongrowth.Earlier001NineThirdColumn."+n))&&
   I.manual.topic_count===18&&I.manual.helper_count===17&&I.manual.concrete_source_defects_found.length===0&&
   I.restrictions.comparison_invocations_before===0&&Object.values(I.restrictions).every(x=>x===0)&&
   I.preparation_history.length===2;
 });
 return {schema:"P196.Earlier001Third.Independent436.Checks.v1",status:observations.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_OBSERVATION",total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),observations,source_changes:0,new_source_comparison_invocations:1,author_replay:0,provider_replay:0,lean:0,native:0,numerical_model:0,inverse_rank_evaluation:0,qualification:"Literal/source/API observations plus separately frozen manual mathematical review. No Lean verification of the new theorem."};
}
