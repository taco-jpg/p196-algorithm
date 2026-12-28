"use strict";
function observeOddCenterRepair436(input,U){
 const body=r=>input.pool[input.roles[r]].body,data=r=>JSON.parse(body(r));
 const old=body("original_source"),s=body("corrected_source"),a=body("original_audit");
 const names=["odd_middle_eight_scalar","odd_middle_eighteen_scalar"],observations=[];
 function check(id,topic,f){try{observations.push({id,topic,pass:!!f()});}catch(e){observations.push({id,topic,pass:false,error:String(e&&e.message||e)});}}
 function span(text,name){
  const start=text.indexOf("private theorem "+name+" ");
  if(start<0)throw Error("Missing scalar "+name);
  const proof=text.indexOf(" := by",start);
  const end=text.indexOf("\nprivate theorem ",proof+1);
  if(proof<0||end<0)throw Error("Missing scalar boundary "+name);
  return{start,proof_start:proof+" := by".length,end,header:text.slice(start,proof),body:text.slice(proof+" := by".length,end)};
 }
 function masked(text){
  const spans=names.map(n=>({...span(text,n),name:n})).sort((a,b)=>b.proof_start-a.proof_start);
  for(const x of spans)text=text.slice(0,x.proof_start)+"\n  <REPAIRED_BODY_"+x.name+">\n"+text.slice(x.end);
  return text;
 }
 check("01","Exact selected source and unchanged audit",()=>["original_source","corrected_source","original_audit"].every(k=>{
  const x=input.pool[input.roles[k]],z=U.rawIdentity(U.utf8Encode(x.body,33554432));
  return z.computed_git_blob===input.roles[k]&&z.bytes===x.bytes&&z.sha256===x.sha256;
 })&&input.roles.corrected_source==="4bc8e184e65602762ee2df607ef6d60f14435c50"&&input.roles.original_audit==="cc42772458a254c2742505c7c5d9bf6322b91e74");
 check("02","Only the two private proof bodies change",()=>masked(old)===masked(s)&&names.every(n=>span(old,n).header===span(s,n).header&&span(old,n).body.trim()==="omega"));
 check("03","Derived carry bounds and exact binary splits",()=>names.every(n=>{
  const b=span(s,n).body;
  return ["c0","c1","c2"].every(c=>b.includes("have h"+c+" : "+c+" ≤ 1 := by omega")&&b.includes("have h"+c+"Cases : "+c+" = 0 ∨ "+c+" = 1 := by omega"))&&
   b.includes("rcases hc0Cases with rfl | rfl <;>\n    rcases hc1Cases with rfl | rfl <;>\n    rcases hc2Cases with rfl | rfl <;>\n    omega");
 }));
 check("04","Complete public and admissible data suffix unchanged",()=>{
  const p="private theorem odd_middle_data",t="theorem growing_odd_middle_eight_eighteen";
  return old.slice(old.indexOf(p))===s.slice(s.indexOf(p))&&old.slice(old.indexOf(t))===s.slice(s.indexOf(t))&&
   s.startsWith("import P196.Foundations.LychrelDigitSums\n")&&!/\b(sorry|admit|native_decide)\b/.test(s);
 });
 check("05","Full8 imported audit and retained public type",()=>{
  const name="growing_odd_middle_eight_eighteen",t=s.slice(s.indexOf("theorem "+name));
  const stop=t.indexOf(" := by"),head=t.slice(("theorem "+name).length,stop).trim();
  const begin=a.indexOf("example")+7,finish=a.indexOf(" :=\n",begin);
  return a.slice(begin,finish).trim()===head&&a.includes(name+" q N j hq hN hj hGrow hTarget")&&
   a.includes("#print axioms P196.Direct196Nongrowth.GrowingOddMiddleEightEighteen."+name);
 });
 check("06","Both directions of the exact new two-stage inverse",()=>{
  const v=data("author_inverse"),st=v.stages;
  return v.counts.pairs===1&&v.counts.stages===2&&v.counts.positions===2&&v.counts.whole_bodies===3&&
   st.length===2&&st[0].before_body===old&&st[1].after_body===s&&st[0].after_body===st[1].before_body&&
   st.every((x,i)=>x.name===names[i]&&x.before_body.slice(x.offset,x.offset+x.deleted.length)===x.deleted&&
    x.before_body.slice(0,x.offset)+x.inserted+x.before_body.slice(x.offset+x.deleted.length)===x.after_body&&
    x.after_body.slice(x.offset,x.offset+x.inserted.length)===x.inserted&&
    x.after_body.slice(0,x.offset)+x.deleted+x.after_body.slice(x.offset+x.inserted.length)===x.before_body);
 });
 check("07","Original failed native history preserved",()=>{
  const f=data("actual_failure");
  return f.source.git_blob===input.roles.original_source&&f.audit.git_blob===input.roles.original_audit&&f.native_calls===1&&
   f.results.length===1&&f.results[0].kind==="compile"&&f.results[0].status==="FAILED"&&f.results[0].exit_code===1&&
   f.active_seconds===1.7004036089929286&&f.retained_products.length===0&&
   f.results[0].stdout.includes(":46:2: error: omega could not prove the goal:")&&f.results[0].stdout.includes(":57:2: error: omega could not prove the goal:");
 });
 check("08","Root author and reviewer qualification",()=>{
  const ix=data("author_index"),rv=data("author_review"),fi=data("first");
  return ix.selected.source.computed_git_blob===input.roles.corrected_source&&
   rv.selected.audit.computed_git_blob===input.roles.original_audit&&rv.author_comparison_invocations===0&&
   fi.source_body===s&&fi.audit_body===a&&input.comparison_invocations===0&&input.reviewer_native_calls===0&&
   input.disclosure.original_source_author===true&&input.disclosure.repair_source_author==="Root179";
 });
 return{schema:"P196_ODD_CENTER_REPAIR_INDEPENDENT_OBSERVATIONS_V1",status:observations.every(x=>x.pass)?"PASS_NARROW_SOURCE_API_ONLY":"SOURCE_OBSERVATION_FAILURE",observations,
 summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},
 reviewer_native_calls:0,old_gate_replays:0,numerical_model_runs:0,qualification:"No compilation or mathematical admission is claimed."};
}
