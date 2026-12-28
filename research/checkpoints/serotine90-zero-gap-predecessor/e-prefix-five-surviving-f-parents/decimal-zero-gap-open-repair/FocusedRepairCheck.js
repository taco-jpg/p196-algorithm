"use strict";
function observeEFiveOpenRepair436(input,U){
 const body=r=>input.pool[input.roles[r]].body,data=r=>JSON.parse(body(r));
 const oldLine="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n";
 const newLine="open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\n";
 const observations=[];
 function check(id,topic,f){try{observations.push({id,topic,pass:!!f()});}catch(e){observations.push({id,topic,pass:false,error:String(e&&e.message||e)});}}
 function changed(role,index){
  const b=body("old_"+role),a=body(role),inv=data("inverse"),st=inv.pairs[index].stages[0],fw=st.forward[0],rv=st.reverse[0];
  const z=U.rawIdentity(U.utf8Encode(a,33554432));
  return b.split(oldLine).length===2&&a===b.replace(oldLine,newLine)&&a.split(newLine).length===2&&
   z.computed_git_blob===input.roles[role]&&
   fw.position===b.indexOf(oldLine)&&fw.delete_text===oldLine&&fw.insert_text===newLine&&
   rv.position===fw.position&&rv.delete_text===newLine&&rv.insert_text===oldLine&&
   b.slice(0,fw.position)+fw.insert_text+b.slice(fw.position+fw.delete_text.length)===a&&
   a.slice(0,rv.position)+rv.insert_text+a.slice(rv.position+rv.delete_text.length)===b;
 }
 check("01","Source has exactly one namespace insertion",()=>changed("source",0));
 check("02","Audit has exactly one namespace insertion",()=>changed("audit",1));
 check("03","Exact existing backCarry namespace provider",()=>{
  const s=body("provider"),p=input.namespace_provider;
  return s.slice(p.namespace_offset).startsWith("namespace DecimalZeroGap")&&
   s.slice(p.definition_offset).startsWith("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)")&&
   p.namespace_offset<p.definition_offset&&!s.slice(p.namespace_offset,p.definition_offset).includes("end DecimalZeroGap");
 });
 check("04","Original history and complete inverse remain intact",()=>{
  const old=data("original_inverse"),v=data("complete_inverse"),c=data("original_checks"),f=data("first");
  return old.pairs.length===2&&v.counts.pairs===2&&v.counts.stages===4&&Object.keys(v.pool).length===5&&
   v.pairs.every((x,i)=>JSON.stringify(x.stages[0])===JSON.stringify(old.pairs[i].stages[0])&&x.stages.length===2)&&
   c.summary.total===8&&c.summary.passed===8&&c.summary.failed===0&&
   f.source_body===body("source")&&f.audit_body===body("audit")&&
   f.compiler_failure_observed===false&&input.focused_invocations===0&&input.old_author_replays===0&&input.native===0;
 });
 return{schema:"P196_E_FIVE_PARENTS_OPEN_REPAIR_FOCUSED_OBSERVATIONS_V1",status:observations.every(x=>x.pass)?"PASS_NARROW_SOURCE_RESOLUTION_REPAIR":"FOCUSED_OBSERVATION_FAILURE",observations,
 summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},
 old_author_replays:0,native:0,compiler_failure_observed:false,
 qualification:"Only new namespace delta and its custody were checked; no dependency proof or original8 comparison was replayed."};
}
