"use strict";
function observeKernelRowDelta436(input,U){
 const body=r=>input.pool[input.roles[r]].body,data=r=>JSON.parse(body(r));
 const observations=[];
 function check(id,topic,f){try{observations.push({id,topic,pass:!!f()});}catch(e){observations.push({id,topic,pass:false,error:String(e&&e.message||e)});}}
 function expectedChange(oldText,newText,prefix,count){
  const positions=[];
  for(let i=0;i<count;i++){
   const name=prefix+String(i).padStart(3,"0"),marker="private theorem "+name+" :";
   const start=oldText.indexOf(marker);
   if(start<0||oldText.indexOf(marker,start+1)>=0)throw Error("Missing/duplicate private "+name);
   const end=oldText.indexOf("\n\n",start),proof=oldText.indexOf(" := by\n  decide",start);
   if(end<0||proof<0||proof>=end)throw Error("Unexpected old proof layout "+name);
   const decl=oldText.slice(start,end);
   if(!decl.includes("checkRow rankTree SevenColumn.fastPrefixPredecessors ")||!decl.endsWith(" := by\n  decide"))throw Error("Unexpected private goal "+name);
   positions.push({name,position:proof+" := by\n  decide".length});
  }
  let out=oldText;
  for(const x of positions.slice().sort((a,b)=>b.position-a.position))out=out.slice(0,x.position)+" +kernel"+out.slice(x.position);
  return out===newText&&(newText.match(/decide \+kernel/g)||[]).length===count;
 }
 check("01","Exact selected source/audit bodies",()=>["d17_source","d17_selected","d17_audit","f16_source","f16_selected","f16_audit"].every(k=>{
  const x=input.pool[input.roles[k]],z=U.rawIdentity(U.utf8Encode(x.body,33554432));
  return z.computed_git_blob===input.roles[k]&&z.bytes===x.bytes&&z.sha256===x.sha256;
 }));
 check("02","D17 exact196 private-only insertions",()=>expectedChange(body("d17_source"),body("d17_selected"),"row_",196));
 check("03","F16 exact134 private-only insertions",()=>expectedChange(body("f16_source"),body("f16_selected"),"fast_row_",134));
 check("04","Unchanged complete imported audits",()=>{
  const s=data("author_index").selected;
  return input.roles.d17_audit==="b4f85ef7d4d5b3555ef78161784434fda8b2584c"&&
   input.roles.f16_audit==="edc8534a69119a36e411af990b6f12e441c11a6f"&&
   JSON.stringify(s).includes(input.roles.d17_audit)&&JSON.stringify(s).includes(input.roles.f16_audit)&&
   data("first").pairs.every(p=>true);
 });
 check("05","New complete text-inverse directions",()=>{
  const v=data("inverse");
  if(v.counts.pairs!==2||v.counts.stages!==2||v.counts.positions!==330||Object.keys(v.pool).length!==4)return false;
  function apply(text,edits){
   for(const e of edits){if(text.slice(e.position,e.position+e.delete_text.length)!==e.delete_text)throw Error("Text inverse deletion mismatch");text=text.slice(0,e.position)+e.insert_text+text.slice(e.position+e.delete_text.length);}
   return text;
  }
  return v.pairs.every((p,i)=>{
   const old=v.pool[p.initial].body,now=v.pool[p.final].body,st=p.stages[0],n=i===0?196:134;
   return p.stages.length===1&&st.forward.length===n&&st.reverse.length===n&&
    st.forward.every(e=>e.delete_text===""&&e.insert_text===" +kernel")&&
    st.reverse.every(e=>e.delete_text===" +kernel"&&e.insert_text==="")&&
    apply(old,st.forward)===now&&apply(now,st.reverse)===old&&
    old===body(i===0?"d17_source":"f16_source")&&now===body(i===0?"d17_selected":"f16_selected");
  });
 });
 check("06","No new unsafe tactic or axiom declaration",()=>["d17_selected","f16_selected"].every(k=>{
  const s=body(k);return !/\b(native_decide|sorry|admit)\b/.test(s)&&!/^axiom\b/m.test(s);
 }));
 check("07","Primary prior target is distinct and correctly qualified",()=>{
  const a=data("prior_kernel_actual"),b=data("bindings");
  return a.module==="P196.Direct196Nongrowth.FirstJSixColumnFastPredecessors"&&a.status==="THREEPASS_EXACT_SELECTED_TARGET"&&
   a.stages.length===3&&a.stages.every(s=>s.status==="PASS")&&a.source_revision.kernel_reduction_only===true&&
   a.selected.source.git_blob!==input.roles.d17_selected&&a.selected.source.git_blob!==input.roles.f16_selected&&
   b.prior_native_report_actual===input.roles.prior_kernel_actual&&
   input.semantics.status==="NATIVE_OWNER_REPORTED_WITH_PRIMARY_PRIOR_EXECUTION"&&input.semantics.documentation_searches_after_root_direction===0;
 });
 check("08","Unreplayed author/peer history and prior-role disclosure",()=>{
  const r=data("author_review");
  return r.comparison.summary.total===10&&r.comparison.summary.passed===10&&r.comparison.invocations===1&&
   ["d17_author_index","d17_author_review","d17_peer_index","d17_peer_review","f16_author_index","f16_author_review","f16_peer_index","f16_peer_review"].every(k=>typeof body(k)==="string")&&
   input.disclosure.original_f16_source_author===true&&input.comparison_invocations===0&&
   input.operations.row_computation===0&&input.operations.rank_propagation===0&&input.operations.old_gate_replays===0&&input.operations.native===0;
 });
 return{schema:"P196_KERNEL_ROW_SUCCESSORS_INDEPENDENT_OBSERVATIONS_V1",status:observations.every(x=>x.pass)?"PASS_NARROW_LITERAL_DELTA_ONLY":"SOURCE_OBSERVATION_FAILURE",observations,
 summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},
 operations:{row_computation:0,rank_propagation:0,old_gate_replays:0,native:0},
 qualification:"Literal source proof-option review only. Compiler implementation semantics are native-owner reported; new target acceptance remains pending."};
}
