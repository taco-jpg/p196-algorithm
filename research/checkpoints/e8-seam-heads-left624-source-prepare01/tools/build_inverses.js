function buildSeamInverse(X,H,G,U,parse){
 const canonical=v=>JSON.stringify(H.canon(v)),out={schema:"p196.e8.seam-heads-left624-complete-control-inverses.v1",status:"EXACT_BIDIRECTIONAL_COMPLETE_BYTES",text:[],json:[]};
 function fullGroups(label,oldText,newText,kind){
  let t=oldText,groups=[];
  function add(name,a,b){if(a===b)return;const off=t.indexOf(a);if(off<0||t.indexOf(a,off+a.length)>=0)throw Error("Unique full region "+label+" "+name);groups.push({label:name,old_text:a,new_text:b,count:1,old_offsets_utf16:[off],new_offsets_utf16:[off]});t=t.slice(0,off)+b+t.slice(off+a.length);}
  if(kind==="driver"){
   const a=parse(oldText),b=parse(newText);if(canonical(Object.keys(a.values))!==canonical(Object.keys(b.values)))throw Error("Constant names differ");
   const pa=oldText.slice(0,oldText.indexOf("\nREPO =")),pb=newText.slice(0,newText.indexOf("\nREPO ="));add("module header",pa,pb);
   for(const k of Object.keys(a.values))add("constant "+k,k+" = "+a.spans[k].text,k+" = "+b.spans[k].text);
   const af=U.functions(oldText),bf=U.functions(newText);if(canonical(af.map(f=>f.name))!==canonical(bf.map(f=>f.name)))throw Error("Function names differ");
   for(let i=0;i<af.length;i++)add("function "+af[i].name,af[i].text,bf[i].text);
  }else{
   const oldLines=oldText.split("\n"),newLines=newText.split("\n");
   if(oldText!==newText){let start=0,endA=oldText.length,endB=newText.length;while(start<endA&&start<endB&&oldText[start]===newText[start])start++;
    while(endA>start&&endB>start&&oldText[endA-1]===newText[endB-1]){endA--;endB--;}
    add("complete changed interval",oldText.slice(start,endA),newText.slice(start,endB));}
  }
  if(t!==newText||U.applyText(newText,groups,true)!==oldText)throw Error("Complete inverse "+label);
  return{label,before:G.textPin(oldText),after:G.textPin(newText),groups,complete_forward_exact:true,complete_reverse_exact:true};
 }
 function normalized(label,before,after,groups){
  let t=before;const gs=groups.map(g=>{const offsets=[];let k=0;while((k=t.indexOf(g.before,k))>=0){offsets.push(k);k+=g.before.length;}
   if(offsets.length!==(g.occurrences??1))throw Error("Group count "+label+"/"+g.label);
   const n={label:g.label,old_text:g.before,new_text:g.after,count:offsets.length,old_offsets_utf16:offsets,new_offsets_utf16:offsets.map((o,i)=>o+i*(g.after.length-g.before.length))};
   t=t.split(g.before).join(g.after);return n;});
  if(t!==after||U.applyText(after,gs,true)!==before)throw Error("Composed exact inverse "+label);
  return{label,before:G.textPin(before),after:G.textPin(after),groups:gs,complete_forward_exact:true,complete_reverse_exact:true};
 }
 out.text.push(fullGroups("executed01 driver to uninvoked c458 repair",X.baseline_driver.text,X.repair_driver.text,"driver"));
 out.text.push(fullGroups("c458 repair driver to current LEFT624",X.repair_driver.text,X.driver.text,"driver"));
 out.text.push(fullGroups("executed01 workflow to uninvoked c458 repair",X.baseline_workflow.text,X.repair_workflow.text,"text"));
 out.text.push(normalized("c458 repair workflow to current LEFT624",X.repair_workflow.text,X.workflow.text,X.workflow_values.groups));
 out.text.push(normalized("executed assembler to exact LEFT parts",X.baseline_assembler.text,X.assembler.text,X.data_values.assemblerGroups));
 for(const [label,a,b]of [["executed outer to c458 repair","baseline_outer","repair_outer"],["repair outer to current","repair_outer","outer"],
 ["executed proof plan to c458 repair","baseline_proof_plan","repair_proof_plan"],["repair proof plan to current","repair_proof_plan","proof_plan"],
 ["executed static to c458 repair","baseline_static","repair_static"],["repair static to current","repair_static","static"],
 ["historical source descriptor to actual input descriptor","source_descriptor","descriptor"]])out.json.push(U.jsonInverse(label,X[a].text,X[b].text));
 out.qualifications={immediate_baseline_executed:true,immediate_baseline_failed_before_source_preparation:true,c458_intermediate_executed:false,
 required_guard_preserved:true,source_mathematical_edits:0,public_type_edits:0,helpers_unchanged:["df79","c458","6c268725"],accepted_proof_replay:0,actual_source_freeze:null};
 return out;
}
