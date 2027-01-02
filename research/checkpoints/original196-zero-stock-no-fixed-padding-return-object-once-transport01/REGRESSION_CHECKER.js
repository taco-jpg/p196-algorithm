function replayZeroStockTransport(input,H,specialize,check) {
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),item=input.items[0],regeneration_checks=[],negative_checks=[];
 const g=specialize(item.basis.controller.text,item.basis.workflow.text,JSON.parse(item.basis.manifest.text),item.row,H);
 for(const key of ["controller","workflow","manifest","delta"]){const t=typeof g[key]==="string"?g[key]:J(g[key]);if(t!==item[key].text)throw Error(key+" regeneration");regeneration_checks.push({name:key,passed:true});}
 const cases=[
 ["wrong original artifact",x=>x.items[0].row.artifact_id+=1],
 ["wrong original run",x=>x.items[0].row.original_run+=1],
 ["old rejected source cannot substitute",x=>x.items[0].row.source.git_blob="cadb9a7538955e6bcd71ab9bcd374d26ff736902"],
 ["wrong exact object length",x=>x.items[0].row.object.bytes+=1],
 ["partial adoption is not FULL PASS",x=>{const i=x.items[0],a=JSON.parse(i.adoption.text);a.status="IMPORTED_AXIOM_AUDIT_REJECTED";i.adoption.text=J(a);i.adoption.identity=H(i.adoption.text);i.row.adoption=i.adoption.identity;}],
 ["RAW chunk cap cannot be enlarged",x=>{const i=x.items[0],line=i.controller.text.match(/^LIMITS = (.*)$/m),limits=JSON.parse(line[1]);limits.maximum_chunks=65;i.controller.text=i.controller.text.replace(line[0],"LIMITS = "+JSON.stringify(limits));i.controller.identity=H(i.controller.text);}]
 ];
 for(const[name,mutate]of cases){const x=clone(input);mutate(x);let gate=null;try{check(x,H);}catch(e){gate=e.message;}if(!gate)throw Error("accepted mutation "+name);negative_checks.push({name,rejected:true,gate});}
 return{schema:"P196_ZERO_STOCK_RAW_EXACT_REGENERATION_AND_NEGATIVES_V1",status:"PASS",regenerations:4,regeneration_checks,semantic_negatives:negative_checks.length,negative_checks,Python_execution:"UNEXECUTED",artifact_acquisitions:0,native_actions:0};
}
