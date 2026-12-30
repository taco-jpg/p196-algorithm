function focusNoFourteenConditions450(input,firstResult,inverse,D){
const contract=function noFourteenConditionsAgree(first,map,parentResult){
  const norm=s=>s.replace(/\s+/g," ").trim();
  function bare(s){s=norm(s);for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
  function split(s,sep){s=bare(s);const out=[];let depth=0,start=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(depth===0&&s[i]===sep){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;}
  const names=["DT17","RT8","guardT","QX14","guardZ","guardK"],outer=split(parentResult,"∧"),chain=split(outer.at(-1),"→"),actual=split(map.conditional,"→");
  return{names,recorded_names:first.returned_conditions,literal_types:map.returned_conditions,parent_conditions:chain.slice(0,6),new_conditions:actual.slice(0,6),parent_chain_length:chain.length,new_chain_length:actual.length,matches:JSON.stringify(first.returned_conditions)===JSON.stringify(names)&&map.returned_conditions.length===6&&chain.length===7&&actual.length===7&&map.returned_conditions.every((c,i)=>bare(c)===bare(chain[i])&&bare(c)===bare(actual[i]))};
},out=[],check=(name,pass,detail="")=>out.push({name,pass:!!pass,detail}),sha=r=>r.computed_git_blob??r.git_blob??r.git_blob_sha1;
try{
 const get=role=>input.pool[input.refs[role]].body,first=JSON.parse(get("first_complete")),map=JSON.parse(get("map")),parent=D(get("parent_source"),input.parent_endpoint),c=contract(first,map,parent.result);
 check("Only failed original label/type observation",firstResult.status==="FAIL"&&firstResult.count===153&&firstResult.passed===152&&firstResult.failed===1&&firstResult.observations.filter(x=>!x.pass)[0].name==="Same six returned conditions");
 check("Original six semantic labels",JSON.stringify(c.recorded_names)===JSON.stringify(c.names));
 check("Original parent and new implication arities",c.parent_chain_length===7&&c.new_chain_length===7&&c.literal_types.length===6);
 check("All six full parent/new proposition correspondences",c.matches,JSON.stringify(c));
 check("Selected pair remains fixed",sha(first.selected.source)===input.refs.source&&sha(first.selected.audit)===input.refs.audit&&input.source_changes_after_first_pair===0);
 check("Correction restricted to one checker position",inverse.counts.pairs===1&&inverse.counts.stages===1&&inverse.counts.positions===1&&inverse.pairs[0].role==="source_checker");
 const pair=inverse.pairs[0],stage=pair.stages[0],p=stage.positions[0],before=inverse.pool[stage.before].body,after=inverse.pool[stage.after].body;
 check("Exact old failed predicate retained",p.removed.includes("JSON.stringify(map.returned_conditions)===JSON.stringify(first.returned_conditions)")&&before.slice(p.before_start,p.before_start+p.removed.length)===p.removed);
 check("Focused correction forward",before.slice(0,p.before_start)+p.inserted+before.slice(p.before_start+p.removed.length)===after);
 check("Focused correction reverse",after.slice(0,p.after_start)+p.removed+after.slice(p.after_start+p.inserted.length)===before);
 check("Corrected whole checker uninvoked",inverse.corrected_whole_invocations===0);
 check("Previous152 observations reused",inverse.preserved_passed_observations===152&&inverse.selected_source_changes===0&&inverse.selected_audit_changes===0);
 return{schema:"p196-q14-no-fourteen-condition-focus-result-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",count:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,observations:out,scope:"Only failed condition reader and exact checker correction.",original_observations_reused:152,effective_original_observations:out.every(x=>x.pass)?153:null,whole_comparison_replays:0,lean:0,native:0};
}catch(error){return{status:"ERROR",error:String(error),observations:out,prefix_returned:true,whole_comparison_replays:0,lean:0,native:0};}
}
