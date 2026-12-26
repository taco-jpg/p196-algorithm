"use strict";
function verifyCertificateRepair(oldDouble,newDouble,oldFive,newFive,delta,fiveStructure) {
 const checks=[],claimChecks=[];const ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,detail});if(!pass)throw Error(id);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function applyEdits(original,edits){
  const ordered=[...edits].sort((a,b)=>a.offset-b.offset),parts=[];let pos=0;
  for(const e of ordered){if(e.offset<pos||original.slice(e.offset,e.offset+e.old.length)!==e.old)throw Error("forward span");parts.push(original.slice(pos,e.offset),e.new);pos=e.offset+e.old.length;}
  parts.push(original.slice(pos));return parts.join("");
 }
 function reverseEdits(result,edits){
  const ordered=[...edits].sort((a,b)=>a.offset-b.offset),parts=[];let pos=0,shift=0;
  for(const e of ordered){const at=e.offset+shift;if(at<pos||result.slice(at,at+e.new.length)!==e.new)throw Error("reverse span");parts.push(result.slice(pos,at),e.old);pos=at+e.new.length;shift+=e.new.length-e.old.length;}
  parts.push(result.slice(pos));return parts.join("");
 }
 const files=[[oldDouble,newDouble,delta.files[0],"double"],[oldFive,newFive,delta.files[1],"five"]];
 function declarations(s){
  const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)\b/gm)],m=new Map();
  for(let i=0;i<ms.length;i++){const a=ms[i],b=ms[i+1];const text=s.slice(a.index,b?b.index:s.length);m.set(a[3],{private:!!a[1],kind:a[2],text,header:text.slice(0,text.indexOf(":="))});}
  return m;
 }
 function treeDefs(s){return [...s.matchAll(/^(?:private )?def (\w+) : StateTree :=\s*[\s\S]*?\n\n/gm)].map(m=>({name:m[1],text:m[0]}));}
 const oldMaps={},newMaps={};
 for(const [old,now,df,name]of files){
  ck(name+" full forward inverse",applyEdits(old,df.edits)===now&&reverseEdits(now,df.edits)===old,df.edits.length);
  ck(name+" imports exact",equal(old.match(/^import .+$/gm),now.match(/^import .+$/gm)));
  ck(name+" resource options exact",equal(old.match(/^set_option .+$/gm),now.match(/^set_option .+$/gm)));
  ck(name+" tree definitions byte exact",equal(treeDefs(old),treeDefs(now)),treeDefs(old).length);
  ck(name+" unavailable projection removed",!now.includes("Bool.and_eq_true.mpr"));
  ck(name+" direct node proof",now.includes("  change (f pivot && (allStates f left && allStates f right)) = true\n  rw [hp, hl, hr]"));
  ck(name+" no holes/custom tactics",!/\b(sorry|admit|axiom|native_decide|elab|unsafe|set_option maxRecDepth 0)\b/.test(now));
  const om=declarations(old),nm=declarations(now);oldMaps[name]=om;newMaps[name]=nm;
  const oldDefs=[...om].filter(([,d])=>d.kind==="def");ck(name+" all old data and checker definitions unchanged",oldDefs.every(([n,d])=>nm.get(n)?.text===d.text),oldDefs.length);
  const oldTypes=[...om].filter(([,d])=>d.kind==="theorem");ck(name+" all old theorem types exact",oldTypes.every(([n,d])=>nm.get(n)?.header===d.header),oldTypes.length);
  for(const n of ["allStates_of_contains","checked_transfer","initial_cut_membership"])ck(name+" unchanged "+n,om.get(n)?.text===nm.get(n)?.text);
  const ep=name==="double"?"double_growth_residual_finite_certificate":"five_row_residual_finite_certificate";
  ck(name+" complete public tail exact",old.slice(old.indexOf("theorem "+ep))===now.slice(now.indexOf("theorem "+ep)));
  ck(name+" selected endpoint is closed",/^theorem \w+ :\n/.test(nm.get(ep).header));
  ck(name+" selected output arity",nm.get(ep).header.split("∧").length===(name==="double"?13:12),nm.get(ep).header.split("∧").length);
 }
 ck("double only one changed proof",delta.files[0].edits.length===1);
 const originalCell=/def cellCheck[\s\S]*?\(List\.range 19\)\.all fun x => ([\s\S]*?)\n\ndef stepCheck/.exec(oldFive)[1];
 const atBody=/private def cellCheckAt[\s\S]*?: Bool :=\n  ([\s\S]*?)\n\nprivate theorem cellCheck_from_columns/.exec(newFive)[1];
 ck("five exact original inner carry checker",originalCell===atBody);
 ck("five exactly two added private declarations",newMaps.five.size-oldMaps.five.size===2&&newMaps.five.has("cellCheckAt")&&newMaps.five.has("cellCheck_from_columns"),newMaps.five.size-oldMaps.five.size);
 const intro=newMaps.five.get("cellCheck_from_columns").text;
 ck("nineteen complete coefficient assumptions",equal([...intro.matchAll(/\(h(\d+) : cellCheckAt target out need s (\d+) = true\)/g)].map(m=>[+m[1],+m[2]]),Array.from({length:19},(_,i)=>[i,i])));
 ck("generic range membership extraction",intro.includes("have hxlt : x < 19 := List.mem_range.mp hx"));
 ck("explicit zero through eighteen cases",intro.includes("x = 0 ∨ x = 1")&&intro.includes("x = 18 := by omega")&&(intro.match(/· exact h\d+/g)||[]).length===19);
 ck("exact five binary ranges per subgoal",(atBody.match(/List\.range 2/g)||[]).length===5&&!atBody.includes("List.range 19"),32);
 const defs=new Map(fiveStructure.defs);
 function resolve(t){while(t.kind==="ref")t=defs.get(t.name);return t;}
 function flatten(t){t=resolve(t);if(t.kind==="empty")return [];return [t.values,...flatten(t.left),...flatten(t.right)];}
 function parseTreeProof(text,ctx){
  const p=text.indexOf("  exact ");let s=text.slice(p+8).trim(),i=0;
  function ws(){while(/\s/.test(s[i]??"")&&i<s.length)i++;}
  function eat(v){ws();if(!s.startsWith(v,i))throw Error("proof token "+v);i+=v.length;}
  function point(){
   eat("(by apply cellCheck_from_columns ");ws();
   const re=/^([\w.]+)\s+(\d+)\s+(\w+)\s+⟨([^⟩]+)⟩\s*<;>\s*decide\)/.exec(s.slice(i));
   if(!re)throw Error("point proof");
   if(re[1]!==ctx.target||+re[2]!==ctx.output||re[3]!==ctx.filter)throw Error("point context");
   i+=re[0].length;return re[4].split(",").map(Number);
  }
  function tree(){
   ws();if(s.startsWith("(by rfl)",i)){i+="(by rfl)".length;return {kind:"empty"};}
   eat("(allStates_node_intro _ _ _ _");const values=point(),left=tree(),right=tree();eat(")");return {kind:"node",values,left,right};
  }
  const result=tree();ws();if(i!==s.length)throw Error("proof trailing");return result;
 }
 function expand(t){t=resolve(t);return t.kind==="empty"?{kind:"empty"}:{kind:"node",values:t.values,left:expand(t.left),right:expand(t.right)};}
 let points=0;
 for(const c of fiveStructure.leaves){
  const old=oldMaps.five.get(c.name),now=newMaps.five.get(c.name);
  const parsed=parseTreeProof(now.text,c),expected=expand(defs.get(c.component));
  if(!equal(parsed,expected)||old.header!==now.header)throw Error("leaf shape "+c.name);
  points+=flatten(expected).length;claimChecks.push({name:c.name,kind:"leaf",source_component:c.component,state_positions:c.nodes,tree_shape_exact:true,context:[c.target,c.output,c.filter],pass:true});
 }
 for(const c of fiveStructure.internals){
  const old=oldMaps.five.get(c.name),now=newMaps.five.get(c.name),root=resolve(defs.get(c.component));
  const m=/\(by apply cellCheck_from_columns ([\w.]+) (\d+) (\w+) ⟨([^⟩]+)⟩ <;> decide\)/.exec(now.text);
  if(!m||m[1]!==c.target||+m[2]!==c.output||m[3]!==c.filter||!equal(m[4].split(",").map(Number),root.values)||now.text.replace(m[0],"(by decide)")!==old.text)throw Error("pivot shape "+c.name);
  points++;claimChecks.push({name:c.name,kind:"pivot",source_component:c.component,state_positions:1,context:[c.target,c.output,c.filter],pass:true});
 }
 ck("all original leaf proof trees checked",fiveStructure.leaves.length===1990,1990);
 ck("all original pivot proofs checked",fiveStructure.internals.length===1979,1979);
 ck("all source-state positions preserved",points===11824,points);
 ck("all coefficient and carry positions preserved",points*19===224656&&points*19*32===7188992,{coefficients:points*19,carry_candidates:points*19*32});
 ck("new decision sites match original states",(newFive.match(/by apply cellCheck_from_columns /g)||[]).length===points,points);
 ck("all decision subgoals bounded by32",delta.source_partition_statistics.newWorstDecisionCandidates===32);
 ck("no resource increase",delta.resource_options_unchanged===true);
 ck("no old census execution in transformation",delta.old_census_reexecuted===false);
 return {schema:"p196-original194-two-certificate-repair-mechanical-v1",status:"FULL_SOURCE_STRUCTURE_PASS_NATIVE_PENDING",checks,claimChecks,counts:{checks:checks.length,per_claim_structure_checks:claimChecks.length,decision_sites:points,per_decision_candidates:32,total_original_candidates:points*19*32},scope:{native:false,census:false,stack_limit_change:false,resource_cap_change:false,hotspot_location:"UNREPORTED_IN_ORIGINAL_LOG",native_fit:"UNTESTED"}};
}
