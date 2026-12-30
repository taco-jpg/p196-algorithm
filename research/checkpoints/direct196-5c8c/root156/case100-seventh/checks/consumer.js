function check(v){
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});
 const p=v.parts,opening="    (\n",closing="    ) ∧\n"+p.extra;
 const restored=p.newD1.replaceAll("ThirteenFiveNineFifteenSeventhAt","ThirteenFiveNineFifteenSixthAt");
 const rest=restored.slice(p.ai);
 add("complete oldest-W parent body inverse",restored.slice(0,p.ai)===p.oldD1.slice(0,p.ai)&&rest.startsWith(opening)&&rest.endsWith(closing)&&restored.slice(0,p.ai)+rest.slice(opening.length,-closing.length)===p.oldD1);
 add("complete X parent definition inverse",p.newD2.replaceAll("FourNineFifteenFiveElevenSeventhAt","FourNineFifteenFiveElevenSixthAt").replaceAll("ThirteenFiveNineFifteenSeventhAt","ThirteenFiveNineFifteenSixthAt")===p.oldD2);
 const od=v.oldThin.slice(v.oldThin.indexOf("def LateOneCase"),v.oldThin.indexOf("theorem actual_"));
 const nd=v.newThin.slice(v.newThin.indexOf("def LateOneCase"),v.newThin.indexOf("theorem actual_"));
 add("complete original late-one predicate inverse",nd.replaceAll("LateOneCaseSeventhThreeTwelveAt","LateOneCaseSixthFifteenAt").replaceAll("BCase100SeventhThreeTwelveReturn.FourNineFifteenFiveElevenSeventhAt","BCase100SixthFifteenReturn.FourNineFifteenFiveElevenSixthAt")===od);
 const oldArgs=v.oldThin.match(/theorem actual_[^\n]+\n([\s\S]*?) :\n    LateOneCase/)[1];
 const newArgs=v.newThin.match(/theorem actual_[^\n]+\n([\s\S]*?) :\n    LateOneCase/)[1];
 add("original109 caller arguments unchanged",oldArgs===newArgs);
 add("same retained earlier body used in result",v.newCore.includes("retainedEarlierBody,selectedSeventh")&&v.newCore.includes("have earlierFields := retainedEarlierBody.1"));
 add("same incoming history supplied without reselection",v.newThin.includes("(t-7) J x selectedFar5 originalHistory")&&!v.newCore.includes("previous_thirteen_five_nine_fifteen"));
 add("all161 inherited provider rows literal",JSON.stringify(v.oldPlan.providers)===JSON.stringify(v.newPlan.providers)&&Object.keys(v.newPlan.providers).length===161);
 add("all38 original pending and targets literal",Object.entries(v.oldPlan.pending_providers).every(([k,r])=>JSON.stringify(v.newPlan.pending_providers[k])===JSON.stringify(r))&&v.oldPlan.targets.every(r=>JSON.stringify(v.newPlan.pending_providers[r.module])===JSON.stringify(r)));
 add("combined203node310edge scope",v.newPlan.node_count===203&&v.newPlan.project_import_edges===310&&v.newPlan.pending_provider_count===40);
 add("full56/29/5/6 theorem audits",v.fullArgs.scalar===56&&v.fullArgs.physical===29&&v.fullArgs.core===5&&v.fullArgs.thin===6);
 add("no proof placeholders or added axioms", [v.scalar,v.physical,v.newCore,v.newThin].every(s=>!/(?:^|\W)(sorry|admit|native_decide|axiom|unsafe)(?:$|\W)/.test(s)));
 return{schema:"p196.case100.seventh-three-twelve.author-checks.v1",status:"AUTHOR_STATIC_ONLY",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,qualification:"Complete text, predicate inverse and source-graph checks only; no Lean execution or independent peer."};
}
return check;
