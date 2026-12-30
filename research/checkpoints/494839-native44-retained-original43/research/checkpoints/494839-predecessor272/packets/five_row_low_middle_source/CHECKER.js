function checkFiveRow(I,H){
 const rows=[];const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(name,ok)=>{rows.push({name,pass:!!ok});if(!ok)throw Error(name)};
 const map={};for(const r of I.api.whole_sources){
  test("whole pin "+r.module,same(H.pin(r.source_text),r.pin));map[r.path]=r.source_text;
  if(r.status==="ACCEPTED_SOURCE_REUSE"||r.module.endsWith(".Spec")){
   const accepted=I.scope.installed.find(a=>a.module===r.module);test("accepted module "+r.module,!!accepted);
   const sha=accepted?.source?.sha256??accepted?.source_sha256;
   test("accepted source exact "+r.module,sha===r.pin.sha256);
  }
 }
 for(const kind of ["own","called"])for(const r of I.api[kind]){
  const source=map[r.source_file];
  test(kind+" source exists "+r.name,typeof source==="string");
  test(kind+" source pin "+r.name,same(H.pin(source),r.source));
  test(kind+" whole span "+r.name,same(H.utf8(source).slice(r.span.byte_start,r.span.byte_end),H.utf8(r.full)));
  for(const f of ["full","type","body"])test(kind+" "+f+" pin "+r.name,same(H.pin(r[f]),r[f+"_pin"]));
  test(kind+" assembly "+r.name,r.type+r.separator+r.body===r.full);
 }
 const current=I.api.whole_sources.find(r=>r.module.endsWith(".FiveRowLowMiddleObstruction"));
 test("own declarations exactly2",I.api.own.length===2);
 test("public main exact name",I.api.own[1].name==="column_low_middle_dual"&&I.api.own[1].visibility==="public");
 test("private scalar only",I.api.own[0].visibility==="private");
 test("current subject identity",same(current.pin,I.scope.subjects[0].source));
 test("only accepted dual import",current.source_text.match(/^import .+$/gm).join("\n")==="import P196.W20ScalarT240.Terminal73IncomingDualTrap");
 test("exact print selector",I.api.prints.length===1&&current.source_text.includes("#print axioms column_low_middle_dual"));
 test("no new axiom or sorry",!/^(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(current.source_text));
 test("no Run prefix premise",!/\b(?:Run|Prefixes|capsB)\b/.test(I.api.own[1].type));
 test("explicit current C cuts",I.api.own[1].type.includes("(hloC : s.loC=0) (hhiC : s.hiC=0)"));
 test("explicit previous threshold",I.api.own[1].type.includes("(hprevious : 4≤s.prevB)"));
 test("conditional current B cuts",I.api.own[1].type.includes("(hfour : s.prevB=4 → s.loB=1 ∧ s.hiB=0)"));
 test("same C incoming/next high",I.api.own[1].type.includes("(hD : u=(z+s.loC)%10+(z+r.hiC)%10)"));
 test("same D high cut",I.api.own[1].type.includes("(hDzero : (u+d)/10=0)"));
 test("same E coefficient",I.api.own[1].type.includes("(hE : v=(u+1)%10+2)"));
 test("same E high cut",I.api.own[1].type.includes("(hEone : (v+e)/10=1)"));
 test("both downstream carry bounds",I.api.own[1].type.includes("(hd : d≤1) (he : e≤1)"));
 test("existing dual conclusion",I.api.own[1].type.trimEnd().endsWith("DualTrap r"));
 const main=I.api.own[1].body;
 test("correct sixth bounded field",main.includes("r.hiC≤1 := br.2.2.2.2.2.1"));
 test("same highC equation",main.includes("hiC.symm.trans hhiC"));
 test("same scalar call",main.includes("scalar_column y z s.loB s.hiB s.prevB r.hiB r.hiC u v d e"));
 const mods=new Set(I.scope.installed.map(r=>r.module));
 test("exact five distinct accepted modules",mods.size===5&&I.scope.installed.length===5);
 for(const r of I.api.whole_sources)for(const imp of r.source_text.matchAll(/^import (.+)$/gm))
  test("import closure "+r.module+" -> "+imp[1],imp[1]==="Std"||mods.has(imp[1]));
 test("scope 1/5/6/1",same(I.scope.scope,{new:1,accepted:5,total:6,prints:1}));
 test("no old replay",I.scope.old_source_replays===0&&I.scope.original_endpoint_requests===0&&I.scope.author_native_invocations===0);
 test("draft whole inverse",I.history.old_full_text.replace("have cases : rc=0 ∨ rc=1 := by omega\n    rcases cases","have rcCases : rc=0 ∨ rc=1 := by omega\n    rcases rcCases")===I.history.current_full_text);
 return{schema:"five-row-low-middle-static-comparison-v1",status:"PASS",pass:rows.length,fail:0,checks:rows,qualification:"Static source/interface verification; no native, finite predicate, or graph evaluation"};
}
