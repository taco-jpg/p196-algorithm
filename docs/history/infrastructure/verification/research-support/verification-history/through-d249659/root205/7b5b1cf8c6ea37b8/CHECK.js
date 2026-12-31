function peerNeutralEliminated(i,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),compact=s=>s.replace(/\s+/g,"");
 const get=(s,n)=>{const a=s.search(new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m"));if(a<0)throw Error(n);const z=s.slice(a),b=z.slice(1).search(/\n(?:(?:private )?(?:def|theorem)\s|end\s)/);return(b<0?z:z.slice(0,b+1)).trim();},body=s=>s.slice(s.indexOf(":=")+2).trim(),header=s=>s.slice(0,s.indexOf(":=")).trim();
 const s=i.source,f=i.full,a=i.imported,p=JSON.parse(i.plan),old=JSON.parse(i.latePlan),cap=JSON.parse(i.capPlan),t=p.targets[0],ns=t.module.slice(5);
 for(const[n,v,k]of[["source",s,"source"],["full",f,"audit"],["imported",a,"imported_audit"]])add("selected "+n+" pin",eq(H.pin(v),t[k]));
 add("exact source59a26",H.pin(s).git_blob==="59a26e64d20b99c8b315bdc828c3a4fb25c7f6a5");
 add("three literal imports",eq(s.match(/^import .+$/gm),t.imports.map(m=>"import "+m)));
 add("three public one private two definitions",(s.match(/^theorem /gm)||[]).length===3&&(s.match(/^private theorem /gm)||[]).length===1&&(s.match(/^def /gm)||[]).length===2);
 add("no placeholders/custom axioms/native_decide",! /\b(sorry|admit|axiom|native_decide)\b/.test(s));
 const names=[["TwoFourteenFourteenSeventeenNineSeventhLateAt","TwoFourteenFourteenSeventeenNineNeutralEliminatedAt"],["FiveNineTenFifteenNineNineSeventhLateAt","FiveNineTenFifteenNineNineNeutralEliminatedAt"]],rename=x=>names.reduce((z,[o,n])=>z.replaceAll(o,n),x);
 for(let j=0;j<names.length;j++){const[o,n]=names[j],d=get(s,n),before=get(i.lateSource,o),extra=j===0?" ∧ 1≤c+a ∧ (c=0 → a=1)":"";
  add("complete old predicate retained "+n,norm(body(d))===norm(rename(body(before))+extra));
  add("FULL complete predicate equality "+n,norm(f).includes(norm("= (\n"+body(d)+") := rfl")));
 }
 add("old neutral definition reused unchanged",s.includes("(NeutralSeventhLateAt TwoFourteenFourteenSeventeenNineSeventhLateAt")&&!/^def Neutral/m.test(s));
 add("old neutral guard remains inside same parent existential",body(get(s,names[0][1])).includes("∃ e a b,")&&body(get(s,names[0][1])).includes("(c=0 → a=0 → NeutralSeventhLateAt (t-1) n e d currentDigits)"));
 const endpoints=t.theorem_endpoints.map(x=>x.split(".").pop());
 for(const n of endpoints){add("full public contract "+n,norm(f).includes(norm(header(get(s,n)).replace(/^theorem\s+\S+/,"example"))));add("full/imported axiom query "+n,f.includes("#print axioms "+ns+"."+n)&&a.includes("#print axioms "+ns+"."+n));}
 const oldNames=["five_nine_ten_fifteen_nine_nine_seventh_late_of_history","actual_five_nine_ten_fifteen_nine_nine_seventh_late"];
 for(let j=0;j<2;j++)add("original public caller"+j+" exact",norm(header(get(s,endpoints[j+1])).replace(/^theorem\s+\S+/,""))===norm(rename(header(get(i.lateSource,oldNames[j])).replace(/^theorem\s+\S+/,""))));
 add("source/full/imported0/3/3 twoequalities",(s.match(/^#print/gm)||[]).length===0&&(f.match(/^#print axioms/gm)||[]).length===3&&(a.match(/^#print axioms/gm)||[]).length===3&&(f.match(/^example\b/gm)||[]).length===5&&t.full_theorems===3&&t.predicate_bodies===2);
 const n=get(s,"neutral_seventh_late_impossible"),par=get(s,"eliminated_parent_history"),outer=get(s,endpoints[1]),actual=get(s,endpoints[2]);
 add("neutral contradiction exact SAME cap caller",compact(n).includes(compact("actual_neutral_seven_range_impossible (t-1) K e canE p a r (columnSum e K 6) pbit abit rbit firstPorts sourceLower sourceBound source7")));
 add("seventh lower and same source7 selected",compact(n).includes(compact("obtain ⟨_currentRoom,_sourceRoom,sourceLower,_sourceUpper,_middleProjection,_middleBound,source7,_rest⟩ := seventh rfl")));
 const neutral=body(get(i.lateSource,"NeutralSeventhLateAt"));
 add("lower9 and upper14 are old source fields",neutral.includes("9≤columnSum e K 6")&&neutral.includes("∧ columnSum e K 6≤14")&&neutral.includes("∧ p+a≤1"));
 add("uses sourceBound14 rather than old upper18",n.includes("firstPorts sourceLower sourceBound source7")&&!n.includes("firstPorts sourceLower _sourceUpper source7"));
 add("neutral contradiction adds no new age/width caller",!header(n).includes("room :")&&!header(n).includes("clock :")&&header(n).includes("(history : NeutralSeventhLateAt t n d parentDigits currentDigits) : False"));
 const tuple=x=>x.replace(/\s+/g,"").split(","),before=tuple(par.match(/obtain ⟨([\s\S]*?)⟩ :=\s*history/)[1]),after=tuple(par.slice(par.lastIndexOf("exact ⟨")+"exact ⟨".length).split("⟩")[0]);
 add("all parent witness fields and alternatives retained",eq(after,before.concat(["bitLower","zeroForcesOne"])));
 add("zero-zero invokes SAME guarded neutral witness",compact(par).includes(compact("neutral_seventh_late_impossible (t-1) n e d currentDigits (neutral cZero aZero)")));
 add("bitLower then c0=>a1 keeps parent bits",par.includes("have bitLower : 1≤c+a")&&par.includes("have zeroForcesOne : c=0 → a=1")&&par.includes("have cZero : c=0 := by omega")&&par.includes("have aZero : a=0 := by omega"));
 add("outer retains original Late provider",outer.includes("five_nine_ten_fifteen_nine_nine_seventh_late_of_history t n d history"));
 add("outer retains same parent witness",outer.includes("eliminated_parent_history (t-1) n c e d earlier")&&outer.includes("low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6,upgraded⟩"));
 add("actual original Projection inputs unchanged",actual.includes("actual_five_nine_ten_fifteen_nine_nine_seventh_projection t n d room can head"));
 add("actual cap exact e569 source",H.pin(i.capSource).git_blob==="e5697146ae5e1d0bf1556197b371aeabb60027ca");
 add("no intermediate NonNine/Eighth/Ninth oldactual/width47 dependency",!t.imports.some(x=>/NonNine|Eighth|Ninth|BActualLateWidth|BNeutralSevenActualExclusion/.test(x)));
 add("all154 original providers literal",Object.keys(p.providers).length===154&&Object.entries(old.providers).every(([m,r])=>eq(r,p.providers[m])));
 add("all14 previous pending providers literal",Object.keys(old.pending_providers).length===14&&Object.entries(old.pending_providers).every(([m,r])=>eq(r,p.pending_providers[m])));
 add("old Late target exact join",["source","audit","imported_audit","imports"].every(k=>eq(old.targets[0][k],p.pending_providers[old.targets[0].module][k])));
 add("new range target exact join",["source","audit","imported_audit","imports"].every(k=>eq(cap.targets[0][k],p.pending_providers[cap.targets[0].module][k])));
 const overlap=Object.keys(cap.providers).filter(m=>p.providers[m]);add("all84 range originals already present",overlap.length===84);
 add("all252 original source/object/import identities",overlap.every(m=>["source","object"].every(k=>["git_blob","sha256","bytes"].every(z=>cap.providers[m][k][z]===p.providers[m][k][z]))&&eq(cap.providers[m].imports,p.providers[m].imports)));
 const all={...p.providers,...p.pending_providers,[t.module]:t},keys=Object.keys(all);let bad=[],edges=0;
 for(const[m,r]of Object.entries(all)){const want=r.imports.filter(x=>x.startsWith("P196."));if(!eq(want,(p.graph[m]||[]).filter(x=>x.startsWith("P196."))))bad.push(m);for(const q of want){edges++;if(!all[q])bad.push(q);}}
 add("complete270-edge import graph",bad.length===0&&edges===270&&p.project_import_edges===270);
 const reach=new Set();function visit(m){if(!all[m]||reach.has(m))return;reach.add(m);p.graph[m].forEach(visit);}visit(t.module);
 add("175nodes154original20pending",keys.length===175&&p.provider_count===154&&p.pending_provider_count===20&&p.target_count===1);
 add("174reachable269edges original unusedprovider",reach.size===174&&[...reach].reduce((n,m)=>n+p.graph[m].filter(x=>all[x]).length,0)===269&&eq(keys.filter(m=>!reach.has(m)),["P196.Actual196FiveFamilyFinalFReuse"]));
 const pos=new Map(p.topological_order.map((m,j)=>[m,j]));add("complete topological order",pos.size===175&&keys.every(m=>pos.has(m)&&p.graph[m].filter(x=>all[x]).every(d=>pos.get(d)<pos.get(m))));
 add("source-only no execution claim",p.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null&&p.native_invocations===0&&p.accepted_provider_replays===0);
 return{schema:"p196-whole-neutral-eliminated-distinct-peer-v1",status:"SOURCE_ONLY_UNCOMPILED",checked:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,qualification:"Distinct review of whole SAME consumer. Reviewer authored imported range rank/actual suppliers; parent separately reviews them. No Lean parser/compiler/kernel or native invocation ran.",native_actions:0,provider_replays:0};
}