function verifyFirstReserveLoss(I,H) {
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>H.canonical(a)===H.canonical(b),pin=(s,p)=>eq(H.textPin(s),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const A=I.api,S=I.source,D=I.driver,C=A.complete_source_closure,P=I.parent,imports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 ck("whole source pin",pin(S,A.subject.source));ck("whole driver pin",pin(D,A.subject.driver));
 ck("API source literal",A.whole_source_utf8===S);ck("API complete driver literal",A.complete_public_type_driver.full_source===D);
 ck("only parent source import",eq(imports(S),[P.subject.module]));ck("only current driver import",eq(imports(D),[A.subject.module]));
 ck("noncomputable driver",D.includes("\nnoncomputable section\n"));ck("autoImplicit false",S.includes("set_option autoImplicit false")&&D.includes("set_option autoImplicit false"));
 ck("five whole declarations",A.own_declarations.length===5&&[...S.matchAll(/^(?:noncomputable )?(?:def|theorem) \w+/gm)].length===5);
 ck("five full types",A.public_types.length===5&&A.counts.public_types===5);
 ck("four exact source audits",eq(audits(S).map(x=>A.subject.namespace+"."+x),A.ordered_audits)&&A.ordered_audits.length===4);
 ck("four exact driver audits",eq(audits(D),A.ordered_audits));
 const opens=s=>s.split("\n").filter(x=>x.startsWith("open "));
 ck("driver lexical opens",opens(S).every(x=>opens(D).includes(x)));
 for(let i=0;i<5;i++){
  const d=A.own_declarations[i],t=A.public_types[i],k=d.name+" ";
  ck(k+"whole extent",S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck(k+"unique declaration",S.indexOf(d.full_declaration)===d.source_start_utf16&&S.lastIndexOf(d.full_declaration)===d.source_start_utf16);
  const head=d.full_declaration.slice(0,d.full_declaration.indexOf(" :=")).trimEnd();
  ck(k+"full header",head===d.full_header);ck(k+"header identity",pin(head,d.header_identity));ck(k+"whole declaration identity",pin(d.full_declaration,d.declaration_identity));
  ck(k+"public",!d.private&&d.visibility==="PUBLIC");ck(k+"qualified name",d.qualified_name===A.subject.namespace+"."+d.name);
  let tail=head.replace(/^(?:noncomputable )?(?:def|theorem)\s+\S+/,"").trim();const bs=[];
  while("({[".includes(tail[0]||"\0")){const pairs={"(":")","{":"}","[":"]"},st=[];let j=0;for(;j<tail.length;j++){const c=tail[j];if(pairs[c])st.push(pairs[c]);else if(st.length&&c===st.at(-1)){st.pop();if(!st.length){j++;break;}}}bs.push(tail.slice(0,j));tail=tail.slice(j).trim();}
  ck(k+"complete binders",eq(bs,d.binders));ck(k+"type separator",tail.startsWith(":"));const res=tail.slice(1).trim();
  ck(k+"complete result",res===d.result_type);const ft="∀ "+bs.join("\n    ")+",\n"+res;
  ck(k+"full dependent type",d.full_type===ft&&t.full_type===ft);
  const args=bs.flatMap(b=>b.slice(1,-1).split(":")[0].trim().split(/\s+/));ck(k+"arguments",eq(args,d.args));
  ck(k+"source/driver owners",eq(t.source,A.subject.source)&&eq(t.driver,A.subject.driver));
  ck(k+"API locator",eq(t.source_declaration_path,["own_declarations",i])&&t.index===i&&t.name===d.qualified_name);
  ck(k+"header extent",S.slice(t.source_header_start_utf16,t.source_header_end_utf16)===head);
  const ex=head.replace(/^(?:noncomputable )?(?:def|theorem)\s+\S+/,"example")+" :=\n  @"+d.qualified_name+" "+args.join(" ");
  ck(k+"complete example",ex===t.full_imported_example&&D.slice(t.driver_start_utf16,t.driver_end_utf16)===ex);ck(k+"example identity",pin(ex,t.example_identity));
 }

 ck("25 complete contracts",A.direct_defining_contracts.contracts.length===25);
 for(const c of A.direct_defining_contracts.contracts){const o=I.owners[c.module],k=c.module+"."+c.name+" ";ck(k+"owner",o&&pin(o.raw,c.source));ck(k+"whole extent",o&&o.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck(k+"header",c.full_declaration.startsWith(c.full_header)&&pin(c.full_header,c.header_identity));ck(k+"declaration",pin(c.full_declaration,c.declaration_identity));}
 const st=A.standard_arithmetic_contract;ck("Lean4.19 multiplication owner",st.version==="leanprover/lean4:v4.19.0"&&pin(I.standard,st.source));ck("exact integer multiplication declaration",I.standard.slice(st.source_start_utf16,st.source_end_utf16)===st.full_declaration);
 const cm=new Map(C.modules.map(r=>[r.module,r])),pm=new Map(P.complete_source_closure.modules.map(r=>[r.module,r]));
 ck("53 unique modules",C.modules.length===53&&cm.size===53);ck("one added module",C.modules.length===pm.size+1&&C.modules.filter(r=>!pm.has(r.module)).every(r=>r.module===A.subject.module));
 ck("own source pin",eq(cm.get(A.subject.module).source,A.subject.source));
 for(const r of C.modules){
  ck(r.module+" imports present",r.imports.every(x=>x==="Std"||cm.has(x)));ck(r.module+" topological order",r.imports.every(x=>C.topological_order.indexOf(x)<C.topological_order.indexOf(r.module)));
  if(I.owners[r.module])ck(r.module+" literal imports",eq(imports(I.owners[r.module].raw),r.imports));
  if(pm.has(r.module)){const o=pm.get(r.module),keys=r.module==="P196.CarrySwitchRunPairing"?["object","status","current_adoption"]:r.module==="P196.CarrySwitchRunControl"?["source","status","historical_rejected_source","current_api","distinct_peer"]:[],x={...r},y={...o};for(const k of keys){delete x[k];delete y[k];}ck(r.module+" inherited row",eq(x,y));}
  if(/UNCOMPILED|UNINVOKED/.test(r.status))ck(r.module+" no object admission",!r.object); if(/CARRIER_UNLOCATED/.test(r.status))ck(r.module+" carrier remains unavailable",r.retained_raw_or_compressed_carrier===null&&r.new_native_or_full_type_credit===0);
 }
 ck("topology permutation",C.topological_order.length===53&&new Set(C.topological_order).size===53&&C.topological_order.every(x=>cm.has(x)));
 ck("complete import edges",eq(C.modules.flatMap(r=>r.imports.filter(x=>cm.has(x)).map(x=>({from:r.module,to:x}))),C.project_edges));
 const pair=cm.get("P196.CarrySwitchRunPairing"),ad=I.adoption.source_and_type_admissions.find(r=>r.module===pair.module);
 ck("RunPairing adopted source",eq(pair.source,ad.source));ck("RunPairing adopted object",eq(pair.object,ad.object));ck("RunPairing no new credit",pair.new_native_or_full_type_credit===0&&pair.status==="ORIGINAL_GUARD25_SOURCE_AND_FULL_TYPES_PASS");
 const rc=cm.get("P196.CarrySwitchRunControl");ck("fresh RunControl source",pin(I.runcontrol.full_source_utf8,rc.source));ck("RunControl remains uncompiled",rc.status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&!rc.object);ck("RunControl peer exact",rc.distinct_peer.git_blob===A.current_authority.current_runcontrol_peer.git_blob);
 ck("parent peer exact",eq(I.parentPeer.subject.source,P.subject.source)&&I.parentPeer.findings.length===0);ck("parent uncompiled retained",cm.get(P.subject.module).status==="SOURCE_ONLY_UNCOMPILED");
 const cs=A.direct_defining_contracts.contracts,find=n=>cs.find(c=>c.name===n);
 ck("ActualControl ignores reserve",find("ActualControl").full_header.includes("(_K n : Nat)")&&!/\b_K\b/.test(find("ActualControl").full_declaration.split(":=")[1]));
 ck("actualStock natural cast",find("actualStock").full_declaration.includes("Int.ofNat")&&find("actualStock").full_declaration.includes(".getD i 0"));
 ck("iterate orientation",find("iterate").full_declaration.includes("| k + 1, x => F (iterate F k x)"));
 ck("original step reserve contraction",find("original_realizes_step_with_reserve").full_header.includes("(K+2)")&&find("original_realizes_step_with_reserve").full_header.includes("(n+1)"));
 ck("same-n explicit horizon",A.own_declarations[0].full_declaration.endsWith("p*((actualStock q L c n 0 i).toNat+1)"));
 ck("strict bound on predecessor only",A.own_declarations[3].result_type.includes("j<reserveLossHorizon")&&!A.own_declarations[3].result_type.includes("j+1<reserveLossHorizon"));
 ck("separate short coordinate",A.own_declarations[3].result_type.includes("∃ z : Fin"));
 ck("ha hLow hc retained",[2,3,4].every(i=>["ha","hLow","hc"].every(x=>A.own_declarations[i].args.includes(x))));
 const clean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("no proof holes or unsafe command",!/\b(sorry|admit|unsafe)\b/.test(clean));ck("no execution claimed",Object.values(A.execution).every(x=>x===0));

 const G=I.graphInverse,old=I.oldAPI,clone=JSON.parse(JSON.stringify(old));
 ck("metadata delta exact path",eq(G.path,["complete_source_closure","project_edges"]));
 ck("metadata delta before69",G.before.length===69&&eq(G.before,old.complete_source_closure.project_edges));
 ck("metadata delta after70",G.after.length===70&&eq(G.after,C.project_edges));
 ck("metadata single own edge append",eq(G.after.slice(0,-1),G.before)&&eq(G.after.at(-1),{from:A.subject.module,to:P.subject.module}));
 clone.complete_source_closure.project_edges=G.after;
 ck("whole API only graph changed",eq(clone,A));
 ck("whole forward serialized identity",pin(JSON.stringify(clone,null,2)+"\n",G.result));
 clone.complete_source_closure.project_edges=G.before;
 ck("whole reverse serialized identity",pin(JSON.stringify(clone,null,2)+"\n",G.base));
 ck("unchanged whole source and driver metadata",eq(A.subject,old.subject)&&A.whole_source_utf8===old.whole_source_utf8&&eq(A.complete_public_type_driver,old.complete_public_type_driver));

 return {schema:"P196_FIRST_RESERVE_LOSS_DISTINCT_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
