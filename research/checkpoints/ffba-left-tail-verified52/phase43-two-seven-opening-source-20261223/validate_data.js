function validate(files,H,declaration) {
 const checks=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw new Error(name);};
 const J=p=>JSON.parse(files[p]),s=files["RootEightPhaseFortyThreeTwoSevenOpening.lean"];
 const dep=J("dependency_bindings.json"),reg=J("registry.json"),apis=J("api_contracts.json"),headers=J("complete_headers.json"),defs=J("complete_definitions.json");
 const core=J("authority/core605.json"),byModule=Object.fromEntries(core.pairs.map(r=>[r.module,r]));
 const normalize=t=>t.replace(/\s+/g,"");
 const tuple=t=>JSON.stringify([t.module,t.source_sha256,t.object_sha256,t.imports]);
 check("subject SHA256",H.sha256(s)===dep.source.sha256);
 check("subject Git blob",H.gitBlobOfText(s,H.utf8)===dep.source.git_blob);
 check("subject bytes",H.utf8(s).length===dep.source.bytes);
 check("registry source pin",JSON.stringify(reg.source.sha256)===JSON.stringify(dep.source.sha256));
 check("source status pending",reg.source.status==="SOURCE_ONLY_INDEPENDENT_PEER_AND_NATIVE_PENDING");
 check("two direct pending imports",JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))===JSON.stringify(dep.direct_imports));
 check("three transitive pending sources",dep.pending_modules.length===3);
 check("fifteen full support sources",dep.support_sources.length===15);
 check("thirty complete APIs",apis.length===30);
 check("seven theorem headers",headers.length===7);
 check("three public audits",reg.endpoints.length===3);
 check("four predicate definitions",defs.length===4);
 check("existing605 core bytes",H.sha256(files["authority/core605.json"])===dep.historical_tuple_authority.sha256);
 check("existing605 count",core.accepted_count===605&&core.pairs.length===605);
 check("unique605 module identities",new Set(core.pairs.map(r=>r.module)).size===605);
 let accepted=0,pending=0;
 for(const row of dep.support_sources){
   const text=files[row.path];
   check("support exists "+row.module,typeof text==="string");
   check("support SHA "+row.module,H.sha256(text)===row.sha256);
   check("support Git "+row.module,H.gitBlobOfText(text,H.utf8)===row.git_blob);
   check("support bytes "+row.module,H.utf8(text).length===row.bytes);
   if(row.accepted605_tuple){
     accepted++;
     check("accepted tuple present "+row.module,!!byModule[row.module]);
     check("accepted full ordered tuple "+row.module,tuple(row.accepted605_tuple)===tuple(byModule[row.module]));
     check("accepted source tuple "+row.module,row.sha256===row.accepted605_tuple.source_sha256);
     check("accepted unchanged status "+row.module,row.status==="ACCEPTED_ORIGINAL_NO_REPLAY");
   }else{
     pending++;
     check("pending module unaccepted "+row.module,!byModule[row.module]);
     check("pending status "+row.module,row.status==="SOURCE_ONLY_NATIVE_PENDING");
   }
 }
 check("twelve exact accepted suppliers",accepted===12);
 check("three exact pending suppliers",pending===3);
 for(const row of apis){
   const supplier=dep.support_sources.find(r=>r.module===row.module),text=files[supplier.path];
   check("API source SHA "+row.name,H.sha256(text)===row.source_sha256);
   check("API source Git "+row.name,H.gitBlobOfText(text,H.utf8)===row.source_git_blob);
   check("API full exact text "+row.name,declaration(text,row.name,row.kind==="theorem"?"header":"body")===row.text);
   check("API text SHA "+row.name,H.sha256(row.text)===row.text_sha256);
 }
 for(const row of headers){
   check("complete header "+row.short_name,declaration(s,row.short_name,"header")===row.header);
   check("header SHA "+row.short_name,H.sha256(row.header)===row.header_sha256);
   check("header visibility "+row.short_name,row.header.startsWith(row.private?"private theorem ":"theorem "));
 }
 for(const row of defs){
   check("full definition "+row.short_name,declaration(s,row.short_name,"body")===row.text);
   check("definition SHA "+row.short_name,H.sha256(row.text)===row.sha256);
 }
 const audits=s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
 check("exact audited public endpoints",JSON.stringify(audits)===JSON.stringify(reg.endpoints.map(r=>r.name.split(".").at(-1))));
 for(const row of reg.endpoints)check("endpoint full header "+row.name,headers.some(h=>h.name===row.name&&!h.private&&h.header===row.header));
 for(const row of dep.adopted_reviews){
   check("full adopted review SHA "+row.subject,H.sha256(files[row.file])===row.sha256);
   check("adopted report PASS "+row.subject,/^PASS/.test(J(row.file).status));
 }
 const later=files[dep.support_sources.find(r=>r.module.endsWith(".RootEightPhaseFortyThreeTwoLaterHeads")).path];
 const parentHeader=declaration(later,"returning_phase43_two_later_heads","header");
 const cut=parentHeader.indexOf(":\n    Head12CompleteTrace Q");
 check("complete later parent conclusion located",cut>=0);
 const oldConclusion=parentHeader.slice(cut+1).replace(/:=\s*$/,"").trim();
 const named=declaration(s,"TwoLaterCompleteTrace","body").split(": Prop :=")[1].trim();
 check("literal full eight-field later parent",normalize(oldConclusion)===normalize(named));
 const trace=declaration(s,"TwoSevenOpeningTrace","body");
 check("complete opening parent retained",trace.includes("TwoOpeningRefinedTrace Q ∧ TwoLaterCompleteTrace Q ∧"));
 check("actual phase47 reset retained",trace.includes("exitCarry (Q 47).tail.reverse 1=0"));
 check("same actual W head",trace.includes("TwoSevenFollowingRows ((Q 45).tail.tail.headD 0)"));
 check("same actual W following1",trace.includes("(exitCarry (Q 45).tail.tail.tail.reverse 1)"));
 check("same actual phase47 following1",trace.includes("(exitCarry (Q 47).tail.tail.reverse 1)"));
 check("actual L head<=1",trace.includes("(Q 43).tail.tail.headD 0≤1"));
 check("actual L following0",trace.includes("exitCarry (Q 43).tail.tail.tail.reverse 0=0"));
 check("earlier actual C/N/L table",trace.includes("EarlyTwoSevenRows ((Q 41).tail.tail.headD 0)")&&trace.includes("(exitCarry (Q 42).tail.tail.reverse 0)"));
 const raw=declaration(s,"phase46_seven_low_suffix_opening","body");
 for(const token of [
 "SixPhase46Sources W V A 1 0","have h46keep := h46",
 "cases W with","exact False.elim (hWne rfl)","cases N with","exact False.elim (hNne rfl)",
 "have hbad : 2≤(0:Nat) := hZtwo",
 "(hNword.trans (aligned_cons w P 0 1))",
 "let q := exitCarry P.reverse 1","let u := exitCarry D.reverse 1",
 "let r := exitCarry (n::D).reverse 1","let k := exitCarry R.reverse 1",
 "have hZreset : (z+k)/10=0",
 "fun x hx => hP x (List.mem_reverse.mp hx)",
 "fun x hx => hD x (List.mem_reverse.mp hx)"
 ])check("raw true-word guard "+token,raw.includes(token));
 const physical=declaration(s,"returning_phase43_two_phase49_seven_opening","body");
 for(const token of [
 "(h49 : (Q 49).headD 0=7)",
 "have hopen := returning_phase43_two_opening_refined Q h hsix hp hk2",
 "returning_phase43_two_later_heads Q h hsix hp hk2",
 "have hports := hopen.2.2.2.2.2.2.1",
 "have hLateActual := hlater.2.2.2.2.2.2.1",
 "simpa only [h43,h45,List.tail_cons] using hports",
 "simpa only [hUword,List.tail_cons] using hportsLU.2.2.1",
 "simpa only [h43old,List.tail_cons] using hLphysical",
 "exact ⟨hopen,hlater,h47r,hWrows,hWphysical,hLphysical,hLport,hEarlyPhysical⟩"
 ])check("physical full-parent join "+token,physical.includes(token));
 const wrapper=declaration(s,"returning_phase12_two_second9_two_phase49_seven_opening","body");
 for(const token of ["(hrow12 : Q 12=P++[2])","(h9 : (Q 33).tail.headD 0=9)","(h49 : (Q 49).headD 0=7)","SecondNineContinuationTrace Q ∧ TwoSevenOpeningTrace Q","ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2 h49"])
   check("original-terminal wrapper "+token,wrapper.includes(token));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
   check("unchanged resource option "+option,s.includes(option));
 check("no sorry/admit",!/\b(?:sorry|admit)\b/.test(s));
 check("no axiom declaration",!/^\s*axiom\s/m.test(s));
 check("no native_decide",!s.includes("native_decide"));
 check("no IO/native commands",!/^\s*#(?:eval|check)\b/m.test(s));
 check("no private alias reconstruction",!s.includes("privateDecl%"));
 check("no K6 physical theorem applied",!s.includes("returning_phase43_six_later_heads"));
 const rr=J("accepted604/receipt.json"),rt=files["accepted604/receipt.json"];
 check("original604 receipt SHA",H.sha256(rt)===dep.accepted_raw_604.original_receipt_sha256);
 check("original604 exact source identity",rt.includes(dep.accepted_raw_604.source_sha256));
 check("original604 exact object identity",rt.includes(dep.accepted_raw_604.object_sha256));
 const mc=J("mathematical_contract.json");
 check("five necessary following rows",mc.following_rows.length===5);
 check("special actual sixth-head outlet",mc.following_rows[4].w===6&&mc.following_rows[4].q===1&&mc.following_rows[4].k===0);
 check("three earlier rows retained",mc.early_rows.length===3);
 check("conditional head7 stated",mc.conditional_scope.actual_phase49_head===7);
 check("no scalar enumeration",mc.scalar_enumeration_calls===0&&dep.scalar_enumeration_calls===0);
 for(const key of ["compiler_calls","checker_calls","object_reads","archive_reads","accepted_replays","acceptance_assessments"])check("zero "+key,dep[key]===0);
 return {schema:"p196-source-text-api-data-validation/v1",status:"PASS",checks:checks.length,passed:checks.length,records:checks,source_sha256:H.sha256(s),full_supplier_sources:15,accepted_tuple_sources:12,pending_sources:3,complete_apis:30,theorem_headers:7,definitions:4,public_endpoints:3,compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,accepted_replays:0,scalar_enumeration_calls:0};
}