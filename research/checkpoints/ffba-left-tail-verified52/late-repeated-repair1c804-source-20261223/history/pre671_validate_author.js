function(F,H,P){
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});const J=p=>JSON.parse(F[p]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=F["history/failed1c804.lean"],now=F["RootEightPhaseFortyThreeSevenSixZeroLateRepeated.lean"],delta=J("proof_delta.json");
 ck("failed exact source pin",H.id(old).sha256==="1c804cdf6758ad6d80b2ad2cbd0287af55248d7d6d829b78114316afbbc035b8");
 ck("current exact source pin",H.id(now).sha256==="6c42f54b7408ef147527ef0f435ec484165f7c9fce52afbdf0afd5cc95b356bb");
 ck("exact three edits",delta.edits.length===3);
 let forward=old;for(const e of delta.edits){ck("unique old span "+e.name,forward.split(e.old).length-1===1);forward=forward.replace(e.old,e.new);}
 ck("complete forward",forward===now);let inverse=now;
 for(const e of [...delta.edits].reverse()){ck("unique new span "+e.name,inverse.split(e.new).length-1===1);inverse=inverse.replace(e.new,e.old);}
 ck("complete inverse",inverse===old);
 ck("no new axiom or bypass",!(/\bsorry\b|\badmit\b|^axiom |native_decide|\bby_contra\b|unsafe\s/m.test(now)));
 ck("no resource relaxation",now.includes("set_option maxHeartbeats 4000000"));
 const I=J("preserved_interfaces.json");
 ck("all29 headers recorded",I.theorem_headers.length===29);
 for(const r of I.theorem_headers){ck("literal header "+r.name,P.decl(old,r.name).header===P.decl(now,r.name).header&&r.old===r.current);}
 ck("all26 other bodies recorded",I.other_bodies.length===26);
 for(const r of I.other_bodies){ck("literal other body "+r.name,P.decl(old,r.name).full===P.decl(now,r.name).full&&H.id(P.decl(now,r.name).full).sha256===r.current_pin.sha256);}
 for(const r of I.definitions)ck("literal definition "+r.name,P.decl(old,r.name).full===r.complete&&P.decl(now,r.name).full===r.complete);
 for(const r of I.macros)ck("literal macro "+r.name,old.includes(r.text)&&now.includes(r.text));
 for(const r of I.physical_producers)ck("entire physical producer "+r.name,r.complete_old===r.complete_current&&P.decl(now,r.name).full===r.complete_old);
 for(const pattern of ["^import .+$","^set_option .+$","^#print axioms .+$"]){ck("literal command family "+pattern,same(old.match(new RegExp(pattern,"gm")),now.match(new RegExp(pattern,"gm"))));}
 ck("ten audits",I.audits.length===10);
 for(const d of delta.changed_declarations){
  ck("complete old changed body "+d.name,P.decl(old,d.name).full===d.old_complete);
  ck("complete new changed body "+d.name,P.decl(now,d.name).full===d.new_complete);
  ck("changed header preserved "+d.name,P.decl(old,d.name).header===d.header&&P.decl(now,d.name).header===d.header);
 }
 const factor=P.decl(now,"phase54_eleven_small_factor").full;
 ck("outer quotient before hvr",factor.includes("rw [List.reverse_cons,exit_append]\n    change (11+exitCarry (v::c::C).reverse 0)/10=1\n    simp only [hvr,Nat.reduceAdd,Nat.reduceDiv]"));
 ck("same complete factor tail",factor.endsWith("Nat.reduceMod,Nat.add_zero,Nat.add_assoc]"));
 const twelve=P.decl(now,"twelve_phase56_small_scalar").full;
 ck("actual bounded p/t cases",twelve.includes("have hpcases : p=0 ∨ p=1 := by omega")&&twelve.includes("have htcases : t=0 ∨ t=1 := by omega"));
 ck("ordered substitutions",twelve.indexOf("subst x")<twelve.indexOf("subst e")&&twelve.indexOf("subst e")<twelve.indexOf("subst h")&&twelve.indexOf("subst h")<twelve.indexOf("simp_all"));
 const ten=P.decl(now,"ten_repeated_scalar").full;
 ck("isolated hc2 context",ten.includes("clear hd hp ht hx he hh hhlo d p x e t h"));
 ck("actual a/w covers",ten.includes("have hacases : a=9 ∨ a=10 := by omega")&&ten.includes("have hwcases : w=0 ∨ w=1 := by omega"));
 ck("unchanged downstream scalar proof",ten.slice(ten.indexOf("  have hd3"))===P.decl(old,"ten_repeated_scalar").full.slice(P.decl(old,"ten_repeated_scalar").full.indexOf("  have hd3")));
 for(const r of J("standard/full_source_bindings.json")){
  const id=H.id(F[r.path]);ck("complete Standard source "+r.path,id.bytes===r.bytes&&id.sha256===r.sha256&&id.git_blob===r.git_blob);
 }
 for(const r of J("standard/complete_interfaces.json")){
  ck("full Standard declaration "+r.name,F[r.source_file].includes(r.text));
  const id=H.id(r.text);ck("Standard declaration pin "+r.name,id.bytes===r.bytes&&id.sha256===r.sha256&&id.git_blob===(r.git_blob||r.git_blob_computed));
  const sid=H.id(F[r.source_file]);ck("Standard defining pin "+r.name,sid.bytes===r.source_pin.bytes&&sid.sha256===r.source_pin.sha256&&sid.git_blob===(r.source_pin.git_blob||r.source_pin.git_blob_computed));
 }
 for(const r of J("complete_changed_body_project_interfaces.json")){
  const text=r.own_unchanged?now:F["support/"+r.module.split(".").pop()+".lean"],d=P.decl(text,r.name);
  ck("full project API "+r.name,d.full===r.full_declaration&&d.header===r.complete_header);
  ck("project source pin "+r.name,same(H.id(text),r.source));
 }
 const cases=J("validation/closed_case_results.json");
 ck("12 exact twelve branches",cases.twelve.length===12&&cases.twelve_consistent===10&&cases.twelve_inconsistent===2);
 ck("four exact hc2 branches",cases.hc2.length===4&&cases.hc2_consistent===3&&cases.hc2_inconsistent===1);
 for(const r of cases.twelve)ck("twelve case "+[r.d,r.p,r.t].join("/"),r.conditional&&r.x===r.d%10+(r.d+r.p)%10&&r.e===Math.floor((r.x+r.t)/10)&&r.h===(r.x+1)%10+(16+r.e)%10);
 for(const r of cases.hc2)ck("hc2 case "+[r.a,r.w].join("/"),r.conditional&&r.c===(r.a+1)%10+(r.a+r.w)%10);
 ck("no diagnostic scalar counterexample",cases.counterexamples.length===0);
 const diag=F["history/saved_native641_compile.log"];ck("saved diagnostic exact pin",H.id(diag).sha256==="5649e107e93d8ed520de70e4a7eb2940fa968d0dea02741d4f1aaadcbdd1851c");
 ck("four diagnostic errors",(diag.match(/: error:/g)||[]).length===4);
 ck("three reported error locations",diag.includes(":267:55: error:")&&diag.includes(":348:40: error:")&&diag.includes(":356:23: error:"));
 ck("rejected sorryAx remains diagnostic only",diag.includes("sorryAx")&&!now.includes("sorryAx"));
 ck("full Root276 prior report",H.id(F["adopted_peers/complete_Root276_prior_math_review.json"]).sha256==="1047ea3971619fce85dc38a662082974524f087ced83f89d7c6c0620db0619d8");
 ck("full Cap83 prior report",J("adopted_peers/complete_Cap83_prior_repair_review.json").coverage.independent_data_checks===83);
 ck("complete prior standard provenance",J("adopted_peers/complete_Cap144_standard_provenance_review.json").validation.independent_static_checks===144);
 ck("no native credit",J("authority/frozen667_and_root641_notice.json").source_only===true);
 return {schema:"p196-late-repeated-repair-author-validation/v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,all_pass:checks.every(x=>x.pass),Lean_execution:false};
}