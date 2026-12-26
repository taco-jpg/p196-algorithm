function validate(authorFiles,binding,commit,H,D) {
 const checks=[],check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw new Error(name);};
 const J=p=>JSON.parse(authorFiles[p]),s=authorFiles["RootEightPhaseFortyThreeThreeSameJ.lean"];
 const norm=t=>t.replace(/\s+/g,""), tuple=t=>JSON.stringify([t.module,t.source_sha256,t.object_sha256,t.imports]);
 check("author commit identity",commit.sha===binding.commit);
 check("author tree identity",commit.commit.tree.sha===binding.tree);
 check("sole immutable parent",commit.parents.length===1&&commit.parents[0].sha===binding.parent);
 check("exact49 author files",binding.files.length===49&&commit.files.length===49);
 check("source SHA256",H.sha256(s)==="878d8c18d691a74ea34251ffa88f6701ad2d262a644a9bc819d3a934ec26a0f6");
 check("source Git",H.gitBlobOfText(s,H.utf8)==="96b6184266bb377d53d99d77d3730df3261da25d");
 check("source bytes",H.utf8(s).length===16851);
 for(const row of binding.files){
   const t=authorFiles[row.path],leaf=commit.files.find(r=>r.filename===binding.prefix+"/"+row.path);
   check("actual added path "+row.path,!!leaf&&leaf.status==="added"&&leaf.sha===row.git_blob);
   check("full content SHA "+row.path,typeof t==="string"&&H.sha256(t)===row.sha256);
   check("full content bytes "+row.path,H.utf8(t).length===row.bytes);
   check("full content Git "+row.path,H.gitBlobOfText(t,H.utf8)===row.git_blob);
 }
 check("exact664661 author bytes",Object.values(authorFiles).reduce((n,t)=>n+H.utf8(t).length,0)===664661);
 const dep=J("dependency_bindings.json"),core=J("accepted607/core607.json"),pairs=Object.fromEntries(core.pairs.map(x=>[x.module,x]));
 check("accepted607 exact core",H.sha256(authorFiles["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 check("accepted607 count unchanged",core.accepted_count===607&&core.pairs.length===607&&Object.keys(pairs).length===607);
 check("genuine prior607 report adopted",J("accepted607/acceptance_review.json").status==="PASS_ORIGINAL_EVIDENCE_ONLY");
 check("all18 full supplier snapshots",dep.sources.length===18);
 let accepted=0,pending=0;
 for(const r of dep.sources){
   const t=authorFiles[r.path];
   check("supplier SHA "+r.module,H.sha256(t)===r.sha256);
   check("supplier bytes "+r.module,H.utf8(t).length===r.bytes);
   check("supplier Git "+r.module,H.gitBlobOfText(t,H.utf8)===r.git_blob);
   if(r.accepted607_tuple){
     accepted++;
     check("unchanged original tuple "+r.module,!!pairs[r.module]&&tuple(pairs[r.module])===tuple(r.accepted607_tuple));
     check("tuple source bound "+r.module,pairs[r.module].source_sha256===r.sha256);
     const imports=t.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
     check("literal ordered imports "+r.module,JSON.stringify(imports)===JSON.stringify(pairs[r.module].imports));
   }else{
     pending++;
     check("pending not accepted "+r.module,!pairs[r.module]);
     check("pending native label "+r.module,r.status.includes("NATIVE_PENDING"));
   }
 }
 check("sixteen accepted sources",accepted===16);
 check("two pending suppliers",pending===2);
 check("only pendingHeadSeven direct import",s.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeHeadSeven");
 const apis=J("api_contracts.json");
 check("32 complete APIs",apis.length===32);
 for(const row of apis){
   const source=dep.sources.find(r=>r.module===row.module),t=authorFiles[source.path];
   check("API source hash "+row.name,H.sha256(t)===row.source_sha256&&H.gitBlobOfText(t,H.utf8)===row.source_git_blob);
   check("API exact full substring "+row.name,t.includes(row.full_text));
   const head=D(t,row.name,row.kind==="header"?"header":row.kind==="definition"?"body":"header");
   check("API complete declaration "+row.name,row.kind==="definition"?row.full_text.trim()===head.trim():row.full_text.startsWith(head));
 }
 const headers=J("complete_headers.json"),defs=J("complete_definitions.json");
 check("all6 new theorem bodies",headers.length===6&&s.split("\n").filter(x=>/^(private )?theorem /.test(x)).length===6);
 for(const row of headers){
   const name=row.name.split(".").at(-1);
   check("complete current header "+name,D(s,name,"header")===row.header);
   check("private/public boundary "+name,row.header.startsWith(row.private?"private theorem ":"theorem "));
 }
 check("all4 new definitions",defs.length===4);
 for(const row of defs)check("complete definition "+row.name,D(s,row.name,"body").trim()===row.full_text.trim());
 const registry=J("endpoint_registry.json");
 const eps=registry.endpoints||registry;
 check("three public endpoints",eps.length===3);
 const auditNames=s.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14));
 check("three exact audit declarations",JSON.stringify(auditNames)===JSON.stringify(headers.filter(x=>!x.private).map(x=>x.name.split(".").at(-1))));
 const parent=authorFiles["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeHeadSeven.lean"];
 const oldHeader=D(parent,"returning_phase43_three_head_seven","header"),newHeader=D(s,"returning_phase43_three_same_j","header");
 check("literal full10-to11 result",oldHeader.replace("returning_phase43_three_head_seven","returning_phase43_three_same_j").replace("ThreeHeadSevenTrace Q :=","ThreeHeadSevenTrace Q ∧ ThreeSameJTrace Q :=")===newHeader);
 const preservation=J("prior_result_preservation.json");
 check("prior metadata exact headers",preservation.old_header===oldHeader&&preservation.current_header===newHeader);
 check("prior complete field counts",preservation.old_predicate_count===10&&preservation.current_predicate_count===11);
 const macros=J("complete_macros.json");
 check("one exact inherited private macro",macros.length===1);
 for(const row of macros){
   const t=authorFiles["support/"+row.module.replaceAll(".","/")+".lean"];
   check("full actual macro text",t.includes(row.full_text));
   const target=apis.find(a=>a.name===row.target_name&&a.module===row.target_module);
   check("full exact private target present",!!target&&target.full_text.startsWith("private theorem reverse_digits_cons"));
 }
 const reviews=[
 ["adopted_head7/root_peer.json","0d5c7b9b46bcf2e63453a3ec4940727de10ab62a478b27d9581dddc2cf2a57d5"],
 ["adopted_uniform/tail_peer.json","35379d99b2813e3f95768ce14ea9ccf1e383d62979a722dd65fd3378f1eec3a3"],
 ["adopted_dbf/root_peer.json","a5c9ab191598da98973cace969b369959973f9ede97f01743a376123f0f0df32"],
 ["adopted_606_repair/env_delta_peer.json","c78fa1a67b31803e946acfdc253a2c89b77514e31e43cb678bb46463178b6338"]
 ];
 for(const [p,hash]of reviews){
   check("adopted full peer SHA "+p,H.sha256(authorFiles[p])===hash);
   check("adopted full peer status "+p,J(p).status.startsWith("PASS"));
 }
 check("old actual606 failure explicit",J("adopted_606_repair/env_delta_peer.json").original.status==="OBSERVED_COMPILE_FAILURE_UNACCEPTED");
 const raw52=D(s,"phase52_fifteen_nine_sources","body");
 for(const token of [
 "phase52Prefix (15::Y)=(9::S)++[10]",
 "phase52FifteenResidual Y=S++[10]",
 "simpa only [List.reverse_nil,exitCarry] using hSr",
 "have hbad : 1=T.length+2",
 "let c := exitCarry P.reverse 1",
 "let R := N152CarrySeparation.NeutralRunInverse.aligned P (j/10) 1",
 "let e := exitCarry R.reverse 1",
 "have hsquot : (s+exitCarry T.reverse 1)/10=0",
 "have hsport : s=9 → exitCarry T.reverse 1=0",
 "hYword.trans (aligned_cons j P 0 1)"
 ])check("complete actual phase52 boundary "+token,raw52.includes(token));
 const raw50=D(s,"phase50_seven_suffix_rows","body");
 for(const token of [
 "phase50SevenResidual X 15=J++[16]",
 "let d := exitCarry R.reverse 0","let T := N152CarrySeparation.NeutralRunInverse.aligned R 0 0",
 "let r := exitCarry T.reverse 0",
 "have hquot : (z+d)/10=0",
 "have hzq : z/10=0",
 "hXword.trans (aligned_cons z R 0 0)",
 "have hport : j=9 ∨ j=14 → exitCarry P.reverse 1=1",
 "exact False.elim (hJne rfl)"
 ])check("complete actual phase50 boundary "+token,raw50.includes(token));
 const physical=D(s,"returning_phase43_three_same_j","body");
 for(const token of [
 "have hkeep := hprior","have hfull := hSeven.1","have hrel := hSeven.2",
 "have hs0 : s=0 := Nat.add_left_cancel hsHead",
 "have hHseven : Q 51=7::J",
 "let Y := N152CarrySeparation.NeutralRunInverse.aligned J 0 1",
 "simpa only [hHseven,List.tail_cons,Y] using hKactual",
 "have hmap52 : phase52Prefix (15::Y)=(9::S)++[10]",
 "have hmap50 : phase50SevenResidual X 15=J++[16]",
 "have hzr : exitCarry (z::R).reverse 0=0 := hsdef.symm.trans hs0",
 "phase52_fifteen_nine_sources J Y S hJ hY hS hJr rfl hmap52 hSr",
 "phase50_seven_suffix_rows z R X J Y S",
 "hkeep.2.2.2.2.2.2.2.2.2,htrace"
 ])check("same literal J integration "+token,physical.includes(token));
 const trace=D(s,"ThreeSameJTrace","body");
 for(const token of ["Q 51=7::J","Q 52=15::Y","Q 53=9::S","exitCarry J 0=1","exitCarry J.reverse 1=1","exitCarry S.reverse 1=0","phase50SevenResidual X 15=J++[16]","phase52FifteenResidual Y=S++[10]"])
   check("retained complete witness "+token,trace.includes(token));
 const table52=D(s,"FifteenNineSourceRows","body"),table50=D(s,"SevenTailSourceRows","body");
 check("nine phase52 necessary alternatives",(table52.match(/∨/g)||[]).length===8);
 check("six phase50 necessary alternatives",(table50.match(/∨/g)||[]).length===5);
 check("neutral J9 actual following1 retained",table52.includes("(j=9 ∧ c=1 ∧ y=9 ∧ s=5+e)"));
 check("neutral J14 actual following1 retained",table52.includes("(j=14 ∧ c=1 ∧ y=9 ∧ s=5+e)"));
 check("W8 z9 alternative retained",table50.includes("(z=9 ∧ d=0 ∧ x=18 ∧ j=15)"));
 check("full priorW8 alternative retained",parent.includes("(w=8 ∧ c=0 ∧ n=16 ∧ q=0 ∧ v=13 ∧ z=9 ∧ d=0)"));
 check("no generic filter imported",!s.includes("RootEightPhaseFortyNineFiftyTwo"));
 check("source contains no admitted proofs",!/\b(sorry|admit|native_decide)\b/.test(s));
 check("no new axioms",!/^\s*axiom\s/m.test(s));
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("unchanged option "+x,s.includes(x)&&parent.includes(x));
 return {schema:"p196-independent-source-text-data-checks/v1",status:"PASS",checks:checks.length,passed:checks.length,records:checks,source_sha256:H.sha256(s),author_files:49,full_sources:18,accepted607_tuples:16,pending_suppliers:2,complete_APIs:32,new_bodies:6,new_definitions:4,endpoints:3,compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,accepted_replays:0,acceptance_assessments:0,scalar_enumeration_calls:0};
}