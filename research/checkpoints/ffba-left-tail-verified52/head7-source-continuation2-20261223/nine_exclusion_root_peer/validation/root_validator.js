function validateTail(p, bank, standard, core, H, D) {
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const s=p["RootEightPhaseFortyNineSevenNineExclusion.lean"];
 check("source_identity",H.sha256(s)==="59a6b2e55af837a1eccb532ef28460abe7ddff823a5521fe618e05d4504296eb"&&H.utf8(s).length===21570&&H.gitBlobOfText(s,H.utf8)==="3aca8c7e729fef934c07a9589c3baf5eb8e10350");
 check("no_unproved_or_bypass_tokens",!(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/).test(H.stripLeanCommentsAndStrings(s)));
 const inspection=H.inspectLeanSource(s),decls=JSON.parse(p["new_declarations.json"]);
 check("proof_and_audit_count",Object.keys(inspection.declarations).length===17&&inspection.audits.length===7);
 for(const row of JSON.parse(p["manifest.json"]).files){
   const text=p[row.path];check("manifest:"+row.path,typeof text==="string"&&H.utf8(text).length===row.bytes&&H.sha256(text)===row.sha256&&H.gitBlobOfText(text,H.utf8)===row.git_blob);
 }
 const contracts=JSON.parse(p["project_contracts.json"]);check("project_count",contracts.length===48);
 for(const c of contracts){
   const f=bank[c.source_sha256];
   check("project:"+c.module+"."+c.name,!!f&&H.sha256(f.content)===c.source_sha256&&H.gitBlobOfText(f.content,H.utf8)===c.source_git_blob&&f.content.includes(c.text)&&H.sha256(c.text)===c.sha256);
 }
 check("standard_count",standard.rows.length===33);
 for(const r of standard.rows)check("standard:"+r.name,r.source_found&&r.contract_sha_exact&&r.exact_text);
 for(const row of decls.theorems){
   const name=row.name.split(".").at(-1),header=D(s,name),body=D(s,name,"body");
   check("declaration:"+name,header===row.header&&H.sha256(header)===row.header_sha256&&H.sha256(body)===row.body_sha256&&H.utf8(body).length===row.body_bytes);
   check("audit_endpoint:"+name,inspection.audits.includes(row.name)===row.audit&&row.public===row.audit);
 }
 for(const row of decls.definitions)check("definition:"+row.name,D(s,row.name,"body")===row.text&&H.sha256(row.text)===row.sha256);
 const unqual=t=>t.replace(/Phase(?:TwelveTwoSecondNineContinuation|FortyThreeSevenLaterSources|FortyThreeSevenPhaseFortyTwoLower|FortyThreeSevenSevenEarlier|FortyThreeSevenSevenSameJ)\./g,"").replace(/\s/g,"");
 const split=h=>{const body=h.slice(0,-2).trimEnd(),k=body.lastIndexOf(" :");return {binder:body.slice(0,k),type:body.slice(k+2).trim()};};
 const parent=p["support/RootEightPhaseFortyThreeSevenSevenNineSixty.lean"];
 for(const row of JSON.parse(p["parent_preservation.json"])){
   const old=split(D(parent,row.parent)),cur=split(D(s,row.child));
   check("parent_binders:"+row.child,unqual(old.binder.replace(row.parent,"ENDPOINT"))===unqual(cur.binder.replace(row.child,"ENDPOINT")));
   check("parent_whole_type:"+row.child,unqual(cur.type).startsWith("("+unqual(old.type)+")∧"));
   check("parent_constructor:"+row.child,D(s,row.child,"body").includes("exact ⟨hkeep,hnew.2⟩"));
 }
 const macro=JSON.parse(p["macro_contract.json"]);
 check("accepted_macro_exact",p["support/RootEightPhaseFiftyThreeSevenSmallThirdRaw.lean"].includes(macro.text)&&H.sha256(macro.text)===macro.sha256);
 check("private_supplier_exact",p["support/RootEightPhaseFifteenTwelveOneSecond.lean"].includes(contracts.find(c=>c.name==="reverse_digits_cons").text));
 for(const [suffix,obj]of [
 ["RootEightPhaseFiftyThreeSevenSmallThirdRaw","d8fe680e418515f39d6d80bc04bd08235824eb0688fd1850aea7dc15b92a093c"],
 ["RootEightPhaseFifteenTwelveOneSecond","f0bb440d807401362649c6c2d13e11f64fd4cf93f9134bf5738aa328b6de893c"]
 ]){
   const found=core.pairs.find(x=>x.module.endsWith("."+suffix));
   check("current623_tuple:"+suffix,!!found&&found.object_sha256===obj&&H.sha256(p["support/"+suffix+".lean"])===found.source_sha256);
 }
 check("current623_count",core.accepted_count===623&&core.pairs.length===623);
 check("unchanged_source_scope",!core.pairs.some(x=>x.module.endsWith(".RootEightPhaseFortyNineSevenNineExclusion")));
 check("full_be64_peer",H.sha256(p["adopted_peers/be64_review.json"])==="e6985792fd059e89aeb145140a568fc6763a98d4322d92fab9f317217d38092c");
 check("full_b52_peer",H.sha256(p["adopted_peers/b52_review.json"])==="72a9c9197879055104afec011c56ab212e245bbf8a866cff21d5799532097e64");
 return {schema:"p196-root-independent-tail59a6-data-checks/v1",checks:checks.length,all_pass:checks.every(x=>x.pass),failures:checks.filter(x=>!x.pass),rows:checks};
}
