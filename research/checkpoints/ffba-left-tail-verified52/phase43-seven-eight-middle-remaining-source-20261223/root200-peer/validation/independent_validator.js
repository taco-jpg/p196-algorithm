function validate808Custody(I){
 const {H,P,files,source,knownProject,knownStandard,core,parent,root172Report,root172Binding,root789Report,cap144Report}=I,c=[];
 const ck=(name,pass)=>c.push({name,pass:!!pass});
 const id=(t,r)=>typeof t==="string"&&H.bytesOf(t).length===r.bytes&&H.sha256(t)===r.sha256&&H.gitBlob(t)===(r.git_blob||r.git_blob_computed||r.actual_git);
 const binding=JSON.parse(files["BYTE_BINDING.json"]);
 ck("32 complete author files",Object.keys(files).length===32);
 ck("31 binding rows",binding.files.length===31);
 for(const row of binding.files)ck("author exact "+row.path,id(files[row.path],row));
 ck("source literal",source===files["RootEightPhaseFortyThreeSevenEightElevenOneMiddleRemaining.lean"]);
 ck("current authority literal",files["authority/core655.json"]===I.coreText);
 ck("Root172 full report literal",files["adopted_peers/Root172_review.json"]===root172Report);
 ck("Root172 full binding literal",files["adopted_peers/Root172_BYTE_BINDING.json"]===root172Binding);
 ck("Root789 full report literal",files["adopted_peers/Root789_review.json"]===root789Report);
 ck("Cap144 full report literal",files["adopted_peers/Cap144_review.json"]===cap144Report);
 const bank=JSON.parse(files["full_project_sources.json"]),sup=JSON.parse(files["supplier_bindings.json"]);
 ck("15 complete direct supplier sources",Object.keys(bank).length===15&&sup.length===15);
 for(const r of sup){
  const t=bank[r.module]?.text;
  ck("full supplier identity "+r.module,id(t,r.source));
  const k=knownProject[r.module];ck("independent retained supplier "+r.module,typeof k==="string"&&t===k);
  if(r.accepted_ordinal)ck("accepted pair literal "+r.accepted_ordinal,JSON.stringify(r.accepted_pair)===JSON.stringify(core.pairs[r.accepted_ordinal-1]));
 }
 const cs=JSON.parse(files["project_contracts.json"]);ck("30 complete project contracts",cs.length===30);
 for(const r of cs){const t=bank[r.module]?.text;ck("complete project contract "+r.module+"."+r.name,id(r.complete_contract,r.contract_identity)&&id(t,r.full_source_identity)&&t.slice(r.source_offset,r.source_offset+r.complete_contract.length)===r.complete_contract);}
 const sb=JSON.parse(files["full_standard_sources.json"]);ck("seven full Standard sources",Object.keys(sb).length===7);
 for(const[path,r]of Object.entries(sb)){ck("Standard file identity "+path,id(r.text,r));ck("independent retained Standard file "+path,r.text===knownStandard[path]);}
 const sc=JSON.parse(files["standard_contracts.json"]);ck("28 full Standard contracts",sc.length===28);
 for(const r of sc){const t=sb[r.full_source_path]?.text;ck("complete Standard contract "+r.qualified_name,id(r.complete_text,r.identity)&&id(t,r.full_source_identity)&&t.includes(r.complete_text));}
 for(const r of JSON.parse(files["pure_aliases.json"])){ck("pure alias literal "+r.name,bank[r.defining_module].text.includes(r.complete_macro)&&id(bank[r.defining_module].text,r.defining_source));ck("current private target literal "+r.name,bank[r.target_module].text.includes(r.current_complete_target_body)&&id(bank[r.target_module].text,r.current_target_source));}
 const ds=P.declarations(source),ps=P.declarations(parent),clean=P.mask(source);ck("13 bodies",ds.filter(d=>d.kind==="theorem").length===13);ck("four definitions",ds.filter(d=>d.kind==="def"||d.kind==="abbrev").length===4);
 ck("only b66 import",JSON.stringify([...clean.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenExclusion"]));
 ck("no unchecked commands",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s|\bunsafe\b/m.test(clean));
 const pub=ds.filter(d=>d.kind==="theorem"&&!d.private).map(d=>"UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining."+d.name);
 ck("all eight public audits exact",JSON.stringify([...clean.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(pub)&&pub.length===8);
 for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ck("option "+opt,clean.includes("set_option "+opt));
 for(const stem of["returning_phase43_seven_eight_eleven_one_middle","returning_phase12_two_second9_seven_eight_eleven_one_middle"]){
  const a=P.typeParts(ds.find(d=>d.name===stem+"_remaining")),b=P.typeParts(ps.find(d=>d.name===stem+"_ten_exclusion"));
  ck("whole physical binders "+stem,P.norm(a.binders)===P.norm(b.binders));
  ck("whole physical parent "+stem,P.norm(P.strip(P.conjunction(a.result)[0]))===P.norm(P.strip(b.result)));
  const first=P.conjunction(b.result)[0],second=P.conjunction(first)[0],producer=P.conjunction(second)[1];
  ck("actual .1.1.2 producer "+stem,P.norm(P.strip(producer))===P.norm("(Q 49).tail.tail.headD 0=11 → exitCarry (Q 49).tail.tail.tail.reverse 0=1 → MiddleTargets Q → ElevenOneMiddleActualTrace Q"));
 }
 function proj(t,path){for(const d of path){const q=P.conjunction(t);if(!q)throw Error("projection not conjunctive");t=q[d-1];}return P.strip(t);}
 const actual=cs.find(x=>x.name==="ElevenOneMiddleActualTrace").complete_contract.split(":=")[1];
 for(const[path,expected]of [[[2,1,1],"ElevenOneEarlierSources Q"],[[2,2,1],"MiddleTargets Q"],[[2,2,2,1],"MiddlePhase46ActualRows Q"]])ck("actual trace projection "+path.join("."),P.norm(proj(actual,path))===P.norm(expected));
 const newRaw=ds.find(d=>d.name==="ElevenOneMiddleRemainingTrace"),oldRaw=P.typeParts(ps.find(d=>d.name==="eleven_one_middle_ten_exclusion")).result;
 ck("whole b66 raw first conjunct",P.norm(P.strip(P.conjunction(newRaw.definition)[0]))===P.norm(P.strip(oldRaw)));
 return c;
}
