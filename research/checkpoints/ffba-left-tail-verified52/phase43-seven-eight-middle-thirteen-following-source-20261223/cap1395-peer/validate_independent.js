function(F,H,P,provided){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})});
 const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
 const git=x=>x.git_blob??x.git_blob_computed;
 const pin=(name,text,id)=>{const a=H.id(text);eq(name+".bytes",a.bytes,id.bytes);eq(name+".sha256",a.sha256,id.sha256);eq(name+".git_blob",a.git_blob,git(id));};
 const J=p=>JSON.parse(F[p]);
 const source=F["RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing.lean"];
 pin("current_source",source,J("source_identity.json"));
 eq("source_standalone",source,provided.source);
 eq("report_standalone",F["author_report.json"],provided.report);
 eq("binding_standalone",F["BYTE_BINDING.json"],provided.binding);
 eq("author_file_count",Object.keys(F).length,35);
 const manifest=J("MANIFEST.json"),binding=J("BYTE_BINDING.json");
 eq("manifest_paths",manifest.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>!["MANIFEST.json","BYTE_BINDING.json"].includes(x)).sort());
 eq("binding_paths",binding.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>x!=="BYTE_BINDING.json").sort());
 for(const r of manifest.files)pin("author_manifest."+r.path,F[r.path],r);
 for(const r of binding.files)pin("author_binding."+r.path,F[r.path],r);
 eq("manifest_bytes",manifest.files.reduce((n,r)=>n+r.bytes,0),manifest.payload_bytes);
 const decls=J("complete_new_declarations.json");
 eq("declarations",decls.length,10);eq("bodies",decls.filter(d=>d.kind==="theorem").length,7);
 eq("private_bodies",decls.filter(d=>d.kind==="theorem"&&d.private).length,3);
 eq("definitions",decls.filter(d=>d.kind==="definition").length,3);
 for(const r of decls){
  const d=P.decl(source,r.name);
  eq("declaration."+r.name+".kind",r.kind==="definition"?["def","abbrev"].includes(d.kind):d.kind==="theorem",true);
  eq("declaration."+r.name+".header",r.kind==="definition"?d.full:d.header,r.header);
  eq("declaration."+r.name+".complete",d.full,r.complete_text);
  pin("declaration."+r.name,r.complete_text,r);
 }
 const prefix="UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing.";
 eq("public_audits",source.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14).trim()),decls.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name));
 check("audit_namespace_open",source.includes("namespace UniformCapLeftTailDynamics")&&source.includes("namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing"));
 check("audit_namespace_not_closed_early",source.indexOf("#print axioms ")<source.indexOf("end PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing"));
 check("no_forbidden_proof_commands",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(source.replace(/^#print axioms .*$/gm,"")));
 check("literal_4M_limit",source.includes("set_option maxHeartbeats 4000000"));
 const bank=J("full_project_sources.json"),contracts=J("project_contracts.json"),suppliers=J("supplier_bindings.json");
 eq("project_contract_count",contracts.length,41);eq("full_project_count",Object.keys(bank).length,17);eq("supplier_count",suppliers.length,17);
 for(const [module,s]of Object.entries(bank)){eq("full_source."+module+".module",s.module,module);pin("full_source."+module,s.text,s);}
 for(const c of contracts){
  const full=bank[c.module],d=P.decl(full.text,c.name);
  pin("contract."+c.name+".source",full.text,c.full_source_identity);
  pin("contract."+c.name+".identity",c.complete_contract,c.contract_identity);
  check("contract."+c.name+".literal",full.text.includes(c.complete_contract));
  eq("contract."+c.name+".offset",full.text.indexOf(c.complete_contract),c.source_offset);
  eq("contract."+c.name+".complete_boundary",c.kind==="definition"?d.full:d.header,c.complete_contract);
 }
 const core=J("authority/core655.json");eq("frozen_author_accepted_count",core.accepted_count,655);
 eq("exact_previously_retained_core655",F["authority/core655.json"],provided.core655);
 eq("accepted_supplier_count",suppliers.filter(s=>Number.isInteger(s.accepted_ordinal)).length,8);
 for(const s of suppliers){
  pin("supplier."+s.module,bank[s.module].text,s.source);
  if(Number.isInteger(s.accepted_ordinal)){
   const r=core.pairs[s.accepted_ordinal-1];
   eq("accepted_tuple."+s.module,r,s.accepted_pair);
   eq("accepted_source."+s.module,r.source_sha256,s.source.sha256);
   eq("accepted_module."+s.module,r.module,s.module);
   eq("accepted_status."+s.module,s.status,"ACCEPTED_INPUT_ONLY");
  }else eq("pending_status."+s.module,s.status,"SOURCE_FULL_PEER_PASS_NATIVE_PENDING");
 }
 const standards=J("standard_contracts.json"),std=J("full_standard_sources.json");
 eq("standard_contracts",standards.length,28);eq("standard_full_sources",Object.keys(std).length,7);
 for(const [path,s]of Object.entries(std))pin("standard_source."+path,s.text,s);
 for(const s of standards){
  const full=std[s.full_source_path];
  pin("standard."+s.qualified_name+".source",full.text,s.full_source_identity);
  pin("standard."+s.qualified_name+".contract",s.complete_text,s.identity);
  check("standard."+s.qualified_name+".literal",full.text.includes(s.complete_text));
  const old=provided.previousStandards.find(x=>x.qualified_name===s.qualified_name);
  eq("standard."+s.qualified_name+".exact_previously_read_contract",s.complete_text,old?.complete_text);
  eq("standard."+s.qualified_name+".exact_previously_read_source",s.full_source_identity,old?.full_source_identity);
 }
 const constructors=J("constructor_bindings.json");eq("logical_constructor_count",constructors.length,4);
 for(const c of constructors){
  pin("constructor."+c.name,c.text,c.identity);
  const full=Object.values(std).filter(x=>x.sha256===c.source.sha256);
  eq("constructor."+c.name+".one_full_source",full.length,1);
  check("constructor."+c.name+".literal",full[0].text.includes(c.text));
 }
 const aliases=J("pure_aliases.json");eq("alias_count",aliases.length,4);eq("direct_aliases",aliases.filter(a=>a.use_in_new_source).length,3);
 for(const a of aliases){
  pin("alias."+a.name+".definer",bank[a.defining_module].text,a.defining_source);
  pin("alias."+a.name+".target_source",bank[a.target_module].text,a.current_target_source);
  pin("alias."+a.name+".macro",a.complete_macro,a.macro_identity);
  check("alias."+a.name+".literal",bank[a.defining_module].text.includes(a.complete_macro));
  const d=P.decl(bank[a.target_module].text,a.target_qualified_name.split(".").pop());
  eq("alias."+a.name+".target_header",d.header,a.complete_target_header);
  eq("alias."+a.name+".target_body",d.full,a.current_complete_target_body);
  eq("alias."+a.name+".historical_body_preserved",a.complete_target_body,a.current_complete_target_body);
  check("alias."+a.name+".identifier_only",a.complete_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"));
  eq("alias."+a.name+".actual_direct_use",source.includes(a.name),a.use_in_new_source);
 }
 const get=n=>{const c=contracts.find(x=>x.name===n);return P.decl(bank[c.module].text,n);};
 const rhs=n=>P.rhs(get(n));
 const projections=[
  ["Keep.1.1","ElevenOneMiddleRemainingTrace",[1,1],"ElevenOneMiddleActualTrace Q"],
  ["Keep.2.1","ElevenOneMiddleRemainingTrace",[2,1],"MiddleRemainingActualRows Q"],
  ["Middle.2.1.1","ElevenOneMiddleActualTrace",[2,1,1],"ElevenOneEarlierSources Q"],
  ["EarlierSources.1","ElevenOneEarlierSources",[1],"SevenEightElevenOneFollowingTrace Q"],
  ["EarlierSources.2.1","ElevenOneEarlierSources",[2,1],"SevenEvenOpeningTrace Q"],
  ["EarlierSources.2.2.1","ElevenOneEarlierSources",[2,2,1],"SevenEightOpeningFacts Q"],
  ["EarlierSources.2.2.2","ElevenOneEarlierSources",[2,2,2],"SevenEightElevenPhase48Trace Q"]
 ];
 for(const [name,def,path,type]of projections)eq("projection."+name,P.project(rhs(def),path),type);
 const counts={"SevenEvenOpeningTrace":33,"SevenEightElevenOneFollowingTrace":51,"SevenEightElevenPhase48Trace":6,"SevenSevenEarlierTrace":44};
 for(const [name,n]of Object.entries(counts))eq("record_fields."+name,P.ex(rhs(name)).fields.length,n);
 eq("record_fields.SevenEightOpeningFacts",P.fields(rhs("SevenEightOpeningFacts")).length,11);
 const trace=P.ex(P.rhs(P.decl(source,"MiddleThirteenFollowingTrace")));
 eq("new_trace_witnesses",trace.binders,"(t : Nat) (M A44 S B L U T : List Nat)");
 eq("new_trace_fields",trace.fields.length,36);
 const fields=[
  "Q 44=12::15::M","Q 45=8::9::5::13::S","Q 46=(18::11::6::B)++[14]","Q 47=16::11::8::L","Q 48=14::3::17::U","Q 49=7::8::11::t::T",
  "bounded M","bounded A44","bounded S","bounded B","bounded L","bounded U","bounded T",
  "S≠[]","B≠[]","L≠[]","U≠[]","T≠[]",
  "exitCarry S.reverse 1=0","exitCarry L.reverse 1=0","exitCarry U.reverse 0=1","exitCarry S 1=1","exitCarry L 0=1","exitCarry T 1=0",
  "B=aligned S 1 1","U=aligned L 0 1","M=9::3::A44",
  "sevenFollowingResidual M 1=(5::13::S)++[16]","thirteenPhase44Tail A44=S++[16]","L=sixPhase46Tail B",
  "8::L=elevenPhase46Tail (6::B)","11::8::L=sevenPhase46Residual (11::6::B) 1 0",
  "eightElevenPhase48Tail 17 U=(t::T)++[4]","sevenPhase48Residual (3::17::U) 14=(8::11::t::T)++[4]",
  "U.length=(t::T).length","MiddleThirteenFollowingRows t (S.headD 0) (exitCarry S.tail.reverse 1)\n      (B.headD 0) (L.headD 0) (exitCarry L.tail.reverse 1) (U.headD 0)"
 ];
 for(let i=0;i<fields.length;i++)eq("new_trace_field."+(i+1),trace.fields[i],fields[i]);
 eq("author_record_layout",J("actual_word_layouts.json").fields.map(x=>x.type),fields);
 eq("exact_two_rows",P.rhs(P.decl(source,"MiddleThirteenFollowingRows")),"(t=14 ∧ s=4 ∧ p=1 ∧ b=10 ∧ l=7 ∧ q=1 ∧ u=15) ∨\n  (t=15 ∧ s=5 ∧ p=0 ∧ b=11 ∧ l=8 ∧ q=0 ∧ u=16)");
 eq("actual_coordinate_order",P.rhs(P.decl(source,"MiddleThirteenActualFollowingRows")),"MiddleThirteenFollowingRows ((Q 49).tail.tail.tail.headD 0)\n    ((Q 45).tail.tail.tail.tail.headD 0)\n    (exitCarry (Q 45).tail.tail.tail.tail.tail.reverse 1)\n    ((Q 46).tail.tail.tail.headD 0) ((Q 47).tail.tail.tail.headD 0)\n    (exitCarry (Q 47).tail.tail.tail.tail.reverse 1)\n    ((Q 48).tail.tail.tail.headD 0)");
 const raw=P.decl(source,"eleven_one_middle_thirteen_following_sources");
 eq("raw_parent_one",P.project(P.result(raw),[1,1]),"ElevenOneMiddleRemainingTrace Q");
 eq("raw_parent_two",P.project(P.result(raw),[1,2]),"SevenSevenEarlierTrace Q");
 const parentText=bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleRemaining"].text;
 const parents=J("physical_parent_preservation.json");eq("physical_parent_count",parents.length,2);
 for(const r of parents){
  const d=P.decl(source,r.new_name),old=P.decl(parentText,r.old_name);
  eq("physical."+r.new_name+".all_binders",P.parameters(d),P.parameters(old));
  eq("physical."+r.new_name+".old_header",old.header,r.complete_old_header);
  eq("physical."+r.new_name+".new_header",d.header,r.complete_new_header);
  eq("physical."+r.new_name+".old_return",P.result(old),r.complete_old_return);
  eq("physical."+r.new_name+".new_return",P.result(d),r.complete_new_return);
  eq("physical."+r.new_name+".whole_first_conjunct",P.strip(P.split(P.result(d),"∧")[0]),P.strip(P.result(old)));
  check("physical."+r.new_name+".whole_parent_constructor",d.full.includes("refine ⟨hKeep,?_⟩"));
  check("physical."+r.new_name+".same_existing_parent_call",d.full.includes(r.actual_parent_call));
  check("physical."+r.new_name+".same_existing_earlier_call",d.full.includes(r.actual_earlier_call));
  const callName=r.actual_earlier_call.split(" ")[0];
  eq("physical."+r.new_name+".earlier_projection",P.project(P.result(get(callName)),[1,1,1,1,2]),"SevenSevenEarlierTrace Q");
 }
 for(const [name,map,bpath,reportPath,bindingPath]of [
  ["Root200",provided.root200,"BYTE_BINDING.json","adopted_peers/Root200_review.json","adopted_peers/Root200_BYTE_BINDING.json"],
  ["Cap807",provided.cap807,"LOCAL_BINDING.json","adopted_peers/Cap807_review.json","adopted_peers/Cap807_LOCAL_BINDING.json"]
 ]){
  const b=JSON.parse(map.files[bpath]);
  for(const r of b.files)pin("adopted."+name+"."+r.path,map.files[r.path],r);
  eq("adopted."+name+".full_report",map.files["review.json"],F[reportPath]);
  eq("adopted."+name+".full_binding",map.files[bpath],F[bindingPath]);
 }
 const prior29683=provided.cap807.files["RootEightPhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour.lean"];
 eq("adopted.Cap807.exact_supplier",prior29683,bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour"].text);
 eq("adopted.Root200.exact_supplier",JSON.parse(F["adopted_peers/Root200_review.json"]).source.sha256,H.sha256(parentText));
 eq("author_history_source_revisions",J("history/author_adapter_history.json").source_revisions,0);
 eq("author_history_native_failures",J("history/author_adapter_history.json").source_native_failures,0);
 return {schema:"p196-middle-thirteen-following-cap-independent-validation/v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,source_execution:0,author_validator_execution:0,prior_proof_replay:0,finite_enumeration:0};
}
