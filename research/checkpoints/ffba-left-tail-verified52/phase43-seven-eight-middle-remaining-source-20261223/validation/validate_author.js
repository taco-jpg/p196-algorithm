function validateMiddleRemaining(files,H,D){
 const checks=[];
 const check=(name,pass)=>{checks.push({name,pass:!!pass});};
 const samePin=(s,p)=>{const z=H.pin(s);return z.bytes===p.bytes&&z.sha256===p.sha256&&z.git_blob_computed===(p.git_blob_computed||p.git_blob||p.actual_git);};
 const fileName="RootEightPhaseFortyThreeSevenEightElevenOneMiddleRemaining.lean";
 const source=files[fileName],id=JSON.parse(files["source_identity.json"]);
 check("current source full identity",samePin(source,id));
 check("fixed source808bee identity",id.sha256==="808bee9d792d79be3d27cc80c7dfde3e48f87df67753be00cb54106b2295bd10");
 check("13 full proof bodies",(source.match(/^(?:private )?theorem /gm)||[]).length===13);
 check("four full definitions",(source.match(/^(?:def|abbrev) /gm)||[]).length===4);
 check("eight audits",(source.match(/^#print axioms /gm)||[]).length===8);
 check("no proof holes or added axioms",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom )/m.test(source));
 check("single explicit parent import",source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenExclusion");
 check("resource guard unchanged",source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 10000")&&source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 const news=JSON.parse(files["complete_new_declarations.json"]);
 check("17 complete declarations bound",news.length===17);
 const bodyNames=[];
 for(const row of news){
  check("new declaration exact "+row.name,D.decl(source,row.name)===row.complete_text);
  check("new declaration identity "+row.name,samePin(row.complete_text,row));
  check("new declaration header "+row.name,row.complete_text.startsWith(row.header));
  if(row.kind==="theorem"){
   bodyNames.push(row.name);
   if(row.complete_text.includes("omega"))check("omega only Nat helpers "+row.name,row.private&&!/List Nat|Nat → List/.test(row.header));
  }
 }
 const findings=JSON.parse(files["body_findings.json"]);
 check("all13 body findings",findings.length===13&&bodyNames.every(n=>findings.some(f=>f.name===n)));
 const bank=JSON.parse(files["full_project_sources.json"]),contracts=JSON.parse(files["project_contracts.json"]);
 check("30 complete direct contracts",contracts.length===30);
 check("15 complete direct supplier texts",Object.keys(bank).length===15);
 for(const [module,row]of Object.entries(bank)){
  check("supplier module exact "+module,row.module===module);
  check("supplier full identity "+module,samePin(row.text,row));
 }
 for(const c of contracts){
  const src=bank[c.module]?.text;
  check("contract defining source present "+c.name,typeof src==="string");
  if(typeof src!=="string")continue;
  check("contract exact declared text "+c.name,src.includes(c.complete_contract));
  check("contract exact offset "+c.name,src.slice(c.source_offset,c.source_offset+c.complete_contract.length)===c.complete_contract);
  check("contract full source identity "+c.name,samePin(src,c.full_source_identity));
  check("contract identity "+c.name,samePin(c.complete_contract,c.contract_identity));
  const full=D.decl(src,c.name);
  check("contract matches complete declaration "+c.name,c.kind==="theorem"?full.slice(0,full.indexOf(":=")).trimEnd()===c.complete_contract:full===c.complete_contract);
 }
 const core=JSON.parse(files["authority/core655.json"]),suppliers=JSON.parse(files["supplier_bindings.json"]);
 check("accepted authority655",core.accepted_count===655&&core.pairs.length===655);
 for(const r of suppliers){
  const src=bank[r.module].text;check("supplier binding bytes "+r.module,samePin(src,r.source));
  if(r.accepted_pair){
   check("accepted pair literal "+r.module,JSON.stringify(core.pairs[r.accepted_ordinal-1])===JSON.stringify(r.accepted_pair));
   check("accepted source exact "+r.module,r.source.sha256===r.accepted_pair.source_sha256);
   check("accepted input only "+r.module,r.status==="ACCEPTED_INPUT_ONLY"&&!r.proof_replayed);
  }else check("pending remains pending "+r.module,r.status==="SOURCE_PEER_REUSE_NATIVE_PENDING");
 }
 const aliases=JSON.parse(files["pure_aliases.json"]);
 check("four inherited pure aliases",aliases.length===4);
 for(const r of aliases){
  const def=bank[r.defining_module].text,tgt=bank[r.target_module].text,name=r.target_qualified_name.split(".").at(-1);
  check("macro exact complete definition "+r.name,def.includes(r.complete_macro));
  check("macro exact defining-source pin "+r.name,samePin(def,r.defining_source));
  check("macro no new implementation "+r.name,r.complete_macro.includes("Lean.mkIdent (Lean.mkPrivateNameCore")&&!source.includes("macro \""+r.name+"\""));
  check("macro exact target header "+r.name,D.decl(tgt,name).startsWith(r.complete_target_header));
  check("macro exact current target body "+r.name,D.decl(tgt,name)===r.complete_target_body);
  check("macro exact current source "+r.name,samePin(tgt,r.current_target_source));
  check("macro current accepted655 status "+r.name,r.current_status==="ACCEPTED_655_INPUT_ONLY");
 }
 const stdbank=JSON.parse(files["full_standard_sources.json"]),std=JSON.parse(files["standard_contracts.json"]);
 check("28 full Standard contracts",std.length===28);
 check("seven full Standard texts",Object.keys(stdbank).length===7);
 for(const [path,row]of Object.entries(stdbank))check("full Standard source identity "+path,samePin(row.text,row));
 for(const r of std){
  const s=stdbank[r.full_source_path]?.text;check("Standard source present "+r.qualified_name,typeof s==="string");
  if(typeof s!=="string")continue;
  check("Standard declaration exact "+r.qualified_name,s.includes(r.complete_text));
  check("Standard declaration identity "+r.qualified_name,samePin(r.complete_text,r.identity));
  check("Standard full source bound "+r.qualified_name,samePin(s,r.full_source_identity));
 }
 const constructors=JSON.parse(files["constructor_bindings.json"]);
 check("four full constructors",constructors.length===4);
 for(const c of constructors){
  const full=Object.values(stdbank).find(r=>samePin(r.text,c.source));
  check("constructor full source "+c.name,!!full);
  check("constructor exact text "+c.name,!!full&&full.text.includes(c.text));
  check("constructor text identity "+c.name,samePin(c.text,c.identity));
 }
 const b66=bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenExclusion"].text;
 const pairs=JSON.parse(files["physical_parent_preservation.json"]);
 check("both physical parents bound",pairs.length===2);
 for(const r of pairs){
  const now=D.result(source,r.newName),before=D.result(b66,r.oldName),first=D.topAnd(now)[0];
  check("whole first conjunct literal "+r.newName,first==="(\n"+before+"\n  )");
  check("whole first conjunct exact parsed "+r.newName,D.norm(first)===D.norm(before));
  check("old full return type exact "+r.newName,r.oldResult===before);
  const od=D.decl(b66,r.oldName),nd=D.decl(source,r.newName);
  check("physical binders literal "+r.newName,od.slice(0,od.indexOf(" :\n")+3).replace(r.oldName,r.newName)===nd.slice(0,nd.indexOf(" :\n")+3));
  let proj=before;for(const f of [1,1,2])proj=D.topAnd(proj)[f-1];
  check("exact .1.1.2 conditional projection "+r.newName,D.norm(proj)===D.norm("((Q 49).tail.tail.headD 0=11 → exitCarry (Q 49).tail.tail.tail.reverse 0=1 → MiddleTargets Q → ElevenOneMiddleActualTrace Q)"));
  check("actual wrapper applies exact projection "+r.newName,nd.includes("hKeep.1.1.2 h11 hone hTargets"));
 }
 const row=(n)=>contracts.find(c=>c.name===n).complete_contract;
 check("whole actual middle parent retained",D.decl(source,"ElevenOneMiddleRemainingTrace").includes("(ElevenOneMiddleActualTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠10)"));
 check("exact actual raw parent callback",D.decl(source,"eleven_one_middle_remaining_sources").includes("eleven_one_middle_ten_exclusion Q hMiddle"));
 check("all14/15 targets retained",D.decl(source,"MiddleRemainingSourceRows").includes("((t=14 ∨ t=15) ∧ o=13")&&D.decl(source,"MiddleRemainingSourceRows").includes("((t=11 ∨ t=14 ∨ t=15) ∧ o=17"));
 check("new raw d17 whole terminal4",D.decl(source,"middle_seventeen_complete_source_rows").includes("eightElevenPhase48Tail 17 U=(t::T)++[4]"));
 check("true d17 low1 reflected0",D.decl(source,"middle_seventeen_complete_source_rows").includes("ffba_seven_even_padded_head U (t::T) 1 0"));
 check("actual target nonempty despite T possibly nil",D.decl(source,"middle_seventeen_complete_source_rows").includes("hUne (by intro hn; cases hn) hmap")&&!D.decl(source,"middle_seventeen_complete_source_rows").includes("T≠[]"));
 check("source minimum5 explicit",D.decl(source,"middle_seventeen_complete_source_rows").includes("(hlower : 5≤L.headD 0)"));
 check("real L/U following carries",D.decl(source,"middle_seventeen_complete_source_rows").includes("ffba_seven_even_tail_bound L 1 hL")&&D.decl(source,"middle_seventeen_complete_source_rows").includes("ffba_seven_even_tail_bound U 0 hU"));
 check("nilB gives11",D.decl(source,"six_phase46_head_six_zero").includes("have hL : L=[11]"));
 check("nilS uses empty inlet1",D.decl(source,"aligned_one_one_reverse_zero_head_ne_zero").includes("have hbad : (1:Nat)=0"));
 check("whole lower bound supplier reused",D.decl(source,"phase46_six_phase48_eleven_impossible").includes("six_phase46_tail_head_lower B L h46"));
 check("actual B alignment low1/high1",D.decl(source,"eleven_one_middle_thirteen_eleven_impossible").includes("have hBaligned : B=aligned S 1 1"));
 check("actual L alignment low0/high1",D.decl(source,"eleven_one_middle_thirteen_eleven_impossible").includes("have hUword : U=aligned L 0 1"));
 check("actual phase46 complete eleven factor",D.decl(source,"eleven_one_middle_thirteen_eleven_impossible").includes("h46actual.trans (phase46_eleven_complete_factor A hA)"));
 check("actual phase46 complete six factor",D.decl(source,"eleven_one_middle_thirteen_eleven_impossible").includes("rw [phase46_six_complete_factor B hB] at hh"));
 check("actual full phase48 producer retained",row("SevenEightElevenPhase48Trace").includes("++[4]"));
 const san=JSON.parse(files["validation/scalar_sanity.json"]);
 check("scalar diagnostic no counterexample",san.counterexamples.length===0&&san.status==="PASS");
 check("six actual correlated d17 bit cases",san.d17.length===6);
 const desired=[[11,6,0,12,1],[14,7,1,15,1],[15,8,0,16,1]];
 check("every d17 case keeps exact correlation",san.d17.every(r=>desired.some(x=>JSON.stringify(x)===JSON.stringify(r.row))));
 const ad=JSON.parse(files["adopted_peers/Root172_adoption.json"]),rep=JSON.parse(files["adopted_peers/Root172_review.json"]),bindings=JSON.parse(files["inherited/complete_parent_bindings.json"]);
 check("full Root172 adopted",ad.check_count===ad.checks.length&&ad.checks.every(x=>x.pass)&&ad.checked_files===13&&ad.author_paths===31);
 check("Root172 complete report identity",samePin(files["adopted_peers/Root172_review.json"],bindings.b66.peer_report));
 check("Root172 full source coverage",rep.coverage.complete_theorem_bodies===9&&rep.coverage.public_audits===8&&rep.coverage.independent_source_and_binding_checks===172);
 check("Root172 source unchanged",rep.review_process.source_corrections.length===0&&rep.preservation.source_unchanged);
 check("Root172 native status pending",rep.native.status==="UNCOMPILED");
 check("Root789 full report carried",JSON.parse(files["adopted_peers/Root789_review.json"]).status.includes("PASS"));
 check("current432406 Cap144 full report carried",JSON.parse(files["adopted_peers/Cap144_review.json"]).subject.sha256==="432406ec58ac56cc0234160cbe5d44099ce369e1ec0abf0553ff0abb06ce8cda");
 const status=JSON.parse(files["authority/status.json"]);
 check("subject no peer/native promotion",status.subject==="SOURCE_ONLY_UNCOMPILED_INDEPENDENT_PEER_PENDING");
 check("all prohibited execution actions zero",Object.values(status.actions).every(n=>n===0));
 check("fixed640 untouched",status.fixed_native640==="UNCHANGED_ROOT_OWNED");
 return {schema:"p196-middle-remaining-static-author-checks/v1",status:checks.every(r=>r.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),checks,compiler:0,kernel:0,scope:"Source, complete API, exact custody, same-word projections and bounded scalar diagnostics. This is not Lean verification."};
}
