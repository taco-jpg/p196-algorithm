(function(H,x,extract){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),F=x.author.files,report=x.report;
 C("complete actual author map identity",H.id(x.authorText).sha256===x.index.whole.sha256&&Object.keys(F).length===26);
 for(const p of x.binding.files){const s=F[p.path],id=H.id(s);C("complete payload "+p.path,id.bytes===p.bytes&&id.sha256===p.sha256&&id.git_blob===p.git_blob);}
 C("current subject exact",F["current/RootEightPhaseFortyThreeSevenEightSixteenEarlierPreimages.lean"]===x.source&&H.id(x.source).git_blob==="05edf32c3288f7c1806c2c27ee17d2398abc2fce");
 C("failed subject exact",F["history/failed_1d5d_EarlierPreimages.lean"]===x.old&&H.id(x.old).git_blob==="8ff7d512040202ff9061a3102cf64047b7571373");
 C("saved original655 complete log exact",F["history/saved_original655_log.txt"]===x.log&&H.id(x.log).git_blob==="7f30dcb7a5384d7fe452303cd94932ad3ee32f52");
 let forward=x.old;for(const e of report.exact_changes){C("one exact old edit "+e.label,forward.split(e.before).length===2);forward=forward.replace(e.before,e.after);}C("two edits exhaust source delta",forward===x.source);
 let inverse=x.source;for(const e of [...report.exact_changes].reverse())inverse=inverse.replace(e.after,e.before);C("exact inverse",inverse===x.old);
 const oldD=extract(x.old),newD=extract(x.source),oldT=oldD.filter(d=>d.kind==="theorem"),newT=newD.filter(d=>d.kind==="theorem");
 C("thirteen theorem bodies",newT.length===13&&oldT.length===13);
 for(let i=0;i<newT.length;i++){C("literal header "+newT[i].name,newT[i].complete_header===oldT[i].complete_header);if(newT[i].name!=="phase40_six_eight_complete_sources")C("literal unchanged body "+newT[i].name,newT[i].complete_body===oldT[i].complete_body);}
 C("exactly one body changed",newT.filter((d,i)=>d.complete_body!==oldT[i].complete_body).length===1);
 const defs=newD.filter(d=>d.kind!=="theorem");C("five definitions literal",defs.length===5&&eq(defs.map(d=>d.complete_declaration),oldD.filter(d=>d.kind!=="theorem").map(d=>d.complete_declaration)));
 C("seven audit lines literal",eq(x.source.match(/^#print axioms .*$/gm),x.old.match(/^#print axioms .*$/gm))&&(x.source.match(/^#print axioms /gm)||[]).length===7);
 C("imports and guards literal",eq(x.source.match(/^import .*$/gm),x.old.match(/^import .*$/gm))&&eq(x.source.match(/^set_option .*$/gm),x.old.match(/^set_option .*$/gm)));
 C("no sorry admit new axiom",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(x.source));
 const body=newT.find(d=>d.name==="phase40_six_eight_complete_sources").complete_body;
 C("actual local inlet and alias retained",body.includes("let D := aligned P (a/10) 1")&&body.includes("have hi : a/10=1 := phase40_six_eight_inlet a b c hrows.2"));
 C("exact congruence transport",body.includes("exact congrArg (fun i : Nat => N152CarrySeparation.NeutralRunInverse.aligned P i 1) hi"));
 C("both complete terminal10 equations retained",body.includes("refine ⟨hmap,?_⟩")&&body.includes("have htail : phase40FourteenTail b D=R++[10]")&&body.includes("hDword,hrows.1,hmap,htail,hrows.2"));
 const S=JSON.parse(F["api/full_current_project_sources.json"]),contracts=JSON.parse(F["api/complete_current_project_contracts.json"]),core=JSON.parse(F["authority/core705.json"]);
 C("current705 exact Root authority",F["authority/core705.json"]===x.coreText&&F["authority/strict_original655_intake147.json"]===x.intakeText);
 for(const [m,s]of Object.entries(S)){const id=H.id(s.text),pair=core.pairs.find(p=>p.module===m);C("accepted supplier "+m,pair?.source_sha256===id.sha256&&s.text.length>0);}
 C("seventeen full current suppliers",Object.keys(S).length===17);
 for(const c of contracts){const s=S[c.module],id=H.id(c.complete_declaration),pair=core.pairs[c.authority.ordinal-1];C("complete current contract "+c.name,s?.text.includes(c.complete_declaration)&&id.sha256===c.declaration_identity.sha256&&pair.module===c.module&&pair.source_sha256===c.source_identity.sha256&&pair.object_sha256===c.authority.tuple.object_sha256);}
 C("thirty-three current contracts",contracts.length===33);
 const std=JSON.parse(F["api/full_standard_sources.json"]),sc=JSON.parse(F["api/complete_standard_contracts.json"]),stdBySha=new Map(Object.values(std).map(s=>[H.id(s.text).sha256,s.text]));
 C("nine full Standard defining texts",Object.keys(std).length===9);
 for(const c of sc){const source=stdBySha.get(c.full_source_pin.sha256);C("complete Standard interface "+c.name,typeof source==="string"&&source.includes(c.complete_segment)&&H.id(c.complete_segment).sha256===c.segment_pin.sha256);}
 const cg=report.complete_argument.complete_congrArg,al=report.complete_argument.complete_aligned;
 C("exact complete congrArg basis",stdBySha.get(cg.full_source_identity.sha256)?.includes(cg.complete_declaration)&&H.id(cg.complete_declaration).sha256===cg.declaration_identity.sha256);
 C("exact alignment function basis",S[al.module].text.includes(al.complete_declaration)&&H.id(al.complete_declaration).sha256===al.declaration_identity.sha256);
 const chain=report.complete_argument.namespace_resolution.complete_existing_import_chain;
 for(let i=0;i<chain.length;i++){const c=chain[i],s=i===0?x.source:S[c.module]?.text;C("full existing import route "+i,typeof s==="string"&&H.id(s).sha256===c.source_identity.sha256&&(!c.next||s.split("\n").includes("import "+c.next)));}
 const name=report.complete_argument.namespace_resolution.constant;
 C("existing complete trace exposed",x.source.includes("open PhaseFortyThreeSevenEightElevenOneSixteen\n")&&S[name.module].text.includes("namespace PhaseFortyThreeSevenEightElevenOneSixteen")&&S[name.module].text.includes(name.complete_declaration));
 const aliases=JSON.parse(F["api/current_private_aliases.json"]);C("four pure aliases",aliases.length===4);
 for(const a of aliases){const s=S[a.target_module],p=core.pairs[a.current_accepted_tuple.ordinal-1];C("exact current alias "+a.name,x.source.includes(a.complete_macro)&&s.text.includes(a.target_complete_declaration)&&p.source_sha256===H.id(s.text).sha256&&p.object_sha256===a.current_accepted_tuple.tuple.object_sha256);}
 const parents=JSON.parse(F["api/whole_physical_parent_preservation.json"]);C("two whole physical wrappers",parents.length===2);
 for(const p of parents){const a=newT.find(d=>d.name===p.theorem),o=oldT.find(d=>d.name===p.theorem);C("whole return literal "+p.theorem,a.complete_declaration===o.complete_declaration&&a.complete_header===p.full_current_header&&a.complete_declaration===p.full_current_declaration);}
 C("complete previous author retained",H.id(F["history/complete_original_author_map.json"]).sha256===report.prior_complete_author.sha256);
 C("complete Env518 evidence retained",H.id(F["history/complete_Env518_source_peer.json"]).sha256===report.prior_independent_authority.full_report.sha256);
 C("prior peer failure limitation explicit",report.prior_independent_authority.adoption_scope.includes("did not detect"));
 C("native remains pending",x.index.native_pending===true&&core.pairs.every(p=>p.module!==report.module));
 const failed=checks.filter(c=>!c.pass);return {schema:"p196-root-earlier655-repair-independent-checks/v1",status:failed.length?"FAIL":"PASS_COMPLETE_EXACT_REPAIR_NATIVE_PENDING",checks_count:checks.length,checks,failed,source:H.id(x.source),old_source:H.id(x.old),current_core:H.id(x.coreText),whole_physical_returns:2,changed_body_count:1,unchanged_body_count:12,public_audits:7};
})
