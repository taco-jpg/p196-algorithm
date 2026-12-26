function validateEightLeading(M,bank,H,D,core) {
 const C=[],ck=(id,pass)=>C.push({id,pass:!!pass}),F=M.files,src=F["RootEightPhaseFortyThreeSevenEightLeadingSources.lean"];
 const pin=(s,r)=>typeof s==="string"&&H.utf8(s).length===r.bytes&&H.sha256(s)===r.sha256&&H.gitBlobOfText(s,H.utf8)===(r.git_blob||r.git_blob_computed||r.computed_git||r.git);
 const sid=JSON.parse(F["source_identity.json"]);
 ck("exact subject",pin(src,sid));ck("29 complete packet files",Object.keys(F).length===29);
 for(const r of JSON.parse(F["MANIFEST.json"]).files)ck("packet:"+r.path,pin(F[r.path],r));
 for(const r of JSON.parse(F["supplier_bindings.json"])){const b=bank[r.sha256];ck("full supplier:"+r.module,!!b&&pin(b.content,r)&&JSON.stringify(H.inspectLeanSource(b.content).imports)===JSON.stringify(r.imports));if(r.accepted_ordinal)ck("accepted original supplier:"+r.module,JSON.stringify(core.pairs[r.accepted_ordinal-1])===JSON.stringify(r.accepted_tuple));}
 for(const r of JSON.parse(F["standard_source_bindings.json"]))ck("full retained standard:"+r.path,!!bank[r.sha256]&&pin(bank[r.sha256].content,r));
 for(const r of JSON.parse(F["project_contracts.json"])){let q=D(bank[r.source_sha256].content,r.name,r.kind==="theorem"?"header":"full");if(r.kind==="theorem")q=q.replace(/\s*:=\s*$/,"");ck("complete project API:"+r.name,H.sha256(r.contract)===r.contract_sha256&&q.trimEnd()===r.contract.trimEnd());}
 for(const r of JSON.parse(F["standard_contracts.json"]))ck("complete standard API:"+r.qualified_name,pin(r.text,r)&&bank[r.full_source_sha256].content.includes(r.text));
 const scan=H.inspectLeanSource(src);ck("13 bodies six audits",Object.keys(scan.declarations).length===13&&scan.audits.length===6);
 ck("exact imports",JSON.stringify(scan.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightFollowingSources","Lean.PrivateName"]));
 ck("no proof escape",!/(^|[^A-Za-z0-9_])(sorry|admit|axiom|unsafe|native_decide|run_tac|elab_rules)(?=$|[^A-Za-z0-9_])/m.test(H.stripLeanCommentsAndStrings(src)));
 ck("fixed options",["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"].every(s=>src.includes("set_option "+s)));
 for(const r of JSON.parse(F["new_declarations.json"]))ck("complete declaration:"+r.name,pin(r.text,r)&&D(src,r.name,"full").trimEnd()===r.text.trimEnd());
 for(const r of JSON.parse(F["macro_contracts.json"])){const owner=bank[r.declaring_source_sha256].content,target=bank[r.target_source_sha256].content;ck("pure alias:"+r.name,pin(r.macro,r)&&owner.includes(r.macro)&&r.macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore")&&r.macro.includes("\x60"+r.target_module)&&r.macro.includes("\x60"+r.target_qualified_name)&&target.includes(r.target_contract));}
 const norm=s=>s.replace(/\s+/g,""),parentSource=F["support/RootEightPhaseFortyThreeSevenEightFollowingSources.lean"];
 for(const r of JSON.parse(F["parent_retention.json"])){const p=D(parentSource,r.parent,"header").replace(/\s*:=\s*$/,""),q=D(src,r.subject,"header").replace(/\s*:=\s*$/,"");const i=p.lastIndexOf(" :\n"),j=q.lastIndexOf(" :\n");let args=p.slice(0,i).replace(r.parent,r.subject);if(r.subject==="seven_eight_leading_sources")args=args.replace("(hSame : SevenSevenSameJTrace Q)","(hSame : SevenSevenSameJTrace Q) (hSixty : ThreeSixtySourceTrace Q)");const tail=r.subject==="seven_eight_leading_sources"?"ThreeSixtySourceTraceQ∧SevenEightLeadingTraceQ∧SevenEightFollowingPortFactsQ":"SevenEightLeadingTraceQ∧SevenEightFollowingPortFactsQ";ck("whole parent:"+r.subject,norm(p)===norm(r.complete_parent_header)&&norm(q)===norm(r.complete_subject_header)&&norm(args)===norm(q.slice(0,j))&&norm(q.slice(j+3))==="("+norm(p.slice(i+3))+")∧"+tail);}
 ck("complete original242c Root320 peer",H.sha256(F["adopted_peers/parent242c_root_review.json"])==="f68734c2ff84772539e2897cfdd387c12b68ac5eb55462b6bc0c7ce8fff7f2e1");
 const p50=D(src,"phase50_eight_leading_complete","full"),p52=D(src,"phase52_eight_following_cut","full"),join=D(src,"seven_eight_leading_sources","full");
 ck("true source low1 alignment",p50.includes("B=aligned T 1 0")&&p50.includes("exitCarry T 1=0")&&p50.includes("X=17::x::B"));
 ck("whole terminal16 cut",p50.includes("phase50SevenResidual X 15=J++[16]")&&p50.includes("eightPhase50Inner (x::B)=U++[16]"));
 ck("length-based U nonemptiness",p50.includes("have hEU : (x::B).length=U.length")&&p50.includes("have hUne : U≠[]"));
 ck("true following low1 high1 alignment",p52.includes("F=aligned U 1 1")&&p52.includes("(digits F 1++[4+exitCarry F 1])")&&p52.includes("(9::(digits F.reverse 1).reverse)=V++[10]"));
 ck("same sixty words identified",["h51c.symm.trans h51s","h52c.symm.trans h52s","h53c.symm.trans h53s","have hT60 : T60=V"].every(s=>join.includes(s)));
 ck("generic whole parents retained",join.includes("refine ⟨hKeep,hSixtyKeep,hNew,?_⟩"));
 ck("actual named quotient equations",join.includes("(U.headD 0+exitCarry U.tail.reverse 1)/10=1")&&join.includes("(F.headD 0+exitCarry F.tail.reverse 1)/10=0"));
 return {schema:"p196-eight-leading-root-independent-checks/v1",checks:C,check_count:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),native_executions:0,accepted_replays:0};
}
