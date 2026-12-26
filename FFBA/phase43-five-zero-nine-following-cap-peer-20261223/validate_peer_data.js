function validateK5Nine(files, authorBinding, commit, H) {
  const checks=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const json=p=>JSON.parse(files[p]);
  const source=files["RootEightPhaseFortyThreeFiveZeroNineFollowing.lean"];
  const parsed=H.inspectLeanSource(source);
  const deps=json("dependency_bindings.json"), core=json("authority/core605.json");
  const modules=new Map(deps.sources.map(s=>[s.module,s]));
  check("fixed source SHA",H.sha256(source)==="aa8911c14200183c868d340854e4b9f998f439adb250bd85fea2aad61420b7d9");
  check("fixed source bytes",H.utf8(source).length===17703);
  check("fixed author commit",commit.sha==="320716eca9ef8df8cb6a4e6619ef750684af789c");
  check("actual author tree",commit.commit.tree.sha===authorBinding.tree);
  check("sole parent",commit.parents.length===1&&commit.parents[0].sha===authorBinding.parent);
  check("exact author file inventory",Object.keys(files).length===43&&authorBinding.files.length===43&&commit.files.length===43);
  const actual=new Map(commit.files.map(r=>[r.filename,r]));
  for(const row of authorBinding.files) {
    const t=files[row.path], entry=actual.get(authorBinding.prefix+"/"+row.path);
    check("author content "+row.path,typeof t==="string"&&H.sha256(t)===row.sha256&&H.utf8(t).length===row.bytes);
    check("actual author path "+row.path,entry&&entry.status==="added"&&entry.sha===row.git_blob);
  }
  check("total author bytes",Object.values(files).reduce((a,t)=>a+H.utf8(t).length,0)===611934);
  const man=json("manifest.json");
  check("manifest exact inventory",man.files.length===42&&man.files.every(r=>H.sha256(files[r.path])===r.sha256&&H.utf8(files[r.path]).length===r.bytes));
  check("accepted605 core binding",H.sha256(files["authority/core605.json"])===deps.core_sha256&&core.accepted_count===605&&core.pairs.length===605);
  check("accepted supplier inventory",deps.sources.length===17);
  for(const s of deps.sources) {
    const p=core.pairs.find(r=>r.module===s.module), text=files[s.path];
    check("accepted source "+s.module,H.sha256(text)===s.sha256&&H.utf8(text).length===s.bytes);
    check("accepted tuple "+s.module,!!p&&p.source_sha256===s.sha256&&p.object_sha256===s.accepted605_tuple.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(s.accepted605_tuple.imports));
    check("actual import list "+s.module,!!p&&JSON.stringify(H.inspectLeanSource(text).imports)===JSON.stringify(p.imports));
  }
  const contracts=json("api_contracts.json");
  check("27 complete API contracts",contracts.length===27);
  for(const a of contracts){
    const s=modules.get(a.module), t=s&&files[s.path];
    check("exact API "+a.module+"."+a.name,!!t&&a.source_sha256===H.sha256(t)&&t.includes(a.text));
  }
  const aliases=json("complete_macros.json");
  for(const a of aliases){
    const t=files[modules.get(a.module).path];
    check("inherited macro "+a.name,t.includes(a.text)&&H.sha256(t)===a.source_sha256);
    const targets=a.text.split(String.fromCharCode(96)).slice(1).map(p=>p.match(/^[A-Za-z0-9_.]+/)?.[0]).filter(Boolean);
    const defsource=modules.get(targets[0]);
    const short=targets[1]?.split(".").at(-1);
    check("private macro target "+a.name,!!defsource&&Object.keys(H.inspectLeanSource(files[defsource.path]).declarations).some(n=>n.endsWith("."+short)));
  }
  check("new private factor alias",source.includes("macro \"ffba_k5_nine_phase46_eight_factor\"")&&source.includes("UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroHeadFour.phase46_eight_factor"));
  const headers=json("complete_headers.json");
  check("seven new proof bodies",headers.length===7&&Object.keys(parsed.declarations).length===7);
  for(const h of headers){
    const n=Object.keys(parsed.declarations).find(n=>n.endsWith("."+h.name));
    check("exact own header "+h.name,!!n&&parsed.declarations[n].header===h.header);
  }
  const defs=json("complete_definitions.json");
  check("three complete definitions",defs.length===3);
  for(const d of defs)check("exact own definition "+d.name,source.includes(d.text));
  const reg=json("registry.json");
  check("five exact endpoint audits",reg.endpoints.length===5&&parsed.audits.length===5&&JSON.stringify(parsed.audits)===JSON.stringify(reg.endpoints.map(e=>e.name)));
  check("own direct imports",JSON.stringify(parsed.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour","Lean.PrivateName"]));
  check("no pending HeadFive dependency",!source.includes("RootEightPhaseFortyThreeFiveZeroHeadFive")&&!parsed.imports.some(m=>m.endsWith("FiveZeroHeadFive")));
  check("no proof bypass or evaluation",!/\b(sorry|admit|axiom|native_decide|unsafe)\b|#eval/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])check("fixed option "+option,source.includes("set_option "+option));
  const parent=files[modules.get("P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour").path];
  check("complete old predicate first",defs.find(d=>d.name==="FiveZeroNineFollowingTrace").text.includes("FiveZeroHeadFourTrace Q ∧"));
  check("original phase12 cut retained",source.includes("(hrow12 : Q 12=P++[2])")&&source.includes("SecondNineContinuationTrace Q ∧ FiveZeroNineFollowingTrace Q"));
  check("accepted selector unchanged",source.includes("ht.1.2.1.2.2.1 ht.2.2.2.2.1")&&parent.includes("ht.1.2.1.2.2.1 ht.2.2.2.2.1"));
  check("same producer fields",source.includes("hprior.1.2.2.2.2.2.2 hk5 hnext0")&&source.includes("hwordsSaved"));
  check("same complete phase46 trace",source.includes("hprior.1.1.2.2.2.2.2.1")&&parent.includes("hprior.1.2.2.2.2.2.1"));
  check("same literal W identity",source.includes("have hWactual : (Q 45).tail.tail=W :="));
  check("true source inlet1",source.includes("exitCarry T 1=1")&&source.includes("aligned T 1 1"));
  check("true target inlet0",source.includes("exitCarry R 0=0"));
  check("full terminal4",source.includes("phase48TwelveZeroResidual Y=R++[4]"));
  check("named cons projections",source.includes("have hfirst := List.cons.inj hcat")&&source.includes("have hsecond := List.cons.inj hfirst.2"));
  check("dependent cons witnesses reflexive",source.includes("exact ⟨T,Y,R,rfl,hT,hTf,hTr,rfl,hY,hDshape,rfl,hR,hRf,hsecond.2⟩"));
  check("symbolic zero addition normalized",source.includes("Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]"));
  check("actual quotient bounds",source.includes("nine_source_scalar w t g (exitCarry G.reverse 1)")&&source.includes("(exitCarry H.reverse 1) ht hv rfl hg18 hGrword he9"));
  const corr=json("history/author_transport_correction.json"), old=files["history/first_unexecuted_source.lean.txt"];
  let restored=source;
  for(const c of corr.changes){
    check("unique preflight delta "+c.old_text.slice(0,40),restored.split(c.new_text).length===2);
    restored=restored.replace(c.new_text,c.old_text);
  }
  check("exact unexecuted history inverse",restored===old&&H.sha256(old)===corr.original_sha256&&H.sha256(source)===corr.current_sha256);
  check("preflight history no invented failure",corr.original_compiler_failure_claimed===false&&corr.status==="UNEXECUTED_AUTHOR_PREFLIGHT_ONLY");
  check("preflight headers identical",JSON.stringify(Object.values(H.inspectLeanSource(old).declarations).map(x=>x.header))===JSON.stringify(Object.values(parsed.declarations).map(x=>x.header)));
  const receipt=json("authority/original605_receipt.json"), pass=json("authority/original605_pass.json"), review=json("authority/review605.json"), peer=json("adopted_reviews/head_four_root_peer.json");
  const tuple=core.pairs.find(r=>r.module.endsWith(".RootEightPhaseFortyThreeFiveZeroHeadFour"));
  check("parent source original receipt",receipt.source_sha256===tuple.source_sha256&&receipt.olean_sha256===tuple.object_sha256&&receipt.passed===true&&receipt.axiom_audit_passed===true);
  check("parent original compile and replay",receipt.steps.length===2&&receipt.steps.every(s=>s.exit_code===0)&&Object.keys(receipt.axioms).length===4);
  check("parent accepted report",review.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&review.accepted_count===605&&review.actual_execution_accepted_count===604&&review.outputs["core605.json"].sha256===H.sha256(files["authority/core605.json"]));
  check("parent original pass",pass.source_sha256===tuple.source_sha256&&pass.object_sha256===tuple.object_sha256&&pass.receipt_sha256===H.sha256(files["authority/original605_receipt.json"]));
  check("full Root parent peer adopted",peer.subject.sha256===tuple.source_sha256&&peer.status==="PASS_COMPLETE_NEW_PROOFS_AND_SAME_WORD_SPECIFICATION"&&H.sha256(files["adopted_reviews/head_four_root_peer.json"])==="288074c1ff2c69ca098cf5e01062182f7e51d8cc98696788cb895cb1c3199ba6");
  return {schema:"p196-cap-independent-text-api-validation/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_total:checks.length,checks,execution:{compiler_calls:0,checker_calls:0,object_reads:0,accepted_replays:0,scalar_enumeration_calls:0}};
}
