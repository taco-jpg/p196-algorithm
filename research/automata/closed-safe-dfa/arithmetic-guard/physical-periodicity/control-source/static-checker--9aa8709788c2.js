function checkPhysicalPeriodicity(a,H) {
  const checks=[]; const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(x,y)=>x&&y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
  const norm=s=>s.replace(/P196\.OriginalArithmeticGuard\.FinitePredecessorCoverage\.iterate/g,"iterate").replace(/\s+/g,"");
  ck("exact new source",eq(H.textPin(a.source_text),a.source));
  ck("exact full-type driver",eq(H.textPin(a.driver_text),a.driver));
  ck("six declarations and complete examples",a.declarations.length===6&&(a.driver_text.match(/^example :/gm)||[]).length===6);
  ck("exact two imports",JSON.stringify([...a.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.CarrySwitchOriginalCommonWindow","P196.CarrySwitchOriginalProfileSuccessor"]));
  ck("no evaluation or proof escape",!/(^\s*(?:axiom|constant|unsafe|partial)\b|\b(?:sorry|admit|native_decide)\b|^\s*#eval\b)/m.test(a.source_text+"\n"+a.driver_text));
  ck("noncomputable imported definition scope",a.driver_text.includes("noncomputable section"));
  ck("five source audit labels",JSON.stringify([...a.source_text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(a.audit_labels));
  ck("five imported full audit names",JSON.stringify([...a.driver_text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(a.audit_labels.map(x=>a.namespace+"."+x)));
  for(const d of a.declarations) {
    ck(d.name+" full declaration span",a.source_text.slice(d.start_utf16,d.end_utf16)===d.full_declaration);
    ck(d.name+" complete header/body",d.full_declaration===d.header+" := "+d.body);
    ck(d.name+" full dependent type",d.full_type==="∀ "+d.binders+",\n    "+d.return_type);
    const ex="example : "+d.full_type+" :=\n  "+a.namespace+"."+d.name;
    ck(d.name+" exact imported example",a.driver_text.includes(ex)&&a.driver_text.indexOf(ex)===a.driver_text.lastIndexOf(ex));
  }
  for(const [name,parent] of a.wrappers) {
    const d=a.declarations.find(x=>x.name===name);
    ck(name+" literal specialized conclusion",norm(d.return_type)===norm(parent.return_type.replace(/\bF\b/g,"profileSuccessor")));
    ck(name+" exact admissibility and low-switch premises",d.binders.includes("(ha : FoldedDecimal.Admissible L q)")&&d.binders.includes("(hLow : ∀ t, threshold ≤ t →\n      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)"));
    ck(name+" consumes both supplied proofs",d.body.includes("(actual_edge_successor q L threshold ha)")&&d.body.includes("(actual_edge_rank_nonincrease q L threshold ha)"));
    ck(name+" no physical/rank caller premise",!d.binders.includes("hPhysical")&&!d.binders.includes("hRank"));
  }
  const cast=a.declarations.find(x=>x.name==="actual_edge_successor").body;
  ck("same q/L/threshold joint target",cast.includes("joint_actual_target_is_successor q L threshold ha sp sc tp tc p r hEdge"));
  ck("explicit dependent control transport",cast.includes("subst tp\n  subst tc"));
  ck("all finite and infinite coordinates recovered",cast.includes("funext i")&&cast.includes("targetProfile sp sc p = r")&&cast.includes("List.getElem_ofFn"));
  ck("existing public getD theorem",cast.includes("N152CarrySeparation.CarrySwitchProfileFragments.getD_at"));
  ck("fixed full Sigma constructor",cast.includes("(fun profile : Fin (targetPattern sp sc p).length → Option Nat =>"));
  ck("rank endpoint exact",a.declarations.find(x=>x.name==="actual_edge_rank_nonincrease").body.includes("joint_actual_profiles_rank_nonincrease q L threshold ha\n    a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2 hEdge"));
  for(const c of a.contracts.project_contracts) {
    ck(c.qualified_name+" header identity",eq(H.textPin(c.full_header),c.header_identity));
    ck(c.qualified_name+" whole declaration",eq(H.textPin(c.full_declaration),c.declaration_identity));
    const t=a.owner_texts[c.source.git_blob];
    ck(c.qualified_name+" exact source extent or immutable inherited locator",t!==undefined?t.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration:!!c.inherited_reference?.document?.git_blob);
    ck(c.qualified_name+" current owner",a.closure.modules.some(r=>r.module===c.module&&eq(r.source,c.source)));
  }
  for(const c of a.contracts.standard_contracts) {
    const t=a.standard_texts[c.owner_identity.git_blob];
    ck(c.name+" exact Lean standard owner",t!==undefined&&eq(H.textPin(t),c.owner_identity));
    ck(c.name+" complete captured contract",t!==undefined&&t.includes(c.exact_text));
  }
  const rows=a.closure.modules,order=a.closure.topological_order;
  ck("unique complete 44-module closure",rows.length===44&&new Set(rows.map(r=>r.module)).size===44&&order.length===44);
  for(const r of rows) {
    ck(r.module+" source identity complete",!!r.source.git_blob&&r.source.bytes>=0&&!!r.source.sha256);
    ck(r.module+" imports closed in topological order",r.imports.filter(x=>x.startsWith("P196.")).every(d=>order.includes(d)&&order.indexOf(d)<order.indexOf(r.module)));
  }
  ck("33 original qualified object rows",rows.filter(r=>r.object).length===33);
  ck("nine pending suppliers remain pending",a.closure.pending_prerequisites.length===9&&a.closure.pending_prerequisites.every(r=>rows.some(s=>s.module===r.module&&!s.object)));
  ck("RunNormalize report not promoted to object custody",rows.find(r=>r.module==="P196.CarrySwitchRunNormalize").object===null&&a.closure.owner_reported_original_pass.status.includes("PARENT_REPORTED"));
  ck("27 parent source/import overlaps",a.closure.overlap_checks.length===27&&a.closure.overlap_checks.every(r=>r.source_equal&&r.project_imports_equal));
  ck("exact source-only physical peer",a.physical_peer.status==="CLOSED_UNCHANGED_SOURCE_API_ONLY_NOT_COMPILED"&&a.physical_peer.unresolved_findings.length===0&&JSON.stringify(a.physical_peer.selected_author_API).includes(a.physical_api.git_blob));
  ck("two whole-file additions invert",a.addition.operations.length===2&&a.addition.operations.every(r=>r.before===null&&r.before_text===null&&eq(H.textPin(r.after_text),r.after)));
  ck("research paths only",a.addition.operations.every(r=>r.path.startsWith("research/checkpoints/494839-original-physical-periodicity/")&&r.path.endsWith(".txt")));
  const failures=checks.filter(c=>!c.pass);
  return {schema:"P196_ORIGINAL_PHYSICAL_PERIODICITY_AUTHOR_CHECKS_V1",status:failures.length?"FINDINGS":"STATIC_SOURCE_DRIVER_CONTRACT_AND_READINESS_JOINS_PASS",source:a.source,driver:a.driver,counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length},checks,failures,execution:{native_source:0,imported_driver:0,provider_replay:0,endpoint_requests:0}};
}