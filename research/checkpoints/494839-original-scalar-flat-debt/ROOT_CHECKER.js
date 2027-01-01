function rootFlatDebtReview(I,A,author,H){
 const checks=[],findings=[];const ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)findings.push(label);},eq=(l,a,b)=>ck(l,H.equal(a,b));
 eq("Author comparisons612",author.comparisons,612);eq("Author findings empty",author.findings,[]);ck("Every author check passed",author.checks.length===612&&author.checks.every(c=>c.pass));
 eq("API complete source pin",A.subject.source,I.sourcePin);eq("API complete driver pin",A.subject.driver,I.driverPin);eq("API whole source",A.subject.full_source_utf8,I.source);eq("API whole driver",A.subject.full_driver_utf8,I.driver);
 eq("Complete declaration locator",A.complete_declarations,{document:I.pins.declarations,path:["declarations"]});eq("All own declarations literal",A.own_declarations,I.D.declarations);eq("Three complete public types",I.T.types.length,3);eq("All ordered audits",A.ordered_axiom_audits,I.T.ordered_axiom_audits);
 eq("Original complete direct project contracts",A.direct_defining_contracts,I.C.contracts);
 eq("Exactly one direct import",[...H.maskLean(I.source).matchAll(/^import\s+([^\r\n]+)/gm)].map(m=>m[1].trim()),["P196.OriginalMotifScalarGrowthDebt"]);
 eq("Only growth debt is pending",I.L.nodes.filter(n=>n.status==="PEER_CLOSED_SOURCE_ONLY_PARENT").map(n=>n.module),["P196.OriginalMotifScalarGrowthDebt"]);
 eq("Qualified parents16",I.Q.qualified_parent_rows.length,16);eq("Pending parent1",I.Q.pending_parent_rows.length,1);eq("Own graph18",I.L.nodes.length,18);
 for(const n of I.L.nodes.filter(n=>n.status==="PEER_CLOSED_SOURCE_ONLY_PARENT")){eq("Pending source identity",n.source.git_blob,"613616b29c9dc7ad944b621a1d1eb85c39612791");eq("Pending has no object",n.object,null);}
 eq("Complete public names",I.T.types.map(t=>t.name),["scalar_flat_suffix_loss","returned_scalar_flat_loss","returned_scalar_alias_debt"]);
 for(const t of I.T.types){const d=I.D.declarations.find(x=>x.name===t.name),cut=d.full_declaration.indexOf(" := by\n");ck("Header includes every let "+t.name,cut>0&&d.full_header===d.full_declaration.slice(0,cut));eq("Imported complete type "+t.name,t.complete_imported_type,H.typeFromHeader(d.full_header));ck("Complete original edge "+t.name,t.complete_source_type.includes("MotifEdge"));if(t.name.startsWith("returned_"))ck("Literal full Frame return "+t.name,t.complete_source_type.includes("(hreturn : f p = f 0)"));}
 const flat=I.D.declarations.find(d=>d.name==="flat_path_counts").full_declaration,bal=I.D.declarations.find(d=>d.name==="returned_scalar_alias_debt").full_declaration;
 ck("Flat induction keeps both low and high",flat.includes("t.low = q / 10 → t.high = q / 10")&&flat.includes("Nat.strongRecOn"));
 ck("Empty prefix handled explicitly",flat.includes("by_cases hx : xs = []"));
 ck("Original overflow retained",flat.includes("have ho := path_overflow hu"));
 ck("Original transition and literal output retained",flat.includes("congrArg State.low he.2.2.2.2")&&flat.includes("ys.getLastD 0 ="));
 ck("Opposite predecessor low handled",flat.includes("by_cases hulow : u.low = q / 10")&&flat.includes("have hKprev"));
 ck("Exact full scalar phase propagation",bal.includes("have hm : ∀ j, j ≤ p")&&bal.includes("edge_scalar_target"));
 ck("True original overflow retained",bal.includes("(e j hj).start_valid")&&bal.includes("if hj : j < p then (e j hj).overflow else 0"));
 ck("Literal max suffix debt retained",bal.includes("fun x => decide (x % 9 = q j % 9)")&&bal.includes(" - K j"));
 ck("Growth law reused directly",bal.includes("returned_scalar_growth_debt p f e hreturn j hj"));
 ck("Exact natural losses retained",bal.includes("if o j = 0 then K j - K (j+1) else 0"));
 ck("Full return cancels exact stock count",bal.includes("have hKreturn : K p = K 0")&&bal.includes("rw [hKreturn] at hfull"));
 ck("No positive-cycle existence added",!I.T.types[2].complete_source_type.includes("(hp : 0 < p)"));
 ck("No placeholder or custom axiom",!/\bsorry\b|\badmit\b|native_decide|^\s*axiom\s/m.test(H.maskLean(I.source)));
 eq("Literal private adapters11",I.R.records.length,11);
 eq("Project whole suppliers6",I.C.whole_sources.length,6);eq("Project contracts16",I.C.contracts.length,16);eq("SDK whole suppliers8",I.S.whole_sources.length,8);eq("SDK contracts32",I.S.contracts.length,32);
 return{schema:"P196_SCALAR_FLAT_DEBT_ROOT_REVIEW_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",comparisons:checks.length,checks,findings,author_comparisons:612,source_compiler_invocations:0};
}