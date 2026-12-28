"use strict";
function checkFourthFour(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of E.references)C("whole reference "+r.id,eq(H(T[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const src=T.source,audit=T.audit,api=JSON.parse(T.api),union=JSON.parse(T.provider_union),accepted=JSON.parse(T.task42_result);
 C("actual original source core",api.source_origin===E.core.sha&&api.audit_origin===E.core.sha&&api.reviewed_commit===E.core.sha);
 for(const role of ["source","audit"]){const leaf=E.source_leaves.find(x=>x.role===role).leaf;C("actual "+role+" Git leaf",leaf.sha===H(T[role]).git_blob&&leaf.size===H(T[role]).bytes);C(role+" full API identity",api[role].sha256===H(T[role]).sha256&&api[role].git_blob===H(T[role]).git_blob&&api[role].bytes===H(T[role]).bytes);}
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]);C("three exact accepted imports",eq(imports,api.imports)&&imports.length===3&&imports.every(n=>union.providers.some(p=>p.module===n)));
 C("only target audit import",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.module]));
 const supplier=union.providers.find(x=>x.module==="P196.Direct196Nongrowth.TwoTenTwelveIncoming");C("public supplier source accepted identity",supplier.source.sha256===H(T.supplier).sha256&&supplier.source.git_blob===H(T.supplier).git_blob);
 C("public supplier receipt exact",supplier.acceptance.record.git_blob===H(T.supplier_acceptance).git_blob);
 const authority=accepted.accepted_authority[0];C("Task42 helper donor exactly accepted",accepted.accepted_module_count===1&&accepted.accepted_endpoint_count===8&&accepted.full_cohort_native_acceptance===true&&authority.source_origin.sha256===H(T.task42_source).sha256);
 const decls=[...src.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)];
 for(const n of E.literal_helpers){const m=decls.find(x=>x[1]===n),idx=decls.indexOf(m),end=idx+1<decls.length?decls[idx+1].index:src.length;const block=src.slice(m.index,end).trim();C("literal inherited whole helper "+n,T.task42_source.includes(block));}
 C("thirteen inherited helper declarations",E.literal_helpers.length===13);
 const pubs=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:api.module+"."+m[1],raw:src.slice(m.index+m[0].length,src.indexOf(":=",m.index))}));const ex=[...audit.matchAll(/^example\b/gm)].map(m=>audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index)));
 C("exact one complete endpoint",pubs.length===1&&ex.length===1&&eq(pubs.map(x=>x.name),api.endpoints)&&api.explicit_imported_types===1);
 for(let i=0;i<pubs.length;i++){const q=pubs[i];C("whole raw public",q.raw===api.raw_public_types[q.name]);C("whole raw imported",ex[i]===api.raw_expanded_types[q.name]);C("full trimmed public",q.raw.trim()===api.full_public_types[q.name]);C("full trimmed imported",ex[i].trim()===api.full_expanded_types[q.name]);C("whole statement equality",q.raw===ex[i]&&H(q.raw).bytes===947);C("nine explicit caller arguments",eq(api.argument_order[q.name],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&api.explicit_argument_counts[q.name]===9);C("exact literal caller",audit.includes("exact "+q.name+" "+api.argument_order[q.name].join(" ")));C("source axiom print",src.split("#print axioms "+q.name).length===2);C("audit axiom print",audit.split("#print axioms "+q.name).length===2);}
 C("accepted generic cover called once",src.split("two_ten_twelve_incoming_cover p L ha").length===2);
 C("late-clock theorem never invoked",!src.includes("two_ten_twelve_late")&&!src.includes("100 ≤"));
 C("both generic growing arms retained",src.includes("rcases hsecond with ⟨hp1,hl2,hh1,_h10⟩ | ⟨hp1,hl2,hh1,_h10⟩"));
 C("growing fourth contradiction uses same carry",src.includes("let b := carry p (L-2)")&&src.includes("let c := carry p (L-3)")&&src.includes("have hreflect : 6 ≤ (7+9*b+c)%10"));
 C("nongrowing fourth uses correlated cell",src.includes("(ng_cell p L 3 0 1 4 ha (by omega) hng hl3 hh3' h3)"));
 C("one canonical predecessor extraction",src.split(":= actual_predecessor k W d hk hcanon hW").length===2);
 C("same width obtained from exact nextWidth",src.includes("have hLW : L = W := hwidth.symm.trans hnext\n  subst L"));
 C("same actual clock and complete join",pubs[0].raw.includes("Canonical (orbit 196 (k-1)) p W")&&pubs[0].raw.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum p W) W i = columnSum d W i)"));
 C("all four predecessor columns explicit",pubs[0].raw.includes("columnSum p W 0 = 1 ∧ columnSum p W 1 = 5")&&pubs[0].raw.includes("columnSum p W 2 = 7 ∧ columnSum p W 3 = 12"));
 C("all correlated low/high ports retained",pubs[0].raw.includes("carry (columnSum p W) 4 = 1")&&pubs[0].raw.includes("carry (columnSum p W) (W-3) = 1 ∧ carry (columnSum p W) (W-4) = 0"));
 C("no admitted declarations",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src)&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(audit));
 C("source-only scope",api.status==="SOURCE_ONLY_UNCOMPILED_PARTIAL_FRONTIER"&&api.native_acceptance===false&&E.native_acceptance===false);
 C("new scalar diagnostics complete",E.diagnostics.states===532&&E.diagnostics.satisfying===22&&E.diagnostics.counterexamples===0&&Object.values(E.diagnostics.rows).flat().every(x=>x.valid));
 C("reset repetition disclosed",E.diagnostics.execution===2&&E.diagnostics.prior_execution.whole_rows_lost_by_runtime_reset===true);
 C("unfinished next transport not an endpoint",!pubs.some(x=>x.name.includes("one_five_seven")));
 return{schema:"p196-fourth-four-root-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false};
}module.exports={checkFourthFour};