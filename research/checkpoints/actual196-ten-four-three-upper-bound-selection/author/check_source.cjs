"use strict";
function checkUpper(T,E,H){
 const rows=[],C=(name,pass)=>rows.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(t,p)=>{const x=H(t);return x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob===p.git_blob;};
 for(const r of E.references)C("whole ordinary reference "+r.id,pin(T[r.id],r.pin));
 const s=T.source,a=T.audit,A=JSON.parse(T["API_BINDINGS.json"]),B=JSON.parse(T["ACTUAL_SOURCE_BINDING.json"]),D=JSON.parse(T["DEPENDENCY_BINDING.json"]),X=JSON.parse(T["TYPE_EXTENSION.json"]),P=JSON.parse(T.parent_api),PG=JSON.parse(T.parent_genuine),OG=JSON.parse(T.obstruction_genuine),S=JSON.parse(T["SOURCE_STATUS.json"]),N=JSON.parse(T["NEW_SCALAR_DIAGNOSTIC.json"]);
 C("actual source origin",A.source_origin==="867bec28be7311526e5e9fccbe0543244bdecf54"&&A.audit_origin===A.source_origin&&B.reviewed_commit===A.source_origin&&E.source_metadata.sha===A.source_origin&&E.source_metadata.tree.sha===B.reviewed_tree);
 for(const r of ["source","audit"]){C("actual "+r+" Git leaf",E[r+"_path"].chain[0].sha===B.reviewed_tree&&E[r+"_path"].leaf.sha===H(T[r]).git_blob&&E[r+"_path"].leaf.size===H(T[r]).bytes);C(r+" whole API binding",pin(T[r],A[r])&&pin(T[r],B[r]));}
 C("one exact direct import",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),A.imports)&&eq(A.imports,["P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection"]));
 C("audit sole target import",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[A.module]));
 C("three explicit public endpoints",A.endpoints.length===3&&[...s.matchAll(/^theorem /gm)].length===3&&[...a.matchAll(/^example\b/gm)].length===3&&A.explicit_imported_types===3);
 const examples=[...a.matchAll(/^example([\s\S]*?):= by\n  exact ([^\n]+)/gm)];
 const lengths=[197,212,1946],counts=[7,8,9];
 for(let i=0;i<3;i++){const ep=A.endpoints[i],n=ep.split(".").at(-1),start=s.indexOf("theorem "+n),raw=s.slice(start+("theorem "+n).length,s.indexOf(":= by",start)),ex=examples[i],call=ex?.[2].split(/\s+/);
 C("full source and import raw type "+n,!!ex&&raw===ex[1]&&raw===A.raw_public_types[ep]&&raw===A.raw_expanded_types[ep]&&raw===B.raw_public_types[ep]&&raw===B.raw_expanded_types[ep]&&H(raw).bytes===lengths[i]);
 C("trimmed maps "+n,A.full_public_types[ep]===raw.trim()&&A.full_expanded_types[ep]===raw.trim()&&B.full_public_types[ep]===raw.trim()&&B.full_expanded_types[ep]===raw.trim());
 C("explicit caller "+n,!!call&&call[0]===ep&&eq(call.slice(1),A.argument_order[ep])&&A.argument_order[ep].length===counts[i]&&A.explicit_argument_counts[ep]===counts[i]&&eq(A.calls[ep],{name:ep,args:call.slice(1)}));
 C("axiom prints "+n,s.split("#print axioms "+ep).length===2&&a.split("#print axioms "+ep).length===2);}
 C("parent raw authority",X.parent_raw===P.raw_public_types[X.parent_theorem]&&X.parent_raw===PG.raw_public_types[X.parent_theorem]&&H(X.parent_raw).bytes===1924);
 C("exact22-byte stronger conclusion",X.guard===" ∧ (a = 0 → b = 1)"&&X.raw_added_bytes===22&&X.new_raw===A.raw_public_types[A.endpoints[2]]&&X.new_raw===X.parent_raw.slice(0,-1)+X.guard+" "&&H(X.new_raw).bytes-H(X.parent_raw).bytes===22);
 C("parent and growth reviews source-only",PG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&OG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&PG.checks_failed===0&&OG.checks_failed===0&&PG.source_origin_commit==="c74068c0d33e4dfabd68530198ad5104ee243461"&&OG.source_origin_commit==="efe9aed3ec31e61d72624d67eecef6610919e37d");
 C("genuine parent and growth source bytes",pin(T.parent,PG.source)&&pin(T.obstruction,OG.source));
 C("thirteen literal reused declarations",E.helpers.length===13&&E.helpers.filter(x=>x.origin_kind==="LEAN_ACCEPTED_TASK42").length===12&&D.helper_reuse.length===13);
 for(const h of E.helpers){const old=h.origin_kind==="LEAN_ACCEPTED_TASK42"?T.donor:T.obstruction;C("literal helper "+h.name,s.includes(h.text)&&old.includes(h.text)&&pin(h.text,D.helper_reuse.find(x=>x.name===h.name).pin));}
 const body=s.slice(s.indexOf("theorem actual196_two_ten_fifteen_four_low_second_full_selection")),obt=body.match(/obtain ⟨([\s\S]*?)⟩ :=\n    TwoTenFifteenFourLowSecondSelection/),ret=body.match(/  exact ⟨([\s\S]*?),hselectb⟩/),fields=x=>x.split(",").map(x=>x.trim());
 C("all38 existing witnesses and proof fields retained",!!obt&&!!ret&&eq(fields(obt[1]),fields(ret[1]))&&eq(fields(obt[1]),E.parent_fields)&&E.parent_fields.length===38);
 C("same predecessor q actual clock",body.includes("((k-1)-1) L q hcanQ")&&body.includes("hcanP,haP,hstrictP,hngP,hnextP,hjoinP")&&body.includes("hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ"));
 C("explicit actual width implication",body.includes("(Nat.le_trans (by decide : 5 ≤ 7) hL7)"));
 C("both old c and new b guards returned",body.includes("hselectc,hselectb⟩")&&body.includes("have hc1 := hselectc ha0")&&body.includes("low_second_middle_bit a b hbb hcut"));
 C("closed18<=17 contradiction",body.includes("have hbad : 18 ≤ 17")&&body.includes("(by decide : ¬ (18 ≤ 17)) hbad"));
 C("physical fourth cell and reflected carry",s.includes("NgCell (p 3) 0 1 (nextColumns p L 3)")&&s.includes("have hh3' : carry p (L-3) = 1")&&s.includes("ng_zero_one_emission_le_seventeen _ _ _ _ hc3"));
 C("scalar retains a0 and a1 cases",s.includes("have haCases : a = 0 ∨ a = 1")&&s.includes("rcases haCases with ha0 | ha1"));
 C("no proof escapes",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac)\b/.test(s.replace(/\/-[\s\S]*?-\//g,""))&&!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac)\b/.test(a));
 C("source-only author classification",A.status==="SOURCE_ONLY_UNCOMPILED"&&A.native_acceptance===false&&B.native_acceptance===false&&D.status==="SOURCE_ONLY_UNCOMPILED");
 C("no runtime execution",Object.values(E.operations).every(x=>x===0));
 return {passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={checkUpper};
