function validateFiveRows(x,H) {
 const checks=[];const check=(name,ok)=>checks.push({name,passed:!!ok});
 const {source,iface,refs,added}=x;
 check("source SHA256",H.sha256(source)==="4a78753e41e8bb2fda2af6186f5e5c1ee0141421dcbd284b7ed7db66c9413acc");
 check("source bytes",H.utf8(source).length===11350);
 check("no unsupported admission",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
 const imports=(source.match(/^import .+$/gm)||[]).map(s=>s.slice(7));
 check("exact three direct imports",JSON.stringify(imports)===JSON.stringify(refs.map(r=>r.module)));
 for(const r of refs){check("exact parent "+r.module,H.sha256(r.source)===r.sha256);check("parent independent review "+r.module,r.review.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");}
 check("parent header is in exact parent",refs[0].source.includes(iface.parent_header));
 check("new header is in candidate",source.includes(iface.current_header));
 check("old type exact after removing new conjunction",iface.current_header.replace(added,"").replace("returning_phase10_twelve_one_sixteen_five_rows","returning_phase10_twelve_one_sixteen_following_carry")===iface.parent_header);
 check("73 parent witnesses",iface.parent_witness_names.length===73);
 check("74 current witnesses",iface.current_witness_names.length===74);
 check("all73 names retained in order",JSON.stringify(iface.current_witness_names.slice(0,73))===JSON.stringify(iface.parent_witness_names));
 const tuple="⟨"+iface.parent_witness_names.join(",")+",hfive⟩";
 check("actual constructor returns full old trace",source.includes("exact "+tuple));
 for(const [n,h] of Object.entries(iface.all_headers))check("complete header "+n,source.includes(h));
 for(const n of iface.audits)check("requested endpoint audit "+n,source.includes("#print axioms "+n.split(".").pop()));
 const allObtains=[...source.matchAll(/obtain ⟨([^⟩]+)⟩ :=/g)].map(m=>m[1].split(",").map(t=>t.trim()));
 const n5=allObtains.find(a=>a[a.length-1]==="hhigh_refined");
 const h7=allObtains.find(a=>a[a.length-1]==="hnext_carry");
 const nested=allObtains.find(a=>a[a.length-1]==="hfset");
 check("N5 producer exact161 projections",n5?.length===161&&n5.slice(0,160).every(t=>t==="_"));
 check("h7 producer exact161 projections",h7?.length===161&&h7.slice(0,160).every(t=>t==="_"));
 check("N5 final tuple exact20 projections",nested?.length===20);
 check("early producer calls same Q and F",source.includes("Q h F7 hrow7 R z hz hrow10 V B12 htrace"));
 check("original Q7 reconstructed from retained words",source.includes("have hrow7' : Q 7=8::13::12::F")&&source.includes("simpa only [hUword,hu13,hv12] using h7word"));
 check("original D physical identity retained",source.includes("simpa only [hDid] using hDset"));
 check("old following-carry theorem reused",source.includes("using hfollowing hf16 hDcase"));
 check("complete nine-row disjunction consumed",source.includes("rcases hrows with hs|hs|hs|hs|hs|hs|hs|hs|hs"));
 check("no new proof macros",(source.match(/^macro /gm)||[]).length===0);
 return {schema:"p196-source-author-checks/v1",passed:checks.every(c=>c.passed),check_count:checks.length,checks,execution:{lean:0,checker:0,intake:0,object_reads:0,numerical_queries:0}};
}