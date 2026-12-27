function checkTenSeventeenFour(I,P,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const ds=P.declarations(I.source),pub=ds.filter(x=>!x.private),ex=P.auditExamples(I.audit);
 add("complete23 declarations",ds.length===23&&ds.every(x=>x.body.trim()!=="by"));
 add("one public endpoint",pub.length===1&&pub[0].name===I.name);
 add("exact seven caller order",P.explicitArguments(pub[0].raw_type).join(",")==="k,W,d,hcanon,h0,h1,h2");
 add("complete imported type",ex.length===1&&ex[0].raw_type===pub[0].raw_type);
 add("complete imported caller",ex[0].body.trim()==="by\n  exact "+I.namespace+"."+I.name+" k W d hcanon h0 h1 h2");
 add("exact expected public type",pub[0].raw_type===I.raw_type);
 add("three direct accepted imports",JSON.stringify(I.source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(I.imports.map(x=>"import "+x)));
 add("source axiom selector",I.source.split("\n").filter(x=>x.startsWith("#print axioms ")).join("\n")==="#print axioms "+I.namespace+"."+I.name);
 add("audit axiom selector",I.audit.split("\n").filter(x=>x.startsWith("#print axioms ")).join("\n")==="#print axioms "+I.namespace+"."+I.name);
 add("no proof escape or unimported by_contra",!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(I.source)));
 const donors=P.declarations(I.dependencies.point_donor.content);
 for(const name of I.literal_donors)add("literal private donor "+name,ds.find(x=>x.name===name)?.whole===donors.find(x=>x.name===name)?.whole);
 for(const [role,v]of Object.entries(I.dependencies)){const p=H(v.content);add("complete pinned input "+role,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob);}
 add("canonical numeric width derivation",I.source.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&I.source.includes("decimalLength_of_canonical (orbit 196 k) d W hcanon"));
 add("same actual first predecessor",I.source.includes("previous_wide k W d (by omega) hcanon hW5"));
 add("same actual second predecessor",I.source.includes("previous_wide (k-1) W p (by omega) hp hW5"));
 add("private2145 applied on selectedq",I.source.includes("actual_two_fourteen_five_impossible ((k-1)-1) M q hq hq0 hq1 hq2"));
 add("private2145 terminates at accepted Global",I.source.includes("(k-1) r W hr hr0")&&I.source.includes("rw [hr1,hr2] at hbound"));
 add("actual center parity reused",I.source.includes("using odd_center_input q 2"));
 add("second predecessor clock normalized",I.source.includes("have htime : (k-1)-1 = k-2"));
 add("both full column joins retained",I.raw_type.includes("nextColumns (columnSum p W) W i = columnSum d W i")&&I.raw_type.includes("nextColumns (columnSum q (W-1)) (W-1) i = columnSum p W i"));
 add("first exact NG cuts",I.raw_type.includes("= [0,0,0,1]")&&I.raw_type.includes("= [0,0,1,0]"));
 add("second exact G cuts",I.raw_type.includes("= [0,1,z,t]")&&I.raw_type.includes("= [1,z,t,h]"));
 add("binary order retained",I.raw_type.includes("z ≤ 1 ∧ t ≤ 1 ∧ h ≤ 1 ∧ z ≤ t"));
 add("zero-cut implication retained",I.raw_type.includes("(t = 0 → h = 0)"));
 add("width-five correlation retained",I.raw_type.includes("(W-1 = 5 → t = 1 ∧ h = z)"));
 add("width-six correlation retained",I.raw_type.includes("(W-1 = 6 → h = t)"));
 return{schema:"p196-ten-seventeen-four-author-source-checks-v1",status:"UNCOMPILED_SOURCE_CHECKS_ONLY",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,native_invocations:0};
}
