function checkConsumer(I,P,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const ds=P.declarations(I.source),ea=P.auditExamples(I.audit),pub=ds.filter(x=>!x.private);
 add("one public declaration",ds.length===1&&pub.length===1);
 add("exact endpoint",pub[0].name===I.name);
 add("seven explicit input arguments",P.explicitArguments(pub[0].raw_type).join(",")==="k,W,d,hcanon,h0,h1,h2");
 add("full imported audit type",ea.length===1&&ea[0].raw_type===pub[0].raw_type);
 add("seven audit caller arguments",ea[0].body.trim()==="by\n  exact "+I.namespace+"."+I.name+" k W d hcanon h0 h1 h2");
 const oldGuard="(hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)";
 const projected=pub[0].raw_type.replace("(hcanon : Canonical (orbit 196 k) d W)",oldGuard).replace("u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧ u+v = 1 ∧","u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧");
 add("exact old profile recovered by type projection",projected===I.oldRawType);
 add("exact four imports",JSON.stringify(I.source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(I.imports.map(x=>"import "+x)));
 add("one source axiom selector",I.source.split("\n").filter(x=>x.startsWith("#print axioms ")).join("\n")==="#print axioms "+I.namespace+"."+I.name);
 add("one audit axiom selector",I.audit.split("\n").filter(x=>x.startsWith("#print axioms ")).join("\n")==="#print axioms "+I.namespace+"."+I.name);
 add("no proof escape tokens",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(I.source)));
 add("no supplied positive time",!pub[0].raw_type.slice(0,pub[0].raw_type.indexOf(":\n")).includes("(hk"));
 add("no supplied width guard",!pub[0].raw_type.slice(0,pub[0].raw_type.indexOf(":\n")).includes("(hW"));
 add("existing numeric width theorem used",I.source.includes("DecimalWidthGrowth.numeric196_width_bounds k"));
 add("same canonical representation width joined",I.source.includes("decimalLength_of_canonical (orbit 196 k) d W hcanon"));
 add("width-three contradiction uses actual row",I.source.includes("columnSum_symmetric d W 0"));
 add("existing SAME1912 profile composed",I.source.includes("k W d hk hcanon hW4 h0 h1 h2"));
 add("same selected predecessor used in104",I.source.includes("(k-1) L r hr hp0 hp18 hp24"));
 add("same selected predecessor used in101713",I.source.includes("(k-1) L r hr hp0 hp117 hp213"));
 add("both off-diagonal cases retained",I.source.includes("have huv : u+v = 1")&&!pub[0].raw_type.includes("u = 0"));
 for(const [role,v] of Object.entries(I.dependencies)){
   const p=H(v.content);
   add("complete dependency source "+role,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob);
 }
 const old=P.declarations(I.dependencies.one_nine_twelve.content).find(x=>!x.private);
 add("old public type source exact",old.raw_type===I.oldRawType);
 for(const role of ["ten_eight_four","ten_seventeen_thirteen"]){
   const x=P.declarations(I.dependencies[role].content).filter(x=>!x.private);
   add(role+" exact all-times public arguments",x.length===1&&P.explicitArguments(x[0].raw_type).join(",")==="k,W,d,hcanon,h0,h1,h2");
 }
 return{schema:"p196-one-nine-twelve-off-diagonal-author-source-checks-v1",status:"UNCOMPILED_SOURCE_CHECKS_ONLY",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,native_invocations:0};
}
