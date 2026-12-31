function check61414(source,audit,refs,copies,apis,plan){
 const checks=[],ck=(id,ok,detail="")=>checks.push({id,passed:!!ok,detail});
 const norm=s=>s.replace(/\s+/g,"");
 const block=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?=(?:private )?(?:theorem|def) |\/--|\/-!|#print|end )/.exec(t);return t.slice(0,e?e.index:t.length).trimEnd()+"\n";};
 const pub=["previous_three_seven_seven","previous_six_fourteen_fourteen"],defs=["ThreeSevenSevenEarlierAt","SixFourteenFourteenEarlierAt"];
 ck("two-exact-imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(plan.roots));
 ck("public-theorem-set",JSON.stringify([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(pub));
 ck("public-definition-set",JSON.stringify([...source.matchAll(/^def (\w+)/gm)].map(x=>x[1]))===JSON.stringify(defs));
 ck("no-admission-or-native-tactic",!/\b(sorry|admit|axiom|native_decide|by_contra|norm_num1)\b|^#eval/gm.test(source));
 for(const [name,value] of [["autoImplicit","false"],["Elab.async","false"],["maxHeartbeats","1000000"]]){
  ck("source-option:"+name,source.includes("set_option "+name+" "+value));
  ck("audit-option:"+name,audit.includes("set_option "+name+" "+value));
 }
 ck("no-linter-suppression",!/(?:set_option\s+(?:linter|warningAsError)|maxRecDepth)/.test(source+audit));
 for(const r of refs){
  ck("reference-bytes:"+r.module,utf8(r.body).length===r.pin.bytes);
  ck("reference-SHA256:"+r.module,sha256(r.body)===r.pin.sha256);
 }
 for(const c of copies){
  const selected=block(source,c.name);
  ck("literal-donor:"+c.name,selected===c.body);
  ck("donor-pin:"+c.name,sha256(selected)===c.sha256&&utf8(selected).length===c.bytes);
  ck("zero-credit:"+c.name,c.credit==="ZERO_NEW_MATHEMATICAL_CREDIT");
 }
 const examples=[...audit.matchAll(/^example\n([\s\S]*?) :=\n  (previous_\w+) t n d _room _can _head/gm)];
 ck("two-complete-assertions",examples.length===2);
 for(const name of pub){
  const decl=block(source,name),header=decl.slice(0,decl.indexOf(" := by"));
  const target=header.replace("theorem "+name,"example").replace(/\(room :/g,"(_room :").replace(/\(can :/g,"(_can :").replace(/\(head :/g,"(_head :");
  ck("literal-full-assertion:"+name,audit.includes(target+" :=\n  "+name+" t n d _room _can _head"));
  ck("exact-entry-room:"+name,header.includes("(room : 5≤n)")&&!/(?:\(.*(?:clock|fourth|history|mode|membership)\s*:)/.test(header));
  ck("one-predecessor-selection:"+name,(decl.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1);
 }
 for(const name of defs){
  const decl=block(source,name),rhs=decl.slice(decl.indexOf(" :=\n")+4).trim();
  ck("anonymous-signature:"+name,audit.includes("#check ("+name+" : Nat → Nat → (Nat → Nat) → Prop)"));
  ck("complete-predicate-rfl:"+name,audit.includes(name+" t n d =\n  ("+rhs+") := rfl"));
  ck("complete-map:"+name,(decl.match(/∀ i,i<n → nextColumns \(columnSum r R\) R i=columnSum d n i/g)||[]).length===1);
  ck("same-own-canonical:"+name,decl.includes("Canonical (orbit 196 (t-1)) r R"));
  ck("derived-current-room-clock:"+name,decl.includes("6≤n ∧ 4≤t"));
 }
 for(const name of pub.concat(defs)){
  const print="#print axioms Direct196Overflow.BSixFourteenFourteenReturn."+name;
  ck("source-print:"+name,source.split("\n").filter(x=>x===print).length===1);
  ck("audit-print:"+name,audit.split("\n").filter(x=>x===print).length===1);
 }
 for(const item of apis){
  const ref=refs.find(x=>x.module===item.module);if(!ref)throw Error("No API source "+item.module);
  ck("existing-public:"+item.name,ref.body.includes("theorem "+item.name)&&!ref.body.includes("private theorem "+item.name));
  ck("whole-public-body:"+item.name,ref.body.includes(item.declaration.trimEnd()));
 }
 const ng0=block(source,"nongrowing_three_seven_seven_ports"),ng1=block(source,"nongrowing_six_fourteen_fourteen_ports");
 for(const tuple of ["0 3 0 0","1 7 0 1","2 7 1 1"])ck("377-inverse:"+tuple,ng0.includes("nongrowing_inverse_at q K "+tuple));
 for(const tuple of ["0 6 0 0","1 14 0 0","2 14 0 0"])ck("61414-inverse:"+tuple,ng1.includes("nongrowing_inverse_at q K "+tuple));
 ck("raw-377-all-ports",ng0.includes("wordPrefix q 3=[1,13,13]")&&ng0.includes("carry q 3=1 ∧ carry q (K-3)=0"));
 ck("raw-61414-all-ports",ng1.includes("wordPrefix q 3=[3,7,7]")&&ng1.includes("carry q 3=0 ∧ carry q (K-3)=0"));
 for(const call of ["q K 1 3 4 1","q K 2 4 3 a","q K 1 6 8 1","q K 2 8 6 a"])ck("existing-balance:"+call,source.includes("growing_actual_interior_balance "+call));
 ck("one-old-head-one-call",(source.match(/actual_one_large_impossible \(t-1\) R r/g)||[]).length===1);
 ck("same-r-377-call",(source.match(/previous_three_seven_seven \(t-1\) R r \(by omega\) canR source/g)||[]).length===1);
 ck("whole-nested-377-predicate",block(source,defs[1]).includes("ThreeSevenSevenEarlierAt (t-1) R r"));
 ck("main-both-modes",block(source,defs[1]).includes("R=n ∧ carry (columnSum r R) R=0")&&block(source,defs[1]).includes("R+1=n ∧ carry (columnSum r R) R=1"));
 ck("377-width-five-corner",block(source,defs[0]).includes("(R=5 → j=1 ∧ f=a)"));
 ck("61414-width-five-corner",block(source,defs[1]).includes("(R=5 → j=0 ∧ f=a)"));
 ck("both-width-six-corners",defs.every(n=>block(source,n).includes("(R=6 → f=j)")));
 ck("377-odd-current-center",block(source,pub[0]).includes("have center := ad.2.2.2.2 2")&&block(source,pub[0]).includes("rw [h2] at center"));
 ck("main-growing-width-four-reflection",block(source,pub[1]).includes("rw [show R-1-1=2 by omega,q1,q2] at reflected"));
 ck("fourth-carry-equations",block(source,"fourth_ports").includes("l=SevenColumn.carry (q 3) lo")&&block(source,"fourth_ports").includes("SevenColumn.carry (q 3) c=carry q (K-3)"));
 ck("three-fourth-port-calls",(source.match(/fourth_ports q R (?:j|0) adR/g)||[]).length===3);
 ck("three-fourth-cut-proofs",(source.match(/have cut4 := (?:non)?growing_next_cut q R 3/g)||[]).length===3);
 ck("main-arbitrary-fourth-traces",block(source,defs[1]).includes("NoOverflow [6,14,14,columnSum d n 3]")&&block(source,defs[1]).includes("OverflowTail [14,14,columnSum d n 3]"));
 ck("377-arbitrary-fourth-tail",block(source,defs[0]).includes("OverflowTail [7,7,columnSum d n 3]"));
 ck("minimal-provider-count",plan.provider_count===97&&Object.keys(plan.providers).length===97);
 ck("single-new-node",plan.graph_count===98&&plan.new_module==="P196.Direct196Overflow.BSixFourteenFourteenReturn");
 ck("Std-only-external",JSON.stringify(plan.external_roots)===JSON.stringify(["Std"]));
 ck("no-pending-provider",!Object.keys(plan.providers).some(x=>/BSixNineNineReturn|BThirteenNineNine|BTwoOneNineReturn|BSixNineThirdBound/.test(x)));
 const visited=new Set(),external=new Set();
 function visit(m){if(visited.has(m))return;if(!plan.providers[m]){external.add(m);return;}visited.add(m);for(const x of plan.providers[m].imports||[])visit(x);}
 plan.roots.forEach(visit);
 ck("complete-no-unused-closure",visited.size===97&&Object.keys(plan.providers).every(x=>visited.has(x)));
 ck("all-original-source-object-pins",Object.values(plan.providers).every(x=>x.source&&x.object&&x.source.bytes>0&&x.object.bytes>0&&/^[a-f0-9]{64}$/.test(x.source.sha256)&&/^[a-f0-9]{64}$/.test(x.object.sha256)));
 return {status:"AUTHOR_STATIC_CHECKS_SOURCE_ONLY",author:"/root/issue_frontier",independent_review:false,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,native_actions:0,transition_queries:0,scalar_enumerations:0,provider_replays:0,object_acquisitions:0};
}
