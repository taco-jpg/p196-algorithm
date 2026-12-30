function reviewGuarded14(I,H){
 const C=[],eq=(a,b)=>H.canon(a)===H.canon(b),check=(name,ok,detail)=>{C.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const R=eval("("+I.types.reader.replace(/;\s*$/,"")+")")(),E=eval("("+I.types.list_adapter+")"),N=R.normalizer({Canonical:R.defFrom(I.types.Canonical_raw,"Canonical")});
 const clean=R.strip(I.source),auditClean=R.strip(I.audit),S=E(clean),A=E(auditClean);
 check("Whole current source and audit fingerprints",eq(H.fingerprint(I.source),I.types.source)&&eq(H.fingerprint(I.audit),I.types.audit));
 check("Retained typed reader fingerprint",eq(H.fingerprint(I.types.reader),I.types.utility_pins.reader));
 check("Retained list adapter fingerprint",eq(H.fingerprint(I.types.list_adapter),I.types.utility_pins.list_adapter));
 check("Exact sole direct parent",eq([...clean.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["Actual196FiveNineEightEarlierHeadRefinementCore"]));
 check("Only two reviewed public declarations",eq([...clean.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),I.types.names)&&[...clean.matchAll(/^private theorem /gm)].length===10);
 check("No proof bypass new axiom or skipped code",![clean,auditClean].some(s=>/\b(?:sorry|admit|native_decide|axiom|constant|unsafe|partial)\b/.test(s)));
 check("Strict source and audit options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 16000","set_option maxHeartbeats 4000000"].every(s=>clean.includes(s)&&auditClean.includes(s)));
 for(const [i,n] of I.types.names.entries()){
  const s=R.declaration(S,n),a=R.declaration(A,n+"_literal");
  check(n+" complete arity",s.groups.length===[6,10][i]&&a.groups.length===[6,10][i]);
  s.groups.forEach((g,k)=>check(n+" literal input"+k,g.name===a.groups[k].name&&eq(N(g.ast),N(a.groups[k].ast))));
  check(n+" whole expanded literal result",eq(N(s.resultAst),N(a.resultAst)));
  check(n+" exact application of all original inputs",a.body.replace(/\s+/g," ").trim()==="by exact "+I.types.namespace+"."+n+" "+s.groups.map(g=>g.name).join(" "));
 }
 const commands=s=>[...s.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]);
 check("Exact four source and four audit query commands",eq(commands(clean),I.types.names.flatMap(n=>["#check "+n,"#print axioms "+n]))&&eq(commands(auditClean),I.types.names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 const pname="actual_five_nine_eight_same_earlier_head_restriction",parent=R.declaration(E(R.strip(I.parent)),pname),current=R.declaration(S,I.types.names[1]);
 check("Current preactivation parent pin",eq(H.fingerprint(I.parent),I.types.original_parent.currentPreactivation));
 for(let j=0;j<10;j++)check("Original parent caller input"+j,current.groups[j].name===parent.groups[j].name&&eq(N(current.groups[j].ast),N(parent.groups[j].ast)));
 const projected=JSON.parse(JSON.stringify(current.resultAst)),e=projected[3][3],f=e[4];check("Single same e/f existential scope",e[0]==="bind"&&e[1]==="∃"&&e[2]==="e"&&f[0]==="bind"&&f[1]==="∃"&&f[2]==="f");
 let parts=[],node=f[4];while(node[0]==="op"&&node[1]==="∧"){parts.push(node[2]);node=node[3];}parts.push(node);
 check("Parent ten fields and one conclusion guard",parts.length===11);
 const added=parts.pop();let rest=parts.pop();while(parts.length)rest=["op","∧",parts.pop(),rest];f[4]=rest;
 check("Entire parent result retained without witness replacement",eq(N(projected),N(parent.resultAst)));
 check("New guard follows from same f and is not a caller premise",added[0]==="op"&&added[1]==="→"&&eq(N(added[2]),N(R.parse("columnSum f (L-1) 3=2"))));
 const fund=I.origins.find(x=>x.module==="P196.Foundations.LychrelDigitSums").body,fd=R.declaration(fund,"Canonical"),td=R.declaration(I.types.Canonical_raw,"Canonical");
 check("Canonical exact original definition",eq(fd.groups.map(g=>g.ast),td.groups.map(g=>g.ast))&&eq(R.parse(fd.body),R.parse(td.body)));
 for(const api of I.types.public_api_headers){const o=I.origins.find(o=>o.pin.git_blob_sha1===api.source.git_blob_sha1);check("Exact original API "+api.name,!!o&&o.body.includes(api.header)&&eq(H.fingerprint(o.body),api.source));}
 for(const o of I.origins){const row=I.accepted_manifest.rows.find(r=>r.module===o.module);check("Original admitted source identity "+o.module,!!row&&o.pin.bytes===row.raw_source.bytes&&o.pin.sha256===row.raw_source.sha256&&o.pin.git_blob_sha1===row.raw_source.git_blob);}
 const raw=(s,n)=>{const q=new RegExp("^(?:private )?theorem\\s+"+n+"\\b","m").exec(s);if(!q)throw Error("missing "+n);const tail=s.slice(q.index),next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(tail.slice(q[0].length));return tail.slice(0,next?q[0].length+next.index:tail.length).trim();};
 const proof=raw(clean,I.types.names[1]);
 for(const n of ["image_prefix","actual_empty_prefix"])check("Zero-credit corrected296 helper copy "+n,raw(clean,n)===raw(R.strip(I.copy_parent),n));
 check("Whole guarded598 caller6-column premise retained",current.header.includes("wordPrefix (columnSum d L) 6=")&&current.groups.length===10);
 check("Same actual g and h complete maps retained",proof.includes("previous_high_head (t-2) K f")&&proof.includes("actual_five_thirteen_seventeen_ten_flat_predecessor")&&proof.includes("⟨timeFour,g,h,canG,flatG,mapG,gCases,canH,flatH,mapH,headH⟩"));
 check("Essential fifth column11/16 derived inside proof",proof.includes("have fourthF : q 4=4 ∨ q 4=13")&&proof.includes("wordPrefix (columnSum g K) 5=[5,13,17,10,v]")&&proof.includes("v=11 ∨ v=16"));
 check("Four time steps derived from actual positive width",proof.includes("actual_width_four_positive")&&proof.includes("(t-3) K g")&&proof.includes("have timeFour : 4≤t := by omega"));
 check("No weakened blanket seven-four exclusion",!/^theorem actual_seven_four_impossible\b/m.test(clean)&&clean.includes("actual_seven_four_nine_zero_impossible")&&clean.includes("actual_fourteen_eight_nine_impossible"));
 return {schema:"p196-root-independent-guarded14-source-review-evidence-v1",status:"PASS_SOURCE_REVIEW_NATIVE_PENDING",comparisons:C.length,checks:C,source:H.fingerprint(I.source),audit:H.fingerprint(I.audit),api_source_count:I.origins.length,author_suite_executed:false,old_suites_executed:false,native:false};
}