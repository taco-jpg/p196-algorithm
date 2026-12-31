function checkH5Continuation(C,H) {
 const out=[];
 function check(name,ok,details){out.push({name,pass:!!ok,...(details===undefined?{}:{details})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("whole own source pin",H.equal(H.textPin(C.source),C.source_pin));
 check("whole driver pin",H.equal(H.textPin(C.driver),C.driver_pin));
 check("exact single project import",eq([...C.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.OriginalArithmeticGuard.GrowingCollarThirdStep"]));
 check("no sorry/admit/native_decide/custom axiom",!/\b(sorry|admit|native_decide)\b|^axiom\s/m.test(C.source));
 check("source has no eval command",!/^#eval/m.test(C.source));
 check("twenty-five own declarations",C.own.length===25);
 check("sixteen public contracts",C.publics.length===16);
 check("thirteen source audit labels",C.audits.length===13);
 for(const d of C.own){
  check("literal declaration span "+d.name,C.source.slice(d.start,d.end)===d.full_declaration);
  check("declaration pin "+d.name,H.equal(H.textPin(d.full_declaration),d.declaration_pin));
  check("complete header "+d.name,d.full_declaration.startsWith(d.full_header+" :="));
 }
 for(const d of C.publics){
  check("full imported type "+d.name,C.driver.includes("example : "+d.full_type+" :=\n  @"+d.qualified_name));
  check("public header retained from checkpoint "+d.name,C.checkpoint_source.includes(d.full_header+" :="));
 }
 check("driver examples exact count",[...C.driver.matchAll(/^example :/gm)].length===16);
 check("driver noncomputable scope",C.driver.includes("noncomputable section"));
 check("driver child namespace",C.driver.includes("namespace "+C.module+".PublicTypeAudit"));
 check("source exact audit order",eq([...C.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),C.audits.map(x=>x.literal)));
 check("driver exact audit order",eq([...C.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),C.audits.map(x=>x.expected_output)));
 for(const a of C.audits)check("public audit "+a.literal,C.publics.some(d=>d.qualified_name===a.expected_output));
 check("fourteen actual defining providers",C.bindings.length===14);
 check("fifteen whole modules",C.modules.length===15);
 const names=new Set(C.modules.map(m=>m.module));
 for(const m of C.modules){
  check("whole provider/source identity "+m.module,H.equal(H.textPin(m.source_text),m.source));
  check("imports literal "+m.module,eq([...m.source_text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),m.imports));
  for(const x of m.imports)check("import resolves "+m.module+" -> "+x,!x.startsWith("P196.")||names.has(x));
  if(m.module!==C.module){
   const b=C.bindings.find(x=>x.module===m.module);
   check("actual source bound "+m.module,!!b&&H.equal(b.source,m.source));
   check("actual object bound "+m.module,!!b&&H.equal(b.object,m.object));
   check("original zero provider replay "+m.module,b?.original_receipt_and_custody?.provider_compiler_invocations===0);
  }
 }
 check("ThirdStep exact accepted object",C.bindings.find(x=>x.module.endsWith(".GrowingCollarThirdStep"))?.object.git_blob==="4bae37d44106fd8614fd0f3d7e8e2acf3fb86619");
 for(const d of C.direct){
  const m=C.modules.find(x=>x.module===d.module);
  check("whole defining contract "+d.qualified_name,!!m&&m.source_text.includes(d.full_declaration));
 }
 check("Lean4.19 SDK exact concat lemma",C.sdk.includes("theorem replicate_append_replicate : replicate n a ++ replicate m a = replicate (n + m) a"));
 check("old invented SDK spelling absent",!C.source.includes("List.replicate_add"));
 check("two SDK references corrected",(C.source.match(/← List\.replicate_append_replicate/g)||[]).length===2);
 check("checkpoint SDK inverse exact",C.sdk_inverse.before_source.split("List.replicate_add").join("← List.replicate_append_replicate")===C.source);
 check("source inverse before pin",H.equal(H.textPin(C.sdk_inverse.before_source),C.sdk_inverse.before));
 check("source inverse after pin",H.equal(H.textPin(C.sdk_inverse.after_source),C.sdk_inverse.after));
 check("source inverse reverse exact",C.source.split("← List.replicate_append_replicate").join("List.replicate_add")===C.sdk_inverse.before_source);
 check("saved history extract has only fixed24 rows",C.history.length===24&&C.history.every(r=>r.h===5&&[6,7,8].includes(r.a)));
 let seen=0;
 for(const r of C.history){
  const a=r.a,b=14-a,n=2*r.k;
  for(const q of r.stored){
   const literal=q.pairs.flatMap(([digit,count])=>Array(count).fill(digit));
   let expected,center;
   if(q.t===3){expected=[2*a-9,2*a,...Array(n).fill(18),2*b+1,2*b-8];center=null;}
   else if(q.t===4){expected=[4*a-17,4*a-19,...Array(n).fill(18),4*b-17,4*b-15];center=null;}
   else if(q.t===5){
    if(n===0){
      expected=a===6?[14,11,11,16]:a===7?[2,2,2,6]:[6,10,11,16];
      center=a===6?null:a===7?8:18;
    }else{
      expected=a===6?[14,11,17,...Array(n-1).fill(18),12,16]:a===7?[2,2,9,...Array(n-1).fill(18),11,6]:[6,10,13,...Array(n-1).fill(18),16,16];
      center=a===6?null:a===7?8:18;
    }
   }else {check("only original t3..5",false);continue;}
   check("saved literal shape a"+a+" k"+r.k+" t"+q.t,eq({pairs:literal,center:q.center},{pairs:expected,center}));
   seen++;
  }
 }
 check("all72 saved states joined",seen===72);
 return {schema:"P196_H5_EIGHTEEN_STATIC_CHECKS_V1",checks:out,total:out.length,failures:out.filter(x=>!x.pass),trajectory_recomputations:0,source_compiler_calls:0,provider_replays:0};
}