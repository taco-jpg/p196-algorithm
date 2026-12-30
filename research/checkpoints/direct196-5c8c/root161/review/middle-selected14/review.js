
function reviewMiddleAndPort(I){
 const H=new Function(I.hash_library)(),P=new Function(I.lean_contract_parser)(),checks=[];
 const check=(id,ok,detail)=>checks.push({id,pass:!!ok,...(!ok?{detail}:{} )});
 const eq=(id,a,b)=>check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const pin=(id,s,p)=>eq(id,H.pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const S=I.selected,O=I.originals;
 const configs=[
 {key:"middleScalar",module:"P196.Direct196Overflow.SelectedXSixSeventhScalar",ns:"Direct196Overflow.SelectedXSixSeventhScalar",full:"middleScalarFull",imported:"middleScalarImported",theorems:["three_steps_x_fifteen_six_seventh_scalar"],counts:[46]},
 {key:"middleFlat",module:"P196.Direct196Overflow.SelectedMiddleSeventhFlatScalar",ns:"Direct196Overflow.SelectedMiddleSeventhFlatScalar",full:"middleFlatFull",imported:"middleFlatImported",theorems:["four_flat_middle_seventh_scalar"],counts:[47]},
 {key:"middlePhysical",module:"P196.Direct196Overflow.SelectedXSixSeventhPhysical",ns:"Direct196Overflow.SelectedXSixSeventhPhysical",full:"middleFull",imported:"middleImported",theorems:["seven_physical_steps_x_fifteen_six_seventh","selected_ports_x_fifteen_six_seventh_impossible"],counts:[39,41]},
 {key:"portScalar",module:"P196.Direct196Overflow.SelectedFourteenSeventhPortScalar",ns:"Direct196Overflow.SelectedFourteenSeventhPortScalar",full:"portScalarFull",imported:"portScalarImported",theorems:["selected_fourteen_seventh_scalar_port"],counts:[17]},
 {key:"portPhysical",module:"P196.Direct196Overflow.SelectedFourteenSeventhPortPhysical",ns:"Direct196Overflow.SelectedFourteenSeventhPortPhysical",full:"portFull",imported:"portImported",theorems:["physical_selected_fourteen_seventh_port"],counts:[18]}];
 const imports=s=>Array.from(s.matchAll(/^import\s+(\S+)/gm),x=>x[1]);
 function binders(sig){let depth=0,start=-1;const out=[];for(let i=0;i<sig.length;i++){
  if("({".includes(sig[i])){if(depth===0)start=i;depth++;}
  else if(")}".includes(sig[i])){depth--;if(depth===0&&start>=0){const g=sig.slice(start+1,i),c=g.indexOf(":");if(c>=0)out.push({names:g.slice(0,c).trim().split(/\s+/),type:g.slice(c+1).trim()});start=-1;}}
  else if(depth===0&&sig[i]===":")break;
 }return out;}
 const argNames=sig=>binders(sig).flatMap(b=>b.names);
 const types=(key,name)=>Object.fromEntries(binders(P.signature(S[key],name)).flatMap(b=>b.names.map(n=>[n,b.type])));
 for(const [key,sha]of Object.entries(I.selected_pins))eq("pin."+key,H.pin(S[key]).git_blob,sha);
 for(const [key,raw]of Object.entries(O))eq("original_pin."+key,H.pin(raw).git_blob,I.original_pins[key]);
 const M=JSON.parse(S.middlePlan),D=JSON.parse(S.portPlan),all={...M.providers,...D.providers,...M.pending_providers,...D.pending_providers,...Object.fromEntries([...M.targets,...D.targets].map(r=>[r.module,r]))};
 for(const c of configs){
  const src=S[c.key],audit=S[c.full],imp=S[c.imported],row=all[c.module],ex=P.examples(audit);
  pin(c.key+".source_plan",src,row.source);pin(c.key+".full_plan",audit,row.audit);pin(c.key+".imported_plan",imp,row.imported_audit);
  eq(c.key+".source_imports",imports(src),row.imports);
  eq(c.key+".full_import",imports(audit),[c.module]);eq(c.key+".imported_import",imports(imp),[c.module]);
  eq(c.key+".full_count",ex.length,c.theorems.length);
  c.theorems.forEach((name,j)=>{
    const sig=P.signature(src,name),actual=ex[j].split(":=")[0].trim(),args=argNames(sig);
    eq(c.key+"."+name+".literal_type",actual,sig);
    eq(c.key+"."+name+".argument_count",args.length,c.counts[j]);
    eq(c.key+"."+name+".full_application",P.norm(ex[j].split(":=")[1]),P.norm(c.ns+"."+name+" "+args.join(" ")));
    check(c.key+"."+name+".source_axiom_print",src.includes("#print axioms "+name));
    check(c.key+"."+name+".imported_axiom_print",imp.includes("#print axioms "+c.ns+"."+name));
  });
  check(c.key+".no_placeholder_or_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(src));
  check(c.key+".strict_implicit",src.includes("set_option autoImplicit false"));
  check(c.key+".synchronous",src.includes("set_option Elab.async false"));
  check(c.key+".no_unavailable_by_contra",!/\bby_contra\b/.test(src));
  eq(c.key+".source_only_status",row.status,"SOURCE_ONLY_UNCOMPILED");
  check(c.key+".no_object",row.object===null||row.object===undefined);
 }
 const before="(r1t+r1s/10)%10+(r1t+h)%10",after="(r1t+(r1s+r1f/10)/10)%10+(r1t+h)%10";
 eq("fix_R1.source_exact_forward",O.middleFlat.replace(before,after),S.middleFlat);
 eq("fix_R1.source_exact_inverse",S.middleFlat.replace(after,before),O.middleFlat);
 eq("fix_R1.audit_exact_forward",O.middleFlatFull.replace(before,after),S.middleFlatFull);
 eq("fix_R1.audit_exact_inverse",S.middleFlatFull.replace(after,before),O.middleFlatFull);
 eq("fix_R1.proof_body_unchanged",S.middleFlat.split(":= by")[1],O.middleFlat.split(":= by")[1]);
 eq("fix_audit.middle_inverse",S.middleFull.replace("open DecimalDigits FoldedDecimal SevenColumnProjection\n",""),O.middleFull);
 eq("fix_audit.port_inverse",S.portFull.replace("open DecimalDigits FoldedDecimal\n",""),O.portFull);
 check("fix_audit.middle_names_bound",S.middleFull.includes("open DecimalDigits FoldedDecimal SevenColumnProjection"));
 check("fix_audit.port_names_bound",S.portFull.includes("open DecimalDigits FoldedDecimal"));
 eq("physical_middle_unchanged",H.pin(S.middlePhysical).git_blob,I.original_pins.middlePhysical);
 eq("physical_port_unchanged",H.pin(S.portPhysical).git_blob,I.original_pins.portPhysical);

 function arithmetic(text){
  const tok=text.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[%/+()=]/g)||[];let i=0;
  function atom(){const t=tok[i++];if(t==="("){const a=sum();if(tok[i++]!==")")throw Error("arithmetic parenthesis");return a;}if(/^\d+$/.test(t))return Number(t);if(!t)throw Error("arithmetic atom");return t;}
  function prod(){let a=atom();while(tok[i]==="/"||tok[i]==="%"){const op=tok[i++];a=[op,a,atom()];}return a;}
  function sum(){let a=prod();while(tok[i]==="+"){i++;a=["+",a,prod()];}return a;}
  function norm(a){if(!Array.isArray(a))return a;const[o,l,r]=a,x=norm(l),y=norm(r);if(o==="+"&&x===0)return y;if(o==="+"&&y===0)return x;if(typeof x==="number"&&typeof y==="number")return o==="+"?x+y:o==="/"?Math.floor(x/y):x%y;return[o,x,y];}
  const l=sum();if(tok[i++ ]!=="=")throw Error("arithmetic equality "+text);const r=sum();if(i!==tok.length)throw Error("arithmetic tail "+text);return[norm(l),norm(r)];
 }
 const A=(x,y)=>"("+x+"+"+y+")",Q=x=>"("+x+"/10)",Dg=(x,l)=>"("+A(x,l)+"%10)";
 const ng=(v,q,l,far)=>v+"="+A(Dg(q,l),Dg(q,far));
 const g=(v,q,prev,l,far)=>v+"="+A(Dg(q,l),Dg(prev,far));
 const rev=(f,q,ff)=>f+"="+Q(A(q,ff));
 const models={
 middleScalar:{
  xReverse:rev("xf7","x8","xf8"),
  xw6:ng("w6","15","1","0"),xw7:ng("w7","6","1","xf7"),xw8:ng("w8","x8","0","xf8"),
  wReverse6:rev("wf6","w7","wf7"),wReverse7:rev("wf7","w8","wf8"),
  wv6:g("v6","w6","3","0",Q(A("w6","wf6"))),
  wv7:g("v7","w7","w6",Q("w6"),"wf6"),
  wv8:g("v8","w8","w7",Q(A("w7",Q("w6"))),"wf7"),
  vReverse6:rev("vf6","v7","vf7"),vReverse7:rev("vf7","v8","vf8"),
  vu6:g("u6","v6","6","0",Q(A("v6","vf6"))),
  vu7:g("u7","v7","v6",Q("v6"),"vf6"),
  vu8:g("u8","v8","v7",Q(A("v7",Q("v6"))),"vf7"),
  uReverse7:rev("uf7","u8","uf8")},
 middleFlat:{
  uReverse:rev("uf6","t","uf7"),
  ur3f:ng("r3f","10","0",Q(A("11","uf6"))),ur3s:ng("r3s","11","1","uf6"),ur3t:ng("r3t","t","1","uf7"),
  r3Reverse:rev("b","r3t","c"),
  r3r2f:ng("r2f","r3f","1",Q(A("r3s","b"))),
  r3r2s:ng("r2s","r3s",Q(A("r3f","1")),"b"),
  r3r2t:ng("r2t","r3t",Q(A("r3s",Q(A("r3f","1")))),"c"),
  r2Reverse:rev("e","r2t","f"),
  r2r1f:ng("r1f","r2f","0",Q(A("r2s","e"))),
  r2r1s:ng("r1s","r2s",Q("r2f"),"e"),
  r2r1t:ng("r1t","r2t",Q(A("r2s",Q("r2f"))),"f"),
  r1Reverse:rev("g","r1t","h"),
  r1df:ng("df","r1f","0",Q(A("r1s","g"))),
  r1ds:ng("ds","r1s",Q("r1f"),"g"),
  r1dt:ng("dt","r1t",Q(A("r1s",Q("r1f"))),"h")},
 portScalar:{
  dReverse:rev("df6","dt","df7"),
  de:g("et","dt","14","1","df6"),
  eReverse:Q(A("et","ef7"))+"=1",
  ef:ng("ft","et","0","ef7"),
  fReverse:Q(A("ft","ff7"))+"=1"}};
 for(const key of ["middleScalar","middleFlat","portScalar"]){
  const c=configs.find(c=>c.key===key),T=types(key,c.theorems[0]);
  for(const[name,expected]of Object.entries(models[key]))eq("original_equation."+key+"."+name,arithmetic(T[name]),arithmetic(expected));
 }
 function tokens(text){const out=[];let depth=0,start=-1;for(let i=0;i<text.length;i++){const c=text[i];if(start<0&&!/\s/.test(c))start=i;if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(depth===0&&/\s/.test(c)&&start>=0){out.push(text.slice(start,i));start=-1;}}if(start>=0)out.push(text.slice(start));return out;}
 function between(s,left,right){const a=s.indexOf(left);if(a<0)throw Error(left);const b=s.indexOf(right,a+left.length);if(b<0)throw Error(right);return s.slice(a+left.length,b).trim();}
 const threeCall=between(S.middlePhysical,"have xThree := three_steps_x_fifteen_six_seventh_scalar","\n  have uLow6");
 const threeArgs=tokens(threeCall);
 const expectedThree=["(x 7)","(w 5)","(w 6)","(w 7)","(v 5)","(v 6)","(v 7)","(u 5)","(u 6)","(u 7)",
 "(carry x (J-7))","(carry x (J-8))","(carry w (J-6))","(carry w (J-7))","(carry w (J-8))",
 "(carry v (J+1-6))","(carry v (J+1-7))","(carry v (J+1-8))","(carry u (J+2-7))","(carry u (J+2-8))",
 "xEighth","xFar7Bit","xFar8Bit","wFar6Bit","wFar7Bit","wFar8Bit","vFar6Bit","vFar7Bit","vFar8Bit","uFar7Bit","uFar8Bit",
 "xFar7","xw6","xw7","xw8","wFar6","wFar7","wv6","wv7","wv8","vFar6","vFar7","vu6","vu7","vu8","uFar7"];
 eq("physical.three_call_all46",threeArgs,expectedThree);
 const flatCall=between(S.middlePhysical,"exact four_flat_middle_seventh_scalar","\n/-- Both selected");
 const flatArgs=tokens(flatCall);
 const expectedFlat=["(u 6)","(r3 4)","(r3 5)","(r3 6)","(r2 4)","(r2 5)","(r2 6)","(r1 4)","(r1 5)","(r1 6)","(d 4)","(d 5)","(d 6)",
 "(carry u (J+2-6))","(carry u (J+2-7))","(carry r3 (J+2-6))","(carry r3 (J+2-7))","(carry r2 (J+2-6))","(carry r2 (J+2-7))","(carry r1 (J+2-6))","(carry r1 (J+2-7))",
 "uCases","uFar6Bit","uFar7Bit","r3Far6Bit","r3Far7Bit","r2Far6Bit","r2Far7Bit","r1Far6Bit","r1Far7Bit","middlePort",
 "uFar6","ur3f","ur3s","ur3t","r3Far6","r3r2f","r3r2s","r3r2t","r2Far6","r2r1f","r2r1s","r2r1t","r1Far6","r1df","r1ds","r1dt"];
 eq("physical.flat_call_all47",flatArgs,expectedFlat);
 const selectedPortCall=between(S.portPhysical,"exact selected_fourteen_seventh_scalar_port","\n#print axioms");
 const expectedPort=["(d 6)","(e 6)","(f 6)","(carry d (K-6))","(carry d (K-7))","(carry e (K+1-7))","(carry f (K+1-7))",
 "(ad.2.2.1 6 (by omega))","df6bit","df7bit","ef7bit","ff7bit","dReverse","de","eReverse.symm","ef","fReverse.symm"];
 eq("physical.port_call_all17",tokens(selectedPortCall),expectedPort);

 const originalMiddle=JSON.parse(O.middlePlan),originalPort=JSON.parse(O.portPlan);
 const middleInverse=JSON.parse(S.middlePlan);
 middleInverse.pending_providers["P196.Direct196Overflow.SelectedMiddleSeventhFlatScalar"].source=originalMiddle.pending_providers["P196.Direct196Overflow.SelectedMiddleSeventhFlatScalar"].source;
 middleInverse.pending_providers["P196.Direct196Overflow.SelectedMiddleSeventhFlatScalar"].audit=originalMiddle.pending_providers["P196.Direct196Overflow.SelectedMiddleSeventhFlatScalar"].audit;
 middleInverse.targets[0].audit=originalMiddle.targets[0].audit;delete middleInverse.peer_readiness_corrections;
 eq("plan.middle_exact_inverse",middleInverse,originalMiddle);
 const portInverse=JSON.parse(S.portPlan);portInverse.targets[0].audit=originalPort.targets[0].audit;delete portInverse.audit_readiness_correction;
 eq("plan.port_exact_inverse",portInverse,originalPort);
 const base=JSON.parse(I.references.base124Plan);
 for(const[key,q,n,e]of [["middle",M,127,195],["port",D,128,196]]){
  eq(key+".provider_count",Object.keys(q.providers).length,124);
  for(const[module,row]of Object.entries(q.providers))eq(key+".provider_literal."+module,row,base.providers[module]);
  const rs={...q.providers,...q.pending_providers,...Object.fromEntries(q.targets.map(r=>[r.module,r]))},graph=q.graph,pos=Object.fromEntries(q.topological_order.map((x,i)=>[x,i]));
  eq(key+".node_count",Object.keys(rs).length,n);eq(key+".declared_count",q.node_count,n);eq(key+".topological_count",q.topological_order.length,n);
  eq(key+".topological_unique",new Set(q.topological_order).size,n);
  let edges=0;for(const[module,row]of Object.entries(rs)){
   eq(key+".imports."+module,graph[module],row.imports);
   for(const dep of row.imports){if(dep.startsWith("P196.")){edges++;check(key+".topological."+module+"->"+dep,dep in rs&&pos[dep]<pos[module]);}else check(key+".standard."+module+"->"+dep,["Lean","Std"].includes(dep));}
  }
  eq(key+".edge_count",edges,e);eq(key+".declared_edges",q.project_import_edges,e);
  const reached=new Set();function visit(x){if(reached.has(x))return;reached.add(x);for(const d of graph[x])if(d in rs)visit(d);}visit(q.targets[0].module);
  eq(key+".minimal_reachable",reached.size,n);
 }
 const refPins={
  foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
  ten:"2ef975fe4901cfb07027919377b52c6011d4bfca",
  d13Physical:"c1e12df4767da294f08cecb77aa855a8032658bd",
  d13Scalar:"d0aebf599d29ede3b8b7ab017f6e457aebfaa203",
  d13Full:"b061ad7aa641d358fecafbf0139de7fec6fa8a11"};
 for(const[key,sha]of Object.entries(refPins))eq("reference_pin."+key,H.pin(I.references[key]).git_blob,sha);
 const macroBinding="let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn";
 const macroName="let name := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission";
 for(const key of ["middlePhysical","portPhysical"]){
  check(key+".private_module_binding",S[key].includes(macroBinding));
  check(key+".private_namespace_binding",S[key].includes(macroName));
  check(key+".official_private_name",S[key].includes("Lean.mkPrivateNameCore supplier name"));
  check(key+".source_of_private_api",I.references.ten.includes("private theorem growing_emission"));
  check(key+".no_helper_reproof",!S[key].includes("theorem growing_emission"));
 }
 const emissionRows=[
 ["xw6","folded_emission_no_overflow","x","J",5,"ax","zx","mx"],
 ["xw7","folded_emission_no_overflow","x","J",6,"ax","zx","mx"],
 ["xw8","folded_emission_no_overflow","x","J",7,"ax","zx","mx"],
 ["wv6","xSixSeventhGrowingEmission","w","J",5,"aw","gw","mw"],
 ["wv7","xSixSeventhGrowingEmission","w","J",6,"aw","gw","mw"],
 ["wv8","xSixSeventhGrowingEmission","w","J",7,"aw","gw","mw"],
 ["vu6","xSixSeventhGrowingEmission","v","J+1",5,"av","gv","mv"],
 ["vu7","xSixSeventhGrowingEmission","v","J+1",6,"av","gv","mv"],
 ["vu8","xSixSeventhGrowingEmission","v","J+1",7,"av","gv","mv"],
 ["ur3v","folded_emission_no_overflow","u","J+2",7,"au","zu","mu"],
 ["ur3f","folded_emission_no_overflow","u","J+2",4,"au","zu","mu"],
 ["ur3s","folded_emission_no_overflow","u","J+2",5,"au","zu","mu"],
 ["ur3t","folded_emission_no_overflow","u","J+2",6,"au","zu","mu"],
 ["r3r2f","folded_emission_no_overflow","r3","J+2",4,"a3","z3","m3"],
 ["r3r2s","folded_emission_no_overflow","r3","J+2",5,"a3","z3","m3"],
 ["r3r2t","folded_emission_no_overflow","r3","J+2",6,"a3","z3","m3"],
 ["r2r1f","folded_emission_no_overflow","r2","J+2",4,"a2","z2","m2"],
 ["r2r1s","folded_emission_no_overflow","r2","J+2",5,"a2","z2","m2"],
 ["r2r1t","folded_emission_no_overflow","r2","J+2",6,"a2","z2","m2"],
 ["r1df","folded_emission_no_overflow","r1","J+2",4,"a1","z1","m1"],
 ["r1ds","folded_emission_no_overflow","r1","J+2",5,"a1","z1","m1"],
 ["r1dt","folded_emission_no_overflow","r1","J+2",6,"a1","z1","m1"]];
 function haveBlock(s,name){const a=s.indexOf("  have "+name+" :=");if(a<0)return "";const b=s.indexOf("\n  have ",a+1),e=s.indexOf("\n  exact ",a+1);const end=Math.min(b<0?s.length:b,e<0?s.length:e);return s.slice(a,end);}
 for(const[name,fn,q,L,i,ad,mode,map]of emissionRows){
  const block=haveBlock(S.middlePhysical,name),start="have "+name+" := "+fn+" "+q+" ("+L+") "+i;
  check("emission."+name+".own_row_index",block.includes(start));
  check("emission."+name+".actual_mode",block.split("\n")[0].endsWith(mode));
  check("emission."+name+".same_map",block.includes("rw ["+map+" "+i+" (by omega)"));
  check("emission."+name+".own_admissibility",block.includes(fn==="folded_emission_no_overflow"?ad+".2.2.2.1":i+" "+ad));
 }
 function affine(expr,variable,lower){
   const token=expr.replace(/\s/g,"").match(/[A-Za-z]+|\d+|[+-]/g);if(!token||token[0]!==variable)throw Error("affine "+expr);
   let c=0,min=lower;for(let i=1;i<token.length;i+=2){const n=Number(token[i+1]);if(token[i]==="+"){c+=n;min+=n;}else{check("index.no_truncation."+expr+"."+i,min>=n);c-=n;min-=n;}}return c;
 }
 for(const[key,variable,lower]of [["middlePhysical","J",8],["portPhysical","K",7]]){
  const matches=Array.from(S[key].matchAll(/show\s+([JK][0-9+\-\s]*)=([JK][0-9+\-\s]*)\s+by omega/g));
  check(key+".has_reflected_index_checks",matches.length>=3);
  matches.forEach((m,i)=>eq(key+".symbolic_reflected_index."+i,affine(m[1],variable,lower),affine(m[2],variable,lower)));
 }
 check("middle_port.derived_not_assumed",S.middlePhysical.includes("have middlePort : u 6=12 → carry u (J+2-7)=1 ∧ carry r3 (J+2-7)=0 := by"));
 check("middle_port.eighth_range_kept",S.middlePhysical.includes("have r3Upper : r3 7≤8 := by omega"));
 check("middle_port.true_reflected_recurrence",S.middlePhysical.includes("have r3Far7 := (folded_carry_transition r3 (J+2) 7"));
 check("middle.final_full_low_carry",S.middlePhysical.includes("rw [m1 6 (by omega),show J+2-1-6=J+2-7 by omega,r1Low6] at r1dt"));
 const baseSignature=P.signature(S.middlePhysical,configs[2].theorems[0]),wrapperSignature=P.signature(S.middlePhysical,configs[2].theorems[1]);
 check("middle.base_no_selected_assumption",!baseSignature.includes("selectedPort")&&!baseSignature.includes("seventhPort"));
 check("middle.wrapper_both_ports",wrapperSignature.includes("(selectedPort : d 4=13 → d 5=5 ∨ d 5=14)")&&wrapperSignature.includes("(seventhPort : d 4=13 → d 5=14 → d 6=4 ∨ d 6=13 ∨ d 6=18)"));
 check("port.reuses_same_D_E_F",S.portPhysical.includes("K d e f (by omega) ad ae af gd ze md me"));
 check("port.true_old_far6_fields",S.portPhysical.includes("rcases old with ⟨_,e4,e5,_,ef6,_,_,_,ff6⟩"));
 check("port.room7_not_silently_strengthened",P.signature(S.portPhysical,configs[4].theorems[0]).includes("(room : 7≤K)"));
 const failures=checks.filter(c=>!c.pass);
 return {schema:"middle_selected14_distinct_peer_result_v1",status:failures.length?"FINDING":"PASS_SOURCE_API_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,failures,original_findings:2,resolved_findings:2,original_equations_checked:36,scalar_profile_reexecutions:0,native_actions:0,provider_replays:0,object_acquisitions:0};
}
return reviewMiddleAndPort;
