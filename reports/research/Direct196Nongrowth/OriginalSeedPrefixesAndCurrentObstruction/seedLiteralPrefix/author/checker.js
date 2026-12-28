function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,outer,trimComments};")();
 const checks=[],bindings=[];const nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 for(const [key,x]of Object.entries({...O,dependency:I.dependency,specification:I.specification,foundation:I.foundation})){
  const p=pin(x.raw);for(const k of["git_blob","bytes","sha256"])check(key+" exact "+k,p[k]===x.pin[k]);
 }
 function block(raw,marker){const at=raw.indexOf(marker);if(at<0)throw Error(marker);const end=raw.indexOf("\n\n",at);return raw.slice(at,end<0?undefined:end);}
 function defBody(raw,name){const b=block(raw,"def "+name),a=b.indexOf(":=");if(a<0)throw Error(name);return b.slice(a+2).trim();}
 const source=O.source.raw,audit=O.audit.raw,names=["seed_selected_iff_literal_prefix","universal_seed_supplier_iff_literal_prefix"];
 const ds=names.map(n=>P.decl(source,"theorem "+n));
 check("public arities1/0",ds[0].names.join(",")==="T"&&ds[1].names.length===0);
 bind("point equivalence header",ds[0].header,I.pieces.prefixHeader);bind("point equivalence proof",ds[0].body,I.pieces.prefixProof);
 bind("obligation equivalence header",ds[1].header,I.pieces.supplierHeader);bind("obligation equivalence proof",ds[1].body,I.pieces.supplierProof);
 check("literal inherited295 specification",I.dependency.raw.includes(I.specification.raw));
 bind("old selected seed definition",defBody(I.specification.raw,"SeedSelected"),"Nonempty (Original24Inputs (T - 6))");
 const record=block(I.specification.raw,"structure Original24Inputs");
 const fields=[...record.matchAll(/^  ([A-Za-z0-9_]+) :/gm)].map(m=>m[1]);
 check("all23 original record fields",fields.join(",")===I.recordFields.join(","));
 function field(name){const at=record.indexOf("\n  "+name+" :");if(at<0)throw Error(name);const tail=record.slice(at+("\n  "+name+" :").length);const next=tail.search(/\n  [A-Za-z0-9_]+ :/);return(next<0?tail:tail.slice(0,next)).trim();}
 const literal=defBody(source,"LiteralSelectedPrefix");
 const expected="∃ (d : Digits) (L r : Nat), Canonical (orbit 196 (T - 6)) d L ∧ 6 ≤ L ∧ 5 ≤ r ∧ r ≤ 8 ∧ [columnSum d L 0, columnSum d L 1, columnSum d L 2, columnSum d L 3, columnSum d L 4] = [1,7,15,11,r]";
 bind("literal prefix exact source domain",literal,expected);
 bind("selected canonical field",field("hd").replace(/\btau\b/g,"(T - 6)"),"Canonical (orbit 196 (T - 6)) d L");
 bind("same minimum width",field("hL"),"6 ≤ L");bind("same lower r",field("hr0"),"5 ≤ r");bind("same upper r",field("hr1"),"r ≤ 8");
 check("same five literal coefficients",nf(literal).includes(nf(field("hcurrent"))));
 check("forward exact8 projections",nf(ds[0].body).includes(nf("exact ⟨q.d,q.L,q.r,q.hd,q.hL,q.hr0,q.hr1,q.hcurrent⟩")));
 const ctor=ds[0].body.slice(ds[0].body.indexOf("exact ⟨{"));
 const assignments=[...ctor.matchAll(/\b([A-Za-z0-9_]+)\s*:=\s*([A-Za-z0-9_]+)/g)].map(m=>[m[1],m[2]]);
 check("all23 constructor assignments",assignments.length===23&&assignments.map(x=>x[0]).join(",")===I.recordFields.join(","));
 for(const [name,value]of assignments)bind("constructor "+name,value,name);
 function args(body,needle,n,start=0){const at=body.indexOf(needle,start);if(at<0)throw Error(needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("argument delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 const canonical=P.decl(I.foundation.raw,"theorem canonical_exists"),positive=P.decl(I.foundation.raw,"theorem orbit_positive");
 check("canonical_exists exact2",canonical.names.join(",")==="n,hn");
 check("orbit_positive exact3",positive.names.join(",")==="n,hn,k");
 let at=0;
 for(const [digit,width,hyp,offset]of I.canonicalRows){
  check("same existential row"+offset,nf(ds[0].body).includes(nf("obtain ⟨"+digit+","+width+","+hyp+"⟩ := canonical_exists")));
  const call=args(ds[0].body,"canonical_exists",2,at);at=call.after;
  const num="(orbit 196 ((T - 6) - "+offset+"))",pr="(orbit_positive 196 (by decide) ((T - 6) - "+offset+"))";
  bind("canonical n at "+offset,call.out[0],num);bind("canonical positivity at "+offset,call.out[1],pr);
  const pos=args(call.out[1],"orbit_positive",3).out;
  ["196","(by decide)","((T - 6) - "+offset+")"].forEach((x,i)=>bind("positive "+offset+" operand"+i,pos[i],x));
  bind("record canonical type at "+offset,field(hyp).replace(/\btau\b/g,"(T - 6)"),"Canonical (orbit 196 ((T - 6) - "+offset+")) "+digit+" "+width);
 }
 check("196 positive ground premise",196>0);
 check("no new clock arithmetic or total equality",!/\b(?:omega|funext|value_injective|orbit_add)\b/.test(ds[0].body+ds[1].body));
 check("no proof escape",!/(^|\n)\s*(?:axiom\s|sorry\b|admit\b|unsafe\b)/.test(source));
 const oldObligation=defBody(I.specification.raw,"UniversalSeedSupplierObligation"),newObligation=defBody(source,"LiteralPrefixSupplierObligation");
 bind("exact universal domain retained",newObligation,oldObligation.replace(/\bSeedSelected\b/g,"LiteralSelectedPrefix"));
 check("both obligation directions use same8 arguments",ds[1].body.split("(h T ell W D E G hCommon hK3)").length===3);
 check("same point equivalence forward",ds[1].body.includes("(seed_selected_iff_literal_prefix T).mp"));
 check("same point equivalence backward",ds[1].body.includes("(seed_selected_iff_literal_prefix T).mpr"));
 check("no universal-seed assertion",ds[1].result.includes("↔")&&!ds[1].result.endsWith("SeedSelected T"));
 let from=0;
 for(let i=0;i<2;i++){
  const at=audit.indexOf("example",from),a=P.decl(audit,"example",at);from=audit.indexOf("#print axioms",at)+1;
  bind("audit"+i+" full domain",a.domain,ds[i].domain);bind("audit"+i+" full result",a.result,ds[i].result);
  const call=args(a.body,I.namespace+"."+names[i],I.arguments[i].length).out;call.forEach((x,j)=>bind("audit"+i+" operand"+j,x,I.arguments[i][j]));
  check("source axioms"+i,source.includes("#print axioms "+names[i]));check("audit axioms"+i,audit.includes("#print axioms "+I.namespace+"."+names[i]));
 }
 const md=JSON.parse(O.metadata.raw),ld=JSON.parse(O.ledger.raw);
 check("obligation remains open",md.qualifications.universalSeedProved===false&&md.qualifications.literalPrefixProved===false);
 check("actual24 untouched",md.qualifications.actual24Mutated===false&&ld.original24Mutation===false);
 check("source-only native0",md.status===I.status&&md.qualifications.native===0&&md.qualifications.dependencyNativeUnbound===true);
 return{schema:"selected-seed-literal-prefix-author-report-v1",status:"PASS_SOURCE_COMPOSITION_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,recordFields:23,canonicalCalls:5,canonicalAndPositivityArguments:25,universalObligationOperands:16,publicArities:[1,0],sourceBuilds:1,authorComparisons:1,failures:0,sourceCorrections:0,auditCorrections:0,native:0,results:checks,bindings,qualifications:I.qualifications};
}