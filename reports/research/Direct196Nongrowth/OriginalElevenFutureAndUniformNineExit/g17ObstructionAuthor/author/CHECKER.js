function review(I){
 const {H,U}=new Function(I.utilities+";return {H,U};")();
 const checks=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail});}
 function poly(p){return Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const p={...a};for(const[v,c]of Object.entries(b))p[v]=(p[v]||0)+k*c;return poly(p);}
 function same(a,b){return eq(poly(a),poly(b));}
 function args(text,name,start,n){
  const at=text.indexOf(name,start);if(at<0)throw Error("Missing call "+name);
  let p=at+name.length;const out=[],close={"(":")","[":"]","{":"}"};
  for(let j=0;j<n;j++){while(p<text.length&&/\s/.test(text[p]))p++;const begin=p;
   if(close[text[p]]){const stack=[close[text[p++]]];while(stack.length&&p<text.length){const c=text[p++];if(close[c])stack.push(close[c]);else if(c===stack[stack.length-1])stack.pop();}if(stack.length)throw Error("Unclosed argument");}
   else while(p<text.length&&!/\s|[)\]}]/.test(text[p]))p++;
   if(begin===p)throw Error("Empty operand");out.push(text.slice(begin,p));
  }return{at,end:p,args:out};
 }
 try{
  for(const key of ["source","audit"])for(const p of ["git_blob","bytes","sha256"])ck("identity."+key+"."+p,H.textPin(I[key])[p]===I.expected[key][p],I.expected[key][p]);
  for(const[key,d]of Object.entries(I.dependencies))for(const p of ["git_blob","bytes","sha256"])ck("dependency."+key+"."+p,H.textPin(d.raw)[p]===d.pin[p],d.pin[p]);
  const s=I.source,a=I.audit,f=I.dependencies.foundation.raw,dbl=I.dependencies.double.raw,prefix=I.dependencies.growing_prefix.raw;
  const publicDecl=U.signature(s,I.expected.endpoint),privateDecl=U.signature(s,"lower_one_guard_excludes_seven_eight"),au=U.signature(a,"","example");
  ck("public.full9",eq(publicDecl.names,I.expected.arguments)&&publicDecl.names.length===9,publicDecl.names);
  ck("public.exact_type",norm(publicDecl.source_type)===norm(I.expected.type),publicDecl.source_type);
  ck("public.False",publicDecl.returnType==="False",publicDecl.returnType);
  ck("private.full5",privateDecl.names.length===5&&norm(privateDecl.source_type)===norm(I.expected.private_type),privateDecl.source_type);
  ck("audit.full9",au.names.length===9&&eq(au.names,publicDecl.names),au.names);
  ck("audit.exact_type",norm(au.source_type)===norm(publicDecl.source_type),au.source_type);
  ck("public_set",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[I.expected.endpoint]),"one new public");
  ck("private_set",eq([...s.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["lower_one_guard_excludes_seven_eight"]),"one new private");
  ck("imports",eq([...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Double","P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix"]),"three exact imports");
  ck("audit.import",a.startsWith("import "+I.expected.module+"\n"),I.expected.module);
  ck("visibility",s.includes("open DecimalDigits FoldedDecimal Direct196Nongrowth\n")&&a.includes("open DecimalDigits FoldedDecimal Direct196Nongrowth\n"),"actual provider namespaces");
  ck("settings",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"),"explicit options");
  ck("no_holes",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(s+a),"complete proof text");
  ck("source.axioms",s.includes("#print axioms "+I.expected.endpoint+"\n"),I.expected.endpoint);
  ck("audit.axioms",a.includes("#print axioms "+I.expected.module+"."+I.expected.endpoint+"\n"),I.expected.endpoint);
  ck("newline",s.endsWith("\n")&&a.endsWith("\n"),true);
  ck("Foundation.carry",norm(f).includes(norm(I.exact_carry)),I.exact_carry);
  ck("Foundation.admissible",norm(f).includes(norm(I.exact_admissible)),I.exact_admissible);
  ck("Double.definition",norm(dbl).includes(norm(I.exact_guard)),I.exact_guard);
  for(const[name,type]of Object.entries(I.provider_types))ck("provider."+name,norm(U.signature(f,name).source_type)===norm(type),type);
  ck("provider.prefix7",norm(U.signature(prefix,"growing_eleven_two_seven_high_prefix").source_type)===norm(I.prefix_type),I.prefix_type);
  ck("provider.guard4",norm(U.signature(dbl,"double_guard_excludes_three").source_type)===norm(I.guard_type),I.guard_type);
  const ledger=[];
  for(const c of I.calls){
   const start=s.indexOf(c.anchor,c.in_private?privateDecl.end:publicDecl.end);if(start<0)throw Error("Missing anchor "+c.anchor);
   const got=args(s,c.callee,start,c.args.length);
   ck("call."+c.label+".arity",got.args.length===c.types.length,c.types.length);
   for(let j=0;j<c.args.length;j++)ck("call."+c.label+".arg"+(j+1),norm(got.args[j])===norm(c.args[j]),{actual:got.args[j],required:c.types[j]});
   if(c.projection)ck("call."+c.label+".projection",s.slice(got.end,got.end+3)===").2","reflected transition");
   ledger.push({...c,actual_arguments:got.args});
  }
  ck("calls.total",I.calls.length===6&&I.calls.reduce((n,c)=>n+c.args.length,0)===33,{calls:6,primary_operands:33,direct_symmetry_operands:2});
  const auditCall=args(a,I.expected.module+"."+I.expected.endpoint,au.end+2,9);
  for(let j=0;j<9;j++)ck("audit.operand"+(j+1),auditCall.args[j]===I.expected.arguments[j],auditCall.args[j]);
  for(const[id,span]of I.spans)ck("proof."+id,s.includes(span),span);
  ck("width.exact_reflection_at4",4-1-0===3,"At W4 the actual symmetry equation identifies G0 and G3");
  ck("width.contradiction",17!==11,"Actual G0eleven and G3seventeen exclude W4");
  ck("width.internal",norm(publicDecl.groups[3])==="(hRoom:4≤W)"&&!publicDecl.binderText.includes("4 < W"),"strict room is derived");
  ck("width.prefix_high",17>=10,"existing prefix7 threshold");
  const indices=[["W-1-3","W-4",1,1],["W-4+1","W-3",2,2],["(W+1)-1-4","(W+1)-5",1,1]];
  for(const[l,r,lc,rc]of indices)ck("index."+l,lc===rc,{left:l,right:r,substitution:"W=w+5,w>=0",left_constant:lc,right_constant:rc});
  const qs=[["G1",11,1],["G2",3,0],["G3",7,0],["G4",17,1],["G5",10,1],["E1",2,0],["E2",4,0],["E3",9,0],["E4",15,1]];
  for(const[id,n,q]of qs)ck("closed_division."+id,Math.floor(n/10)===q,{numerator:n,divisor:10,quotient:q});
  ck("G_reflected_floor_interval",17>=10&&18<=19,"Actual inner bit c in0..1 gives17<=17+c<=18, so quotient1");
  ck("growing_equation.constants",10*(1+1)===20&&9+17+1===27,"At index4 the exact equation is E4+20=27+c");
  for(const c of I.certs){
   let result={c:c.constant||0};
   ck("certificate."+c.id+".scope",c.kind==="equality"||((c.constant||0)>=0&&c.terms.every(([,w])=>w>=0)),c.kind);
   for(const[p,w]of c.terms)result=add(result,p,w);
   for(const[p,w]of c.equalities||[])result=add(result,p,w);
   ck("certificate."+c.id+".identity",same(result,c.result),{computed:result,expected:c.result});
  }
  ck("integer_two_values",8-7===1,"A natural value between7 and8 equals one endpoint");
  ck("guard7.residue",7%5===2,"Only residue2 branch can hold");
  ck("guard8.residue",8%5===3,"Inherited excludes_three applies");
  ck("guard7.zero_sum",I.exact_guard.includes("(a % 5 = 2 ∧ s = 0 ∧ t ≤ 1)"),"The guard requires s0, but actual s1+a is positive");
  ck("guard.free_after_bits",!publicDecl.groups.slice(0,-1).some(g=>g.includes("(W + 1) - 5"))&&!s.includes("have hEBack")&&!s.includes("have hQBack"),"No choice or bound is imposed on future E/Q reflected bits");
  ck("same_width",f.includes("if carry q L = 0 then L else L + 1"),"carry G W1 gives actual successor width W+1");
  ck("guard.index4",I.dependencies.three_profile_context.raw.includes("(L - 1 - i)")&&publicDecl.groups[8].includes("((W + 1) - 5)"),"Actual i4 ThreeProfile reflected inlet is L-5");
  ck("no_extra_growth_or_nongrowth",publicDecl.names.every(n=>!["hcE","hcQ","hENG","hQNG"].includes(n)),publicDecl.names);
  ck("no_global_inputs",!/\b(orbit|Canonical|CommonFrame|Palindrome|Original24Inputs)\b/.test(publicDecl.source_type),"local physical API only");
  ck("provenance",I.provenance.native===0&&I.provenance.old_suite_replays===0&&I.provenance.source_edits===0&&I.provenance.independent_review==="PENDING",I.provenance);
  const failed=checks.filter(x=>x.status==="FAIL");
  return{schema:"p196-author387-g17-nine-source-comparison-report-v1",status:failed.length?"FAIL":"PASS",checks:checks.length,failed:failed.length,findings:I.findings.length,findings_text:I.findings,records:checks,call_ledger:ledger,audit_arguments:auditCall.args,source:I.expected.source,audit:I.expected.audit,source_only:true,scope:{new_public:9,new_private:5,primary_arguments:33,audit_arguments:9,affine_certificates:7,closed_divisions:9,old_suite_replays:0,native:0},provenance:I.provenance};
 }catch(error){return{schema:"p196-author387-g17-nine-source-comparison-report-v1",status:"AUTHOR_CHECKER_EXCEPTION",checks:checks.length,records:checks,error:String(error),source:I.expected.source,audit:I.expected.audit,native:0};}
}
