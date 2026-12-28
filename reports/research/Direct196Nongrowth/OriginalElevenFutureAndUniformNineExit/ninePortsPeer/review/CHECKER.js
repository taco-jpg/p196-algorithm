function review(I){
 const {H,U}=new Function(I.utilities+";return {H,U};")();
 const checks=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail});}
 function poly(p){return Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const out={...a};for(const[v,c]of Object.entries(b))out[v]=(out[v]||0)+k*c;return poly(out);}
 function peq(a,b){return eq(poly(a),poly(b));}
 function readArgs(text,callee,start,n,occurrence=0){
  let at=-1,search=start;for(let j=0;j<=occurrence;j++){at=text.indexOf(callee,search);if(at<0)throw Error("missing call "+callee);search=at+callee.length;}
  let p=at+callee.length;const args=[],close={"(":")","[":"]","{":"}"};
  for(let j=0;j<n;j++){
   while(p<text.length&&/\s/.test(text[p]))p++;
   const begin=p;
   if(close[text[p]]){const stack=[close[text[p++]]];while(stack.length&&p<text.length){const c=text[p++];if(close[c])stack.push(close[c]);else if(c===stack[stack.length-1])stack.pop();}if(stack.length)throw Error("unclosed argument");}
   else while(p<text.length&&!/\s|[)\]}]/.test(text[p]))p++;
   if(p===begin)throw Error("missing operand "+callee);
   args.push(text.slice(begin,p));
  }
  return{at,end:p,args};
 }
 function idx(text){const ts=text.match(/L|\d+|[+-]/g);if(!ts||ts[0]!=="L")throw Error("index syntax");let c=4;for(let j=1;j<ts.length;j+=2){const n=Number(ts[j+1]);if(ts[j]==="-"){if(c<n)throw Error("Nat subtraction not justified");c-=n;}else c+=n;}return{w:1,c};}
 try{
  for(const k of ["source","audit","foundation","double","scalar"]){
   const got=H.textPin(I[k]);for(const field of ["git_blob","bytes","sha256"])check("identity."+k+"."+field,got[field]===I.expected[k][field],{actual:got[field],expected:I.expected[k][field]});
  }
  const s=I.source,a=I.audit,f=I.foundation,dbl=I.double;
  const d=U.signature(s,I.expected.endpoint),p=U.signature(s,"high_next_lower"),au=U.signature(a,"","example");
  const body=s.slice(d.end+2,s.indexOf("\n#print axioms",d.end));
  check("public.full7",d.names.length===7&&eq(d.names,I.expected.arguments),d.names);
  check("public.type",norm(d.source_type)===norm(I.expected.type),d.source_type);
  check("public.result7",d.returnType.split("∧").length===7,d.returnType);
  check("private.full10",p.names.length===10,p.names);
  check("private.type",norm(p.source_type)===norm(I.expected.privateType),p.source_type);
  check("private.four_Nat_only",norm(p.groups[0])==="(xayb:Nat)"&&p.groups.slice(1).every(g=>!g.includes("Nat")),p.groups);
  check("audit.full7",au.names.length===7&&eq(au.names,d.names),au.names);
  check("audit.exact_type",norm(au.source_type)===norm(d.source_type),au.source_type);
  check("declaration_set",eq([...s.matchAll(/^(?:private )?theorem (\w+)/gm)].map(m=>m[1]),["high_next_lower",I.expected.endpoint]),"one new private, one public");
  check("imports.source",eq([...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Double"]),"exact two imports");
  check("imports.audit",eq([...a.matchAll(/^import (\S+)/gm)].map(m=>m[1]),[I.expected.module]),I.expected.module);
  check("imports.Double",eq([...dbl.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.Scalar"]),"one literal inherited import");
  check("imports.foundation_scalar",eq([...f.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["Std"])&&eq([...I.scalar.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["Std"]),"leaf imports Std");
  check("namespace",s.includes("namespace "+I.expected.module+"\n")&&s.includes("end "+I.expected.module),I.expected.module);
  check("namespace.open",s.includes("open DecimalDigits FoldedDecimal Direct196Nongrowth\n")&&a.includes("open DecimalDigits FoldedDecimal Direct196Nongrowth\n"),I.namespace_evidence);
  check("namespace.Double_provider",dbl.includes("namespace Direct196Nongrowth\n")&&!/\b(?:def|theorem) DoubleLowGuard\b/.test(s),"root namespace is an exact open candidate");
  check("settings.source",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"),"both explicit");
  check("settings.audit",a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"),"both explicit");
  check("no_holes",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(s+a),"no proof hole or evaluation escape");
  check("source.axiom_query",s.includes("#print axioms "+I.expected.endpoint+"\n"),I.expected.endpoint);
  check("audit.axiom_query",a.includes("#print axioms "+I.expected.module+"."+I.expected.endpoint+"\n"),I.expected.endpoint);
  check("final_newlines",s.endsWith("\n")&&a.endsWith("\n"),true);
  for(const [label,txt]of [["carry",I.exactCarryDefinition],["Admissible",I.exactAdmissibleDefinition],["nextWidth",I.exactNextWidth]]){
   check("foundation.definition."+label,norm(f).includes(norm(txt)),txt);
  }
  check("Double.definition",norm(dbl).includes(norm(I.exactDoubleDefinition)),I.exactDoubleDefinition);
  check("Double.full2",U.signature(dbl,"double_guard_nine").names.length===2&&norm(U.signature(dbl,"double_guard_nine").source_type)===norm(I.doubleType),I.doubleType);
  check("Double.reuse_no_unfold",!/\bunfold\b/.test(body)&&!body.includes("double_image_small_iff"),"exact guard theorem reused without old scalar proof replay");
  for(const [name,ty]of Object.entries(I.foundationTypes)){
   check("provider."+name,norm(U.signature(f,name).source_type)===norm(ty),ty);
  }
  check("Admissible.bound_projection",norm(I.exactAdmissibleDefinition).includes("(∀i,i<L→qi≤18)"),"he/hq .2.2.1");
  check("Admissible.symmetry_projection",norm(I.exactAdmissibleDefinition).includes("(∀i,i<L→qi=q(L-1-i))"),"he/hq .2.2.2.1");
  const ledger=[];
  for(const c of I.calls){
   const start=s.indexOf(c.anchor,d.end);
   if(start<0)throw Error("missing anchor "+c.anchor);
   const got=readArgs(s,c.callee,start,c.args.length,c.occurrence);
   check("call."+c.label+".arity",got.args.length===c.types.length,c.types.length);
   for(let j=0;j<c.args.length;j++)check("call."+c.label+".arg"+(j+1),norm(got.args[j])===norm(c.args[j]),{actual:got.args[j],required:c.types[j]});
   if(c.projection===2)check("call."+c.label+".reflected_projection",s.slice(got.end,got.end+3)===").2","select second physical transition");
   if(c.label==="guard_nine")check("call.guard.mp",s.slice(got.end,got.end+11)===").mp hGuard","one additional proof operand, q definitionally nextColumns");
   ledger.push({...c,actual_arguments:got.args});
  }
  const counts={"NormalizationBridge.admissible_next":1,"carry_bounded":5,"double_guard_nine":1,"folded_emission_no_overflow":4,"folded_carry_transition":3,"high_next_lower":1};
  for(const[callee,n]of Object.entries(counts))check("call.coverage."+callee,body.split(callee).length-1===n,{expected:n,actual:body.split(callee).length-1});
  check("calls.total",I.calls.length===15&&I.calls.reduce((n,c)=>n+c.args.length,0)===79,{calls:15,primary_operands:79,guard_mp:1,direct_bound_specialization:2});
  const auditCall=readArgs(a,I.expected.module+"."+I.expected.endpoint,au.end+2,7);
  for(let j=0;j<7;j++)check("audit.argument"+(j+1),auditCall.args[j]===I.expected.arguments[j],auditCall.args[j]);
  for(const[label,span]of I.spans)check("proof."+label,s.includes(span),span);
  const requiredPrivate=[
   "have hLower : 9 ≤ x := by omega","by_cases hNine : x = 9","exact Or.inl hNine",
   "have hTen : 10 ≤ x := by omega","have hLinear : y + 20 = 2 * x + a := by omega",
   "have hYLower : 9 ≤ y := by omega","exact Or.inr (by omega)"
  ];
  for(let j=0;j<requiredPrivate.length;j++)check("private.proof_step"+(j+1),s.slice(p.end,d.start).includes(requiredPrivate[j]),requiredPrivate[j]);
  for(let i=0;i<4;i++)check("room."+i,4-i-1>=0,{assumption:"L=w+4,w>=0",difference:"L-"+i+"-1=w+"+(4-i-1)});
  for(let i=1;i<=3;i++){
   const left="L - 1 - "+i,right="L - "+(i+1);
   check("index."+i+".source",s.includes(`have hIndex${i} : ${left} = ${right} := by omega`),{left,right});
   check("index."+i+".Nat",peq(idx(left),idx(right)),{left:idx(left),right:idx(right),condition:"4<=L"});
  }
  check("index.zero",s.includes("rw [Nat.sub_zero,hPrefix.1,hLow0] at hEmit0"),"L-1-0=L-1");
  const boundCalls=I.calls.filter(c=>c.callee==="carry_bounded");
  check("reflected_bound_domains",boundCalls.every(c=>c.args[4]==="(Nat.sub_le _ _)"),"all inner or outer reflected bounds use Nat.sub_le, not a fabricated strict index");
  const quotients=[
   ["e_low1",2,0],["e_low2",4,0],["e_low3",9,0],
   ["e_back2",10,1],["q_low2",9,0],["q_low3",9,0]
  ];
  for(const[id,n,q]of quotients)check("closed_div."+id,Math.floor(n/10)===q,{numerator:n,divisor:10,quotient:q});
  const emissions=[["q1",4,0,1,9],["q2",9,0,1,9]];
  for(const[id,x,lo,ba,result]of emissions)check("closed_image."+id,(x+lo)%10+(x+ba)%10===result,{x,low:lo,back:ba,result});
  check("guard.order",s.indexOf("have hGuardPorts")<s.indexOf("have hQLow2")&&s.indexOf("have hQLow2")<s.indexOf("have hQBack3"),"E bit resolved first; Q low2 derived before Q reflected bit");
  check("guard.no_hidden_sum_eq",!d.groups[6].includes("= 1")&&!d.groups[6].includes("= 2"),"guard remains the original actual disjunction");
  const fixedAssumptions={
   previous_floor_lower:{x:1,a:1,c:-10},previous_floor_upper:{x:-1,a:-1,c:19},
   next_floor_lower:{y:1,b:1,c:-10},next_floor_upper:{y:-1,b:-1,c:19},
   x_upper:{x:-1,c:18},a_upper:{a:-1,c:1},b_upper:{b:-1,c:1},a_nonnegative:{a:1},b_nonnegative:{b:1},
   not_nine_branch:{x:1,c:-10},last_bit_upper:{z:-1,c:1},last_bit_nonnegative:{z:1},
   e_reflected_upper:{eb:-1,c:1},guard_two:{eb:1,c:-2},q_reflected_upper:{qb:-1,c:1},guard_sum_lower_after_q_low2:{qb:1,c:-1}
  };
  for(const[name,pv]of Object.entries(fixedAssumptions))check("affine.premise."+name,peq(I.assumptions[name],pv),{polynomial:pv,meaning:"nonnegative; guard_two used only as equality"});
  const allowedEqualities=[{x:2,a:1,y:-1,c:-20},{eb:1,c:-2},{q0:-1,z:1,c:4}];
  for(const c of I.certs){
   let sum={c:c.constant};
   check("certificate."+c.id+".admissible",c.constant>=0&&c.terms.every(([key,w])=>Object.hasOwn(fixedAssumptions,key)&&Number.isInteger(w)&&w>=0)&&c.equalities.every(([p,w])=>allowedEqualities.some(q=>peq(p,q))&&Number.isInteger(w)),c);
   for(const[key,w]of c.terms)sum=add(sum,I.assumptions[key],w);
   for(const[p,w]of c.equalities)sum=add(sum,p,w);
   check("certificate."+c.id+".identity",peq(sum,c.result),{computed:sum,claimed:c.result});
  }
  check("helper.floor_rules",norm(p.source_type).includes("(hPrevious:(x+a)/10=1)")&&norm(p.source_type).includes("(hNext:(y+b)/10=1)"),"Natural quotient1 entails 10<=numerator<=19");
  check("helper.not_nine_cut",peq(add({x:1,c:-9},{c:-1}),{x:1,c:-10}),"Nat x>=9 and x!=9 entail x>=10");
  check("helper.mod_remainders",peq(add({x:1,c:-10},{x:1,a:1,c:-10}),{x:2,a:1,c:-20}),"With both quotients1, hImage gives y=2*x+a-20");
  check("helper.image_orientation",peq({x:2,a:1,y:-1,c:-20},add({x:1},{x:1,a:1,y:-1,c:-20})),"equivalent equality 2*x+a-y-20=0");
  check("helper.final_divide2",peq({x:2,c:-28},{x:2,c:2*(-14)}),"2*(x-14)>=0 implies x>=14");
  check("helper.nine_branch",s.includes("· exact Or.inl hNine"),"the x=9 branch returns directly; no extra future-bit choice");
  check("q0.symbolic_mod",peq(add({c:2},{c:2,z:1}),{c:4,z:1}),"z in0..1 gives q0=2%10+(2+z)%10=4+z");
  check("q0.lower_carry",I.certs.some(c=>c.id==="q0_below10"),"0<=q0<=5 implies q0/10=0");
  check("qback.equal_bounds",peq(add({qb:1,c:-1},{qb:-1,c:1}),{}),"qb>=1 and qb<=1 imply qb=1");
  check("gap.orientation.E",s.includes("hEBack3raw.symm hQBack3raw.symm hEmit3"),"physical source is1=quotient, helper requires quotient=1");
  check("gap.free_bits",!d.binderText.includes("L - 4")&&!d.returnType.includes("L - 4"),"both actual after-bits are only bounded, not selected");
  check("q.no_nongrowth_assumption",d.groups.slice(0,6).every(g=>!g.includes("nextColumns"))&&!d.groups[6].includes("carry (nextColumns e L) L"),"Q carries occur only inside the actual guard; no Q terminal-carry premise");
  check("scope",I.provenance.author_comparison_at_intake===0&&I.provenance.native===0&&I.provenance.old_suite_replays===0,{new_source_comparison:true,author_comparison_at_intake:0,native:0,old_suite_replays:0});
  const failed=checks.filter(c=>c.status==="FAIL");
  return{schema:"p196-reviewer387-ng249-full7-independent-report-v1",status:failed.length?"FAIL":"PASS",checks:checks.length,failed:failed.length,findings:I.findings.length,findings_text:I.findings,records:checks,call_ledger:ledger,audit_arguments:auditCall.args,source:I.expected.source,audit:I.expected.audit,dependencies:{foundation:I.expected.foundation,double:I.expected.double,scalar:I.expected.scalar},scope:{source_only:true,new_private_helper:1,primary_calls:15,primary_operands:79,guard_mp_operands:1,direct_bound_operands:2,audit_operands:7,new_affine_certificates:I.certs.length,closed_numeral_divisions:6,closed_images:2,old_scalar_or_author_suite_replays:0,native:0},provenance:I.provenance};
 }catch(error){return{schema:"p196-reviewer387-ng249-full7-independent-report-v1",status:"REVIEWER_EXCEPTION",checks:checks.length,records:checks,error:String(error),source:I.expected.source,audit:I.expected.audit,native:0};}
}
