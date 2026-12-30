function checkTwoThreeFuture(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[];
 const ck=(id,b)=>{if(!b)throw Error(id);checks.push({id,status:"PASS"});},canon=x=>T.strip(x).replace(/\s+/g,"");
 const s=input.source,a=input.audit,m=input.metadata,name=m.name;
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 const sig=U.signature(s,name),ss=U.signature(s,m.scalar_name);
 ck("public.full28",sig.names.length===28);ck("scalar.full32",ss.names.length===32);
 ck("public.arguments.literal",JSON.stringify(sig.names)===JSON.stringify(m.arguments));
 ck("audit.full_domain_and_result",a.includes(sig.header.replace("theorem "+name,"example")));
 ck("audit.complete_application",a.includes("exact "+m.module+"."+name+" "+sig.names.join(" ")));
 ck("audit.axioms",a.includes("#print axioms "+m.module+"."+name));
 ck("source.import_only_foundation",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 ck("public.no_added_global_witness",!/\borbit196\b|\bCanonical\b|\bPalindrome\b/.test(sig.header));
 ck("public.same_admissible_width",sig.header.includes("(hd : Admissible N d) (hu : Admissible N u)")&&sig.header.includes("(hr : Admissible N r) (hq : Admissible N q)"));
 ck("public.exact_room",sig.header.includes("(hi0 : 0<i) (hi : i<N)"));
 ck("public.exact_predecessor",sig.header.includes("(hQPrev : q (i-1)=10) (hQBackPrev : backCarry q N (i-1)=1)"));
 ck("public.exact_guards",sig.header.includes("(hSmall : s i≤4) (hNotThree : s i≠3)"));
 ck("public.exact_current_choices",sig.header.includes("(hD : d i=2 ∨ d i=3)"));
 for(const n of m.private_reuse.names)ck("private.literal."+n,U.decl(s,n)===U.decl(input.helperParent,n));
 const physical=ss.returnType.replace(/\b(qbn|dn|un|rn|qn|db|ub|rb|qb|d|u|r|q|s)\b/g,x=>"("+m.variable_substitution[x]+")");
 ck("public.result_scalar_substitution",canon(physical)===canon(sig.returnType));
 const fields=T.split(T.strip(ss.returnType),"∧");ck("result.common_fields",fields.length===4&&fields.slice(0,3).map(canon).join(";")==="dn=0;un=0;rn=1");
 const branches=T.split(T.strip(fields[3]),"∨");ck("result.two_D_cases",branches.length===2);
 const two=T.split(T.strip(branches[0]),"∧"),three=T.split(T.strip(branches[1]),"∧");
 ck("D2.common",two.slice(0,3).map(canon).join(";")==="d=2;qn=0;qb=0");
 ck("D3.common",three.slice(0,2).map(canon).join(";")==="d=3;qn=1");
 const r2=T.split(T.strip(two[3]),"∨"),r3=T.split(T.strip(three[2]),"∨");ck("seven.rows",r2.length===3&&r3.length===4);
 for(const[d,rows]of[[2,r2],[3,r3]])for(let i=0;i<rows.length;i++){const expected=input.rows.filter(r=>r.d===d)[i];ck("D"+d+".row"+i,canon(rows[i])===canon(expected.target));}
 const body=U.decl(s,name).slice(U.decl(s,name).indexOf(":= by"));
 ck("public.scalar_application",body.includes("apply narrow_two_three_ten_small_future (d i) (u i) (r i) (q i) (s i)\n    (carry d (i+1)) (carry u (i+1)) (carry r (i+1)) (carry q (i+1))\n    (backCarry d N (i+1)) (backCarry u N (i+1)) (backCarry r N (i+1))\n    (backCarry q N i) (backCarry q N (i+1))"));
 ck("public.scalar_proof_arguments",body.match(/^  · /gm).length===18);
 for(const term of["hDCol.2.2.2.2.1","hUCol.2.2.2.2.1","hRCol.2.2.2.2.1","hQCol.2.2.2.1","hQCol.2.2.2.2.1"])ck("public.bit_projection."+term,body.includes("exact "+term));
 for(const [column,low]of[["hDCol","hLow.1"],["hUCol","hLow.2.1"],["hRCol","hLow.2.2.1"],["hQCol","hLow.2.2.2"]])ck("public.low_bounds."+column,body.includes("And.intro "+column+".2.2.2.2.2.1 "+column+".2.2.2.2.2.2.1")&&body.includes(low));
 ck("public.growing_normalization",body.includes("growing_balance q N i hq hi0 hi hQG")&&body.includes("simpa only [hQPrev,hQBackPrev,hLow.2.2.2] using hQMap"));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("no_holes_or_unjustified_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
 ck("linear.completed_PASS",input.linear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&input.linear.checks===941&&input.linear.implications===26&&input.linear.clauses===920);
 ck("linear.case_count",input.linearInput.cases.length===26);
 const initial=new Set(ss.groups.slice(1).filter(g=>!g.startsWith("(_hNotThree")).flatMap(g=>T.split(g.slice(g.indexOf(":")+1,-1).trim(),"∧")).map(canon));
 const global=new Set(initial),br={2:new Set(),3:new Set()};
 for(const c of input.linearInput.cases){const d=c.id.startsWith("D2_")?2:c.id.startsWith("D3_")?3:null,known=new Set([...global,...(d?br[d]:[])]);
  if(d)known.add("d="+d);if(/complete_row/.test(c.id)){const row=input.rows.find(r=>"D"+r.d+"_S"+r.s+"_complete_row"===c.id);known.add("s="+row.s);}
  for(const p of c.positive)ck("linear.premise."+c.id+"."+canon(p),known.has(canon(p)));
  for(const f of T.split(T.strip(c.target),"∧"))(d?br[d]:global).add(canon(f));
 }
 return{schema:"p196-two-three-future-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,checks,source:m.source,audit:m.audit,public_arity:28,scalar_arity:32,mathematical_linear:input.linear,linear_report:input.linearReportPin,old_private_proofs_reused:4,native_calls:0,global_claim:false};
}