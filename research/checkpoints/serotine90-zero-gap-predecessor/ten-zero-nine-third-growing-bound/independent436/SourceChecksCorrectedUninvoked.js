function compareTenZeroNineThirdPeer436(inputWrapper,U) {
 const checks=[],norm=s=>s.replace(/\s+/g," ").trim(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const need=(v,m)=>{if(!v)throw Error(m)};
 const identity=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));need(r.bytes===w.record.bytes&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256,"whole body "+w.record.computed_git_blob)};
 const group=(name,fn)=>{try{checks.push({name,pass:true,detail:fn()})}catch(e){checks.push({name,pass:false,error:String(e.message||e)})}};
 try{
  const I=JSON.parse(inputWrapper.body),A=JSON.parse(I.author_input.body),P=Object.fromEntries(A.bodies.map(w=>[w.record.computed_git_blob,w]));
  const at=id=>{need(!!P[id],"missing direct body "+id);return P[id]};
  const S=at("adda35fd0bf8c807a19bd9816bad661dc184857f").body,T=at("3e064aba3522545fd1e8823b806739774bc6f15e").body;
  const Old=at("ca47277319a5cad919cdfaac1d6663846da5b0d6").body;
  const donor=at("a84482c676a766243dc33c533b774f435ab010f4").body;
  const F=at("8a865176625283648a8a20dd2411ed77670eb0a2").body;
  const PP=at("bddb63494cb05566e4013ecc37bb0ad00c35c7d6").body;
  const parse=Function(I.supplements.parser.body+";return parseDH16Declaration;")();
  const audit=Function(I.supplements.audit_parser.body+";return parseZeroSixteenAudits437;")();
  const names=["growing_ten_zero_nine_third_le_ten","numeric_ten_zero_nine_eleven_nongrowing"],args=[["q","N","hq","hN","hGrow","h0","h1"],["n","t","hn","ht","m","l","M","L","hm","hl","hL","hWord"]];
  group("fixed complete input and selected pair",()=>{
   identity(inputWrapper);identity(I.author_input);for(const w of A.bodies)identity(w);for(const w of Object.values(I.supplements))identity(w);
   need(A.bodies.length===9,"nine original direct bodies");
   need(I.selected.source.computed_git_blob==="adda35fd0bf8c807a19bd9816bad661dc184857f"&&I.selected.audit.computed_git_blob==="3e064aba3522545fd1e8823b806739774bc6f15e","fixed pair");
   return {author_direct_bodies:9,supplement_bodies:Object.keys(I.supplements).length};
  });
  group("unchanged full raw7 and canonical12 imported interfaces",()=>{
   const ds=names.map(n=>parse(S,n)),olds=names.map(n=>parse(Old,n)),aa=audit(T);need(aa.length===2,"two full examples");
   for(let k=0;k<2;k++){
    need(eq(ds[k].args,args[k])&&eq(aa[k].args,args[k]),"ordered arguments "+k);
    need(norm(ds[k].header)===norm(olds[k].header)&&norm(ds[k].result)===norm(olds[k].result),"unchanged public type "+k);
    need(norm(ds[k].header)===norm(aa[k].header)&&norm(ds[k].result)===norm(aa[k].result),"complete audit type "+k);
    need(norm(aa[k].proof)==="P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound."+names[k]+" "+args[k].join(" "),"ordered full application "+k);
    need(T.includes("#print axioms P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound."+names[k]),"public audit query "+k);
   }
   return {full_arities:[7,12],unchanged_public_types:true,unchanged_audit:true};
  });
  group("five literal adapters and direct Foundation APIs",()=>{
   const ns=["fringe_carry_equations","fringe_growing_equation","canonical_next_map","one_step_clock","bit_one"];
   for(const n of ns)need(n==="canonical_next_map" ? norm(parse(S,n).declaration)===norm(parse(donor,n).declaration) : parse(S,n).declaration===parse(donor,n).declaration,"literal copy "+n);
   need(eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"sole source import");
   need(PP.includes("import P196.Foundations.LychrelDigitSums"),"canonical Foundation provider");
   need(norm(F).includes("theorem column_equation (q : Nat → Nat) (i : Nat) : output q i + 10 * carry q (i + 1) = q i + carry q i"),"exact ordinary column equation");
   need(norm(F).includes("theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9"),"exact ordinary output bound");
   need(S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"required namespaces");
   return {literal_adapters:5,provider_reexecution:false};
  });
  group("coefficient bit and affine helper prerequisites",()=>{
   const coeff=["scalar_ten_head","scalar_zero_second","scalar_nine_second"];
   for(const n of coeff){const h=parse(S,n).header;need(h.includes("x ≤ 18")&&h.includes("c ≤ 1"),"explicit coefficient/carry "+n);if(n!=="scalar_ten_head")need(h.includes("b ≤ 1"),"reflected bit "+n);}
   const zero=norm(parse(S,"affine_zero_third").header),nine=norm(parse(S,"affine_nine_third").header);
   need(zero.includes("y+10*(c+1)=x+10+1+b")&&zero.includes("z+10*c=x+1")&&zero.includes("b≤1")&&zero.includes("z≤9"),"zero third inlets");
   need(nine.includes("y+10*(c+1)=x+9+0+1")&&nine.includes("z+10*c=x+0")&&nine.includes("z≤9"),"nine third inlets");
   need(parse(S,"scalar_terminal_nine").header.includes("b≤1"),"terminal bit bound");
   need([...S.matchAll(/^private theorem /gm)].length===13,"complete private count");
   const m=JSON.parse(I.supplements.manual_review.body);need(m.helper_assessments.length===8&&m.max_affine_nat_parameters===5,"all eight new helper assessments");
   return {coefficient_helpers:3,max_coefficient_Nat:3,affine_helpers:3,max_affine_Nat:5,other_new_helpers:2,scalar_execution:0};
  });
  group("raw same-row third bound and boundary domains",()=>{
   const d=parse(S,names[0]),pr=norm(d.proof);
   need(d.header.includes("(hN : 3 ≤ N)")&&norm(d.result)==="nextColumns q N 2 ≤ 10","raw full bound");
   for(const s of ["have hColumn := column_equation q 2","have hOutput := output_bounded q 2","scalar_terminal_nine (backCarry q N 1) (hBit 1) hStep0","affine_second 0 (q 1) (carry q 2) hEq1","affine_second 9 (q 1) (carry q 2) hEq1","affine_zero_third (q 2) (carry q 3) (backCarry q N 2) (nextColumns q N 2) (output q 2) hEq2 hColumn (hBit 2) hOutput","affine_nine_third (q 2) (carry q 3) (nextColumns q N 2) (output q 2) hEq2 hColumn hOutput"])need(pr.includes(s),"actual branch binding "+s);
   need(pr.includes("(hq.2.2.1 1 (hIndex 1 (by decide))) (hLow 2 (by decide)) (hBit 2) he hStep1"),"actual second coefficient bounds");
   need(pr.includes("Nat.le_trans hi hN")&&pr.includes("(Nat.sub_le N i)"),"ordinary and reflected domains");
   need(!/\bnative_decide\b|\binterval_cases\b|\bdecide\s+\+native\b/.test(d.proof),"no target enumeration/native");
   return {raw_N_minimum:3,same_q_at_column2:true,third_coefficient_enumeration:0,both_second_output_phases:true};
  });
  group("canonical t1 width contradiction and complete SAME map",()=>{
   const d=parse(S,names[1]),pr=norm(d.proof),h=norm(d.header),r=norm(d.result);
   need(h.includes("(ht : 1≤t)")&&h.includes("Canonical (orbit n (t-1)) m M")&&h.includes("Canonical (orbit n t) l L"),"same supplied witnesses");
   for(const s of ["h0.symm.trans (hSym.trans h2)","canonical_next_map n (t-1) m l M L hm hlNext","input_width_three (columnSum m M) M L hWidth hL4","(columnSum m M) M hmA hM3 hGrow hOut0 hOut1","rw [hOut2] at hThird","exact False.elim ((by decide : ¬ (11≤10)) hThird)","simpa only [nextWidth,hZero,if_pos] using hWidth"])need(pr.includes(s),"canonical binding "+s);
   need(r==="4≤L ∧ 4≤M ∧ carry (columnSum m M) M=0 ∧ M=L ∧ nextWidth (columnSum m M) M=L ∧ (∀ i, i<L → nextColumns (columnSum m M) M i=columnSum l L i)","whole canonical result");
   return {earliest_time:1,current_width:">=4",predecessor_width:">=4",same_supplied_witnesses:true,terminal:0,equal_width:true,full_map:true};
  });
  group("exact preventive forward and reverse textual refinement",()=>{
   const R=JSON.parse(at("109de772e6f3c2ffae13a1c29f21f1585051e900").body);
   need(R.original_source_body===Old&&R.selected_source_body===S,"both complete source states");
   need(R.edits.length===10&&R.name_edits.length===3,"exact recorded spans");
   const edits=[...R.edits,...R.name_edits.map(x=>[x.before,x.after])];
   let f=Old;for(const [before,after] of edits){need(f.split(before).length===2,"unique forward span");f=f.replace(before,after)}need(f===S,"exact forward selected source");
   let b=S;for(const [before,after] of [...edits].reverse()){need(b.split(after).length===2,"unique reverse span");b=b.replace(after,before)}need(b===Old,"exact reverse original source");
   need(R.new_native_execution===0&&R.existing_target_native_failures===0&&R.all_public_types_unchanged===true,"preventive target qualification");
   return {textual_edits:13,forward_exact:true,reverse_exact:true,observed_O_target_failure:false};
  });
  group("author evidence and independent source-only history",()=>{
   const ar=JSON.parse(I.supplements.author_review.body),ac=JSON.parse(I.supplements.author_checks.body);
   need(ar.first_comparison.pass===8&&ar.first_comparison.total===8&&ar.first_comparison.scalar_assignments===192,"held author first outcome");
   need(ac.pass===8&&ac.total===8&&ac.new_scalar_assignments===192,"whole author checks");
   need(ar.new_native_execution===0&&ar.native==="PENDING","frozen native status");
   need(JSON.parse(I.supplements.manual_review.body).topics.length===14,"complete manual topics");
   need(!/\b(?:sorry|admit|native_decide)\b|^axiom /m.test(S+"\n"+T),"no unproved/native declaration");
   return {author_first_pass:"8/8",author_scalar192_replayed:false,manual_topics:14,comparison_replay:0,native:0};
  });
  const passed=checks.filter(x=>x.pass).length;
  return {schema:"p196-ten-zero-nine-third-independent436-checks-v1",status:passed===checks.length?"PASS":"FAIL",input:inputWrapper.record,source:I.selected.source,audit:I.selected.audit,total:checks.length,passed,failed:checks.length-passed,checks,native:0,scalar_execution:0,inverse_enumeration:0,rank_propagation:0,ancestor_replay:0,qualification:"One new source/API/text comparison only; not Lean compilation or proof execution."};
 }catch(e){return {schema:"p196-ten-zero-nine-third-independent436-checks-v1",status:"ERROR",input:inputWrapper.record,checks,total:checks.length,passed:checks.filter(x=>x.pass).length,error:String(e.message||e),native:0};}
}
