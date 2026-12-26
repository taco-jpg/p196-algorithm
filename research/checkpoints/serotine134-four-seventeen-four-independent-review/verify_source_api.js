function inspectFour174(I,H) {
 const checks=[]; const ck=(id,pass,detail={})=>checks.push({id,pass:!!pass,detail});
 const decls=text=>{
  const ms=[...text.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_']+)\b/gm)],out={};
  for(let i=0;i<ms.length;i++){
   const start=ms[i].index,end=i+1<ms.length?ms[i+1].index:text.indexOf("\n#print axioms",start);
   const block=text.slice(start,end<0?text.length:end).replace(/\n\/--[\s\S]*?-\//g,"").trimEnd();
   out[ms[i][3]]={private:!!ms[i][1],kind:ms[i][2],block,type:block.slice(ms[i][0].length,block.indexOf(":=")).trim()};
  }return out;
 };
 const S=I.source.content,A=I.audit.content,d=decls(S),donor=decls(I.donor.content);
 for(const [label,r] of Object.entries(I.records)){
  const got=H(r.content);
  ck(label+"_bytes",got.bytes===r.pin.bytes);
  ck(label+"_sha256",got.sha256===r.pin.sha256);
  ck(label+"_git_blob",got.git_blob===r.pin.git_blob);
 }
 const imports=t=>[...t.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 const prints=t=>[...t.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
 ck("source_foundation_only",JSON.stringify(imports(S))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 ck("audit_import_current_module",JSON.stringify(imports(A))===JSON.stringify([I.module]));
 ck("namespace_commands_inside",S.includes("namespace "+I.module+"\n")&&S.trimEnd().endsWith("end "+I.module)&&S.lastIndexOf("#print axioms")<S.lastIndexOf("end "+I.module));
 ck("two_public_fourteen_private",Object.values(d).filter(x=>!x.private).length===2&&Object.values(d).filter(x=>x.private).length===14);
 ck("ordered_public_names",JSON.stringify(Object.entries(d).filter(([,v])=>!v.private).map(([n])=>I.module+"."+n))===JSON.stringify(I.endpoints));
 const examples=[...A.matchAll(/^example\b/gm)];
 ck("exactly_two_full_audit_examples",examples.length===2);
 const full_public_types={},full_expanded_types={},raw_public_types={},raw_audit_types={},audit_applications={},argument_counts=[];
 const args=t=>{
  let i=0;const names=[];
  while(i<t.length){
   while(/\s/.test(t[i]||"")&&i<t.length)i++;
   if(t[i]!=="(")break;
   let start=i++,depth=1;
   while(depth&&i<t.length){if(t[i]==="(")depth++;if(t[i]===")")depth--;i++;}
   const group=t.slice(start+1,i-1);names.push(...group.slice(0,group.indexOf(":")).trim().split(/\s+/));
  }return names;
 };
 for(let i=0;i<I.endpoints.length;i++){
  const ep=I.endpoints[i],short=ep.split(".").pop(),pub=d[short],m=examples[i],assign=A.indexOf(":=",m.index);
  const raw=A.slice(m.index+"example".length,assign),typ=pub.type,atype=raw.trim();
  const app=A.slice(assign+2,A.indexOf("\n#print axioms",assign)).trim();
  const actualArgs=args(typ);
  full_public_types[ep]=typ;full_expanded_types[ep]=atype;raw_audit_types[ep]=raw;
  raw_public_types[ep]=pub.block.slice(("theorem "+short).length,pub.block.indexOf(":="));
  audit_applications[ep]=app;argument_counts.push(actualArgs.length);
  ck("full_type_equality_"+i,typ===atype);
  ck("author_public_map_"+i,I.api.full_public_types[ep]===typ);
  ck("author_audit_map_"+i,I.api.full_expanded_types[ep]===atype);
  ck("exact_argument_list_"+i,JSON.stringify(actualArgs)===JSON.stringify(I.expected_args[i]));
  ck("exact_full_application_"+i,app===ep+" "+actualArgs.join(" "));
 }
 ck("source_commands_full_order",JSON.stringify(prints(S))===JSON.stringify(I.endpoints));
 ck("audit_commands_full_order",JSON.stringify(prints(A))===JSON.stringify(I.endpoints));
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
  ck("source_option_"+o,S.includes("set_option "+o+"\n"));ck("audit_option_"+o,A.includes("set_option "+o+"\n"));
 }
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_holes_or_trust_extensions",!/\b(sorry|admit|axiom|unsafe|native_decide|opaque|extern|implemented_by|run_tac|run_cmd)\b/.test(code));
 ck("no_linter_disabling",!S.includes("linter."));
 const reused=[];
 for(const r of I.reuse.copied_private_declarations){
  const same=d[r.name].block===donor[r.name].block,pin=H(d[r.name].block+"\n\n");
  ck("exact_helper_"+r.name,same);ck("helper_documentary_pin_"+r.name,pin.bytes===r.bytes&&pin.sha256===r.sha256&&pin.git_blob===r.git_blob_sha1);
  reused.push({name:r.name,...pin,exact:same});
 }
 ck("same_actual_time",full_public_types[I.endpoints[1]].includes("Canonical (orbit 196 (k-1)) a W"));
 ck("same_actual_width",full_public_types[I.endpoints[1]].includes("nextWidth (columnSum a W) W = W"));
 ck("actual_positive_time_and_width_guard",full_public_types[I.endpoints[1]].includes("(hk : 0 < k)")&&full_public_types[I.endpoints[1]].includes("(hW : 5 ≤ W)"));
 ck("all_emitted_digits_retained",full_public_types[I.endpoints[1]].includes("∀ i : Nat, i < W → output (columnSum a W) i = d i"));
 ck("all_emitted_columns_retained",full_public_types[I.endpoints[1]].includes("nextColumns (columnSum a W) W i = columnSum d W i)"));
 ck("same_reflected_parameter",full_public_types[I.endpoints[1]].includes("carry (columnSum a W) (W-4) = b"));
 ck("actual_digit_uniqueness_api",d.actual196_four_seventeen_four_incoming_profile.block.includes("canonical_next_no_overflow")&&d.actual196_four_seventeen_four_incoming_profile.block.includes("value_injective"));
 const x=9,lo=1,hi=0,y=9,a=1,b=0;
 const cell={x,lo,hi,y,a,b,coefficient_bound:x<=18,low_bound:a<=1,high_bound:b<=1,forward_quotient:a===Math.floor((x+lo)/10),backward_quotient:hi===Math.floor((x+b)/10),emission:y+10*(a+hi)===2*x+lo+b,claimed_conclusion:x===4&&a===0&&b===0};
 ck("fixed_scalar_counterexample_satisfies_all_premises",Object.entries(cell).filter(([,v])=>typeof v==="boolean").filter(([k])=>k!=="claimed_conclusion").every(([,v])=>v));
 ck("current_ng_1_0_9_claim_holds_at_fixed_input",cell.claimed_conclusion,{expected_for_valid_source:true,actual:false,blocker:"Omitted x=9,a=1,b=0 arm"});
 const q=[2,8,12,9,0,9,12,8,2],L=q.length,c=[0],digits=[];
 for(let i=0;i<L;i++){digits.push((q[i]+c[i])%10);c.push(Math.floor((q[i]+c[i])/10));}
 const next=digits.map((v,i)=>v+digits[L-1-i]);
 const admissible={positive_width:L>0,positive_outer:q[0]>0,bounded:q.every(v=>v<=18),symmetric:q.every((v,i)=>v===q[L-1-i]),even_center:q.every((v,i)=>i!==L-1-i||v%2===0)};
 ck("single_fixed_row_admissible",Object.values(admissible).every(Boolean));
 ck("single_fixed_row_nongrowing",c[L]===0);
 ck("single_fixed_row_exact_target",JSON.stringify(next.slice(0,4))===JSON.stringify([4,17,4,9]));
 ck("single_fixed_row_exposes_same_missing_arm",q[3]===9&&c[4]===1&&c[L-4]===0);
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,full_public_types,full_expanded_types,raw_public_types,raw_audit_types,audit_applications,argument_counts,reused,scalar_counterexample:cell,row_counterexample:{q,L,carry:c,digits,nextColumns:next,admissible,low_0_to_4:c.slice(0,5),high_0_to_4:Array.from({length:5},(_,i)=>c[L-i])},claim:"One explicitly supplied row and one scalar instance were checked. No search or enumeration was performed."};
}
