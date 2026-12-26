
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}

function fixedPrefix(g,outputs) {
 let positions=0;
 let rows=[];
 for(let x=1;x<=18;x++)for(let h=0;h<=1;h++){
  positions++;
  if(Math.floor((x+h)/10)!==g)continue;
  const y=g===1?1+(x%10):(x%10)+((x+h)%10);
  if(y!==outputs[0])continue;
  rows.push({coefficients:[x],low:[0,Math.floor(x/10)],high:[g,h]});
 }
 const stages=[{column:0,output:outputs[0],rows:JSON.parse(JSON.stringify(rows))}];
 for(let i=1;i<outputs.length;i++){
  const next=[];
  for(const r of rows)for(let x=0;x<=18;x++)for(let h=0;h<=1;h++){
   positions++;
   const lo=r.low[i],hi=r.high[i];
   if(Math.floor((x+h)/10)!==hi)continue;
   const delayed=g===1?(r.coefficients[i-1]+hi)%10:(x+h)%10;
   if((x+lo)%10+delayed!==outputs[i])continue;
   next.push({coefficients:[...r.coefficients,x],low:[...r.low,Math.floor((x+lo)/10)],high:[...r.high,h]});
  }
  rows=next;
  stages.push({column:i,output:outputs[i],rows:JSON.parse(JSON.stringify(rows))});
 }
 return {clock:g,outputs,positions,stages,final:rows};
}

function verifyTenFiveZeroEighteen(input) {
 const checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const count=(s,t)=>s.split(t).length-1;
 const check=(name,pass,details={})=>{checks.push({name,pass:!!pass,details});if(!pass)throw Error("Author check failed: "+name);};
 const api=JSON.parse(input.api_text),types=JSON.parse(input.types_text),inv=JSON.parse(input.inverse_text);
 const moduleG="P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroEighteenFourIncoming";
 const moduleN="P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming";
 check("all immutable inputs match their Git identities",
   Object.entries(input.pins).every(([key,pin])=>gitBlob(input[({api:"api_text",types:"types_text",inverse:"inverse_text",novelty:"novelty_text"})[key]||key])===pin));
 check("both complete source modules use the declared namespace",
   input.generic.includes("namespace "+moduleG+"\n")&&input.generic.endsWith("end "+moduleG+"\n")&&
   input.numeric.includes("namespace "+moduleN+"\n")&&input.numeric.endsWith("end "+moduleN+"\n"));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("exact existing-result and fresh dependency imports",
   eq(imports(input.generic),["P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes","P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"])&&
   eq(imports(input.numeric),[moduleG]));
 check("existing growing10/5/0 theorem is invoked once and not copied",
   count(input.generic,"growing_ten_five_zero_impossible q L")===1&&
   !input.generic.includes("theorem growing_ten_five_zero_impossible"));
 check("existing growing5/2 theorem is invoked once and not copied",
   count(input.generic,"growing_five_two_impossible q L")===1&&
   !input.generic.includes("theorem growing_five_two_impossible"));
 check("all six complete creations invert exactly",
   inv.files.length===6&&inv.total_stages===6&&inv.files.every(f=>{
    if(f.stages.length!==1||f.before!==""||f.stages[0].position!==0||f.stages[0].from!=="")return false;
    const forward=f.before.slice(0,0)+f.stages[0].to+f.before.slice(0);
    const backward=forward.slice(0,0)+f.stages[0].from+forward.slice(f.stages[0].to.length);
    return forward===f.after&&backward===f.before&&gitBlob(f.before)===f.before_git_blob&&gitBlob(f.after)===f.after_git_blob&&
      f.stages[0].before_git_blob===f.before_git_blob&&f.stages[0].after_git_blob===f.after_git_blob&&
      utf8(f.after).length===f.after_bytes;
   }));
 check("creation identities bind both sources full API types and both audits",
   eq(inv.files.map(f=>f.after_git_blob),[input.pins.generic,input.pins.numeric,input.pins.generic_audit,input.pins.numeric_audit,input.pins.types,input.pins.api]));
 check("four physical support declarations remain byte exact",
   inv.copied_support_provenance.slice(0,4).every(p=>input.generic.includes(p.exact_declaration)&&
    input.old_four_edge_generic.includes(p.exact_declaration)&&gitBlob(p.exact_declaration)===p.exact_declaration_git_blob));
 const cp=inv.copied_support_provenance[4];
 check("canonical transport helper remains byte exact",
   input.numeric.includes(cp.exact_declaration)&&input.old_four_edge_numeric.includes(cp.exact_declaration)&&
   count(input.numeric,"private theorem canonical_step_pair_predecessor")===1&&gitBlob(cp.exact_declaration)===cp.exact_declaration_git_blob);
 const srcs=[input.generic,input.numeric];
 check("ordinary proof language has no forbidden escape",
   srcs.every(s=>!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s)&&!/^elab\b/m.test(s)));
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"];
 check("original ordinary resource options are preserved",srcs.every(s=>eq(s.split("\n").filter(l=>l.startsWith("set_option ")),options)));
 function header(s,n){const t="theorem "+n;const st=s.indexOf(t),en=s.indexOf(" := by",st);if(st<0||en<0||count(s,t)!==1)throw Error("header");return s.slice(st,en);}
 function args(h){
  let s=h.replace(/^theorem \S+/,"").trimStart(),r=[];
  while(s[0]==="("){let dep=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")dep++;if(s[i]===")")dep--;if(dep===0){end=i;break;}}
   const b=s.slice(1,end),co=b.indexOf(":");if(end<0||co<0)throw Error("binder");r.push(...b.slice(0,co).trim().split(/\s+/));s=s.slice(end+1).trimStart();}
  if(s[0]!==":")throw Error("result delimiter");return r;
 }
 const endpoints=types.endpoints.map((e,i)=>{
  const src=i===0?input.generic:input.numeric,audit=i===0?input.generic_audit:input.numeric_audit;
  const h=header(src,e.name),a=args(h),expected=h.replace("theorem "+e.name,"example")+" := by";
  return {...e,computed_header:h,computed_args:a,exact_audit_header_count:count(audit,expected),
   full_call_count:count(audit,"exact "+e.fully_qualified_name+" "+a.join(" ")+"\n"),
   print_count:count(audit,"#print axioms "+e.fully_qualified_name+"\n"),
   check_count:count(audit,"#check @"+e.fully_qualified_name+"\n")};
 });
 check("three full unspecialized headers and43 arguments",
   endpoints.length===3&&eq(endpoints.map(e=>e.computed_args.length),[23,10,10])&&
   endpoints.every(e=>e.computed_header===e.full_type&&eq(e.computed_args,e.argument_names)&&e.explicit_arguments===e.computed_args.length));
 check("complete imported examples exactly match headers and argument order",
   endpoints.every(e=>e.exact_audit_header_count===1&&e.full_call_count===1&&e.print_count===1&&e.check_count===1));
 check("all three complete results are False",endpoints.every(e=>e.full_type.endsWith(": False")&&e.result==="False"));
 check("API binds the complete sources and literal endpoint types",
   api.modules[0].source_git_blob===input.pins.generic&&api.modules[1].source_git_blob===input.pins.numeric&&
   eq(api.modules.flatMap(m=>m.endpoints),types.endpoints));
 check("generic caller retains four rows four admissibilities and all full joins",
   ["(v c b a : Nat → Nat) (V C B A : Nat)","(hv : Admissible V v)","(hc : Admissible C c)","(hb : Admissible B b)","(ha : Admissible A a)",
    "(hVC : nextWidth v V = C)","(hvc : ∀ i, i < C → nextColumns v V i = c i)",
    "(hCB : nextWidth c C = B)","(hcb : ∀ i, i < B → nextColumns c C i = b i)",
    "(hBA : nextWidth b B = A)","(hba : ∀ i, i < A → nextColumns b B i = a i)"].every(t=>endpoints[0].full_type.includes(t)));
 check("generic target width and exact four output values are unchanged in scope",
   endpoints[0].full_type.includes("(hW : 4 ≤ nextWidth a A)")&&
   [10,5,0,18].every((n,i)=>endpoints[0].full_type.includes(`(h${i} : nextColumns a A ${i} = ${n})`))&&
   !endpoints[0].full_type.includes("carry "));
 check("all three profile definitions preserve twelve physical facts",
   input.profile_specs.length===3&&input.profile_specs.every(p=>{
    const def=`def ${p.name} (q : Nat → Nat) (L : Nat) : Prop :=\n  `+
     p.coeff.map((n,i)=>`q ${i} = ${n}`).join(" ∧ ")+" ∧\n  "+
     p.low.map((n,i)=>`carry q ${i+1} = ${n}`).join(" ∧ ")+" ∧\n  "+
     p.high.map((n,i)=>`carry q (L-${i+1}) = ${n}`).join(" ∧ ")+"\n";
    return count(input.generic,def)===1;
   }));
 check("three NG profile proofs use every actual column0 through3",
   input.profile_specs.every(p=>{
    const st=input.generic.indexOf("private theorem "+p.fun);
    const en=input.generic.indexOf("\nprivate theorem ",st+20);
    const body=input.generic.slice(st,en);
    return p.target.every((n,i)=>body.includes(`(h${i} : nextColumns q L ${i} = ${n})`))&&
     [0,1,2,3].every(i=>body.includes(`actual_nongrowing_cell q L ${i} hq (by omega) hNG`))&&
     p.coeff.every((n,i)=>body.includes(`have hq${i} : q ${i} = ${n} := by omega`))&&
     p.low.every((n,i)=>body.includes(`have hl${i+1} : carry q ${i+1} = ${n} := by omega`))&&
     p.high.every((n,i)=>body.includes(`have hh${i+1}eq : carry q (L-${i+1}) = ${n} := by omega`));
   }));
 check("all actual low carry recurrences and reflected quotient shifts are explicit",
   count(input.generic,"have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl")===3&&
   count(input.generic,"simp only [ix3] at hh4 ht3 he3")===3&&
   input.generic.includes("(folded_carry_transition q L i hi hq.2.2.2.1).2.symm"));
 check("third growing arm retains delayed source18 contradiction",
   input.generic.includes("private theorem growing_two_eleven_four_impossible")&&
   input.generic.includes("have hq0 : q 0 = 11 := by omega")&&
   input.generic.includes("have hq1 : q 1 = 18 := by omega")&&
   input.generic.includes("rw [h2, hq1] at ge2"));
 check("last growing arm keeps both reflected first-cut alternatives",
   input.generic.includes("(q 1 = 4 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨\n      (q 1 = 13 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)")&&
   input.generic.includes("rcases hhead1 with ⟨hq1, hl2, hr1⟩ | ⟨hq1, hl2, hr1⟩"));
 check("last growing arm keeps both third-source values and real next delay",
   input.generic.includes("have hq2 : q 2 = 8 ∨ q 2 = 17 := by")&&
   input.generic.includes("(q 3 + carry q 3) % 10 + (q 2 + carry q (L-3)) % 10 at ge3"));
 check("width3 is explicitly dispatched through actual output symmetry",
   input.generic.includes("by_cases hL : 4 ≤ L")&&
   input.generic.includes("have hL3 : L = 3 := by omega")&&
   input.generic.includes("have hm := growing_width_three_mirror q L hL3 hG")&&
   input.generic.includes("columnSum_symmetric (extended q L) (L+1) 0 (by omega)"));
 check("nongrowing outer1 rejection keeps source positivity",
   input.generic.includes("have hpos := hq.2.1")&&
   input.generic.includes("actual_nongrowing_cell q L 0 hq hq.1 hNG"));
 check("four profiles compose through the supplied joins on every used column",
   ["hba","hcb","hvc"].every(j=>[0,1,2,3].every(i=>input.generic.includes(`(${j} ${i} (by omega)).trans`)))&&
   input.generic.includes("exact fourth_all_clock_impossible v V hv hvW hv0 hv1 hv2 hv3"));
 check("canonical helper preserves supplied target and authentic width uniqueness",
   cp.exact_declaration.includes("DecimalDigits.canonical_exists n hn")&&
   cp.exact_declaration.includes("FoldedDecimal.representation_next")&&
   cp.exact_declaration.includes("DecimalQuantitativeMass.decimalLength_of_canonical")&&
   cp.exact_declaration.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums")&&
   cp.exact_declaration.includes("(hsame i hi).trans (hrep i hi)"));
 check("numeric proof derives four real consecutive positive ancestors",
   ["canonical_step_pair_predecessor (orbit n 3) d L","canonical_step_pair_predecessor (orbit n 2) a A",
    "canonical_step_pair_predecessor (orbit n 1) b B","canonical_step_pair_predecessor n c C hn hc"].every(t=>input.numeric.includes(t))&&
   [1,2,3].every(i=>input.numeric.includes(`DecimalDigits.orbit_positive n hn ${i}`)));
 check("numeric bridge retains full joins and all four supplied target columns",
   ["fun i hi => (hab i hi).symm","fun i hi => (hbc i hi).symm","fun i hi => (hcv i hi).symm"].every(t=>input.numeric.includes(t))&&
   [0,1,2,3].every(i=>input.numeric.includes(`((hda ${i} (by omega)).symm.trans h${i})`)));
 check("actual bridge keeps explicit age4 and exact orbit_add identity",
   endpoints[2].full_type.includes("(hk : 4 ≤ k)")&&
   input.numeric.includes("have hage : k-4+4 = k := by omega")&&
   input.numeric.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm")&&
   input.numeric.includes("Canonical (orbit (orbit 196 (k-4)) 4) d L"));
 const records=input.scalar_queries.map(q=>({name:q.name,...fixedPrefix(q.clock,q.outputs)}));
 check("six bounded scalar query records reproduce exactly",
   records.length===6&&eq(records,input.expected_scalar_records)&&records.reduce((n,r)=>n+r.positions,0)===1470);
 check("first NG four-cell result is unique with all eight cuts",
   records[0].final.length===1&&eq(records[0].final[0],{coefficients:[5,2,10,8],low:[0,0,0,1,0],high:[0,0,1,0,1]}));
 check("second NG four-cell result is unique with all eight cuts",
   records[1].final.length===1&&eq(records[1].final[0],{coefficients:[2,11,4,14],low:[0,0,1,0,1],high:[0,1,0,1,0]}));
 check("third NG four-cell result is unique with all eight cuts",
   records[2].final.length===1&&eq(records[2].final[0],{coefficients:[1,5,12,6],low:[0,0,0,1,0],high:[0,0,1,0,1]}));
 check("third growing2/11 arm forces source second18 then cannot emit4",
   records[3].stages[1].rows.length===2&&records[3].stages[1].rows.every(r=>eq(r.coefficients,[11,18]))&&records[3].final.length===0);
 check("all eight oldest growing prefixes preserve both correlated cuts",
   records[4].final.length===8&&records[4].final.every(r=>
    r.coefficients[0]===10&&r.low[1]===1&&
    (r.high[1]===0?r.coefficients[1]===4&&r.low[2]===0:r.coefficients[1]===13&&r.low[2]===1)&&
    (r.high[2]===0?r.coefficients[2]===8&&r.low[3]===0:r.coefficients[2]===17&&r.low[3]===1)));
 check("each last growing delay is at least7 and fourth output6 has no cell",
   records[4].final.every(r=>(r.coefficients[2]+r.high[3])%10>=7)&&records[5].final.length===0);
 const novelty=JSON.parse(input.novelty_text);
 check("novelty record preserves exact source issues and claimed bounded scope",
   novelty.current_checkpoint==="0c32866804aa3af2d286b35d8ac1dcf3d28e8a68"&&
   novelty.claim.root_announcement_event===8827&&novelty.current_issue.exact_numeric_or_name_matches.length===0);
 check("source pending and actual-time qualifications remain explicit",
   srcs.every(s=>s.includes("SOURCE_ONLY_NATIVE_PENDING"))&&api.scope.actual_age_is_explicit_input&&api.scope.native_executions===0);
 return {schema:"p196-ten-five-zero-eighteen-author-mechanical-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
  checks:checks.length,passed:checks.filter(c=>c.pass).length,check_details:checks,
  full_endpoint_bindings:endpoints,scalar_records:records,scalar_candidate_positions:1470,
  scalar_scope:"Six fixed local arithmetic queries on at most four columns; no global graph, inverse-word search, complete numeral census or accepted-proof execution.",
  mathematical_result:"The full new source proves a four-SAME-incoming exclusion for10/5/0/18; native validation remains pending.",
  limitations:{Lean_executed:false,proof_kernel_executed:false,compiler_fit_measured:false,actual_time_below4_claimed:false},
  actions:{native:0,provider:0,ref_mutations:0,graph_census:0,accepted_proof_reexecutions:0}};
}
