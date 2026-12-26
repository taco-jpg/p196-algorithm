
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


function verifyTen140Return(input){
 const checks=[],record=[];
 const check=(name,pass,evidence={})=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw new Error("FAIL "+name)};
 const count=(s,x)=>s.split(x).length-1;
 const id=s=>({git_blob:gitBlob(s),utf8_bytes:utf8(s).length});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const args=header=>{
  let depth=0,start=-1;const result=[];
  for(let i=0;i<header.length;i++){
   if(header[i]==="("){if(depth===0)start=i+1;depth++;}
   else if(header[i]===")"){depth--;if(depth===0&&start>=0){const group=header.slice(start,i),colon=group.indexOf(":");if(colon>=0){const left=group.slice(0,colon).trim();if(/^[A-Za-z][A-Za-z0-9_]*(?:\s+[A-Za-z][A-Za-z0-9_]*)*$/.test(left))result.push(...left.split(/\s+/));}}}
  }
  return result;
 };
 check("all_six_selected_file_identities",Object.entries(input.files).every(([k,s])=>gitBlob(s)===input.pins[k]),Object.fromEntries(Object.entries(input.files).map(([k,s])=>[k,id(s)])));
 const inv=JSON.parse(input.inverse);check("complete_creation_inverse_six_files",inv.files.length===6);
 for(const f of inv.files){
  const body=input.files[f.key];if(f.before!==""||f.after!==body||f.before_git_blob!==gitBlob("")||f.after_git_blob!==gitBlob(body)||f.stages.length!==1||f.stages[0].position!==0||f.stages[0].from!==""||f.stages[0].to!==body)throw new Error("Creation "+f.path);
  const forward=f.before.slice(0,0)+f.stages[0].to+f.before.slice(0);
  const back=forward.slice(f.stages[0].to.length);
  if(forward!==body||back!==f.before)throw new Error("Inverse "+f.path);
  record.push({path:f.path,before:id(f.before),after:id(body),forward_exact:true,inverse_exact:true});
 }
 check("all_six_full_forward_inverse_pairs_exact",record.length===6,{records:record});
 const g=input.files.generic_source,n=input.files.numeric_source,types=JSON.parse(input.files.full_types),api=JSON.parse(input.files.api);
 check("full_three_headers_match_source_boundary",types.endpoints.every(p=>count(input.files[p.file+"_source"],p.source_boundary)===1));
 check("full_arguments_independently_parsed_23_10_10",same(types.endpoints.map(p=>args(p.header).length),[23,10,10])&&types.endpoints.every(p=>same(args(p.header),p.args)),{parsed:types.endpoints.map(p=>({name:p.name,args:args(p.header)}))});
 check("full_imported_examples_explicit_calls",types.endpoints.every(p=>{const a=input.files[p.file+"_audit"];return count(a,p.header.replace("theorem "+p.name,"example")+" := by")===1&&count(a,"exact "+p.fully_qualified+" "+p.args.join(" "))===1}));
 check("all_three_source_prints_and_audit_prints_exact",types.endpoints.every(p=>count(input.files[p.file+"_source"],"#print axioms "+p.name+"\n")===1&&count(input.files[p.file+"_audit"],"#print axioms "+p.fully_qualified+"\n")===1));
 check("public_endpoints_only_selected_three",same([...g.matchAll(/^theorem (\w+)/gm),...n.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),types.endpoints.map(x=>x.name)));
 check("six_support_definitions_exact",Object.entries(types.supporting_predicate_definitions).length===6&&Object.entries(types.supporting_predicate_definitions).every(([name,text])=>count(name==="CanonicalFourIncoming"?n:g,text)===1)&&same(types.supporting_predicate_definitions,api.supporting_predicate_definitions));
 check("direct_imports_exact",same(g.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes"])&&same(n.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn"]));
 check("dependency_foundation_and_f04e_identities",gitBlob(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&gitBlob(input.f04e)==="f04e9e2f4765d95b7999527cb6730768a964c6d7");
 check("public_f04e_eight_prefix_theorem_reused_once",count(g,"have h := growing_outer_ten_eight_prefix_restriction")===1&&input.f04e.includes("theorem growing_outer_ten_eight_prefix_restriction"));
 check("three_full_join_assumptions_and_generated_fourth_edge",types.endpoints[0].header.includes("(hvc : ∀ i, i < C → nextColumns v V i = c i)")&&types.endpoints[0].header.includes("(hcb : ∀ i, i < B → nextColumns c C i = b i)")&&types.endpoints[0].header.includes("(hba : ∀ i, i < A → nextColumns b B i = a i)")&&types.endpoints[0].header.includes("(hW : 4 ≤ nextWidth a A)"));
 check("four_admissibilities_all_clock_inputs",["(hv : Admissible V v)","(hc : Admissible C c)","(hb : Admissible B b)","(ha : Admissible A a)"].every(x=>types.endpoints[0].header.includes(x))&&!types.endpoints[0].header.includes("carry "));
 check("four_clock_result_and_derived_widths_exact",g.includes("carry a A = 0 ∧ carry b B = 0 ∧ carry c C = 0 ∧ carry v V = 1 ∧\n  B = A ∧ C = B ∧ V+1 = C"));
 check("both_original_target_fourth_alternatives_retained",types.endpoints[0].header.includes("nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 18")&&api.mathematical_scope.input_target_prefix[3]==="9 or 18");
 check("growing_width3_boundary_uses_actual_extended_symmetry",g.includes("columnSum_symmetric (extended q L) (L+1) 0")&&count(g,"growing_width_three_mirror q L hL3 hG")===2);
 check("five_seven_zero_uses_three_active_input_columns",g.includes("(hL : 3 ≤ L)\n    (hG : carry q L = 1)\n    (h0 : nextColumns q L 0 = 5)")&&g.includes("have hq1 : q 1 = 2 ∨ q 1 = 11"));
 check("two_thirteen_growing_bound_is_two_active_columns",g.includes("(hL : 2 ≤ L)\n    (hG : carry q L = 1)\n    (h0 : nextColumns q L 0 = 2)"));
 check("outer_one_nongrowing_contradiction_retains_positive_head",g.includes("have hpos := hq.2.1\n    obtain ⟨hb0, hh1, ht0, he0⟩")&&g.includes("actual_nongrowing_cell q L 0 hq hq.1 hNG"));
 check("oldest_first_reflected_cut_keeps_both_cases",g.includes("(q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨\n   (q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)"));
 check("oldest_second_and_fourth_cut_correlations_explicit",g.includes("q 2 = 9 ∧ q 1 = 5 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0")&&g.includes("q 3 = y-9 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0")&&g.includes("q 3 = y ∧ carry q 4 = 1 ∧ carry q (L-3) = 1"));
 check("all_intermediate_profiles_returned_same_rows",g.includes("hAP, hBP, hCP, hc2, hvReturn, hcorrelated")&&g.includes("SecondProfile b B (a 3) ∧ ThirdProfile c C (b 3)"));
 const oldStart=input.f3ff.indexOf("private theorem canonical_step_pair_predecessor"),oldEnd=input.f3ff.indexOf("\ntheorem two_reverse_add_ten_five_nine_eighteen_impossible",oldStart);
 const helper=input.f3ff.slice(oldStart,oldEnd);
 check("canonical_transport_helper_byte_exact",count(n,helper)===1&&gitBlob(helper)==="be6c29d40d38af24ab2f91a806cd079f44372afc");
 check("four_canonical_ancestor_calls_original_target_retained",count(n,"    canonical_step_pair_predecessor ")===4&&n.includes("canonical_step_pair_predecessor (orbit n 3) d L")&&n.includes("canonical_step_pair_predecessor n c C hn hc"));
 check("canonical_return_contains_four_full_joins",types.supporting_predicate_definitions.CanonicalFourIncoming.match(/∀ i, i </g).length===4);
 check("canonical_return_has_four_actual_numeric_states",["Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V"].every(x=>n.includes(x)));
 check("actual_age_is_explicit_and_derived_time_identity_used",types.endpoints[2].header.includes("(hk : 4 ≤ k)")&&n.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm")&&n.includes("have hage : k-4+4 = k := by omega"));
 check("no_extra_numeric_ancestor_or_existence_premise",same(args(types.endpoints[1].header),["n","d","L","hn","hd","hL","h0","h1","h2","h3"])&&same(args(types.endpoints[2].header),["k","d","L","hk","hd","hL","h0","h1","h2","h3"]));
 check("source_only_resources_ordinary_lean",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"].every(x=>g.includes(x)&&n.includes(x))&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|noncomputable)\b/.test(g+n));
 const local=(mode,outputs)=>{
  let states=[{coefficients:[],low:[0],high:[mode]}],positions=0;
  for(let i=0;i<outputs.length;i++){const next=[];for(const s of states)for(let x=i===0?1:0;x<=18;x++)for(let h=0;h<=1;h++){positions++;const low=s.low[i],high=s.high[i];if(Math.floor((x+h)/10)!==high)continue;const out=mode===0?(x+low)%10+(x+h)%10:i===0?x%10+1:(x+low)%10+(s.coefficients[i-1]+high)%10;if(out===outputs[i])next.push({coefficients:[...s.coefficients,x],low:[...s.low,Math.floor((x+low)/10)],high:[...s.high,h]});}states=next;}
  return{mode,outputs,positions,cases:states};
 };
 const cases=input.scalar_queries.map(([label,mode,outputs])=>({label,...local(mode,outputs)}));
 const find=label=>cases.find(x=>x.label===label);
 const expect=(label,list)=>same(find(label).cases,list);
 check("bounded_first_ng_9_unique",expect("ng1009",[{coefficients:[5,7,0,4],low:[0,0,0,0,0],high:[0,0,0,0,1]}]));
 check("bounded_first_ng_18_unique",expect("ng10018",[{coefficients:[5,7,0,9],low:[0,0,0,0,0],high:[0,0,0,0,0]}]));
 check("bounded_second_ng_4_unique",expect("ng5704",[{coefficients:[2,13,9,11],low:[0,0,1,1,1],high:[0,1,1,1,1]}]));
 check("bounded_second_ng_9_unique",expect("ng5709",[{coefficients:[2,13,9,14],low:[0,0,1,1,1],high:[0,1,1,1,0]}]));
 check("bounded_third_ng_11_two_cases_exact",expect("ng213911",[{coefficients:[1,6,9,15],low:[0,0,0,0,1],high:[0,0,1,1,1]},{coefficients:[1,6,14,15],low:[0,0,0,1,1],high:[0,0,1,1,0]}]));
 check("bounded_third_ng_14_two_cases_exact",expect("ng213914",[{coefficients:[1,6,9,17],low:[0,0,0,0,1],high:[0,0,1,1,0]},{coefficients:[1,6,14,16],low:[0,0,0,1,1],high:[0,0,1,1,1]}]));
 check("bounded_disallowed_growth_570_and_213_empty",find("g570").cases.length===0&&find("g213").cases.length===0);
 check("bounded_initial_growth_10_14_empty",find("g1009").cases.length===0&&find("g10018").cases.length===0);
 check("bounded_outer_one_nongrowing_all_four_empty",["ng16915","ng16917","ng161415","ng161416"].every(x=>find(x).cases.length===0));
 check("bounded_growing_source_of_third9_alternatives_empty",find("g16915").cases.length===0&&find("g16917").cases.length===0);
 const expectedReturn=z=>{
  const out=[];
  for(const h4 of [0,1])out.push({coefficients:[10,5,9,z-9],low:[0,1,0,0,0],high:[1,0,0,0,h4]});
  for(const first of [5,14])for(const high3 of [0,1])for(const high4 of [0,1])out.push({coefficients:[10,first,18,high3===0?z-9:z],low:[0,1,first===5?0:1,1,high3],high:[1,first===5?0:1,1,high3,high4]});
  return out;
 };
 const sorted=x=>x.map(s=>JSON.stringify(s)).sort();
 check("bounded_growing_return15_all_ten_cut_assignments",same(sorted(find("g161415").cases),sorted(expectedReturn(15))));
 check("bounded_growing_return16_all_ten_cut_assignments",same(sorted(find("g161416").cases),sorted(expectedReturn(16))));
 const uniqueCoefficients=label=>[...new Set(find(label).cases.map(x=>JSON.stringify(x.coefficients)))].map(x=>JSON.parse(x));
 check("five_correlated_oldest_prefixes_per_original_target",same(uniqueCoefficients("g161415"),api.mathematical_scope.target9.oldest_prefixes)&&same(uniqueCoefficients("g161416"),api.mathematical_scope.target18.oldest_prefixes));
 check("existing_105918_and_1014918_exclusions_not_triggered",["g161415","g161416"].every(label=>find(label).cases.every(s=>!same(s.coefficients,[10,5,9,18])&&!same(s.coefficients,[10,14,9,18]))));
 check("necessary_only_scope_explicit",api.mathematical_scope.no_unconditional_exclusion===true&&api.mathematical_scope.no_constructed_full_history_control===true&&api.mathematical_scope.no_actual196_occurrence_claim===true&&api.mathematical_scope.no_fixed_reflected_cut_for_outer10===true);
 return{schema:"p196-ten-fourteen-zero-author-mechanical-v1",status:"PASS_SOURCE_STATIC_AND_BOUNDED_LOCAL_ARITHMETIC_NATIVE_PENDING",check_count:checks.length,passed:checks.length,failed:0,checks,creation_records:record,local_scalar_checks:{queries:cases.length,candidate_positions:cases.reduce((s,r)=>s+r.positions,0),max_columns:Math.max(...cases.map(r=>r.outputs.length)),cases,scope:"Bounded four-column necessity checks only. No full-word graph, ancestry census, canonical witness search or old graph decision is evaluated."},execution:{lean:0,python:0,controller:0,graph_or_census:0,provider_log:0,artifact:0,refs:0},limitations:["Lean elaboration and kernel acceptance remain pending.","The local scalar survivors do not establish full admissible or canonical history existence."]};
}
