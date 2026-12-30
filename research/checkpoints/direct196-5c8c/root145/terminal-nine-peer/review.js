
function independentTerminalNineLayers(source) {
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const getList=name=>{
    const m=source.match(new RegExp("^def "+name+" : List \\(List Nat\\) := (\\[[^\\n]*\\])$","m"));
    if(!m)throw Error("missing literal "+name);
    return JSON.parse(m[1]);
  };
  const bad=getList("badGrowingPrefixes");
  const stats={flat_states:0,growing_states:0,flat_scalar_trials:0,growing_scalar_trials:0,terminal_states:0,terminal_accepted:0,terminal_rejected:0,max_solutions_per_bit_pair:0};
  const flatMemo=new Map(),gMemo=new Map(),rootMemo=new Map();
  const quotient=x=>Math.floor(x/10),digit=x=>x%10;
  function flat(a,b,rs){
    const key=JSON.stringify([a,b,rs]);
    if(flatMemo.has(key))return flatMemo.get(key);
    stats.flat_states++;
    if(!rs.length){const out=[[]];flatMemo.set(key,out);return out;}
    const [r,...tail]=rs,out=[];
    for(let ap=0;ap<=1;ap++)for(let bp=0;bp<=1;bp++){
      const choices=[];
      for(let q=0;q<=18;q++){
        stats.flat_scalar_trials++;
        if(quotient(q+a)===ap&&quotient(q+bp)===b&&digit(q+a)+digit(q+bp)===r)choices.push(q);
      }
      stats.max_solutions_per_bit_pair=Math.max(stats.max_solutions_per_bit_pair,choices.length);
      if(choices.length>1)throw Error("nonunique flat cell");
      for(const q of choices)for(const suffix of flat(ap,bp,tail))out.push([q,...suffix]);
    }
    flatMemo.set(key,out);return out;
  }
  function growing(p,a,b,rs){
    const key=JSON.stringify([p,a,b,rs]);
    if(gMemo.has(key))return gMemo.get(key);
    stats.growing_states++;
    if(!rs.length){
      stats.terminal_states++;
      const witnesses=[];
      for(let z=0;z<=1;z++)if(quotient(p+z)===b)witnesses.push(z);
      const out=witnesses.length?[[]]:[];
      stats[witnesses.length?"terminal_accepted":"terminal_rejected"]++;
      gMemo.set(key,out);return out;
    }
    const [r,...tail]=rs,out=[];
    for(let ap=0;ap<=1;ap++)for(let bp=0;bp<=1;bp++){
      const choices=[];
      for(let q=0;q<=18;q++){
        stats.growing_scalar_trials++;
        if(quotient(q+a)===ap&&quotient(p+bp)===b&&digit(q+a)+digit(p+bp)===r)choices.push(q);
      }
      stats.max_solutions_per_bit_pair=Math.max(stats.max_solutions_per_bit_pair,choices.length);
      if(choices.length>1)throw Error("nonunique growing cell");
      for(const q of choices)for(const suffix of growing(q,ap,bp,tail))out.push([q,...suffix]);
    }
    gMemo.set(key,out);return out;
  }
  function roots(p){
    const key=JSON.stringify(p);
    if(rootMemo.has(key))return rootMemo.get(key);
    if(!p.length)return[[]];
    const out=flat(0,0,p).map(x=>x.slice());
    for(let q0=0;q0<=18;q0++)if(digit(q0)+1===p[0])
      for(const suffix of growing(q0,quotient(q0),1,p.slice(1)))out.push([q0,...suffix]);
    const filtered=out.filter(q=>q[0]>0);
    rootMemo.set(key,filtered);return filtered;
  }
  // Follow the accepted recursive membership rule, retaining last occurrence.
  function dedupLast(xs){return xs.filter((x,i)=>!xs.slice(i+1).some(y=>same(x,y)));}
  const layers=[bad],details=[];
  for(let step=1;step<=13;step++){
    const inputs=layers[step-1],perPrefix=inputs.map(prefix=>({prefix,roots:roots(prefix)}));
    const raw=perPrefix.flatMap(row=>row.roots),result=dedupLast(raw),literal=getList("growingLayer"+step);
    layers.push(result);
    details.push({step,input_count:inputs.length,raw_count:raw.length,duplicate_count:raw.length-result.length,output_count:result.length,literal_equal:same(result,literal),per_prefix:perPrefix,result,literal});
  }
  return{layers,counts:layers.map(x=>x.length),details,stats,scope:"Only the new nine-prefix thirteen-layer candidate was evaluated from original scalar equations. No accepted certificate or forward graph was evaluated."};
}


function reviewTerminalNine(I,pin) {
 const checks=[];
 const check=(id,ok,evidence)=>checks.push({id,passed:!!ok,evidence:evidence===undefined?null:evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g,"");
 const A=I.artifacts,body=k=>A[k].content;
 const S=body("source"),U=body("upstream_source"),G=body("parent_source"),F=body("audit"),Q=body("imported_audit");
 const fixedPins={
 source:"092900c3fe86bd68ec4d91112a65ebcad634fae0",
 audit:"5659e316a788575e985b185dcc8ba7a173b3b4ca",
 imported_audit:"e9c1e94eb16449476ba2b15584618416a156cd03",
 layers:"7f891477c35ec5cc7cd9a86373e1f7d8b039898d",
 reproducer:"77736e9329ecf5ac9164253f68d8a66eaed7861c",
 parent_source:"46e4b8b79620644f5e981787599049f26875683c",
 upstream_source:"2023f030656d2bcfd9d59011297d9c9a6ed1f600",
 terminal_js:"8475f961ad7ada258ced7a6edacac92821ca365c",
 parent_peer_map:"fcd247a108b3dcc1b4e11340686acd3051701b91",
 parent_peer_report:"36e174646d995d7b44575f8daf144a31b2692193",
 upstream_acceptance_receipt:"30526d29f903d804c7019587ab6c830956efa049",
 width_source:"8a865176625283648a8a20dd2411ed77670eb0a2",
 original_s512_profiles:"e689f5cf453629a5a4d11edcc6474bae0bd4eb3d"
 };
 for(const [k,sha] of Object.entries(fixedPins)){
  const p=pin(body(k));
  check("identity."+k+".git",p.git_blob===sha,{expected:sha,actual:p.git_blob});
  check("identity."+k+".whole",p.bytes===A[k].bytes&&p.sha256===A[k].sha256&&p.git_blob===A[k].git_blob,p);
 }
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1].trim());
 check("imports.target",same(imports(S),["P196.DigitCarry.TerminalPrefixCylinderAncestry"]));
 check("imports.full_audit",same(imports(F),["P196.DigitCarry.TerminalNineGrowingCylinders"]));
 check("imports.imported_audit",same(imports(Q),["P196.DigitCarry.TerminalNineGrowingCylinders"]));
 check("imports.pending_parent",same(imports(G),["P196.DigitCarry.PrefixCylinderAncestry"]));
 check("imports.accepted_upstream",same(imports(U),["P196.DigitCarry.ExampleFamilyExclusion"]));
 check("namespace.target",S.includes("namespace DecimalTerminalNineGrowingCylinders")&&S.includes("end DecimalTerminalNineGrowingCylinders"));
 check("namespace.parent",G.includes("namespace DecimalTerminalPrefixCylinderAncestry")&&G.includes("theorem actual_prefix_inverse_closed"));
 check("namespace.upstream",U.includes("namespace DecimalPrefixCylinderAncestry")&&U.includes("theorem mem_dedup"));
 function theoremHeader(s,n) {
  const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);
  if(!m)throw Error("missing theorem "+n);
  const end=s.indexOf(":= by",m.index);
  if(end<0)throw Error("missing proof separator "+n);
  return s.slice(m.index+m[0].length,end).trim();
 }
 function theoremBlock(s,n) {
  const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);
  if(!m)throw Error("missing block "+n);
  const rest=s.slice(m.index+m[0].length);
  const end=/^(?:theorem |private theorem |def |\/--|#print |end )/m.exec(rest);
  return (m[0]+rest.slice(0,end?end.index:rest.length)).trim();
 }
 const publicNames=[...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
 check("public.exact_three_names",same(publicNames,I.expected_public_theorems),publicNames);
 const examples=[...F.matchAll(/^example\b/gm)].map(m=>{
  const start=m.index+m[0].length,end=F.indexOf(":= by",start);
  if(end<0)throw Error("missing audit example separator");
  return F.slice(start,end).trim();
 });
 check("audit.full_example_count",examples.length===3,examples.length);
 const bad=I.exact_bad_prefixes,ten=[...bad,I.remaining_prefix];
 for(let i=0;i<I.expected_public_theorems.length;i++){
  const n=I.expected_public_theorems[i],h=theoremHeader(S,n);
  check("contract."+n+".whole",norm(h)===norm(I.expected_public_contracts[i]),h);
  const expanded=h.replace(/\bbadGrowingPrefixes\b/g,JSON.stringify(bad)).replace(/\btenGrowingPrefixes\b/g,JSON.stringify(ten));
  check("audit."+n+".literal_full_type",norm(examples[i])===norm(expanded),examples[i]);
  check("audit."+n+".explicit_application",F.includes("DecimalTerminalNineGrowingCylinders."+n));
 }
 const prints=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 const qualified=I.expected_public_theorems.map(n=>"DecimalTerminalNineGrowingCylinders."+n);
 check("prints.source_exact",same(prints(S),I.expected_public_theorems));
 check("prints.full_audit_exact",same(prints(F),qualified));
 check("prints.imported_audit_exact",same(prints(Q),qualified));
 check("audit.separate_has_no_type_substitution",!/^example\b/m.test(Q));
 check("source.no_admission_or_custom_axiom",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(S.replace(/\/--[\s\S]*?-\//g,"")));
 check("source.thirteen_kernel_decide_assertions",[...S.matchAll(/^private theorem growingLayer\d+_checked .* := by decide$/gm)].length===13);
 check("source.no_original_certificate_invocation",!/\b(?:eight_layer_certificate|layer[1-8]_checked|coverageCheck|FwdW3|late_prefix_mem)\b/.test(S));
 check("definitions.last_occurrence_dedup",norm(U).includes(norm("| p::rest => if p∈rest then dedup rest else p::dedup rest")));
 check("definitions.cols_order",norm(U).includes(norm("| n+1 => q i :: cols q (i+1) n")));
 check("definitions.flat_original_equations",norm(U).includes(norm("if q≤18 ∧ (q+a)/10=ap ∧ (q+bp)/10=b ∧ (q+a)%10+(q+bp)%10=r then")));
 check("definitions.growing_original_equations",norm(G).includes(norm("if q≤18 ∧ (q+a)/10=ap ∧ (p+bp)/10=b ∧ (q+a)%10+(p+bp)%10=r then")));
 check("definitions.growing_terminal",norm(G).includes(norm("| [] => if terminalBit p b then [[]] else []"))&&norm(G).includes(norm("(List.range 2).any fun z => decide ((p+z)/10=b)")));
 check("definitions.root_modes_positive",norm(G).includes(norm("((flatInv 0 0 (r::rs)) ++"))&&norm(G).includes(norm("if q%10+1=r then"))&&norm(G).includes(norm("(growInvClosed q (q/10) 1 rs).map (q::·)"))&&norm(G).includes(norm(".filter fun p => p.headD 0 > 0")));
 check("definitions.new_layer",norm(S).includes(norm("def inverseLayerClosed (ps : List (List Nat)) : List (List Nat) := dedup (ps.flatMap rootsInvClosed)")));
 check("definitions.new_iteration",norm(S).includes(norm("def inverseLayersClosed (ps : List (List Nat)) : Nat → List (List Nat) | 0 => ps | k+1 => inverseLayerClosed (inverseLayersClosed ps k)")));
 const layerData=independentTerminalNineLayers(S);
 const record=JSON.parse(body("layers"));
 check("initial.exact_nine",same(layerData.layers[0],bad),layerData.layers[0]);
 check("initial.distinct_nine",new Set(bad.map(JSON.stringify)).size===9);
 check("initial.survivor_separate",!bad.some(x=>same(x,I.remaining_prefix)));
 check("initial.ten_definition",norm(S).includes(norm("def tenGrowingPrefixes : List (List Nat) := badGrowingPrefixes ++ [[14,16,12,18,9]]")));
 check("layers.exact_counts",same(layerData.counts,I.expected_counts),layerData.counts);
 check("layers.record_counts",same(record.counts,I.expected_counts),record.counts);
 check("layers.record_parent",record.generic_source===fixedPins.parent_source);
 check("layers.record_empty_depth",record.empty_depth===13&&record.status==="COMPUTATIONAL_ONLY_NOT_LEAN");
 check("layers.exact_remaining",same(record.remaining,I.remaining_prefix));
 for(const row of layerData.details){
  const n=row.step,prior=n===1?"badGrowingPrefixes":"growingLayer"+(n-1);
  check("layer."+n+".whole_source_literal",row.literal_equal,{input_count:row.input_count,raw_count:row.raw_count,duplicate_count:row.duplicate_count,output_count:row.output_count});
  check("layer."+n+".whole_author_record",same(row.result,record.layers[n]));
  check("layer."+n+".coefficients_and_length",row.result.every(p=>p.length===5&&p[0]>0&&p.every(q=>Number.isInteger(q)&&q>=0&&q<=18)));
  check("layer."+n+".dedup_distinct",new Set(row.result.map(JSON.stringify)).size===row.result.length);
  const header=theoremHeader(S,"growingLayer"+n+"_checked");
  check("layer."+n+".certificate_exact_equation",norm(header)===norm(": inverseLayerClosed "+prior+"=growingLayer"+n),header);
  const marker="private theorem growingLayer"+n+"_checked";
  const pos=S.indexOf(marker);
  check("layer."+n+".certificate_kernel_decide_options",S.slice(Math.max(0,pos-73),pos).includes("set_option maxHeartbeats 0 in")&&S.slice(Math.max(0,pos-73),pos).includes("set_option maxRecDepth 10000 in"));
 }
 check("layers.scalar_solution_unique_per_bit_pair",layerData.stats.max_solutions_per_bit_pair===1,layerData.stats);
 check("layers.actual_empty_final",layerData.layers[13].length===0);
 check("layers.no_earlier_empty",layerData.layers.slice(0,13).every(x=>x.length>0));
 check("layers.legal_outer_ten_growth_retained",layerData.details.some(row=>row.per_prefix.some(r=>r.prefix[0]===10&&r.roots.some(q=>q[0]===9))));
 const cert=theoremBlock(S,"thirteen_layer_certificate");
 check("certificate.full_thirteen_chain",Array.from({length:13},(_,i)=>"growingLayer"+(i+1)+"_checked").every(n=>cert.includes(n))&&cert.includes("growingLayer13]"));
 check("certificate.exact_result",norm(theoremHeader(S,"thirteen_layer_certificate"))===norm(": inverseLayersClosed badGrowingPrefixes 13=[]"));
 const substitutions=[
  ["actual196_prefix_ancestry_closed","actual196_prefix_ancestry"],
  ["actual_prefix_inverse_closed","actual_prefix_inverse"],
  ["rootsInvClosed","rootsInv"],
  ["inverseLayerClosed_sound","inverseLayer_sound"],
  ["inverseLayersClosed_first","inverseLayers_first"],
  ["inverseLayersClosed","inverseLayers"],
  ["inverseLayerClosed","inverseLayer"]
 ];
 for(const [n,old] of [["inverseLayerClosed_sound","inverseLayer_sound"],["inverseLayersClosed_first","inverseLayers_first"],["actual196_prefix_ancestry_closed","actual196_prefix_ancestry"]]){
  let txt=theoremBlock(S,n).replace(/^private theorem /,"theorem ");
  for(const [from,to]of substitutions)txt=txt.replace(new RegExp("\\b"+from+"\\b","g"),to);
  check("reused_structure."+n,norm(txt)===norm(theoremBlock(U,old)),"Complete accepted proof structure is literal after listed relation/name substitutions; no old certificate is evaluated.");
 }
 const parentType="(v : Nat) (d e : Nat → Nat) (K J n : Nat) (hd : Canonical v d K) (he : Canonical (step v) e J) (hn : 1≤n) (hk : n≤K) : cols (columnSum d K) 0 n ∈ rootsInvClosed (cols (columnSum e J) 0 n)";
 check("api.actual_inverse_parent_exact",norm(theoremHeader(G,"actual_prefix_inverse_closed"))===norm(parentType));
 const widthType="(K : Nat) : ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7";
 check("api.actual_numeric_width_exact",norm(theoremHeader(body("width_source"),"numeric196_width_bounds"))===norm(widthType));
 check("api.actual_numeric_width_namespace",body("width_source").includes("namespace DecimalWidthGrowth"));
 const ap=theoremBlock(S,"actual196_prefix_ancestry_closed");
 check("ancestry.same_selected_canonical_pair",ap.includes("⟨d,K,hd,hlow,_⟩")&&ap.includes("actual_prefix_inverse_closed (orbit 196 s) d e K J 5 hd hstep (by decide) hK"));
 check("ancestry.clock_shift_same_witness",ap.includes("let s := t-1")&&ap.includes("t=s+1")&&ap.includes("s-k=t-(k+1)")&&ap.includes("ih s K d")&&ap.includes("rw [htime] at hf"));
 check("ancestry.requires_own_clock_only",norm(I.expected_public_contracts[0]).includes("k+10≤t")&&!/\bPalindrome\b/.test(I.expected_public_contracts.join(" ")));
 const boundaryTimes=Array.from({length:13},(_,i)=>{const depth=i+1,time=23-depth;return {depth,own_predecessor_time:time,numeric_lower_numerator:time+11,least_width:Math.ceil((time+11)/4)};});
 check("clock.boundary_thirteen_steps",boundaryTimes.at(-1).own_predecessor_time===10&&boundaryTimes.every(r=>r.least_width>=5),boundaryTimes);
 check("clock.threshold_is_13_plus_10",13+10===23);
 const exclusion=theoremBlock(S,"actual196_no_bad_growing_prefix_late");
 check("exclusion.specializes_exact_thirteen",exclusion.includes("actual196_prefix_ancestry_closed t 13 J e")&&exclusion.includes("(by omega) he badGrowingPrefixes hp")&&exclusion.includes("rw [thirteen_layer_certificate] at hm")&&exclusion.includes("List.not_mem_nil hm"));
 const unique=theoremBlock(S,"actual196_late_growing_prefix_unique");
 check("unique.same_current_row",unique.includes("actual196_no_bad_growing_prefix_late t J e ht he")&&unique.includes("List.mem_append.mp hp")&&unique.includes("List.mem_singleton"));
 const orig=JSON.parse(body("original_s512_profiles")).residual_fifth9_local.complete_profiles;
 const origUnique=[...new Map(orig.map(p=>[JSON.stringify(p.source),p.source])).values()];
 check("scope.original_profiles_retained16",orig.length===16);
 check("scope.exact_ten_old_prefixes",same(origUnique,ten),origUnique);
 const PM=JSON.parse(body("parent_peer_map")),PR=JSON.parse(body("parent_peer_report"));
 check("authority.parent_peer_binds_selected_source",PM.subject.source.blob===fixedPins.parent_source&&PR.subject.source.blob===fixedPins.parent_source);
 check("authority.parent_peer_report_exact_pin",PM.files.some(r=>r.path==="report.json"&&r.blob===fixedPins.parent_peer_report&&r.sha256===A.parent_peer_report.sha256));
 check("authority.parent_peer_actual_71_0_13",PR.actual_checks.passed===71&&PR.actual_checks.failed===0&&PR.actual_checks.assessments===13);
 check("authority.parent_still_native_not_run",PR.native.status==="NOT_RUN"&&PR.native.new_target_actions===0&&PR.open_findings===0);
 check("authority.old_receipt_literal_scope",body("upstream_acceptance_receipt").includes(fixedPins.upstream_source)&&body("upstream_acceptance_receipt").includes("Exact 23 source/olean dependency pairs preserved.")&&body("upstream_acceptance_receipt").includes("Strict Lean4.19.0 warning-as-error compile"));
 check("scope.no_new_native_or_provider_execution",I.native_actions===0&&I.provider_proof_executions===0&&I.provider_objects_read===0&&I.accepted_certificate_evaluations===0&&I.ref_mutations===0);
 const results={
  schema:"p196.terminal-nine-growing.distinct-review-result.v1",
  status:checks.some(x=>!x.passed)?"SOURCE_REVIEW_FINDINGS":"PASS_SOURCE_API_NATIVE_PENDING",
  passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,
  checks,independent_layers:layerData,clock_boundary:boundaryTimes,
  limitations:I.qualifications,
  native_actions:0,provider_proof_executions:0,provider_objects_read:0,accepted_certificate_evaluations:0,ref_mutations:0
 };
 return results;
}
if(typeof module!=="undefined")module.exports={reviewTerminalNine,independentTerminalNineLayers};
