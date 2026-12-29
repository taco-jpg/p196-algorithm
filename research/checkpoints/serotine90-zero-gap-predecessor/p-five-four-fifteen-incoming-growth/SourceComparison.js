function checkP5415Source436(input,U){
 const rows=Object.fromEntries(input.direct_bodies.map(x=>[x.role,x]));
 const get=k=>{if(!rows[k])throw Error("Missing body "+k);return rows[k].body;};
 const norm=x=>String(x).replace(/\s+/g," ").trim();
 const need=(x,m)=>{if(!x)throw Error(m);};
 const has=(b,s,m)=>need(norm(b).includes(norm(s)),m);
 const decl=(b,n)=>{
  const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(b);need(m,"declaration "+n);
  const start=m.index+m[0].length,cut=b.indexOf(":=",start);need(cut>=0,"proof separator "+n);
  const tail=b.slice(cut+2),next=tail.search(/^(?:private theorem |theorem |#print |end )/m);
  return {type:b.slice(start,cut).trim(),proof:tail.slice(0,next<0?tail.length:next).trim()};
 };
 const observations=[],scalars=[];
 const observe=(name,fn)=>{try{fn();observations.push({name,status:"PASS"});}catch(e){observations.push({name,status:"FAIL",error:String(e)});}};
 const source=get("source"),audit=get("audit"),map=JSON.parse(get("map")),construction=JSON.parse(get("construction"));
 observe("Selected pair and thirteen complete direct bodies",()=>{
  need(input.direct_body_count===13&&input.direct_bodies.length===13&&Object.keys(rows).length===13,"thirteen distinct roles");
  for(const row of input.direct_bodies){
   const actual=U.rawIdentity(U.utf8Encode(row.body,33554432));
   for(const key of ["bytes","computed_git_blob","sha256"])need(actual[key]===row.record[key],"identity "+row.role+" "+key);
  }
  need(rows.source.record.computed_git_blob==="30ce999e788528596c454483f0a2cf8b299a0365","first selected source");
  need(rows.audit.record.computed_git_blob==="e75f90c9d85d999b42883eca028755342ea74052","first selected audit");
  need(source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","single exact import");
  has(source,"open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization","required Foundation namespaces");
  has(source,"open DecimalPrefixObstruction","existing prefix namespace");
 });
 observe("All four complete public types and full3/7/5/12 imported audits",()=>{
  const starts=[...audit.matchAll(/^example\b/gm)].map(x=>x.index);
  need(starts.length===4&&map.endpoints.length===4,"four public examples");
  need(map.endpoints.map(x=>x.args.length).join(",")==="3,7,5,12","full public arities");
  map.endpoints.forEach((e,i)=>{
   need(norm(decl(source,e.name).type)===norm(e.type),"source full type "+e.name);
   const cut=audit.indexOf(":=",starts[i]),next=i+1<starts.length?starts[i+1]:audit.indexOf("#print",cut);
   need(norm(audit.slice(starts[i]+"example".length,cut))===norm(e.type),"audit full type "+e.name);
   need(norm(audit.slice(cut+2,next))===e.name+" "+e.args.join(" "),"ordered full application "+e.name);
   has(audit,"#print axioms P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing."+e.name,"public axiom query "+e.name);
   need(!/\bomega\b/.test(decl(source,e.name).proof),"no public wide solver "+e.name);
  });
 });
 observe("Five exact copied adapters and three small coefficient specifications",()=>{
  need(construction.literal_copies.length===5,"five literal copies");
  const byId=Object.fromEntries(input.direct_bodies.map(x=>[x.record.computed_git_blob,x.body]));
  for(const x of construction.literal_copies){
   need(source.includes(x.body),"selected copy "+x.name);
   need(byId[x.donor.computed_git_blob]?.includes(x.body),"whole donor copy "+x.name);
  }
  for(const n of ["scalar_odd_zero_inlet","scalar_four_after_two","scalar_fifteen_after_twelve"]){
   const d=decl(source,n);
   for(const s of ["x≤18","c≤1","b≤1","c=(x+","(x+b)/10"])has(d.type,s,"scalar explicit inlet "+n+" "+s);
   has(d.proof,"rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega","binary carry cases "+n);
  }
  has(decl(source,"scalar_odd_zero_inlet").type,"(2*a+1)+10*(c+0)=2*x+0+b","generic odd affine inlet");
  has(decl(source,"scalar_four_after_two").type,"4+10*(c+1)=2*x+0+b","child4 affine inlet");
  has(decl(source,"scalar_fifteen_after_twelve").type,"15+10*(c+0)=2*x+1+b","child15 affine inlet");
  need((source.match(/^private theorem /gm)||[]).length===14,"fourteen private declarations");
 });
 observe("Only304 new bounded scalar-instantiation validations",()=>{
  let tested=0;
  const odd={name:"scalar_odd_zero_inlet",assignments:0,satisfying:0,instantiations:[2,3]};
  for(const a of [2,3])for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let b=0;b<=1;b++){
   tested++;odd.assignments++;
   if(c===Math.floor(x/10)&&0===Math.floor((x+b)/10)&&(2*a+1)+10*c===2*x+b){
    odd.satisfying++;need(x===a&&c===0&&b===1,"odd counterexample "+JSON.stringify({x,a,c,b}));
   }
  }
  scalars.push(odd);
  for(const spec of [{name:"scalar_four_after_two",low:0,back:1,child:4,want:[12,1,0]},{name:"scalar_fifteen_after_twelve",low:1,back:0,child:15,want:[7,0,0]}]){
   const out={name:spec.name,assignments:0,satisfying:0};
   for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let b=0;b<=1;b++){
    tested++;out.assignments++;
    if(c===Math.floor((x+spec.low)/10)&&spec.back===Math.floor((x+b)/10)&&spec.child+10*(c+spec.back)===2*x+spec.low+b){
     out.satisfying++;need(x===spec.want[0]&&c===spec.want[1]&&b===spec.want[2],"scalar counterexample "+JSON.stringify({spec:spec.name,x,c,b}));
    }
   }
   scalars.push(out);
  }
  need(tested===304&&scalars.map(x=>x.satisfying).join(",")==="2,1,1","exact304 new assignments and four valid inlets");
 });
 observe("Exact prior one-six and outer-two API reuse with symbolic inverse joins",()=>{
  const provider=get("prefix_obstruction");
  for(const n of ["overflow_one_six_forces_large_delay","overflow_outer_two_second_le_eleven","input_width_ge_four","even_no_overflow_inverse","represented_prefix_iff"])need(provider.includes("theorem "+n+" "),"existing provider "+n);
  const no163=decl(source,"no_output_prefix_one_six_three").proof;
  has(no163,"input_width_ge_four q N 1 6 3 hq hWord (by decide) (by decide)","all-width domain");
  has(no163,"(Nat.le_trans (by decide : 3≤4) hN4) hGrow hWord.2.1 hWord.2.2.1).2.2","exact delayed-digit operands");
  has(no163,"folded_emission_overflow q N 2 (Nat.lt_of_lt_of_le (by decide : 2<4) hN4) hGrow","same third emission");
  const inv=decl(source,"prefix_two_twelve_seven_inverse").proof;
  has(inv,"overflow_outer_two_second_le_eleven q N hq (Nat.le_trans (by decide : 2≤4) hN4) hGrow hWord.2.1","existing growth obstruction");
  has(inv,"even_no_overflow_inverse q N 0 1","first even inverse");
  has(inv,"even_no_overflow_inverse q N 1 6","second even inverse");
  has(inv,"scalar_odd_zero_inlet (q 2) 3 (carry q 3) (backCarry q N 3)","third odd inverse");
  const raw=decl(source,"nongrowing_five_four_fifteen_inverse").proof;
  has(raw,"scalar_odd_zero_inlet (q 0) 2 (carry q 1) (backCarry q N 1)","raw first coefficient");
  has(raw,"scalar_four_after_two (q 1) (carry q 2) (backCarry q N 2)","raw second coefficient");
  has(raw,"scalar_fifteen_after_twelve (q 2) (carry q 3) (backCarry q N 3)","raw third coefficient");
  has(raw,"hLow1,hLow2,hLow3,hBack1,hBack2,hBack3","retained correlated carries");
 });
 observe("Canonical age2/3, supplied witnesses, and full map retention",()=>{
  const numeric=decl(source,"numeric_after_two_no_two_twelve_seven").proof;
  has(numeric,"LychrelCertificates.orbit_add n (t-2) 2","actual orbit join");
  has(numeric,"(orbit n (t-2)) (orbit_positive n hn _) d L hCanonical","positive shifted seed and same row");
  const main=decl(source,"five_four_fifteen_incoming_growing").proof;
  for(const s of [
   "canonical_next_map n (t-1) q p Q P hq hpNext",
   "NormalizationBridge.canonical_admissible (orbit n (t-1)) q Q hq",
   "n (t-1) hn (previous_age_two t ht) q Q hq",
   "nongrowing_five_four_fifteen_inverse (columnSum q Q) Q hqA hZero hRawWord",
   "simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth",
   "hP5,growing_width_lower Q P hP5 hQP,hGrow,hQP.symm,hWidth,hMap"
  ])has(main,s,"canonical join "+s);
  has(map.canonical.map,"forall i<P","complete map domain");
  need(map.canonical.minimum_age===3&&map.numeric_cut.minimum_age===2,"exact sufficient ages");
 });
 observe("Complete partial/final text history and stopped duplicate qualification",()=>{
  need(construction.counts.pairs===3&&construction.counts.stages===3&&construction.counts.positions===3&&construction.counts.whole_bodies===4,"3/3/3/4 creation history");
  for(const role of ["partial_source","source","audit"]){
   need(construction.bodies.find(x=>x.role===role).body===get(role),"whole text endpoint "+role);
   const pair=construction.pairs.find(x=>x.after.computed_git_blob===rows[role].record.computed_git_blob);
   need(pair?.stages.length===1&&pair.stages[0].offset===0&&pair.stages[0].deleted===""&&pair.stages[0].inserted===get(role),"literal complete creation span "+role);
  }
  const hist=JSON.parse(get("history"));
  need(hist.comparisons_before_freeze===0&&hist.scalar_checks_before_freeze===0&&hist.source_edits_after_first===0,"frozen first-comparison history");
  need(hist.preparation.length===2&&hist.preparation.every(x=>x.comparisons===0&&x.source_writes===0),"two pre-dispatch interruptions");
  need(hist.duplicate_candidate.status==="DUPLICATE_CANDIDATE_UNCOMPILED_STOPPED"&&hist.duplicate_candidate.author_comparisons===0&&hist.duplicate_candidate.scalar_validation===0,"old duplicate stopped untested");
 });
 observe("Manual universal reasoning and narrow source-only assurance",()=>{
  const m=JSON.parse(get("manual"));
  need(m.new_scalar_assessments.length===3&&m.index_helper_assessments.length===3&&m.topics.length===14,"complete manual coverage");
  need(m.new_scalar_assessments.every(x=>x.nat_arguments<=4)&&m.maximum_private_nat_arguments===4,"small scalar limit");
  need(m.new_scalar_assessments[0].universal_finding.includes("No bound on a"),"universal odd-helper qualification");
  need(m.source_changes_after_first===0&&m.native_invocations===0&&m.ancestor_replay===0,"no source correction/native/ancestor replay");
  need(input.comparisons_before_freeze===0&&input.native_or_rank_or_inverse_evaluation===0,"one new bounded source task");
 });
 const failed=observations.filter(x=>x.status!=="PASS");
 return {schema:"p196-P5415-source-observations-v1",status:failed.length?"FAIL_SOURCE_OBSERVATIONS":"PASS_SOURCE_ONLY",observations,passed:observations.length-failed.length,failed,scalar_validation:scalars,scalar_assignments:scalars.reduce((a,b)=>a+b.assignments,0),comparison_invocations:1,native:0,inverse_or_rank_evaluation:0,accepted_supplier_replay:0};
}
