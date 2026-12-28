function checkForcedGrowingPrefixPredecessor437(I,U){
 const out=[],add=(name,pass)=>out.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/P196\.Direct196Nongrowth\./g,"").replace(/\s+/g,"");
 const body=k=>I.pool[I.roles[k]].body;
 const id=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
 const decl=(s,n)=>{const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error("Missing declaration "+n);const t=s.slice(m.index),e=/\n(?=(?:private )?theorem |def |#print |end )/.exec(t);return t.slice(0,e?e.index:t.length).trim();};
 try{
  add("exact input schema",I.schema==="p196-forced-growing-prefix-predecessor-author-input-v1");
  add("all full body identities",Object.entries(I.pool).every(([pin,w])=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));return pin===r.computed_git_blob&&same(id(w.record),r)}));
  add("all roles resolve and exact body count",Object.values(I.roles).every(x=>I.pool[x])&&I.body_count===Object.keys(I.pool).length);
  const s=body("source"),a=body("audit"),c=body("certificate"),ca=body("certificate_audit");
  const fixed={certificate:"5b9a0b99afe2ab192434b334f098d5b73cc31829",certificate_audit:"69453a7575ea047ef0368cee281463cfc2941cc1",source:"1ab3c3de5782a951132412fda820a4c7fcbc26f4",audit:"61eeda8c068981e0e0e6f9f247eb3acd476ed855"};
  for(const k of Object.keys(fixed))add("selected "+k+" exact",I.roles[k]===fixed[k]);
  const F=JSON.parse(body("first")),D=JSON.parse(body("projection")),V=JSON.parse(body("inverse")),M=JSON.parse(body("map")),H=JSON.parse(body("history")),L=JSON.parse(body("manual"));
  add("first complete whole selected bytes",Object.keys(fixed).every(k=>F.bodies[k].body===body(k)&&F.selected[k].computed_git_blob===fixed[k]));
  add("exact immutable saved projection",I.roles.projection==="6f369f7c3dafefdde4a275d288f23b1d0bf2b87c"&&D.inverse_calls===0&&D.rank_recomputations===0);
  add("two complete saved target lists",same(D.targets.map(x=>[x.target,x.predecessors,x.overflow]),[
   [[14,2,9,9,14],[[7,1,4,9,17],[7,1,4,14,16]],[]],
   [[14,2,9,9,9],[[7,1,4,9,9],[7,1,4,9,14],[7,1,4,14,14]],[]]
  ]));
  add("five saved rank rows retained",same(D.finite_nodes.map(x=>[x.word,x.rank,x.row.predecessors]),[
   [[7,1,4,14,16],2,[[3,10,11,16,17]]],
   [[7,1,4,14,14],2,[[3,10,11,16,16]]],
   [[3,10,11,16,17],1,[[1,15,5,8,8]]],
   [[3,10,11,16,16],1,[[1,15,5,8,8]]],
   [[1,15,5,8,8],0,[]]
  ]));
  const nodes=[...c.matchAll(/RankTree\.node (\d+) (\[[\d,]+\]) (\d+)/g)].map(x=>({key:Number(x[1]),word:JSON.parse(x[2]),rank:Number(x[3])}));
  add("all five tree rows are saved data",nodes.length===5&&nodes.every(x=>D.finite_nodes.some(y=>same(x.word,y.word)&&x.rank===y.rank)));
  add("tree pivots match recorded encoding only",nodes.every(x=>I.encoding_only.some(y=>same(x.word,y.word)&&x.key===y.key&&x.rank===y.rank)));
  add("certificate exact named roots",c.includes("def rootFourteen : Word := [14,2,9,9,14]")&&c.includes("def rootNine : Word := [14,2,9,9,9]"));
  add("certificate exact finite words",c.includes("def finiteFourteen : Word := [7,1,4,14,16]")&&c.includes("def finiteNine : Word := [7,1,4,14,14]"));
  add("certificate ordinary decide only",!c.includes("native_decide")&&(c.match(/:= by decide/g)||[]).length===4&&c.includes("unfold CheckedRows\n  decide"));
  const P=Function(body("declaration_parser")+";return parseDH16Declaration;")();
  const AP=Function(body("audit_parser")+";return parseZeroSixteenAudits437;")();
  const certNames=["exact_fourteen_predecessors","exact_nine_predecessors","checked_rows","checked_widths","finite_ranks"],cas=AP(ca);
  add("exact five certificate public interfaces",(c.match(/^theorem /gm)||[]).length===5&&cas.length===5);
  for(let j=0;j<certNames.length;j++){const pd=P(c,certNames[j]);add("full certificate audit "+certNames[j],pd.args.length===0&&cas[j].args.length===0&&norm(pd.result)===norm(cas[j].result)&&cas[j].proof===certNames[j]);}
  const pd=P(s,"forced_growing_prefix_has_nongrowing_predecessor"),as=AP(a);
  add("full12 exact ordered caller",same(pd.args,["n","t","hn","ht","d","c","L","M","hd","hc","hL","hWord"])&&norm(pd.header)===norm(M.public_core.header));
  add("full12 complete imported type",as.length===1&&same(as[0].args,pd.args)&&norm(as[0].header)===norm(pd.header)&&norm(as[0].result)===norm(pd.result)&&norm(pd.result)===norm(M.public_core.result));
  add("full12 exact imported application",norm(as[0].proof)===norm("P196.Direct196Nongrowth.ForcedGrowingPrefixHasNongrowingPredecessor.forced_growing_prefix_has_nongrowing_predecessor n t hn ht d c L M hd hc hL hWord"));
  add("canonical imports retained",s.startsWith("import P196.Foundations.LychrelDigitSums\n")&&s.includes("import P196.Agent104P620Witness.ActualPrefix")&&s.includes("import P196.Direct196Nongrowth.EarlierFiveAncestryCuts")&&s.includes("import P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate"));
  add("canonical provider import bridge whole",body("rank_transport").includes("import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts")&&body("grandparent_import_bridge").includes("PrefixObstruction")&&body("canonical_provider").includes("theorem canonical_columns_agree"));
  add("age4 rank2 exact helper",s.includes("(ht : 4 ≤ t) (h : t - 1 ≤ 2)")&&s.includes("n hn (t - 1) d L 2 hd hL hr"));
  add("two SAME rank2 exclusions",(pd.proof.match(/False\.elim \(rank_two_impossible/g)||[]).length===2&&(pd.proof.match(/n t hn ht d L hd hL5 hr/g)||[]).length===2&&pd.proof.includes("finite_ranks.1")&&pd.proof.includes("finite_ranks.2"));
  add("same canonical predecessor output",pd.proof.includes("representation_next (orbit n (t - 1)) d q L hd")&&pd.proof.includes("(step (orbit n (t - 1))) f c (nextWidth q L) M hf hcStep"));
  add("full map and prefix membership",pd.proof.includes("have hMap (i : Nat) (hi : i < M)")&&pd.proof.includes("actual_mem_prefixPredecessors q L 5 hq (by decide) hL5")&&pd.result.includes("∀ i, i < M"));
  add("derived terminal zero and equal width",pd.proof.includes("NormalizationBridge.outer_small_no_overflow q L hq (by rw [hq0]; decide)")&&pd.proof.includes("have hWidth : M = L := hw.symm.trans (by simp [nextWidth,hZero])"));
  const helperNames=[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
  add("exact eight private declarations",same(helperNames,["clock_succ","age_not_two","next_width_room","prefix_five_fields","rank_two_impossible","nongrowing_balance","scalar_zero","scalar_one"]));
  for(const x of M.literal_declarations)add("literal donor declaration "+x.name,decl(s,x.name)===x.body&&decl(I.pool[x.donor].body,x.name)===x.body);
  add("two exact cancellation helpers",norm(decl(s,"scalar_zero")).includes(norm("(x b : Nat) (h : x = x + b) : b = 0 := by omega"))&&norm(decl(s,"scalar_one")).includes(norm("(x b : Nat) (h : x + 1 = x + b) : b = 1 := by omega")));
  add("all five valid nongrowing columns",[0,1,2,3,4].every(i=>pd.proof.includes("nongrowing_balance q L "+i+" hq h"+i+"L hZero")));
  add("common ordinary/reflected carries exact",same(M.common_lows,{indices:[1,2,3,4],values:[0,0,0,0]})&&same(M.common_reflected,{indices:[1,2,3,4],values:[0,0,1,1]})&&pd.proof.includes("hLow1,hLow2,hLow3,hLow4,hBack1,hBack2,hBack3,hBack4,hLastPorts"));
  add("three correlated final carry ports",same(M.carry_table,[{C4:14,D4:17,low5:1,back5:0},{C4:9,D4:9,low5:0,back5:1},{C4:9,D4:14,low5:1,back5:1}])&&pd.proof.includes("scalar_zero 34 (backCarry q L 5) he4")&&pd.proof.includes("scalar_one 18 (backCarry q L 5) he4")&&pd.proof.includes("scalar_one 28 (backCarry q L 5) he4"));
  add("new public proof has no arithmetic solver",!(/\b(?:omega|native_decide|sorry|admit)\b/.test(pd.proof)));
  add("no new unchecked axioms",![s,c,a,ca].some(x=>/^\s*(?:axiom|constant)\s/m.test(x)||/\b(?:sorry|admit|native_decide)\b/.test(x)));
  add("all six axiom queries match selected endpoints",certNames.every(n=>ca.includes("#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate."+n))&&a.includes("#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixHasNongrowingPredecessor.forced_growing_prefix_has_nongrowing_predecessor"));
  add("complete four-file creation inverse",same(V.counts,{pairs:4,stages:4,positions:4,complete_bodies:5})&&V.pairs.length===4&&Object.keys(V.bodies).length===5&&V.pairs.every(p=>p.stages.length===1&&V.bodies[p.before.computed_git_blob].body===""&&V.bodies[p.after.computed_git_blob].body===body(p.role)&&p.stages[0].after===p.after.computed_git_blob));
  add("twenty substantive manual topics",L.topics.length===20&&L.topics.every(t=>t.status==="SOURCE_ASSESSED_UNCOMPILED"));
  add("first history preserved without replay",H.precomparison_errors.length===0&&H.selected_edits_after_first_complete===0&&Object.values(I.forbidden_invocations).every(x=>x===0)&&I.source_comparison_invocations_before_freeze===0);
  add("source-only and certificate execution boundary",I.status==="SOURCE_ONLY_UNCOMPILED"&&F.status_at_freeze.native===0&&F.status_at_freeze.decide_evaluations===0&&M.native===0&&M.finite_computations===0);
  return {schema:"p196-forced-growing-prefix-predecessor-author-checks-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",observations:out,passed:out.filter(x=>x.pass).length,total:out.length,invocations:{this_source_comparison:1,Lean:0,native:0,prefix_inverse:0,rank:0,ancestor:0}};
 }catch(e){return {schema:"p196-forced-growing-prefix-predecessor-author-checks-v1",status:"ERROR",error:String(e),returned_prefix:out,passed:out.filter(x=>x.pass).length,returned:out.length,invocations:{this_source_comparison:1,Lean:0,native:0,prefix_inverse:0,rank:0,ancestor:0}}}
}
