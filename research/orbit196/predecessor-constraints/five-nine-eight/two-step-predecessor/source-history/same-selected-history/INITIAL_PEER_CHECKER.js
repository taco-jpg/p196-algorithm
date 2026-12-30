function review296(H,R,L){
 const source=load("source296"),audit=load("audit296"),parent=load("n598_source"),x=load("source296_type_inputs"),checks=[],C=(name,v,detail)=>{checks.push({name,pass:!!v,...(detail===undefined?{}:{detail})});store("source296_peer_partial",checks);if(!v)throw Error(name);},eq=(a,b)=>H.canon(a)===H.canon(b);
 const stripped=R.strip(source),literal=R.strip(audit),s=L(stripped),a=L(literal),canon=R.defFrom(load("source296_canonical_definition"),"Canonical"),N=R.normalizer({Canonical:canon}),names=["actual_five_nine_eight_same_two_step_predecessors","actual_five_nine_eight_both_one_impossible"];
 C("Exact whole current source",eq(H.fingerprint(source),x.source));C("Exact whole full literal audit",eq(H.fingerprint(audit),x.audit));
 C("Sole admitted parent import",eq([...stripped.matchAll(/^import\s+(\S+)/gm)].map(v=>v[1]),["P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor"]));
 C("Literal audit imports only current target",eq([...literal.matchAll(/^import\s+(\S+)/gm)].map(v=>v[1]),["Actual196FiveNineEightTwoStepPredecessorCore"]));
 C("Two exact public declarations",eq([...stripped.matchAll(/^theorem\s+(\w+)/gm)].map(v=>v[1]),names));C("Two complete literal declarations",eq([...literal.matchAll(/^theorem\s+(\w+)/gm)].map(v=>v[1]),names.map(n=>n+"_literal")));
 C("No proof escape or added definition",!/^\s*(?:axiom|opaque|unsafe|abbrev|def|inductive|structure)\b/m.test(stripped)&&!/[\s(](?:sorry|admit|native_decide)\b/.test(stripped+literal));
 C("Strict current options",stripped.includes("set_option autoImplicit false")&&stripped.includes("set_option Elab.async false")&&!/set_option\s+linter\.[^\s]+\s+false/.test(stripped+literal));
 C("Exact source four queries",eq([...stripped.matchAll(/^#(?:check|print axioms)\s+(\S+)/gm)].map(v=>v[1]),names.flatMap(n=>[n,n])));
 C("Exact literal four queries",eq([...literal.matchAll(/^#(?:check|print axioms)\s+(\S+)/gm)].map(v=>v[1]),names.flatMap(n=>[n+"_literal",n+"_literal"])));
 C("Canonical body bound to actual Foundation",eq(R.parse(x.Canonical_raw.split(":=")[1]),canon.ast)&&H.fingerprint(load("foundation_for294")).git_blob_sha1==="8a865176625283648a8a20dd2411ed77670eb0a2");
 const inventory=[];for(const [i,name] of names.entries()){const p=R.declaration(s,name),q=R.declaration(a,name+"_literal");C("Complete arity "+name,p.groups.length===[10,6][i]&&q.groups.length===p.groups.length);
 for(let k=0;k<p.groups.length;k++){C("Whole input "+name+"/"+k,p.groups[k].name===q.groups[k].name&&eq(N(p.groups[k].ast),N(q.groups[k].ast)));}
 C("Whole expanded result "+name,eq(N(p.resultAst),N(q.resultAst)));
 C("Literal proof applies same declaration and complete inputs "+name,q.body.replace(/\s+/g," ").trim()==="by exact P196.Direct196Nongrowth.FiveNineEightTwoStepPredecessor."+name+" "+p.groups.map(g=>g.name).join(" "));
 inventory.push({name,inputs:p.groups.length,full_inputs:q.groups.length,complete_result:true});
 }
 const current=R.declaration(s,names[0]),prior=R.declaration(L(R.strip(parent)),"actual_five_nine_eight_flat_predecessor");
 C("Original parent ten-input contract",prior.groups.length===10);
 for(let k=0;k<10;k++)C("Original exact retained input "+k,current.groups[k].name===prior.groups[k].name&&eq(N(current.groups[k].ast),N(prior.groups[k].ast)));
 C("One actual predecessor source retained",current.body.includes("Earlier000FiveNineEightFlatPredecessor.actual_five_nine_eight_flat_predecessor")&&current.body.includes("t L a z d hL ha hz hd hp"));
 C("Second predecessor uses selected same e",current.body.includes("ZeroGapASecondActual.previous_columns (t-1) L e previousPositive canE"));
 C("Two-step time bound internally derived",current.body.includes("have timeBound : 2≤t := by omega")&&current.body.includes("actual_width_four_positive (t-1) L e"));
 C("Second width internally derived",current.body.includes("have predecessorWidth : K=L-1 := by")&&current.body.includes("simpa only [nextWidth,grow,Nat.one_ne_zero,if_false] using width"));
 C("Whole maps carried to same output witness",current.body.includes("⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation,canF,grow,mapF,good,head⟩"));
 C("Bad rows use actual preceding canonical state",stripped.includes("actual_empty_prefix (t-2) K 3 f [1,4,17]")&&stripped.includes("actual_empty_prefix (t-2) K 4 f [1,7,6,17]")&&stripped.includes("actual_empty_prefix (t-2) K 4 f [1,7,6,18]"));
 C("Original all-width actual eleven-sixteen supplier reused",stripped.includes("actual_eleven_seven_port_zero s K z f (by omega) hz canonical firstTwo")&&load("source296_head11").includes("theorem actual_eleven_seven_port_zero"));
 C("Endpoint uses same complete theorem",R.declaration(s,names[1]).body.includes("t L 1 1 d hL (by decide) (by decide) hd hp")&&R.declaration(s,names[1]).body.includes("joined.2.1"));
 return{status:"PASS_GENUINE_CURRENT_SOURCE_AND_COMPLETE_LITERAL_REQUIRES_NATIVE",checks,comparison_count:checks.length,inventory,source:H.fingerprint(source),full_literal_audit:H.fingerprint(audit),shared_reader:H.fingerprint(x.reader),shared_list_notation_adapter:H.fingerprint(x.list_adapter),author_suite_reexecuted:false,closed_inverse_tables_reexecuted:false,native_started:false};
}