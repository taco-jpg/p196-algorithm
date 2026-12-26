function verifySecondIncomingSourcePeer(I) {
  const U=Function(I.utility_factory)(),P=Function(I.parser+"\nreturn {declaration,parseExpression,flattenRight,maskComments};")();
  const checks=[],id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function ck(name,condition){checks.push({name,passed:!!condition});}
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  let edges=0;
  for(const row of I.rows){const s=I.sources[row.module],x=id(s);ck("source:"+row.module,x.bytes===row.bytes&&x.sha256===row.sha256&&x.computed_git_blob===row.computed_git_blob);ck("imports:"+row.module,eq(imports(s),row.imports));for(const dep of row.imports){ck("closed:"+row.module+"->"+dep,dep==="Std"||typeof I.sources[dep]==="string");if(I.sources[dep])edges++;}}
  ck("fourNodesFourEdges",Object.keys(I.sources).length===4&&I.rows.length===4&&edges===4);
  const foundation=I.sources["P196.Foundations.LychrelDigitSums"],supplier=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"],g=I.sources[I.endpoints[0].module],n=I.sources[I.endpoints[1].module];
  ck("foundation8a865",id(foundation).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("literal25137",id(supplier).computed_git_blob==="25137efc804f29b5b1fdb1571764fd975dac8db3");
  ck("literal589138",id(g).computed_git_blob==="589138f6bfd6b49db5005b1d2b7c91c8bf20bb21");
  ck("literalAba7",id(n).computed_git_blob==="aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade");
  for(const e of I.endpoints){const source=I.sources[e.module],d=P.declaration(source,e.name),ex=d.header.replace("theorem "+e.name,"example");ck("fullHeader:"+e.name,e.full_header===d.header&&eq(e.arguments,d.arguments)&&e.arity===d.arguments.length&&e.result===d.result);ck("fullAudit:"+e.name,e.audit.includes(ex+" :=")&&eq(id(e.audit),e.audit_identity)&&eq(id(source),e.source_identity));ck("exactAuditImport:"+e.name,eq(imports(e.audit),[e.module]));ck("axiomPrint:"+e.name,e.audit.includes("#print axioms "+e.module+"."+e.name));const mask=P.maskComments(source).replace(/#print axioms[^\n]*/g,"");ck("noEscape:"+e.name,!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra)\b/.test(mask));}
  ck("full7And9",eq(I.endpoints.map(x=>x.arity),[7,9]));
  ck("sevenAuditArguments",I.endpoints[0].audit.includes("growing_five_six_third_le_eleven v V hv hV hg h0 h1"));
  ck("nineAuditArguments",I.endpoints[1].audit.includes("five_leading_selected_triples_nongrowing u t U T hu hWidth hEdge hT hHead"));
  ck("growingOuterFourteen",g.includes("have hv0 : v 0 = 14 := by omega")&&g.includes("have hl1 : carry v 1 = 1 := by omega"));
  ck("growingOuterEquation",g.includes("next_column_overflow_outer v V hv.1 hg")&&g.includes("(folded_carry_transition v V 0 hv.1 hv.2.2.2.1).2"));
  ck("growingDelayedIndex0",g.includes("folded_delay_update v V 0 hv.1 hv.2.2.2.1")&&g.includes("extended v V (V-1) = (14 + carry v (V-1)) % 10"));
  ck("growingEmissionOrientation",g.includes("(folded_emission_overflow v V 1 (by omega) hg).symm.trans h1")&&P.declaration(foundation,"folded_emission_overflow").header.includes("nextColumns q L i ="));
  ck("growingSecondChoices",g.includes("have hv1 : v 1 = 1 ∨ v 1 = 10 := by omega"));
  ck("growingThirdBound",g.includes("(v 1 + carry v (V-2)) % 10 ≤ 2 := by omega")&&g.includes("Nat.mod_lt _ (by decide)")&&g.includes("folded_emission_overflow v V 2 (by omega) hg"));
  ck("growingActualBackCarry",g.includes("carry v (V-1) = (v 1 + carry v (V-2)) / 10")&&g.includes("have hIndex : V-1-1 = V-2 := by omega"));

  ck("inputWidthDerived",n.includes("have hUThree : 3 ≤ U := by")&&n.includes("nextWidth u U ≤ U+1")&&n.includes("unfold nextWidth\n      split <;> omega"));
  ck("carryDichotomy",n.includes("by_cases hz : carry u U = 0")&&n.includes("carry_bounded u U hu.2.2.1 U (Nat.le_refl U)")&&n.includes("have hg : carry u U = 1 := by omega"));
  ck("reuse25137",n.includes("growing_five_two_impossible u U hu (by omega)\n          hg hOut0 ((hEdge 1 (by omega)).trans h1)"));
  ck("twoHighThirdExclusions",(n.match(/growing_five_six_third_le_eleven u U hu hUThree/g)||[]).length===2&&n.includes("nextColumns u U 2 = 13")&&n.includes("nextColumns u U 2 = 18"));
  ck("widthAfterNongrowth",n.includes("simpa only [nextWidth, if_pos hNG] using hWidth")&&n.includes("have hUFour : 4 ≤ U := by omega"));
  const hs=n.indexOf("private theorem same_nongrowing_cell_balance"),he=n.indexOf("\ntheorem five_leading_selected_triples_nongrowing",hs),helper=n.slice(hs,he).trimEnd();
  ck("literalBalanceReuse",I.helper_donor.includes(helper));
  for(const j of [0,1,2])ck("nongrowingCell:"+j,n.includes("same_nongrowing_cell_balance u U "+j+" hu (by omega) hNG"));
  ck("completeNongrowingBounds",["b0","b1","b2","bL1","bL2","bL3","bH1","bH2","bH3"].every(x=>n.includes("have "+x+" :=")));
  ck("outer2Ports01",n.includes("u 0 = 2 ∧ carry u 1 = 0 ∧ carry u (U-1) = 1 := by omega"));
  ck("threeCompleteProfiles",P.flattenRight(P.parseExpression(n.slice(n.indexOf(":=",n.indexOf("def FiveLeadingSelectedTripleProfile"))+2,hs).trim()).root,"∨").length===3);
  for(const x of ["u 1 = 11 ∧ carry u 2 = 1 ∧ carry u (U-2) = 0","u 1 = 13 ∧ carry u 2 = 1 ∧ carry u (U-2) = 0","u 2 = 1 ∧ carry u 3 = 0 ∧ carry u (U-3) = 0","u 2 = 6 ∧ carry u 3 = 0 ∧ carry u (U-3) = 0","u 2 = 8 ∧ carry u 3 = 0 ∧ carry u (U-3) = 1"])ck("exactLocalImplication:"+x,n.includes(x+" := by omega"));
  ck("literalTargetAndPortReturns",(n.match(/exact ⟨h1, h2, by simp only \[hu0, hu1, hu2\]/g)||[]).length===3&&(n.match(/by simp only \[hL0, hL1, hL2, hL3\]/g)||[]).length===3&&(n.match(/by simp only \[hNG, hH1, hH2, hH3\]/g)||[]).length===3);
  ck("auditDefinitionVisible",I.endpoints[1].audit.includes("open "+I.endpoints[1].module));
  ck("diagnosticIdentity",id(I.diagnostic).computed_git_blob==="1ee047b3b20cb2929ff72f30ce7c3079d00b9b66");
  const diag=JSON.parse(I.diagnostic);let growingTraces=0,growingCells=0,ngCells=0;
  ck("savedTightLocalMaximum11",diag.max_surviving===11&&diag.growing_five_six_third.length===19&&diag.growing_five_six_third.some(r=>r.r===11&&r.traces.length>0)&&diag.growing_five_six_third.filter(r=>r.r>11).every(r=>r.traces.length===0));
  for(const row of diag.growing_five_six_third)for(const t of row.traces){const q=t.input,l=t.low,h=t.high,out=t.outputs;growingTraces++;ck("growingTraceBounds:"+row.r+":"+growingTraces,q.length===3&&l.length===4&&h.length===4&&l[0]===0&&h[0]===1&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&[...l,...h].every(x=>x===0||x===1)&&eq(out,[5,6,row.r]));for(let j=0;j<3;j++){const delayed=j===0?1:(q[j-1]+h[j])%10;ck("heldGrowingCell:"+growingTraces+":"+j,l[j+1]===Math.floor((q[j]+l[j])/10)&&h[j]===Math.floor((q[j]+h[j+1])/10)&&out[j]===(q[j]+l[j])%10+delayed);growingCells++;}}
  const expected=[{target:[5,2,3],input:[2,11,1],low:[0,0,1,0],high:[0,1,0,0]},{target:[5,6,13],input:[2,13,6],low:[0,0,1,0],high:[0,1,0,0]},{target:[5,6,18],input:[2,13,8],low:[0,0,1,0],high:[0,1,0,1]}];
  ck("threeHeldTriples",diag.selected_triples.length===3);
  for(let k=0;k<3;k++){const row=diag.selected_triples[k],t=row.nongrowing.traces[0],e=expected[k];ck("fixedTriple:"+k,eq(row.target,e.target)&&row.nongrowing.traces.length===1&&row.growing.traces.length===0&&eq(t.input,e.input)&&eq(t.low,e.low)&&eq(t.high,e.high));ck("noRealizationClaim:"+k,row.nongrowing.global_word_realization===false&&row.nongrowing.lean_verified===false);for(let j=0;j<3;j++){ck("heldNGCell:"+k+":"+j,t.low[j+1]===Math.floor((t.input[j]+t.low[j])/10)&&t.high[j]===Math.floor((t.input[j]+t.high[j+1])/10)&&row.target[j]+10*(t.low[j+1]+t.high[j])===2*t.input[j]+t.low[j]+t.high[j+1]);ngCells++;}}
  return{schema:"p196-second-incoming-independent-source-checks-v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_ONLY":"FAIL",passed:checks.filter(x=>x.passed).length,total:checks.length,failed:checks.filter(x=>!x.passed),scope:{new_sources:2,full_endpoints:2,arities:[7,9],explicit_arguments:16,project_source_nodes:4,project_source_edges:4},fixed_data:{growing_traces:growingTraces,growing_cells:growingCells,nongrowing_cells:ngCells,new_search:false},checks,limitations:["Independent full source/API and fixed supplied-data review; no Lean execution.","No author inverse or author executable was supplied for reproduction.","No original/provider/ref/native action or accepted proof replay."]};
}
