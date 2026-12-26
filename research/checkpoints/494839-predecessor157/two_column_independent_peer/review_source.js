function reviewTwoColumnSource(input, H) {
 const {program,boundary,receipt,baseBoundary,deltaBoundary,api,sources}=input;
 const P=program.text,B=boundary.value,R=receipt.value,A=baseBoundary.value,D=deltaBoundary.value,checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 check("program exact immutable identity",eq(H.pin(P),program.pin)&&eq(program.pin,B.program)&&eq(program.pin,R.program));
 check("boundary exact immutable identity",eq(H.pin(boundary.text),boundary.pin)&&eq(boundary.pin,R.boundary));
 check("original single execution remains computational",R.status==="ONE_COMPLETE_COMPUTATIONAL_EXECUTION_NOT_LEAN"&&R.consumed===true&&R.replayed_previous_queries===0&&R.native_invocations===0);
 check("width14 and phase53 scope",B.scope.width_at_least===14&&B.scope.source_phase===22&&B.scope.last_phase===53&&B.scope.incoming_phase===21);
 check("fixed three carry phases",eq(B.scope.fixed_future_carries,[22,23,24]));
 check("prior base graph identity",eq(A.inputs.saved_prefix_dag,B.inputs.prefix_dag));
 check("prior delta graph identity",eq(D.inputs.saved_dag,B.inputs.prefix_dag));
 check("prior base specification identity",eq(A.inputs.scalar_specification,B.inputs.scalar_spec));
 check("prior delta specification identity",eq(D.inputs.spec,B.inputs.scalar_spec));
 check("prior memo identity",eq(D.inputs.prior_memo,B.inputs.one_column));
 check("incoming ancestry identity",eq(D.inputs.incoming,B.inputs.incoming_inverse));
 check("source arity and finite budget",P.startsWith("function persistentSecondColumn(flat,leftRows,firstBase,firstDelta,incoming,joint,maxStates=2000000) {"));
 const wanted=[
 ["source phase interval","flat.filter(s=>s.phase>=22&&s.phase<=53)"],
 ["old deterministic edge keys",'assert(!m.has(2*i+c),"deterministic old edge");m.set(2*i+c,j);'],
 ["base arrays copied","{visited:l.visited.slice(),live:l.live.slice()}"],
 ["memo extension disjoint",'assert((m.visited[i]&l.visited_added[i])===0,"disjoint inherited memo")'],
 ["exact normalization carry fold","const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;};"],
 ["left prefix inlet","norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)))"],
 ["linked high and low inlets","h1=Math.floor((y+eta)/10),h0=Math.floor((x+h1)/10),L1=Math.floor((x+L)/10)"],
 ["first extra parity formula","const xp=(x+L)%10+(t%2===1?(x+h1)%10:(p[p.length-1]+h0)%10);"],
 ["second extra parity formula","const yp=(y+L1)%10+(t%2===1?(y+eta)%10:(x+h1)%10);"],
 ["known negative only","if((m.visited[i]&bit)&&!(m.live[i]&bit))"],
 ["free terminal relaxation","if(t===53){live=true;counters.new_terminal_states++;}"],
 ["both high inlet choices","else for(let eta=0;eta<2;eta++)"],
 ["strict future advance","if(future(t+1,j,u.x,u.y))"],
 ["completed memo marking","const r=m.get(k)||{v:0,l:0,w:0};r.v|=bit;if(live){r.l|=bit;if(choice===1)r.w|=bit;}m.set(k,r);return live;"],
 ["phase25 future join","if(t===25)return future(t,i,x,y);"],
 ["same forced carry","if(u.h0!==(code&1))"],
 ["forced code shift","if(forced(t+1,j,u.x,u.y,code>>1))"],
 ["complete incoming two-extra loop","for(let x21=0;x21<19;x21++)for(let y21=0;y21<19;y21++)for(let eta21=0;eta21<2;eta21++)"],
 ["incoming current high inlet","if(h0!==p.c21)continue;"],
 ["incoming same low inlet","const L1=Math.floor((x21+p.low21)/10),x22=(x21+p.low21)%10+(x21+h1)%10,y22=(y21+L1)%10+(y21+eta21)%10;"],
 ["deduplicate only equal incoming images","const k=x22*19+y22;if(!pairs.has(k))pairs.set(k,{x22,y22,x21,y21,eta21,h21_at13:h1});"],
 ["preimage future cache identity",'const k=pi+"/"+wi;'],
 ["exact saved carry code","code=w.c22+2*w.c23+4*w.c24;"],
 ["saved prefix join22/23","out.get(22).get(2*p.row22_index+w.c22)===w.row23_index&&out.get(23).get(2*w.row23_index+w.c23)===w.row24_index"],
 ["original old compatibility conditions",'assert(w.four_ok&&w.future_four_ok,"existing incoming premises");'],
 ["full retained decision requests","for(const r of joint.records)for(const wi of r.retained_future)check(r.preimage,wi);"],
 ["budget exception only",'if(e.message!=="TWO_COLUMN_BUDGET")throw e;'],
 ["unfinished decisions retained","if(d&&d.feasible===false)"],
 ["original full context retained","records.push({...r,before_second_persistent_column:r.retained_future,retained_future:retained})"],
 ["no independent positive cap claim","Positive paths are not caps."],
 ["width coverage qualification","Actual width14 coverage and every negative Lean certificate remain unproved."]
 ];
 for(const [name,literal]of wanted)check(name,P.includes(literal),{literal});
 const refs=new Map(api.entries.map(e=>[e.module+"."+e.name,e]));
 check("21 complete reference declarations",api.records===21&&api.entries.length===21&&refs.size===21);
 for(const e of api.entries){
  const s=sources[e.source.git_blob];
  check("complete API source interval "+e.name,typeof s==="string"&&s.slice(e.source_offset,e.source_offset+e.full.length)===e.full);
  check("complete API declaration reconstruction "+e.name,e.type+e.separator+e.body===e.full);
  check("three API fingerprints "+e.name,eq(H.pin(e.full),e.full_pin)&&eq(H.pin(e.type),e.type_pin)&&eq(H.pin(e.body),e.body_pin));
 }
 const named=n=>api.entries.find(e=>e.name===n);
 check("norm signature before inner let",named("norm").type==="def norm : List Nat → Nat → List Nat × Nat");
 check("incoming let return not truncated",named("caps_phase21_incoming_twelfth").type.includes("let Q :=")&&named("caps_phase21_incoming_twelfth").type.includes(").getD 11 0=y"));
 const left=named("leftRows").body.match(/\[[\s\S]*\]/);
 check("exact leftRows literal",left!==null&&eq(JSON.parse(left[0]),A.inputs.leftRows)&&eq(JSON.parse(left[0]),D.inputs.leftRows));
 const findings=[
 {topic:"state variables",result:"The local variables x,y denote two extra coefficients after the saved prefix. They are distinct from the label coordinates p.x,p.y at phase22 positions10 and11."},
 {topic:"linked high carries",result:"For extra coefficients x,y and outer high inlet eta, reverse normalization through y and x gives h1=floor((y+eta)/10), h0=floor((x+h1)/10). The same eta determines both; independent carries are not mixed."},
 {topic:"linked low carries",result:"The prefix fold gives L at its right boundary, then L1=floor((x+L)/10). This is the exact lowCarry recurrence of the same row."},
 {topic:"clock and moving alignment",result:"Spec.clock is zero at odd phases and one at even phases. At clock0 both extra cells use their own high digits; at clock1 the first uses the prefix's final high digit and the second uses x's high digit. Dropping advance removes the same leading cell in both base and extended prefixes, leaving both extras adjacent to the shortened base."},
 {topic:"relative phase ports",result:"The reviewed scope uses b in {0,80,160}. These offsets preserve leftRow modulo8, clock modulo2, advance modulo4 and cut modulo20 through the retained phases. The scalar/right inlet is allowed to be either bit, so the computation remains a necessary relaxation."},
 {topic:"depth and width",result:"Saved base depth is 12-floor((t-21)/4), t=22..53. Two extra coefficients require initial width14. This review does not derive width14 from the original15 assumptions."},
 {topic:"incoming fields",result:"The exact incoming contract identifies p.c21 with H21(12), distinct from p.K=H21(10), and p.low21 with L21(12). The two new phase21 coefficients are positions12,13 with outer inlet H21(14). Their linked first inlet must equal p.c21. Parent numeric low21 fields are preserved, not recomputed."},
 {topic:"incoming coverage",result:"The source loops over all19*19*2 phase21 choices; existential deduplication occurs only after both output coefficients coincide. It does not restrict to a single previously saved first-column witness."},
 {topic:"same incoming future",result:"Each decision is keyed by the same preimage and retained witness index. Its phase22,23,24 carries are forced in order and joined to the same saved old-prefix edges, then phase25 uses the common future memo."},
 {topic:"old memo reuse",result:"The exact base and delta graph/spec pins coincide. Arrays are copied and disjoint extensions ORed. Only already-visited negative one-column states prune two-column candidates. Soundness therefore retains the inherited one-column-negative and old-graph-completeness obligations."},
 {topic:"termination and budget",result:"Every recursive edge increments phase. Memo bits are written only after a completed state result. The budget catch records partial completion and removes only incoming choices with an explicit completed false decision, preserving all unfinished choices."},
 {topic:"terminal relaxation",result:"Phase53 is freely live after inherited one-column-negative pruning. Positive partial paths do not establish caps, endpoint compatibility, a full cycle, or P196."},
 {topic:"review execution boundary",result:"Only exact-text extraction, hashing, source comparisons and saved-record/mask/index comparisons were run. No program update/future/forced function, transition model, census, Lean compilation or prior query was invoked."}
 ];
 return {schema:"p196-two-column-independent-source-and-reference-comparison-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_CONTRACT_WITH_EXPLICIT_COMPUTATIONAL_QUALIFICATIONS":"REVIEWER_COMPARISON_NEEDS_INSPECTION",program:program.pin,boundary:boundary.pin,original_receipt:receipt.pin,prior_boundaries:[baseBoundary.pin,deltaBoundary.pin],checks,total_checks:checks.length,failed_checks:checks.filter(c=>!c.pass),findings,preparation_history:"An earlier in-memory comparison construction did not leave a complete saved result. No verdict was inferred from it. This complete utility reads pinned text and does not evaluate the subject program.",execution:{subject_program:0,transition_model:0,Lean:0,old_query_replay:0}};
}
