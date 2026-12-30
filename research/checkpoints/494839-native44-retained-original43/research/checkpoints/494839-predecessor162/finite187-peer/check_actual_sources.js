function verifyActualPreparation(x,H,extract){
 const checks=[],records=[];const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);function check(name,p){checks.push({name,pass:!!p});if(!p)throw Error(name);}
 const sources=new Map(x.prior_sources.map(s=>[s.module,s]));
 for(const s of x.subjects) sources.set(s.module,s);
 for(const [module,s] of sources)check("complete-source-pin:"+module,equal(H.pin(s.text),s.pin));
 for(const r of [...x.prior_api_records,...x.own_records]){
  const s=sources.get(r.module);check("API-source-present:"+r.name,!!s);check("API-source-identity:"+r.name,equal(s.pin,r.source));
  const actual=extract(s.text,r.name);check("API-whole-declaration:"+r.name,actual.full===r.full);check("API-full-type:"+r.name,actual.type===r.type);check("API-full-body:"+r.name,actual.body===r.body);check("API-delimiter:"+r.name,actual.separator===r.separator);
  check("API-full-pin:"+r.name,equal(H.pin(r.full),r.full_pin));check("API-type-pin:"+r.name,equal(H.pin(r.type),r.type_pin));check("API-body-pin:"+r.name,equal(H.pin(r.body),r.body_pin));records.push({...r});
 }
 const transport=x.subjects.find(s=>s.pin.git_blob==="eb4de8ccd393deb834eb48d7541253df98b45a71"),wrapper=x.subjects.find(s=>s.pin.git_blob==="3864c895e5c86a08586f067814e54354f82a6125");
 check("two-current-subjects",x.subjects.length===2&&!!transport&&!!wrapper);check("original15-whole-block-present",wrapper.text.includes(x.original15.full));check("original15-prior-whole-block",x.original15.exact_prior_contains===true);
 check("explicit-width15-only",wrapper.text.includes("    15≤width →\n")&&wrapper.text.includes("(hw15 : 15≤width)"));
 check("three-actual-prefix-extensions",(wrapper.text.match(/Terminal22ThirteenPrefixScaffold\.caps_extend_actual_prefix/g)||[]).length===4);
 check("actual-extensions-depths",wrapper.text.includes(" 12 (by omega) (seed i) h22")&&wrapper.text.includes(" 13 (by omega) (seed i ++ [x]) actual13")&&wrapper.text.includes(" 14 hw15 (seed i ++ [x,y]) actual14"));
 check("only-C-incoming-nonzero-call",(wrapper.text.match(/Terminal22ThirdColumnIncomingGuards\.caps_six_five_four_first_extra_ne/g)||[]).length===1);
 check("actual-phase27-derived",wrapper.text.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix"));
 check("no-extra-public-phase27-original-premise",!extract(wrapper.text,"caps_phase20_low_twelve_three_column_four_excluded").type.includes("(h27"));
 check("four-literal-parameter-tuples",extract(wrapper.text,"badParameters").body.trim()==="[(6,0,0,1),(6,0,0,10),(6,0,5,4),(14,1,0,0)]");
 check("thirty-one-calls",x.transport_calls.length===31&&(transport.text.match(/exact caps_three_depth_forward_mem/g)||[]).length===31);
 for(const c of x.transport_calls){
  const k=20-Math.floor((c.phase-1)/4),advance=c.phase%4===0?1:0,nextK=k-advance;
  check("source-phase:"+c.phase,c.phase>=22&&c.phase<=52&&c.next===c.phase+1);check("source-depths:"+c.phase,equal(c.source_depths,[k-2,k-1,k]));
  check("target-depths:"+c.phase,equal(c.target_depths,[nextK-2,nextK-1,nextK]));check("advance:"+c.phase,c.advance===advance);
  check("whole-call-in-source:"+c.phase,transport.text.includes(c.whole_call));check("whole-template-exact:"+c.phase,c.actual_call_exact===true);
  check("prior-guard-depth:"+c.phase,c.prior_guard_type_exact===true);check("generic-physical-width:"+c.phase,k>=3&&k<=15);
 }
 check("terminal-exact-empty-three-way",transport.text.includes("simpa only [emptyOne53,emptyTwo53,emptyThree53,List.not_mem_nil,or_self] using at53"));
 const old=x.historical_wrapper.text,needle="rw [hV,hK,hx,hy]",replacement="rewrite [hV,hK,hx,hy]";
 check("repair-four-old-occurrences",old.split(needle).length===5);check("repair-four-new-occurrences",wrapper.text.split(replacement).length===5);
 check("repair-whole-forward",old.split(needle).join(replacement)===wrapper.text);check("repair-whole-inverse",wrapper.text.split(replacement).join(needle)===old);
 for(const n of ["caps_phase22_four_seed_impossible","badParameters","caps_phase20_low_twelve_three_column_four_excluded"])check("repair-public-type-unchanged:"+n,extract(old,n).type===extract(wrapper.text,n).type);
 const prints=x.subjects.flatMap(s=>[...s.text.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>({module:s.module,declaration:m[1]})));
 check("three-print-commands",prints.length===3);for(const s of x.subjects)check("no-unchecked-proof-escape:"+s.module,!/\b(sorry|admit|unsafe|axiom)\b/.test(s.text.replace(/^#print axioms .+$/gm,"")));
 check("finite-still-explicitly-pending",x.finite_api===null&&x.status==="SOURCE_REVIEW_IN_PROGRESS_FINITE_API_PENDING");
 return{schema:"P196.sparse-third-actual-prior-api-and-source-comparison.v1",status:"SOURCE_PRIOR_API_CHECKS_PASS_FINITE_API_PENDING",check_count:checks.length,checks,subjects:x.subjects.map(s=>({module:s.module,pin:s.pin})),source_pins:[...sources.values()].map(s=>({module:s.module,pin:s.pin})),records,transport_calls:x.transport_calls,original15:x.original15,source_repair_comparison:x.source_repair_comparison,printed_declarations:prints,pending:["Every current finite source/type/guard/seed/empty binding","Finite source-and-data independent closure"],qualification:"Complete current actual source and exact previously reviewed called APIs were inspected. This record is not a closed whole peer and asserts no native acceptance.",execution:{lean:0,native:0,model:0,recurrence:0,query:0,original_acquisition:0,installation:0,activation:0}};
}
