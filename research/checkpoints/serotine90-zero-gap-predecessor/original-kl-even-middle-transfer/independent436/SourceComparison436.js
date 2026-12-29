function reviewEvenMiddle436(input,U){
 const observations=[];
 const rows=Object.fromEntries(input.direct_bodies.map(x=>[x.role,x]));
 const get=k=>{if(!rows[k])throw Error("Missing role "+k);return rows[k].body;};
 const norm=s=>String(s).replace(/\s+/g," ").trim();
 const need=(b,m)=>{if(!b)throw Error(m);};
 const has=(body,part,m)=>need(norm(body).includes(norm(part)),m);
 const typeOf=(body,name)=>{
   const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m");
   const m=re.exec(body);need(m,"declaration "+name);
   const start=m.index+m[0].length,cut=body.indexOf(":=",start);
   need(cut>=0,"declaration separator "+name);
   return body.slice(start,cut).trim();
 };
 const observe=(name,fn)=>{try{fn();observations.push({name,status:"PASS"});}catch(e){observations.push({name,status:"FAIL",error:String(e)});}};
 const source=get("selected_source"),audit=get("selected_audit"),map=JSON.parse(get("operand_map"));
 observe("Exact selected source, audit, and whole direct-input custody",()=>{
   need(input.direct_body_count===18&&input.direct_bodies.length===18,"18 direct bodies");
   need(Object.keys(rows).length===18,"distinct roles");
   for(const x of input.direct_bodies){
     const actual=U.rawIdentity(U.utf8Encode(x.body,33554432));
     for(const field of ["bytes","computed_git_blob","sha256"])need(actual[field]===x.record[field],"identity "+x.role+" "+field);
   }
   need(rows.selected_source.record.computed_git_blob==="ce8916c3ca1f9b6fb6284d83b9083e41db61bf98","fixed source");
   need(rows.selected_audit.record.computed_git_blob==="3c6c1205e5235f10c57f7cf7ef4f5edbedceb729","fixed audit");
   need(source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums","one canonical Foundation import");
   need(audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.EvenMiddleNongrowingTransport","audit import");
   has(source,"open DecimalDigits FoldedDecimal DecimalZeroGap","namespace opens");
 });
 observe("Literal full9 source and imported audit application",()=>{
   const selectedType=typeOf(source,"same_even_middle_nongrowing_transfer");
   need(norm(selectedType)===norm(map.selected.full_type),"map full type");
   need(map.selected.full_arguments.join(" ")==="q r R j hq hj hWidth hZero hMap","ordered full9");
   const examples=[...audit.matchAll(/^example\b/gm)];
   need(examples.length===1,"one audit example");
   const start=examples[0].index+"example".length,cut=audit.indexOf(":=",start);
   need(norm(audit.slice(start,cut))===norm(selectedType),"entire audit type");
   const end=audit.indexOf("#print",cut);
   need(norm(audit.slice(cut+2,end))==="same_even_middle_nongrowing_transfer q r R j hq hj hWidth hZero hMap","all nine audit operands");
   has(audit,"#print axioms P196.Direct196Nongrowth.EvenMiddleNongrowingTransport.same_even_middle_nongrowing_transfer","public axiom query");
 });
 observe("Three small helper specifications and explicit bounds",()=>{
   need((source.match(/^private theorem /gm)||[]).length===3,"three private declarations");
   const idx=typeOf(source,"middle_indices");
   for(const s of ["(R j : Nat)","2 ≤ j","R = 2*j-2","j-2 < R","j ≤ R","(j-2)+1=j-1","(j-1)+1=j","R-1-(j-2)=j-1","R-(j-2)=j"])has(idx,s,"index "+s);
   const carry=typeOf(source,"repeated_middle_carry");
   for(const s of ["(x a b c : Nat)","x ≤ 18","a ≤ 1","b ≤ 1","b = (x+a)/10","c = (x+b)/10","c=b"])has(carry,s,"carry inlet "+s);
   has(source,"by_cases hSmall : x ≤ 8","low coefficient split");
   has(source,"by_cases hNine : x=9","boundary coefficient split");
   const affine=typeOf(source,"middle_affine");
   has(affine,"(v x a c : Nat)","four affine values");
   has(affine,"v+10*(c+c)=2*x+a+c","exact affine inlet");
   has(affine,"v+19*c=2*x+a","exact affine result");
 });
 observe("Foundation interfaces and exact middle-index proof joins",()=>{
   const foundation=get("foundation");
   for(const api of map.foundation_apis)need(norm(typeOf(foundation,api.name))===norm(api.full_type),"literal Foundation type "+api.name);
   for(const s of [
     "have hSym := hq.2.2.2.1 (j-2) hi",
     "simpa only [hMirror] using hSym.symm",
     "(folded_carry_transition q R (j-2) hi hq.2.2.2.1).1",
     "have h : carry q ((j-1)+1)=(q (j-1)+carry q (j-1))/10 := rfl",
     "(hq.2.2.1 (j-2) hi)",
     "carry_bounded q R hq.2.2.1 (j-2) (Nat.le_of_lt hi)",
     "carry_bounded q R hq.2.2.1 (j-1) (Nat.le_trans (Nat.sub_le j 1) hjR)",
     "next_column_no_overflow q R (j-2) hi hq.2.2.2.1 hZero",
     "rw [hNext,hReflect,hMirror,hSame,hMap (j-2) hi] at hEmission"
   ])has(source,s,"proof join "+s);
   const pub=source.slice(source.indexOf("theorem same_even_middle_nongrowing_transfer"),source.indexOf("#print axioms same_even_middle_nongrowing_transfer"));
   need(!/\bomega\b/.test(pub),"no public solver");
 });
 observe("Complete retained172 context and conditional SAME applications",()=>{
   const wrapper=get("original_wrapper_source"),manual=JSON.parse(get("peer_support:manual"));
   need(wrapper.includes(map.center_exports.complete_newest_result),"whole literal newest result");
   has(wrapper,map.original_domain.literal_header,"original8 domain");
   const begin=wrapper.lastIndexOf("  exact ⟨a,N,");
   need(begin>=0,"final retained constructor");
   const end=wrapper.indexOf("hSeventeenthProfile⟩",begin);
   need(end>=0,"final retained endpoint");
   const names=wrapper.slice(begin+"  exact ⟨".length,end+"hSeventeenthProfile".length).split(",").map(x=>x.trim());
   need(names.length===172,"172 retained names");
   need(JSON.stringify(names)===JSON.stringify(manual.retained_original_names),"literal retained name order");
   need(map.same_map_bindings.length===2,"two conditional mappings");
   const kj=map.same_map_bindings[0],lk=map.same_map_bindings[1];
   need(kj.q==="columnSum seventeenthDigit R17"&&kj.r==="columnSum sixteenthDigit R16"&&kj.R==="R17","K to J SAME rows");
   need(kj.source_width_equality==="R17=R16"&&kj.existing_map_domain==="i<R16"&&kj.required_map_domain==="i<R17","K to J width and domain");
   need(lk.q==="columnSum l Q"&&lk.r==="columnSum seventeenthDigit R17"&&lk.R==="Q","L to K SAME rows");
   need(lk.source_width_equality==="Q=R17"&&lk.existing_map_domain==="i<R17"&&lk.required_map_domain==="i<Q","L to K width and domain");
   need(norm(typeOf(get("k_to_l_source"),"k_six_prefixes_nine_l_parents"))===norm(map.k_to_l.complete_type),"exact separately supplied K-to-L type");
   has(map.application_fragment.body,"hKToJ i (by simpa only [hKR16] using hi)","K domain conversion");
   has(map.application_fragment.body,"hLToK i (by simpa only [hLR17] using hi)","L domain conversion");
   need(map.application_fragment.kind.includes("not a new original8 endpoint"),"conditional template qualification");
 });
 observe("Author first failure, focused correction, and exact creation bodies retained",()=>{
   const hist=JSON.parse(get("peer_support:author_history"));
   const first=JSON.parse(hist.original_comparison.body),focus=JSON.parse(hist.focused_result.body),repair=JSON.parse(hist.observer_correction.body);
   need(first.passed===4&&first.failed.length===1,"original4/5 outcome");
   need(first.failed[0].error.includes("preparation outcomes preserved"),"history-only failed predicate");
   need(focus.passed===1&&focus.failed.length===0&&focus.completed_groups_replayed===0,"focused1 outcome");
   need(repair.selected_source_change===false&&repair.audit_change===false&&repair.input_change===false,"observer-only correction");
   need(repair.removed_predicate==="input.history.preparation.every(x=>x.comparison_invocations===0)","exact old predicate");
   need(repair.inserted_predicate.includes('hasOwnProperty.call(x,"comparisons")'),"explicit old record field");
   need(hist.invocation_counts.corrected_whole_checker===0&&hist.selected_source_changes===0,"no whole replay or source edit");
   const inv=JSON.parse(get("creation_inverse"));
   need(inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.whole_bodies===3,"2/2/2/3 text inverse");
   need(inv.bodies.find(x=>x.role==="source").body===source&&inv.bodies.find(x=>x.role==="audit").body===audit,"whole selected inverse endpoints");
   need(inv.pairs[0].stages[0].inserted===source&&inv.pairs[1].stages[0].inserted===audit,"literal original creation spans");
 });
 observe("Late CommonFrame custody preserves original qualifications",()=>{
   const defs=get("peer_support:commonframe_recovered"),report=JSON.parse(get("peer_support:retained_center_report"));
   for(const name of ["CommonFrame","K3NotNine"])need(defs.includes(report.exact_definitions[name]),"literal recovered "+name);
   has(defs,"110 ≤ T ∧ Canonical (orbit 196 T) D ell","current row and lower clock");
   has(defs,"(∀ s, s ≤ T → ¬ Palindrome (orbit 196 s)) ∧ Palindrome (orbit 196 (T + 1))","first palindrome clock");
   has(defs,"OneNineClockProfiledRun T ell 3 W D E G","imported deeper profile");
   need(report.scope_limits.OneNineClockProfiledRun_body_not_located_in_this_bounded_intake===true,"bounded deeper-custody qualification");
   need(map.original_domain.commonframe_definition==="UNHELD","original frozen annotation retained");
   need(map.limits.includes("No fixed central value or bit is proved."),"no fixed-center conclusion");
 });
 observe("Manual review completeness and source-only execution boundary",()=>{
   const m=JSON.parse(get("peer_support:manual"));
   need(m.helper_assessments.length===3&&m.helper_assessments.every(x=>x.verdict==="VALID"&&x.nat_arguments<=4),"three bounded helper assessments");
   need(m.topics.length===14&&m.complete_source_read&&m.audit_read,"complete manual/API review");
   need(m.disclosure.includes("bounded manual confirmation"),"prior mathematical contribution disclosed");
   need(m.selected_changes===0&&m.native_calls===0&&m.author_or_ancestor_gate_replay===0,"unchanged source/no replay");
   need(input.previous_independent_comparisons===0,"sole new comparison");
 });
 const failed=observations.filter(x=>x.status!=="PASS");
 return {schema:"p196-even-middle-independent-observations-v1",status:failed.length?"FAIL_SOURCE_OBSERVATIONS":"PASS_SOURCE_ONLY",observations,passed:observations.length-failed.length,failed,comparison_invocations:1,native:0,scalar_enumeration:0,inverse_or_rank_evaluation:0,author_or_ancestor_replay:0};
}
