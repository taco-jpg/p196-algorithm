function reviewZeroRunRepair(d,H){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass){store("zrr1_root_failed_checks",checks);throw Error(name);}},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=H.fingerprint,delta=JSON.parse(d.delta),prior=JSON.parse(d.prior_peer),authorInputs=JSON.parse(d.author_inputs).inputs;
 for(const[k,v]of Object.entries(d))if(authorInputs[k])C("complete exact input "+k,eq(fp(v),authorInputs[k]));
 C("original source bound by original genuine peer",eq(fp(d.old_source),prior.source)&&eq(fp(d.audit),prior.full_literal_audit));
 C("original and current source bound by exact delta",eq(fp(d.old_source),delta.original_source)&&eq(fp(d.source),delta.current_source)&&eq(fp(d.audit),delta.unchanged_full_literal_audit));
 C("only two named private bodies",delta.edits.length===2&&eq(delta.edits.map(e=>e.declaration),["first_prefix_rows","second_prefix_rows"]));
 let forward=d.old_source;
 for(const e of [...delta.edits].sort((a,b)=>b.original_start-a.original_start)){
  C("exact original complete private body "+e.declaration,d.old_source.slice(e.original_start,e.original_end)===e.before);
  C("same complete private declaration header "+e.declaration,d.old_source.slice(0,e.original_start).endsWith(e.header_unchanged)&&d.source.includes(e.header_unchanged));
  C("no theorem type or premise in replacement "+e.declaration,!/^\s*(?:theorem|def|axiom|set_option|import)\b/m.test(e.after));
  forward=forward.slice(0,e.original_start)+e.after+forward.slice(e.original_end);
 }
 C("complete forward source reconstruction",forward===d.source);
 let reverse=d.source;for(const e of [...delta.edits].reverse()){C("unique current repair body "+e.declaration,reverse.split(e.after).length===2);reverse=reverse.replace(e.after,e.before);}
 C("whole exact inverse reproduces original bytes",reverse===d.old_source);
 const matches=s=>[...s.matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)\b/gm)],old=matches(d.old_source),now=matches(d.source);
 C("same18 declaration names order",old.length===18&&eq(old.map(m=>m[1]),now.map(m=>m[1])));
 const section=(s,ms,i)=>s.slice(ms[i].index,i+1<ms.length?ms[i+1].index:s.length),head=s=>s.slice(0,s.indexOf(":="));
 for(let i=0;i<old.length;i++){const name=old[i][1],a=section(d.old_source,old,i),b=section(d.source,now,i);C("complete unchanged declaration header "+name,head(a)===head(b));if(!delta.edits.some(e=>e.declaration===name))C("whole unchanged declaration "+name,a===b);}
 C("imports macros namespace and options exact",d.source.slice(0,now[0].index)===d.old_source.slice(0,old[0].index));
 const output=s=>s.split("\n").filter(x=>x.startsWith("#")),sourceOutputs=output(d.source),auditOutputs=output(d.audit);
 C("same eight ordered source outputs",sourceOutputs.length===8&&eq(sourceOutputs,output(d.old_source)));
 C("same eight literal outputs and four literals",auditOutputs.length===8&&[...d.audit.matchAll(/^theorem\s/gm)].length===4);
 C("no bypass in current source",!/\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|#eval|#reduce/.test(d.source));
 const actualLines=[...d.log.matchAll(/\.lean:(\d+):\d+: error:/g)].map(v=>Number(v[1]));
 C("all9 actual failed diagnostics remain bound",eq(actualLines,[83,84,81,97,99,101,102,107,95])&&fp(d.log).git_blob_sha1==="23e42ea52d580e123c934abfabe80363f6636111");
 C("old source rejected and no acceptance inferred",d.log.includes("sorryAx")&&delta.actual_failure.admission===false&&delta.actual_failure.run===52909898697);
 C("original empty noPred2 equation",d.fast_pred.includes("def noPred2 : List Nat → Nat → Nat → List (List Nat)\n  | [], _, _ => [[]]"));
 C("original terminal overflow Boolean equation",d.fast_pred.includes("| [], a, _, y =>\n      cond (Nat.beq (a / 10) y || Nat.beq ((a + 1) / 10) y) [[]] []"));
 C("original overflow head guard rejects11",d.fast_pred.includes("def ovPred2 : List Nat → List (List Nat)\n  | [] => []\n  | v :: p =>\n      cond (Nat.blt 0 v && Nat.ble v 10)"));
 C("original singleton positive-head filter",d.fast_pred.includes("def headPos (s : List Nat) : Bool := Nat.blt 0 (s.headD 0)")&&d.fast_pred.includes("(noPred2 p 0 0).filter headPos ++ ovPred2 p"));
 const first=delta.edits[0].after,second=delta.edits[1].after;
 C("first exact empty base proved by rfl",first.includes("have noBase : noPred2 [] 0 0=[[]] := rfl"));
 C("first same arbitrary-m run with explicit singleton simplification",first.includes("simpa only [List.append_nil,noBase,List.map_cons,List.map_nil] using\n      Direct196Overflow.ZeroGapA.no_run m []"));
 C("first unchanged imported front followed by definitional map reduction",first.includes("rw [retainedAFlatFront (List.replicate m 0),run]\n    rfl"));
 C("first final reduction only singleton filter and head11 overflow",first.endsWith("  rw [flat]\n  rfl\n\n"));
 C("second three exact terminal bases by rfl",["have noBase : noPred2 [] 0 0=[[]] := rfl","have zeroBase : ovTailPred2 [] 0 0 0=[[]] := rfl","have nineBase : ovTailPred2 [] 9 1 1=[[]] := rfl"].every(z=>second.includes(z)));
 C("second arbitrary-m identities remain original",second.includes("Direct196Overflow.ZeroGapA.no_run m []")&&second.includes("(retainedSecondGrowingRuns m []).1")&&second.includes("(retainedSecondGrowingRuns m []).2"));
 C("second explicit singleton map normalization",["noBase","zeroBase","nineBase"].every(z=>second.includes("simpa only [List.append_nil,"+z+",List.map_cons,List.map_nil] using")));
 C("second exact flat front and singleton reduction",second.includes("rw [retainedSecondFlatFront (List.replicate m 0),run]\n    rfl"));
 C("second exact three growing families and definitional reductions",second.includes("rw [retainedSecondGrowingFront (List.replicate m 0),zeroRun,nineRun]\n    rfl")&&second.endsWith("  rw [flat,growing]\n  rfl\n\n"));
 C("no finite inverse enumeration introduced",delta.edits.every(e=>!/\b(?:decide|native_decide|interval_cases|cases|induction|unfold|simp_all)\b/.test(e.after)));
 C("same original no_run supplier",d.zero_a.includes("theorem no_run")&&d.zero_a.includes("List.replicate m 0"));
 C("same original overflow_runs supplier",d.zero_second.includes("theorem overflow_runs")&&d.zero_second.includes("List.replicate m 9"));
 C("same public arities retained",eq(prior.interfaces?.map(z=>z.arity)??prior.public_arities,[8,9,7,0]));
 return{schema:"p196-root-genuine-zero-run-repair01-source-review-v1",status:"PASS_CURRENT_EXACT_PRIVATE_PROOF_REPAIR",checks,current_comparisons:checks.length,source:fp(d.source),full_literal_audit:fp(d.audit),original_source:fp(d.old_source),prior_genuine_peer:fp(d.prior_peer),prior_suite_repeated:false,changed_private_bodies:2,unchanged_headers:18,unchanged_declarations:16,public_arities:[8,9,7,0],source_query_outputs:8,audit_query_outputs:8,literal_declarations:4,native_execution:0,provider_execution:0};
}