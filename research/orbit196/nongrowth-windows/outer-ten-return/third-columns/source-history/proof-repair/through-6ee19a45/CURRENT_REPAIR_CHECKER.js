raw=>{const matches=[...raw.matchAll(/^(private )?(theorem|def)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];return matches.map((m,j)=>{const end=j+1<matches.length?matches[j+1].index:raw.indexOf("\n#check",m.index);const body=raw.slice(m.index,end<0?raw.length:end).trimEnd();const split=body.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],header:body.slice(0,split),body,start:m.index};});}

function reviewTenThirdRepair(i,H){
 const out=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail=null)=>{out.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 for(const k of ["original","current","audit","delta","failure","failure_log","prior_peer"])check("whole exact "+k,eq(H.fingerprint(i[k].raw),i[k].pin));
 const d=JSON.parse(i.delta.raw),f=JSON.parse(i.failure.raw),p=JSON.parse(i.prior_peer.raw);
 check("delta original pin",eq(d.original,i.original.pin));check("delta current pin",eq(d.repaired,i.current.pin));
 check("delta unchanged full audit",eq(d.unchanged_full_literal_audit,i.audit.pin));
 check("delta actual failure pin",eq(d.original_failure,i.failure.pin));check("delta exact complete log",eq(d.original_log,i.failure_log.pin));
 const before=d.operation.before,after=d.operation.after;
 check("only requested private declaration",d.operation.declaration==="stable_of_not_exception");
 check("one old proof occurrence",i.original.raw.split(before).length===2);
 check("one new proof occurrence",i.current.raw.split(after).length===2);
 check("whole forward reconstruction",i.original.raw.replace(before,after)===i.current.raw);
 check("whole inverse reconstruction",i.current.raw.replace(after,before)===i.original.raw);
 const a=i.read_declarations(i.original.raw),b=i.read_declarations(i.current.raw);
 check("all33 declaration names/kinds exact",a.length===33&&b.length===33&&a.every((x,j)=>x.name===b[j].name&&x.kind===b[j].kind&&x.private===b[j].private));
 check("all33 complete headers unchanged",a.every((x,j)=>x.header===b[j].header));
 check("six complete definitions unchanged",a.filter(x=>x.kind==="def").length===6&&a.filter(x=>x.kind==="def").every(x=>x.body===b.find(y=>y.name===x.name).body));
 const changed=a.filter((x,j)=>x.body!==b[j].body);
 check("exactly one proof body changed",changed.length===1&&changed[0].name==="stable_of_not_exception");
 check("all32 other declarations unchanged",a.filter(x=>x.name!=="stable_of_not_exception").every(x=>x.body===b.find(y=>y.name===x.name).body));
 const pubs=a.filter(x=>x.kind==="theorem"&&!x.private);
 check("all3 complete public declarations unchanged",pubs.length===3&&pubs.every(x=>x.body===b.find(y=>y.name===x.name).body));
 const cmds=raw=>raw.split("\n").filter(x=>x.trimStart().startsWith("#"));
 check("six unchanged source queries",cmds(i.original.raw).length===6&&eq(cmds(i.original.raw),cmds(i.current.raw)));
 check("six full audit queries",cmds(i.audit.raw).length===6);
 check("imports namespaces options exact",i.original.raw.slice(0,a[0].start)===i.current.raw.slice(0,b[0].start));
 check("prior genuine current source authority exact",p.source.git_blob_sha1===i.original.pin.git_blob_sha1&&eq(p.full_literal_audit,i.audit.pin)&&p.reviewer==="/root"&&p.current_comparisons===133&&p.mathematical_assessments===19);
 check("three original/full interfaces retained",eq(p.interfaces.map(x=>x.arity),[4,5,5])&&eq(p.queries,{source:6,audit:6}));
 check("actual failed run exact",f.run===52907214412&&f.job===163795775804&&f.head==="c54604e2f1b28d4b035f52162d9457e72f10a151"&&f.attempt===1);
 check("failed source/full binding",eq(f.source,i.original.pin)&&eq(f.full_literal_audit,i.audit.pin));
 check("single actual error line194",eq(f.actual_failure.compiler_error_locations,[194])&&(i.failure_log.raw.match(/: error:/g)||[]).length===1&&i.failure_log.raw.includes(".lean:194:2: error: omega could not prove the goal:"));
 check("complete log custody",["bytes","sha256","git_blob_sha1"].every(k=>f.complete_compile_log[k]===i.failure_log.pin[k]));
 check("failure zero admission and no later gates",eq(f.actual_failure.admitted_modules,[])&&f.actual_failure.default_replay_entered===false&&f.actual_failure.full_literal_audit_entered===false);
 check("failed source consumption and once charge retained",f.source_claim_remains_consumed===true&&f.whole_seconds_added_once==="24.778506273"&&f.leaf_seconds_included_in_whole===true);
 const header=a.find(x=>x.name==="stable_of_not_exception").header;
 check("blocked hypothesis unchanged and explicit",header.includes("(blocked : (x=5 ∨ x=14) → (y=4 ∨ y=13) → False)"));
 check("explicit four-way source support split",after.includes("unfold ThirdSourceSupport at support\n  unfold StableThirdSourceSupport\n  rcases support with h4 | h5 | h13 | h14"));
 check("unchanged x4 branch injection",after.includes("· exact Or.inl h4"));
 check("unchanged x13 branch injection",after.includes("· exact Or.inr (Or.inr (Or.inl h13))"));
 check("x5 interval branches use second disjunct",after.includes("refine Or.inr (Or.inl ⟨hx, ?_⟩)")&&after.includes("rcases hy with h4 | h79 | h13 | h1618"));
 check("x14 interval branches use fourth disjunct",after.includes("refine Or.inr (Or.inr (Or.inr ⟨hx, ?_⟩))")&&after.includes("rcases hy with h4 | h78 | h13 | h1618"));
 for(const [x,y] of [["Or.inl hx","Or.inl h4"],["Or.inl hx","Or.inr h13"],["Or.inr hx","Or.inl h4"],["Or.inr hx","Or.inr h13"]])check("correct blocked application "+x+" / "+y,after.includes("(blocked ("+x+") ("+y+")).elim"));
 check("each surviving interval re-injected exactly",(after.match(/exact Or.inl h7[89]/g)||[]).length===2&&(after.match(/exact Or.inr h1618/g)||[]).length===2);
 check("changed proof contains no new computation or axiom",!/\b(omega|decide|native_decide|sorry|admit|axiom)\b/.test(after));
 check("existing source resource policy unchanged",eq(i.original.raw.match(/^set_option .*$/gm),i.current.raw.match(/^set_option .*$/gm)));
 return{status:"PASS_GENUINE_FOCUSED_TEN_THIRD_REPAIR_SOURCE_NATIVE_PENDING",current_comparisons:out.length,results:out,native_execution:0,provider_execution:0,experiment_reruns:0,prior133_review_rerun:false};
}

function checkTenThirdRepair(input,H) { input.read_declarations=declarations; return reviewTenThirdRepair(input,H); }
