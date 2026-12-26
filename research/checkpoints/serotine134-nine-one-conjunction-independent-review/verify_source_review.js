function reviewRepair(I,H){
const checks=[],ck=(id,v)=>checks.push({id,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(x,p)=>{const h=H(x);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
for(const [k,v]of Object.entries(I.records))ck("input."+k,pin(v.content,v.pin));
const R=I.records,s=R.source.content,a=R.audit.content,b=R.baseline_source.content,ba=R.baseline_audit.content,d=JSON.parse(R.delta.content),api=JSON.parse(R.api.content),prior=JSON.parse(R.prior_review.content);
ck("prior.genuine",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit==="260b6e9ec94e4ce8fed53d43c745f045f54dfbdd"&&prior.checks_failed===0&&prior.blockers.length===0);
ck("current.pair",R.source.commit===I.reviewed_commit&&R.audit.commit===I.reviewed_commit&&I.reviewed_commit==="275ece5b1321712ced5423e0890ada1672836d01");
ck("baseline.source_pin",pin(b,d.baseline)&&pin(b,prior.source));ck("baseline.audit_pin",pin(ba,prior.audit));ck("prior.review_pin",pin(R.prior_review.content,d.baseline.genuine_peer));
ck("current.source_pin",pin(s,d.current.source));ck("current.audit_pin",pin(a,d.current.audit));ck("audit.entire_exact",a===ba);
ck("one.patch",d.patches.length===1&&d.patches[0].declaration==="growing_one_fourth");
const p=d.patches[0];ck("one.before_occurrence",b.split(p.before).length===2);ck("one.after_occurrence",s.split(p.after).length===2);
ck("whole.forward",b.replace(p.before,p.after)===s);ck("whole.inverse",s.replace(p.after,p.before)===b);
ck("private.type_exact",p.before.slice(0,p.before.indexOf(":= by"))===p.after.slice(0,p.after.indexOf(":= by")));
const decls=x=>[...x.matchAll(/^(?:private )?(?:theorem|def) (\w+)[\s\S]*?(?=^(?:private )?(?:theorem|def) |^#check|^#print|^end |\s*$)/gm)];
const starts=x=>[...x.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(m=>({name:m[1],start:m.index}));
const bs=starts(b),ss=starts(s);ck("40.names_exact",bs.length===40&&eq(bs.map(x=>x.name),ss.map(x=>x.name)));
for(let k=0;k<bs.length;k++){const bb=b.slice(bs[k].start,bs[k+1]?.start??b.length),nn=s.slice(ss[k].start,ss[k+1]?.start??s.length);ck("declaration."+bs[k].name,bs[k].name==="growing_one_fourth"?bb.replace(p.before,p.after)===nn:bb===nn);}
const module=prior.module,name=prior.endpoints[0].slice(module.length+1),f=module+"."+name;
const ps=s.indexOf("theorem "+name)+8+name.length,pe=s.indexOf(":= by",ps),as=a.indexOf("example")+7,ae=a.indexOf(":= by",as);
const raw=s.slice(ps,pe),araw=a.slice(as,ae),type=raw.trim(),atype=araw.trim();
ck("full.type_same",type===atype&&type===prior.full_public_types[f]&&atype===prior.full_expanded_types[f]);ck("full.raw_maps_same",raw===prior.raw_public_types[f]&&araw===prior.raw_expanded_types[f]);
ck("API.maps",api.full_public_types[f]===type&&api.full_expanded_types[f]===atype&&api.paired_commit===I.reviewed_commit);
ck("API.origins",api.source.commit===I.reviewed_commit&&api.audit.commit===I.reviewed_commit&&pin(s,api.source)&&pin(a,api.audit));
ck("imports_exact",eq(s.match(/^import .+$/gm),b.match(/^import .+$/gm))&&eq(a.match(/^import .+$/gm),ba.match(/^import .+$/gm)));
ck("options_exact",eq(s.match(/^set_option .+$/gm),b.match(/^set_option .+$/gm)));
ck("public.entire_proof_exact",s.slice(s.indexOf("\ntheorem "+name))===b.slice(b.indexOf("\ntheorem "+name)));
ck("no_holes_axioms_tactic_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b|#eval|linter\./.test((s+"\n"+a).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
ck("full_FQN_axiom_commands",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[f])&&eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[f]));
ck("print_inside_namespace",s.trimEnd().endsWith("end "+module)&&s.indexOf("#print axioms "+f)<s.lastIndexOf("end "+module));
ck("unique_scalar_goal_explicit",p.after.includes("have hxNine : x = 9 := by")&&p.after.includes("exact ⟨rfl, rfl, rfl, hxNine⟩"));
ck("same_three_binary_bounds",["c","d","e"].every(x=>p.after.includes("have h"+x+"Cases : "+x+" = 0 ∨ "+x+" = 1 := by omega")));
ck("simplification_only_hypotheses",!p.after.includes("⊢")&&p.after.includes("Nat.reduceMod] at _hback _hout"));
ck("no_new_caller_assumption",!p.after.includes("assume")&&p.after.slice(0,p.after.indexOf(":= by"))===p.before.slice(0,p.before.indexOf(":= by")));

const saved=JSON.parse(R.saved_failure.content),fb=JSON.parse(R.failure.content);
ck("saved_failure_pin",pin(R.saved_failure.content,fb.saved_original_acceptance));
ck("saved_original_identity",saved.identity.run_id===51928173233&&saved.identity.job_id===160550880822&&saved.identity.run_attempt===1&&saved.identity.head===fb.head_sha);
ck("saved_exact_failure",saved.failed_modules.length===1&&saved.failed_modules[0].source_commit===prior.reviewed_commit&&saved.failed_modules[0].private_theorem==="growing_one_fourth"&&saved.failed_modules[0].line===365&&saved.failed_modules[0].column===43&&saved.failed_modules[0].diagnostic.includes("No usable constraints"));
ck("saved_partial_partition",saved.native_conclusion==="failure"&&saved.accepted_modules.length===1&&saved.accepted_modules[0]==="P196.Actual196NongrowthAdjacency.EighteenAffineIncomingProfile"&&saved.unattempted_modules.length===1&&saved.root_original_transcript_review.accepted_endpoint_count===1&&!saved.root_original_transcript_review.full_cohort_native_acceptance);

return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,full_public_types:{[f]:type},full_expanded_types:{[f]:atype},raw_public_types:{[f]:raw},raw_expanded_types:{[f]:araw},operations:{native:0,original_endpoint:0,original_payload:0,scalar_census:0,source_edits:0,ref_mutations:0}};
}
function runAll(I){const D=Function(I.digest_support.streaming_digests+";return makeStreamingDigests();")();const H=Function("D",I.digest_support.hash_text+";return hashText;")(D);return reviewRepair(I,H);}
