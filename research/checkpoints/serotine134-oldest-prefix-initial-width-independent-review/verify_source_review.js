export function verifySource(input,H) {

function decls(s){const m=[...s.matchAll(/^(private )?(theorem|def)\s+([A-Za-z0-9_']+)\b/gm)];return m.map((a,i)=>{let b=s.slice(a.index,i+1<m.length?m[i+1].index:s.length);const e=b.slice(a[0].length).search(/^(?:\/--|\/-!|#|end\b)/m);if(e>=0)b=b.slice(0,a[0].length+e);b=b.trimEnd();let p=b.indexOf(":=");return{name:a[3],private:!!a[1],kind:a[2],block:b,head:p<0?b:b.slice(0,p).trimEnd(),body:p<0?"":b.slice(p+2).trim()};});}
const by=(a,n)=>a.find(v=>v.name===n);
const sig=d=>d.head.replace(/^(?:private )?theorem\s+\S+\s*/,"").trim();
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const occur=(s,t)=>s.split(t).length-1;
const lines=(s,p)=>s.split("\n").filter(x=>x.startsWith(p));
return (function(input,H){
 const {cfg,source,audit,baseline,baselineAudit,prior,priorRaw,delta,foundation,failure,diagnostic}=input,checks=[];
 const check=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
 const old=decls(baseline),cur=decls(source),module="P196.Actual196NongrowthAdjacency.OldestSeedFoldedPrefixImageObstruction";
 const names=["forbidden_oldest_prefix_no_predecessor","actual196_row_cannot_have_oldest_prefix"],fqns=names.map(x=>module+"."+x),types=Object.fromEntries(names.map(n=>[module+"."+n,sig(by(cur,n))]));
 const ats=[...audit.matchAll(/^example\s+([\s\S]*?)\s*:=/gm)].map(x=>x[1].trim());
 const expected={source:{bytes:10805,git_blob:"d0eb603e1e2baaf4dc6c4af3d25093a396ac4854",sha256:"454e5c044e2c48b6700f6c5eff2753c55aa0eddcd1a15dc287cd87884c611df6"},baseline:{bytes:10716,git_blob:"913922704d58d3a37583fe156c612cf4d04615be",sha256:"38272b9a4ce02d4027e843d782a8ff67d77094059f6affc1dba941128549ae34"},audit:{bytes:1202,git_blob:"47a2af2b22af11c7e6b5461c5daa2c13c823c30d",sha256:"6befb7518428bf99fa54c27d01e1d91848514c373580a64aad79d724b93f6c78"},prior:{bytes:32228,git_blob:"bf651533dc6d8418b41439ab0267aacab2c5c85c",sha256:"2d3433bf2ca67d07c2a80649d2940874a0f16ca4636d5c3b3c99356451422afc"}};
 for(const [label,s] of [["source",source],["baseline",baseline],["audit",audit],["prior",priorRaw]])for(const [k,v]of Object.entries(expected[label]))check(label+"_"+k,H(s)[k]===v);
 check("prior_standard_schema",prior.schema==="p196-independent-source-api-review-v1");
 check("prior_exact_source_pair",prior.reviewed_commit===cfg.baseline);
 check("prior_exact_endpoints",same(prior.endpoints,fqns));
 check("patch_before_unique",occur(baseline,delta.exact_patch.before)===1);
 check("patch_after_unique",occur(source,delta.exact_patch.after)===1);
 check("full_forward_reconstruction",baseline.replace(delta.exact_patch.before,delta.exact_patch.after)===source);
 check("full_inverse_reconstruction",source.replace(delta.exact_patch.after,delta.exact_patch.before)===baseline);
 check("exact_89_byte_net_change",H(source).bytes-H(baseline).bytes===89);
 check("whole_audit_unchanged",audit===baselineAudit);
 check("all_declarations_preserved",same(old.map(x=>[x.private,x.kind,x.name]),cur.map(x=>[x.private,x.kind,x.name])));
 check("exact_two_public_theorems",same(cur.filter(x=>!x.private&&x.kind==="theorem").map(x=>x.name),names));
 for(const d of old){const c=by(cur,d.name);check("same_header_"+d.name,d.head===c.head);if(d.name!==names[1])check("same_body_"+d.name,d.block===c.block);}
 for(let i=0;i<names.length;i++){const f=fqns[i];check("prior_type_"+names[i],types[f]===prior.full_public_types[f]);check("prior_expanded_"+names[i],types[f]===prior.full_expanded_types[f]);check("full_audit_type_"+names[i],types[f]===ats[i]);check("audit_application_"+names[i],audit.includes("exact "+f+(i===0?" p L ha hL hp":" k d W hc hW hp")));}
 check("same_generic27_hypothesis",types[fqns[0]].includes("(hL : 27 ≤ L)"));
 check("same_actual28_hypothesis",types[fqns[1]].includes("(hW : 28 ≤ W)"));
 check("same_actual_prefix_hypothesis",types[fqns[1]].includes("(hp : ∀ i : Nat, i < 27 → columnSum d W i = forbiddenPrefix i) : False"));
 check("source_full_axiom_commands",same([...source.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),fqns));
 check("audit_full_axiom_commands",same([...audit.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),fqns));
 check("imports_unchanged",same(lines(source,"import "),lines(baseline,"import ")));
 check("Foundation_only",same(lines(source,"import "),["import P196.Foundations.LychrelDigitSums"]));
 check("options_unchanged",same(lines(source,"set_option "),lines(baseline,"set_option ")));
 check("open_namespaces_unchanged",same(lines(source,"open "),lines(baseline,"open ")));
 for(const token of ["sorry","admit","unsafe","native_decide"])check("no_"+token,!new RegExp("\\b"+token+"\\b").test(source));
 check("no_new_axiom",!/^(?:private )?axiom\b/m.test(source));
 check("no_disabled_linter",!source.includes("linter."));
 check("failed_decide_removed",!source.includes(delta.exact_patch.before));
 check("original_length_equality_retained",source.includes("have hlength := DecimalQuantitativeMass.decimalLength_of_canonical 196 d W hc"));
 check("accepted_width_at_zero",source.includes("obtain ⟨e, L, he, _, hupp⟩ := DecimalWidthGrowth.numeric196_width_bounds 0"));
 check("same196_canonical_length",source.includes("have hlength' := DecimalQuantitativeMass.decimalLength_of_canonical 196 e L he"));
 check("existing_omega_retained",source.includes(delta.exact_patch.after+"    omega\n  | succ k =>"));
 check("successor_branch_byte_exact",by(cur,names[1]).body.split("  | succ k =>")[1]===by(old,names[1]).body.split("  | succ k =>")[1]);
 const wa="theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7",la="theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L";
 check("actual_width_API_signature",foundation.includes(wa));
 check("actual_canonical_length_API_signature",foundation.includes(la));
 check("accepted_Foundation_identity",H(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&H(foundation).sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
 check("original_failure_source",failure.source_pair===cfg.baseline&&failure.status==="ORIGINAL_COMPILE_FAILED_NO_OBJECT");
 check("original_failure_run",failure.run_id===51888796390&&failure.job_id===160425113496);
 check("original_failure_no_acceptance",failure.transcript_review.accepted_module_count===0&&failure.transcript_review.accepted_endpoint_count===0&&failure.transcript_review.stages[0].object_hashes_after[module]===null);
 check("actual_single_decide_error",failure.diagnostic.error_count===1&&diagnostic.includes("tactic 'decide' failed")&&diagnostic.includes("DecimalQuantitativeMass.decimalLength 196 = 3"));
 check("failed_axiom_print_not_credit",diagnostic.includes("sorryAx")&&failure.qualification.includes("Neither endpoint has native acceptance"));
 check("current_native_pending",delta.native_acceptance===false&&delta.status==="SOURCE_ONLY_NATIVE_PENDING");
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,module,fqns,types,audit_types:Object.fromEntries(fqns.map((f,i)=>[f,ats[i]])),old_declarations:old,current_declarations:cur,used_api_signatures:{numeric196_width_bounds:wa,decimalLength_of_canonical:la}};
})(input,H);
}
