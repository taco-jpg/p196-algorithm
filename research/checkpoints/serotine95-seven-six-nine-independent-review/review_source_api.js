function reviewSevenSixNine(i,U,G){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}},cp=(n,s,p)=>{for(const[k,v]of Object.entries(pin(s)))ck(n+" "+k,v===p[k]);};
const s=i.source.content,a=i.audit.content,d=i.provider.content,accept=JSON.parse(i.acceptance.content),module="P196.Actual196NongrowthAdjacency.SevenSixNineAffineIncomingProfile",provider="P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile",endpoint=module+".actual196_seven_six_nine_affine_incoming_profile";
cp("exact source",s,i.expectedSource);cp("exact audit",a,i.expectedAudit);
for(const[n,f]of Object.entries({source:i.source,audit:i.audit,provider:i.provider,acceptance:i.acceptance}))ck("actual complete Git "+n,f.sha===pin(f.content).git_blob);
function defs(t){const m=[...t.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return Object.fromEntries(m.map((x,n)=>[x[1],t.slice(x.index,n+1<m.length?m[n+1].index:t.indexOf("#print axioms",x.index)).trim()]));}
const sd=defs(s),pd=defs(d),donors=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","same_canonical_columns","actual_predecessor","growing_head_small","ng_0_0_seven","ng_seven_two_second","growing_seven_two_second"];
for(const n of donors)ck("literal donor "+n,sd[n]===pd[n]);
ck("12 donor and3 new declarations",Object.keys(sd).length===15&&Object.keys(sd).filter(x=>!donors.includes(x)).sort().join(",")==="actual196_seven_six_nine_affine_incoming_profile,growing_seven_six_nine_profile,growing_seven_six_nine_third");
const known=accept.accepted.find(x=>x.module===provider);
ck("provider native accepted",accept.full_cohort_native_acceptance===true&&accept.checks_failed===0&&!!known);
ck("provider exact source bytes",known.source_sha256===pin(d).sha256&&known.source_bytes===pin(d).bytes);
ck("provider original three stages",known.stage_receipts.length===3&&known.stage_receipts.every(x=>x.status==="PASS"));
ck("provider allowed axioms",Object.values(known.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
const sm=/^theorem (\w+)/m.exec(s),am=/^example\b/m.exec(a),raw=s.slice(sm.index+sm[0].length,s.indexOf(":=",sm.index)),araw=a.slice(am.index+am[0].length,a.indexOf(":=",am.index)),type=raw.trim();
ck("one exact endpoint",sm[1]==="actual196_seven_six_nine_affine_incoming_profile"&&[...s.matchAll(/^theorem /gm)].length===1);
ck("complete raw source audit",raw===araw);ck("full11 direct arguments",a.includes(endpoint+" k W b d hk hcanon hW hb h0 h1 h2\n"));
ck("only exact public provider import",eq([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums",provider]));
ck("audit selected module",eq([...a.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[module]));

for(const t of[s,a]){ck("exact axiom query",t.includes("#print axioms "+endpoint+"\n"));ck("no forbidden proof tokens",!/^\s*(?:axiom|opaque)\b/m.test(t)&&!/\b(?:sorry|admit|native_decide|run_tac|unsafe)\b/.test(t));}
ck("exact public obstruction application",s.includes(provider+".actual196_three_thirteen_impossible\n      (k-1) L a (by omega) hprev (by omega) hp0 hp1"));
ck("public obstruction not recopied",!sd.actual196_three_thirteen_impossible);
for(const f of["(hk : 2 ≤ k)","(hcanon : Canonical (orbit 196 k) d W)","(hW : 5 ≤ W)","(hb : b ≤ 1)","6 ≤ W ∧ (b = 0 → 8 ≤ W)","Canonical (orbit 196 (k-1)) a L","Admissible L (columnSum a L) ∧ 5 ≤ L","nextWidth (columnSum a L) L = W","nextColumns (columnSum a L) L i = columnSum d W i","carry (columnSum a L) L = 1 ∧ L+1 = W","∃ h : Nat, h ≤ 1 ∧ h ≤ b","= [16,9,9-5*b]","= [0,1,1,1-b]","= [1,0,0,h]","(L = 5 → b = 1 ∧ h = 1)","(L = 6 → b = 1 ∧ h = 0)"])ck("full actual field "+f,type.includes(f));
ck("L4 collision same low2 high2",s.includes("have hi : L-2 = 2 := by omega")&&s.includes("rw [hi] at hh2"));
ck("L5 collision same low2 high3",s.includes("have hi : L-3 = 2 := by omega")&&s.includes("exact hl2"));
ck("L6 collision same low3 high3",s.includes("have hi : L-3 = 3 := by omega")&&s.includes("exact hl3"));
const diag={assignments:0,antecedents:0,failures:[],solutions:[]};for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let b=0;b<=1;b++){diag.assignments++;if(l===Math.floor((x+1)/10)&&0===Math.floor((x+h)/10)&&(x+1)%10+9===9+5*b){diag.antecedents++;diag.solutions.push({x,l,h,b});if(x!==9-5*b||l!==1-b||h>b)diag.failures.push({x,l,h,b});}}
ck("new scalar preserves wrap exactly",diag.assignments===152&&diag.antecedents===3&&!diag.failures.length&&diag.solutions.some(x=>x.x===9&&x.b===0&&x.l===1&&x.h===0));
const bad=checks.filter(x=>!x.pass),binding=f=>({commit:f.commit,path:f.path,...pin(f.content),git_blob_sha1:pin(f.content).git_blob});
return{schema:"p196-independent-source-api-review-v1",status:bad.length?"BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95/Bowen",source_author:"R134 /root/verification_access",authorship_disclosure:"Root suggested the direct continuation and the L6 boundary, but did not author or edit this Lean source. Exact R134 source is reviewed here.",reviewed_commit:i.source.commit,module,endpoints:[endpoint],source:binding(i.source),audit:binding(i.audit),imports:["P196.Foundations.LychrelDigitSums",provider],full_public_types:{[endpoint]:type},full_expanded_types:{[endpoint]:araw.trim()},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:araw},full_expanded_audit_matches_public_type_byte_for_byte:raw===araw,explicit_argument_counts:{[endpoint]:11},checks_passed:checks.length-bad.length,checks_failed:bad.length,blockers:bad.map(x=>x.name),checks,provider_reuse:{source:binding(i.provider),original_acceptance:binding(i.acceptance),literal_declarations:donors,public_obstruction:provider+".actual196_three_thirteen_impossible",native_acceptance:true,portable_object_custody:"PENDING"},new_scalar_diagnostics:diag,findings:i.findings,native_acceptance:false,operations:{native_commands:0,original_endpoint_requests:0,accepted_proof_replays:0,ref_mutations:0},P196_status:"UNDECIDED"};
}
