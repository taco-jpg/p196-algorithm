function reviewFourteenThirteenNine(i,U,G){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}},cp=(n,s,p)=>{for(const[k,v]of Object.entries(pin(s)))ck(n+" "+k,v===p[k]);};
const s=i.source.content,a=i.audit.content,d=i.donor.content,accepted=JSON.parse(i.acceptance.content),module="P196.Actual196NongrowthAdjacency.FourteenThirteenNineIncomingProfile",endpoint=module+".actual196_fourteen_thirteen_nine_incoming_profile";
cp("exact source",s,i.expectedSource);cp("exact audit",a,i.expectedAudit);
ck("actual source Git",i.source.sha===pin(s).git_blob);ck("actual audit Git",i.audit.sha===pin(a).git_blob);ck("actual donor Git",i.donor.sha===pin(d).git_blob);ck("actual saved acceptance Git",i.acceptance.sha===pin(i.acceptance.content).git_blob);
function defs(t){const m=[...t.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return Object.fromEntries(m.map((x,n)=>[x[1],t.slice(x.index,n+1<m.length?m[n+1].index:t.indexOf("#print axioms",x.index)).trim()]));}
const sd=defs(s),dd=defs(d),donors=["NgCell","ng_cell","same_canonical_columns","actual_predecessor","growing_outer_at_most_ten","ng_fourteen","ng_fourteen_four_second"];
for(const n of donors)ck("literal accepted helper "+n,sd[n]===dd[n]);
ck("only seven donor and one new private declarations",Object.keys(sd).length===9&&Object.keys(sd).filter(n=>!donors.includes(n)).sort().join(",")==="actual196_fourteen_thirteen_nine_incoming_profile,ng_zero_one_nine");
const donor=accepted.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile");
ck("saved native acceptance",accepted.checks_failed===0&&accepted.full_cohort_native_acceptance===true&&!!donor);
ck("accepted exact donor source",donor.source_sha256===pin(d).sha256&&donor.source_bytes===pin(d).bytes);
ck("accepted three donor stages",donor.stage_receipts.length===3&&donor.stage_receipts.every(x=>x.status==="PASS"));
ck("accepted donor axiom subset",Object.values(donor.observed_axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
const sm=/^theorem (\w+)/m.exec(s),am=/^example\b/m.exec(a),raw=s.slice(sm.index+sm[0].length,s.indexOf(":=",sm.index)),araw=a.slice(am.index+am[0].length,a.indexOf(":=",am.index)),type=raw.trim();
ck("one public and one full audit",[...s.matchAll(/^theorem /gm)].length===1&&[...a.matchAll(/^example\b/gm)].length===1);
ck("complete literal raw API",raw===araw);ck("complete trimmed API",type===araw.trim());
ck("nine direct callers",a.includes(endpoint+" k W d hk hcanon hW h0 h1 h2\n"));

ck("source Foundation only",eq([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
ck("audit selected import only",eq([...a.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[module]));
ck("public exact namespace",s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n"));
for(const t of[s,a]){ck("fully qualified axiom query",t.includes("#print axioms "+endpoint+"\n"));ck("no forbidden proof tokens",!/^\s*(?:axiom|opaque)\b/m.test(t)&&!/\b(?:sorry|admit|native_decide|run_tac|unsafe)\b/.test(t));}
for(const f of ["(hk : 0 < k)","(hcanon : Canonical (orbit 196 k) d W)","(hW : 5 ≤ W)","6 ≤ W ∧ ∃ r","Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i","= [7,6,9+5*b]","= [0,0,0,b]","= [0,0,1,1]","(W = 6 → b = 1)"])ck("retained full field "+f,type.includes(f));
ck("width orientation preserves W",s.includes("have hWL : W = L := by")&&s.includes("using hrwidth.symm\n  subst hWL"));
ck("width5 uses same carry2",s.includes("have hind : W-3 = 2 := by omega")&&s.includes("simpa only [hind] using hh3"));
ck("width6 uses same carry3",s.includes("have hind : W-3 = 3 := by omega")&&s.includes("intro hwidth"));
const diag={assignments:0,antecedents:0,failures:[]};for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){diag.assignments++;if(l===Math.floor(x/10)&&1===Math.floor((x+h)/10)&&9+10*(l+1)===2*x+h){diag.antecedents++;if(x!==9+5*l||h!==1)diag.failures.push({x,l,h});}}
ck("new scalar exact finite diagnostic",diag.assignments===76&&diag.antecedents===2&&diag.failures.length===0);
const bad=checks.filter(x=>!x.pass),binding=(f,p)=>({...pin(f.content),commit:p.commit,path:p.path,git_blob_sha1:pin(f.content).git_blob});
return{schema:"p196-independent-source-api-review-v1",status:bad.length?"BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95/Bowen",source_author:"R126 /root/earlier_witness_source",authorship_disclosure:"Root provided the mathematical outline and now reviews R126's exact Lean realization; Root did not author or edit the Lean source.",reviewed_commit:i.source.commit,module,endpoints:[endpoint],source:binding(i.source,i.source),audit:binding(i.audit,i.audit),imports:["P196.Foundations.LychrelDigitSums"],full_public_types:{[endpoint]:type},full_expanded_types:{[endpoint]:araw.trim()},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:araw},full_expanded_audit_matches_public_type_byte_for_byte:raw===araw,explicit_argument_counts:{[endpoint]:9},checks_passed:checks.length-bad.length,checks_failed:bad.length,blockers:bad.map(x=>x.name),checks,donor_reuse:{source:{commit:i.donor.commit,path:i.donor.path,...pin(d)},acceptance:{commit:i.acceptance.commit,path:i.acceptance.path,...pin(i.acceptance.content)},literal_declarations:donors},new_scalar_diagnostics:diag,findings:i.findings,native_acceptance:false,operations:{native_commands:0,original_endpoint_requests:0,accepted_proof_replays:0,ref_mutations:0},P196_status:"UNDECIDED"};
}
