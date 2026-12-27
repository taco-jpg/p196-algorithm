function originalText(x){const r=x.original_builder_result;
const v={};for(const k of["module","source","source_sha256","source_snapshot","started_utc","lean_sha256","checker_sha256"])v[k]=r[k];
v.steps=r.steps.map(s=>Object.fromEntries(["name","command","exit_code","seconds","maxrss_kib","log","log_sha256"].map(k=>[k,s[k]])));v.passed=r.passed;v.source_unchanged=r.source_unchanged;if(r.olean_sha256)v.olean_sha256=r.olean_sha256;
if(r.axioms){v.axioms={};for(const n of x.expected_audits.filter(n=>r.axioms[n]?.length))v.axioms[n]=r.axioms[n];for(const n of x.expected_audits.filter(n=>r.axioms[n]?.length===0))v.axioms[n]=r.axioms[n];v.axiom_audit_passed=r.axiom_audit_passed;}
return JSON.stringify(v,null,2)+"\n";}
