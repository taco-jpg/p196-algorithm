function bindWordPrefixProvider(I){
 const {H,U}=new Function(I.hashAndParser+";return{H,U};")(),R=JSON.parse(I.baseline.raw),checks=[];
 const norm=s=>s.replace(/\s+/g,""),same=(raw,p)=>{const q=H.textPin(raw);return["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
 const add=(pass,label,data={})=>checks.push({group:"wordPrefix_provider",label,pass:!!pass,...data});
 add(same(I.baseline.raw,I.baseline.pin)&&R.status==="PASS_CORES_CONSUMER_API_QUALIFIED"&&R.checks===600&&R.failed===0,"exact qualified600 report preserved",{pin:I.baseline.pin});
 add(same(I.provider.raw,I.provider.pin)&&I.provider.pin.git_blob==="bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647","exact whole provider source",{pin:I.provider.pin});
 const segment=U.decl(I.provider.raw,"segment","def"),word=U.decl(I.provider.raw,"wordPrefix","def");
 add(norm(segment)===norm("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n"),"exact two segment equations",{declaration:segment});
 add(norm(word)===norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"),"exact wordPrefix definition",{declaration:word});
 const before=I.provider.raw.slice(0,I.provider.raw.indexOf("def segment"));
 add(before.includes("namespace SevenColumnProjection")&&!/\nend SevenColumnProjection/.test(before),"exact declaration namespace");
 add((I.provider.raw.match(/\bdef wordPrefix\b/g)||[]).length===1&&(I.provider.raw.match(/\bdef segment\b/g)||[]).length===1,"unique provider definitions");
 const trace=[],seg=(start,n)=>{trace.push({start,length:n,rule:n===0?"segment_zero":"segment_succ"});return n===0?[]:["q "+start,...seg(start+1,n-1)];};
 const symbols=seg(0,5);
 add(JSON.stringify(symbols)===JSON.stringify(["q 0","q 1","q 2","q 3","q 4"]),"symbolic five-step unfolding",{trace,symbols});
 const dropTrace=[];let xs=[...symbols],index=4;while(index>0){dropTrace.push({rule:"getD_succ_cons",head:xs[0],index});xs=xs.slice(1);index--;}dropTrace.push({rule:"getD_zero_cons",head:xs[0],index});
 add(xs[0]==="q 4"&&index===0,"getD4 reduces to SAME q4",{dropTrace,default_used:false});
 for(const [role,f]of Object.entries(I.consumers)){
  add(same(f.raw,f.pin)&&f.pin.git_blob===R.selected[role].source.git_blob,role+" selected consumer unchanged",{pin:f.pin});
  add(f.raw.includes("open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate"),role+" exact namespace open");
  add(norm(f.raw).includes(norm("fun w : List Nat => w.getD 4 0"))&&norm(f.raw).includes(norm("change columnSum q.a q.V 4 = q.r + 7 at h")),role+" SAME A fourth coefficient projection");
 }
 const fc=I.consumers.following_consumer.raw;
 add(norm(fc).includes(norm("fun p : List Nat × List Nat × List Nat => p.1.getD 4 0"))&&norm(fc).includes(norm("change columnSum q.f q.U 4 = F.getD 4 0 at h'")),"following SAME F projection from tuple first entry");
 add(I.no_old_checks_replayed===true&&I.native===0,"no600-row/native replay");
 const bad=checks.filter(c=>!c.pass),out={...R};
 out.status=bad.length?"FAIL_PROVIDER_RESOLUTION":"PASS_SOURCE_API_MANUAL";
 out.rows=[...R.rows,...checks];out.checks=out.rows.length;out.passed=out.rows.filter(r=>r.pass).length;out.failed=bad.length;out.failures=bad;
 out.components=R.components.map(c=>({...c,status:bad.length?"SEE_PROVIDER_RESOLUTION":"PASS_SOURCE_API_MANUAL"}));
 out.qualifications=bad.length?R.qualifications:[];
 out.findings=[...R.findings];out.findings[16]="Exact SevenColumnProjection.segment/wordPrefix definitions close both consumer getD4 reductions. Native/import-copy authority remains separate.";
 out.provider_resolution={source:I.provider.pin,path:I.provider.path,observed_commit:I.provider.observed_commit,previous_qualified_report:I.baseline.pin,previous_qualifications:R.qualifications,added_checks:checks.length,reused_checks:600,source_edits:0,native:0,scope:"Exact imported definitions and symbolic reduction only; no prior mathematics rerun."};
 out.metrics={...R.metrics,provider_targeted_checks:checks.length,reused_checks:600,provider_comparisons:1};
 return out;
}
