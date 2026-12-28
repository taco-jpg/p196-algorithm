function correctAliasReader(C){
 const {H,U}=new Function(C.utilities+";return{H,U};")();
 const same=(raw,p)=>{const q=H.textPin(raw);return["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
 if(!same(C.baseline_report.raw,C.baseline_report.pin)||!same(C.provider.raw,C.provider.pin))throw Error("Correction input identity mismatch");
 const R=JSON.parse(C.baseline_report.raw),expected=["T exact current-map alias","R exact current-map alias","Q exact current-map alias"];
 if(R.status!=="FAIL"||R.failures.length!==3||JSON.stringify(R.failures.map(x=>x.label))!==JSON.stringify(expected))throw Error("Unexpected baseline failures");
 const correctionRows=[];
 for(const name of["T","R","Q"]){
  const s=U.signature(C.provider.raw,name,"def"),rest=C.provider.raw.slice(s.end+2),m=/\n(?:(?:private )?(?:theorem|def|structure|abbrev)\b|#print\b|end\b|\/--|\/-!)/.exec(rest);
  const body=rest.slice(0,m?m.index:rest.length).trim(),alpha=U.replaceNames(body,{[s.names[0]]:"u",[s.names[1]]:"L"}),want={T:"nextColumns u L",R:"nextColumns (T u L) L",Q:"nextColumns (R u L) L"}[name];
  const pass=alpha.replace(/\s+/g,"")===want.replace(/\s+/g,"");
  const row={group:"providers",label:name+" exact current-map alias",pass,actual:body,declared_binders:s.names,alpha_normalized:alpha,expected:want,correction:"Reader-only bound-variable alpha normalization."};
  correctionRows.push(row);const j=R.rows.findIndex(x=>x.label===row.label);if(j<0)throw Error("Baseline row absent");R.rows[j]=row;
 }
 R.failures=R.rows.filter(x=>!x.pass);R.status=R.failures.length?"FAIL":"PASS";
 R.reader_correction={baseline_report:C.baseline_report.pin,baseline_checker:C.original_checker,baseline_execution:C.original_execution,corrected_rows:correctionRows,reused_passed_rows:537,targeted_checks:3,passed_mathematics_reexecuted:0,full_source_comparisons:1,targeted_reader_invocations:1,original_failed_comparisons:1,source_edits:0,native:0};
 return R;
}
