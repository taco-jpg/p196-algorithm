function focusedFourth(I,U,original,corrected) {
  const f=Object.fromEntries(I.files.map(x=>[x.key,x.body])),n=x=>x.replace(/\s+/g," ").trim();
  function result(s,name) {
    const a=s.indexOf("theorem "+name)+("theorem "+name).length,b=s.indexOf(" := by\n",a);
    let d=0;for(let i=a;i<b;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]===":"&&d===0)return s.slice(i+1,b);}
    throw Error("No complete result");
  }
  const old=result(f.ref000Old,"physical000_ten_nine_third_profiles").trim();
  const current=result(f.ref000Source,"physical000_ten_nine_third_nine_or_seventeen");
  const endpoint="(nextColumns (nextColumns (nextColumns u L) L) L 2 = 9 ∨ nextColumns (nextColumns (nextColumns u L) L) L 2 = 17)";
  const before='n(p.result)===n("("+old.result+") ∧ "+endpoint)';
  const after='n(p.result)===n("("+old.result.trim()+") ∧ "+endpoint)';
  const offset=original.indexOf(before);
  const changed=offset>=0&&original.indexOf(before,offset+1)<0&&corrected===original.slice(0,offset)+after+original.slice(offset+before.length);
  const fixed=["ref000Source","ref000Audit","ref000Old"].every(key=>{
    const row=I.files.find(x=>x.key===key),v=U.rawIdentity(U.utf8Encode(row.body));
    return v.computed_git_blob===row.record.computed_git_blob&&v.sha256===row.record.sha256&&v.bytes===row.record.bytes;
  });
  const checks=[
    {name:"failed_whole_old_result_group_only",status:n(current)===n("("+old+") ∧ "+endpoint)&&f.ref000Source.includes("refine ⟨hOld, ?_⟩")?"PASS":"FAIL",evidence:"Trim surrounding old-result whitespace before adding the observer's outer parentheses; entire old result remains exact."},
    {name:"exact_one_span_observer_correction",status:changed?"PASS":"FAIL",evidence:"Only old.result becomes old.result.trim() in the failed predicate. Corrected whole checker is not invoked."},
    {name:"selected_source_audit_old_provider_unchanged",status:fixed?"PASS":"FAIL",evidence:"Whole exact byte identities remain unchanged."}
  ];
  return {schema:"p196.physical000-fourth.independent-focused-checks.v1",checks,passed:checks.filter(x=>x.status==="PASS").length,total:checks.length,whole_comparison_invocations:1,focused_comparison_invocations:1,passed_groups_replayed:0,corrected_whole_invocations:0,source_edits:0,audit_edits:0,native_invocations:0};
}
