"use strict";
function reviewActualFringeAuditRepair436(I,U) {
 const o=[],b=r=>I.pool[I.roles[r]].body,j=r=>JSON.parse(b(r)),add=(id,ok,evidence)=>o.push({id,status:ok?"PASS":"FAIL",evidence});
 try {
  const s=b("source"),old=b("old_audit"),a=b("audit"),v=j("inverse"),st=v.pairs[0].stages[0];
  const identity=x=>U.rawIdentity(U.utf8Encode(x,33554432));
  add("01-exact-held-bodies",Object.entries(I.pool).every(([k,w])=>{const z=identity(w.body);return z.computed_git_blob===k&&z.bytes===w.record.bytes&&z.sha256===w.record.sha256;}),"Ten complete old/new direct bodies authenticated.");
  function resultOfLastExample(x){const at=x.lastIndexOf("\nexample\n"),c=x.indexOf(" :\n",at),e=x.indexOf(" :=\n",c);if(at<0||c<at||e<c)throw Error("Example bounds");return x.slice(c+3,e);}
  const before=resultOfLastExample(old),after=resultOfLastExample(a);
  const th=s.indexOf("theorem global_not_nine_three_nongrowing_zero_ten_seven_midpoint_fringe"),c=s.indexOf(" :\n",th),e=s.indexOf(" := by",c);
  if(th<0||c<th||e<c)throw Error("Selected source bounds");
  const type=s.slice(c+3,e),label="columnSum g W 2=10 →\n",k=type.lastIndexOf(label);
  if(k<0)throw Error("Final selected antecedent absent");
  const expected=type.slice(k+label.length).trim();
  if(!expected.startsWith("∃ (a : Nat→Nat) (N : Nat),"))throw Error("Independent selected result guard");
  add("02-preserved-real-defect",before===")"&&j("diagnosis").exact_cause.old_index===-1&&b("old_checker").includes("       ∃ (a : Nat→Nat)"),"Old missing result and duplicated seven-space lookup preserved.");
  add("03-only-one-audit-span",st.removed===")"&&old.slice(0,st.position)===a.slice(0,st.position)&&old.slice(st.position+1)===a.slice(st.position+st.inserted.length),"Full8, full17 header/application and query unchanged.");
  add("04-literal-complete-result",after.trim()===expected&&after.length>1000,"Corrected result equals the selected source type, recovered independently after its final G2ten antecedent.");
  add("05-existential-and-fringe",after.includes("∃ j,")&&after.includes("DoubleLowGuard 11 2 1")&&after.includes("columnSum a N 1=6")&&after.includes("columnSum a N 1=15"),"Same a/N/j, midpoint fields and both fringe phases retained.");
  add("06-full17-call-unchanged",a.includes("(global_not_nine_three_nongrowing_zero_ten_seven_midpoint_fringe t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen")&&(a.match(/^example/gm)||[]).length===2,"Exactly two examples, original ordered17 application.");
  add("07-forward-inverse",old.slice(0,st.position)+st.inserted+old.slice(st.position+st.removed.length)===a,"Complete one-span forward reconstruction.");
  add("08-reverse-inverse",a.slice(0,st.position)+st.removed+a.slice(st.position+st.inserted.length)===old,"Complete inverse recovers exact08be.");
  add("09-qualified-history",j("old_checks").pass===37&&I.old_full17_assurance_invalidated===true&&I.whole_replay===false&&I.roles.source==="098f0455f04feb6db73351413ffa9d1028998ac5","Historical37 retained; its full17 assurance is explicitly invalidated, with source unchanged.");
  return{schema:"p196-actual-fringe-audit-repair-result-v1",status:o.every(x=>x.status==="PASS")?"PASS_NARROW_AUDIT_CORRECTION_ONLY":"FAIL_NARROW_CORRECTION",observations:o,pass:o.filter(x=>x.status==="PASS").length,fail:o.filter(x=>x.status==="FAIL").length,complete:true,selected:I.selected,no_whole_replay:true};
 }catch(e){return{schema:"p196-actual-fringe-audit-repair-result-v1",status:"ERROR",observations:o,pass:o.filter(x=>x.status==="PASS").length,fail:o.filter(x=>x.status==="FAIL").length,complete:false,error:String(e?.stack||e)};}
}
