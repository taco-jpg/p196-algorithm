function compare000ScalarThird436(I,U){
 const B=I.bodies,S=B.source.body,A=B.audit.body,observations=[];
 const compact=s=>s.replace(/\s+/g,""),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));return r.bytes===w.record.bytes&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256;};
 function parse(s){let d=0,start=-1,cut=-1;const args=[];for(let i=0;i<s.length;i++){const c=s[i];if(c===":"&&d===0){cut=i;break;}if(c==="("){if(d===0)start=i+1;d++;}else if(c===")"){d--;if(d<0)throw Error("Unbalanced binder");if(d===0){const b=s.slice(start,i),j=b.indexOf(":");if(j<0)throw Error("Missing binder type");args.push(...b.slice(0,j).trim().split(/\s+/));}}}if(cut<0||d!==0)throw Error("Missing result");return{args,binders:s.slice(0,cut).trim(),result:s.slice(cut+1).trim()};}
 function decl(n,priv=false){const tag=(priv?"private theorem ":"theorem ")+n,at=S.indexOf(tag);if(at<0)throw Error("Missing "+n);const cut=S.indexOf(":= by",at);if(cut<0)throw Error("Missing proof");const tail=S.slice(cut+5),m=/\n(?:private theorem |theorem |\/--|end )/.exec(tail);return{...parse(S.slice(at+tag.length,cut)),proof:(m?tail.slice(0,m.index):tail).trim()};}
 function balanced(s){s=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");const st=[],op={"(":")","[":"]","{":"}","⟨":"⟩"},cl=new Set(Object.values(op));for(const c of s){if(op[c])st.push(op[c]);else if(cl.has(c)&&st.pop()!==c)return false;}return st.length===0;}
 const check=(name,f)=>{try{const pass=f();observations.push({name,pass:pass===true,detail:pass===true?"PASS":pass});}catch(e){observations.push({name,pass:false,error:String(e)});}};
 const pubs=I.map.public;
 check("Whole fixed source/audit/first and complete provenance identities",()=>{
  const F=JSON.parse(B.first.body),AI=JSON.parse(B.author_input.body),FI=JSON.parse(B.author_focused_input.body);
  return I.body_count===17&&Object.keys(B).length===17&&Object.values(B).every(id)&&
   F.source_body===S&&F.audit_body===A&&AI.source===S&&AI.audit===A&&FI.source===S&&FI.audit===A&&
   id({body:AI.foundation,record:AI.foundation_record})&&AI.foundation.startsWith("import Std\n")&&
   I.selected.source.computed_git_blob===B.source.record.computed_git_blob&&I.selected.audit.computed_git_blob===B.audit.record.computed_git_blob;
 });
 check("All four full8/9/9/10 contracts and exact ordered direct audit applications",()=>{
  const marks=[...A.matchAll(/^example /gm)].map(m=>m.index);
  const audits=marks.map((at,k)=>{const cut=A.indexOf(":=",at),end=marks[k+1]??A.indexOf("\n#print",cut);return{...parse(A.slice(at+8,cut)),term:A.slice(cut+2,end).trim()};});
  return audits.length===4&&balanced(S)&&balanced(A)&&pubs.every((q,i)=>{
   const d=decl(q.name),e=audits[i];
   return d.args.length===q.full&&same(d.args,q.args)&&same(e.args,q.args)&&
    compact(d.result)===compact(q.result)&&compact(e.result)===compact(d.result)&&
    compact(e.binders)===compact(d.binders)&&compact(e.term)===compact(q.name+" "+q.args.join(" "));
  });
 });
 check("Exact scalar predicate with all six quotient/emission constraints",()=>{
  const at=S.indexOf("def ThirdProfiles"),cut=S.indexOf(":=",at),end=S.indexOf("\nprivate theorem",cut);
  return compact(S.slice(cut+2,end))===compact(I.map.predicate_conjuncts.join(" ∧ "))&&
   I.map.predicate_conjuncts.length===10&&
   compact(decl("third_profile_bounds").binders)===compact("(a b c d x y z : Nat) (hP : ThirdProfiles a b c d x y z)");
 });
 check("All ten private helper contracts are bounded; exact range and emission inlets reach the public proof",()=>{
  const names=[...S.matchAll(/^private theorem (\S+)/gm)].map(m=>m[1]);
  const D=compact(decl("third_profile_bounds").proof);
  return names.length===10&&same(names,I.manual.helper_assessments.map(x=>x[0]))&&
   names.every(n=>{const d=decl(n,true);const count=[...d.binders.matchAll(/\(([^()]*) : Nat\)/g)].reduce((s,m)=>s+m[1].trim().split(/\s+/).length,0);return count<=4;})&&
   ["middle_bounds b c y z hy hz hV hR hVR","input_bounds a b x hx hB hM.1 hM.2.1","suffix_bound c d z hz hM.2.2.1 hM.2.2.2 hRG"].every(x=>D.includes(compact(x)))&&
   compact(decl("middle_bounds",true).result)===compact("4 ≤ b ∧ b ≤ 9 ∧ 9 ≤ c ∧ c ≤ 18")&&
   compact(decl("four_eight",true).binders).includes(compact("(hy : y ≤ 1)"))&&
   compact(decl("four_nine",true).binders).includes(compact("(hz : z ≤ 1)"));
 });
 check("Factored correlations and unchanged explicit two-exclusion boundary",()=>{
  const P=compact(decl("four_output_profile").proof),Q=compact(decl("four_output_bounds").proof),E=decl("after_two_small_prefix_exclusions");
  return ["first_four b x hx hB","four_eight c d y z hy hVR8 hRG","four_nine c d y z hy hz hV9 hR hVR9 hRG"].every(x=>P.includes(compact(x)))&&
   Q.includes(compact("have hy := hP.2.2.1"))&&Q.includes(compact("have hz := hP.2.2.2.1"))&&
   Q.includes(compact("high_outputs d y z hy hz h.2.2.2"))&&Q.includes(compact("Or.inl h.2.2.2.2.2"))&&
   compact(E.binders)===compact("(a b c d x y z : Nat) (hP : ThirdProfiles a b c d x y z) (hn2 : a ≠ 2) (hn3 : a ≠ 3)")&&
   compact(E.proof).includes(compact("endpoint_after_exclusions a (third_profile_bounds a b c d x y z hP).1 hn2 hn3"))&&
   compact(E.proof).includes(compact("four_output_profile a b c d x y z hP ha"))&&
   compact(E.proof).includes(compact("four_output_bounds a b c d x y z hP ha"));
 });
 check("Imports, standard source vocabulary, public solver isolation and complete axiom queries",()=>{
  return same(S.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"])&&
   same(A.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.Earlier000TenNineThirdScalar"])&&
   !/\b(sorry|admit|axiom|native_decide|norm_num|interval_cases|by_contra)\b/.test(S)&&
   pubs.every(q=>!/\bomega\b/.test(decl(q.name).proof))&&
   ["ThirdProfiles",...pubs.map(q=>q.name)].every(n=>A.includes("#print axioms "+n))&&
   !/\b(Canonical|FirstHit|iterPairs|Admissible)\b/.test(pubs.map(q=>decl(q.name).binders).join("\n"));
 });
 check("Original3/8 and focused5/5 history retained; finite experiment not rerun",()=>{
  const C=JSON.parse(B.author_checks.body),F=JSON.parse(B.author_focused_checks.body),FI=JSON.parse(B.author_focused_input.body),R=JSON.parse(B.author_review.body);
  return C.status==="FAIL"&&C.checks.length===8&&C.checks.filter(x=>x.pass).length===3&&
   F.status==="PASS_FOCUSED_CONTRACTS_ONLY"&&F.checks.length===5&&F.checks.every(x=>x.pass)&&
   C.checks.filter(x=>!x.pass).every(x=>F.checks.some(y=>y.name===x.name))&&
   FI.original_result.computed_git_blob===B.author_checks.record.computed_git_blob&&
   FI.source===S&&FI.audit===A&&R.source_edits===0&&R.audit_edits===0&&
   R.focused_contracts.old_passed_groups_replayed===0&&Object.values(I.limits).every(x=>x===0)&&
   I.manual.concrete_defects.length===0&&I.manual.helper_count===10;
 });
 return{schema:"P196.Earlier000ThirdScalar.Independent436.Checks.v1",status:observations.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_OBSERVATION",total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),observations,new_comparison_invocations:1,selected_changes:0,author_replay:0,finite_experiment_replay:0,model_evaluation:0,lean:0,native:0,provider_replay:0,inverse_rank:0,qualification:"A bounded literal/API comparison supplements the frozen universal Nat manual review. No physical attachment, exclusion discharge, first-hit or global196 conclusion is established here."};
}
