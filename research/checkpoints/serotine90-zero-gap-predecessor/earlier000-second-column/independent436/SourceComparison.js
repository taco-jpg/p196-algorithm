function compare000Second436(I,U){
 const B=I.bodies,S=B.source.body,A=B.audit.body,M=I.map,observations=[];
 const compact=s=>s.replace(/\s+/g,""),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const id=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));return r.bytes===w.record.bytes&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256;};
 const check=(name,f)=>{try{const r=f();observations.push({name,pass:r===true,detail:r===true?"PASS":r});}catch(e){observations.push({name,pass:false,error:String(e)});}};
 function sig(s){let d=0,start=-1,cut=-1;const args=[];for(let i=0;i<s.length;i++){const c=s[i];if(c===":"&&d===0){cut=i;break;}if(c==="("){if(d===0)start=i+1;d++;}else if(c===")"){d--;if(d<0)throw Error("Unbalanced binder");if(d===0){const b=s.slice(start,i),j=b.indexOf(":");if(j<0)throw Error("Missing binder type");args.push(...b.slice(0,j).trim().split(/\s+/));}}}if(cut<0||d!==0)throw Error("Missing full result");return{args,binders:s.slice(0,cut).trim(),result:s.slice(cut+1).trim()};}
 function decl(n,priv=false){const tag=(priv?"private theorem ":"theorem ")+n,at=S.indexOf(tag);if(at<0)throw Error("Missing "+n);const cut=S.indexOf(":= by",at);if(cut<0)throw Error("Missing proof separator");const tail=S.slice(cut+5),m=/\n(?:private theorem |theorem |def |\/--|#print|end )/.exec(tail);return{...sig(S.slice(at+tag.length,cut)),proof:(m?tail.slice(0,m.index):tail).trim()};}
 function defBody(n){const at=S.indexOf("def "+n+" "),cut=S.indexOf(": Prop :=",at);if(at<0||cut<0)throw Error("Missing predicate");const tail=S.slice(cut+9),m=/\n(?:def |private theorem |\/--)/.exec(tail);return(m?tail.slice(0,m.index):tail).trim();}
 function balanced(s){s=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");const st=[],op={"(":")","[":"]","{":"}","⟨":"⟩"},cl=new Set(Object.values(op));for(const c of s){if(op[c])st.push(op[c]);else if(cl.has(c)&&st.pop()!==c)return false;}return st.length===0;}
 function noLets(s){return s.replace(/^let v := nextColumns u L\s+let r := nextColumns v L\s+(?:let g := nextColumns r L\s+)?/,"");}
 let D,N;
 check("Complete fixed bodies and unchanged first complete pair",()=>{
  const F=JSON.parse(B.first.body);
  return I.body_count===24&&Object.keys(B).length===24&&Object.values(B).every(id)&&F.source.body===S&&F.audit.body===A&&F.comparison_invocations===0&&
   I.selected.source.computed_git_blob===B.source.record.computed_git_blob&&I.selected.audit.computed_git_blob===B.audit.record.computed_git_blob;
 });
 check("Full9 no-G1 caller and full10 specialization have the complete19/nine output fields",()=>{
  D=decl(M.public[0].name);N=decl(M.public[1].name);
  const common="(u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 1) (hcU : carry u L = 0) (hcV : carry (nextColumns u L) L = 0) (hcR : carry (nextColumns (nextColumns u L) L) L = 0)";
  const G="nextColumns (nextColumns (nextColumns u L) L) L";
  return same(D.args,M.public[0].args)&&same(N.args,M.public[1].args)&&
   compact(D.binders)===compact(common+"(hG : "+G+" 0 = 10 ∨ "+G+" 0 = 11)")&&
   compact(N.binders)===compact(common+"(hG : "+G+" 0 = 10)(hG1 : "+G+" 1 = 9)")&&
   M.public[0].result_fields.length===19&&M.public[1].result_fields.length===9&&
   [D,N].every((d,i)=>compact(noLets(d.result))===compact(M.public[i].result_fields.join(" ∧ ")))&&balanced(S)&&balanced(A);
 });
 check("Both direct imported audits match entire let-bound propositions and ordered applications",()=>{
  const marks=[...A.matchAll(/^example\b/gm)].map(m=>m.index);
  return marks.length===2&&[D,N].every((d,i)=>{
   const at=marks[i],app=A.indexOf("\n  "+M.public[i].name,at),cut=A.lastIndexOf(":=",app),end=marks[i+1]??A.indexOf("\n#print",app);
   if(app<0||cut<at)throw Error("Full audit boundary");
   const e=sig(A.slice(at+7,cut)),term=A.slice(cut+2,end).trim();
   return same(e.args,d.args)&&compact(e.binders)===compact(d.binders)&&compact(e.result)===compact(d.result)&&compact(term)===compact(M.public[i].name+" "+d.args.join(" "));
  });
 });
 check("Exact equations and all eight factored correlated families retain the free bits",()=>{
  const expected="x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ ("+M.profiles.map(x=>"("+x+")").join(" ∨ ")+")";
  return M.equations.length===9&&M.profiles.length===8&&compact(defBody("SecondEquations"))===compact(M.equations.join(" ∧ "))&&compact(defBody("SecondProfiles"))===compact(expected)&&
   compact(D.proof).includes(compact("⟨hx, hy, hz, huWindow.1, hv1eq', hvHigh', hr1eq', hg0', hg1eq'⟩"))&&
   compact(D.proof).includes(compact(M.scalar_call));
 });
 check("Literal Foundation domains and actual six emissions/three folded/six bounded-port calls",()=>{
  const proof=compact(D.proof),F=compact(B.foundation.body);
  const calls=M.actual_calls.next_column_no_overflow.map(a=>"next_column_no_overflow "+a.join(" "))
   .concat(M.actual_calls.folded_carry_transition.map(a=>"folded_carry_transition "+a.join(" ")))
   .concat(M.actual_calls.admissible_next.map(a=>"admissible_next "+a.join(" ")));
  return calls.every(c=>proof.includes(compact(c)))&&
   (D.proof.match(/\bnext_column_no_overflow\b/g)||[]).length===6&&
   (D.proof.match(/\bfolded_carry_transition\b/g)||[]).length===3&&
   ["u","v","r"].every(q=>[1,2].every(i=>proof.includes(compact("carry_bounded "+q+" L h"+q+".2.2.1 (L - "+i+") (Nat.sub_le L "+i+")"))))&&
   compact(decl("one_lt",true).binders).includes(compact("(hL : 2 ≤ L)"))&&
   compact(decl("double_sub",true).result)===compact("L - 1 - 1 = L - 2")&&
   F.includes(compact("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"))&&
   F.includes(compact("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)"));
 });
 check("All37 private statements and the two eight-value assemblies retain their explicit prerequisites",()=>{
  const ns=[...S.matchAll(/^private theorem (\S+)/gm)].map(m=>m[1]),large=["scalar_profiles","profile_ten_nine"];
  const P=compact(decl("scalar_profiles",true).proof);
  return ns.length===37&&same(ns,I.manual.helper_assessments.map(x=>x[0]))&&
   ns.every(n=>{const d=decl(n,true),k=[...d.binders.matchAll(/\(([^()]*) : Nat\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0);return large.includes(n)?k===8&&!/\bomega\b/.test(d.proof):k<=4;})&&
   !/\bomega\b/.test(D.proof+N.proof)&&
   ["source_choices a b x y hx hy ha hb hw","offset_bounds 10 x (by decide) (by decide) hx","offset_bounds 12 x (by decide) (by decide) hx","offset_bounds 16 x (by decide) (by decide) hx","last_high c s d z hcLow (weaken_eleven c hcHigh) hz hs hd","last_high c s d z hcLow (weaken_fifteen c hcHigh) hz hs hd","last_high c s d z hcLow hcHigh hz hs hd"].every(s=>P.includes(compact(s)));
 });
 check("Unique ten/nine projection uses the same actual profile and existing low-carry equations",()=>{
  const P=compact(N.proof),Q=compact(decl("profile_ten_nine",true).proof);
  return P.includes(compact(M.physical_full_call))&&P.includes(compact(M.projection_call))&&
   compact(decl("profile_ten_nine",true).result)===compact("a = 6 ∧ b = 12 ∧ c = 4 ∧ x = 0 ∧ y = 0 ∧ z = 1")&&
   Q.includes(compact("six_nine_bits x y z hx hy hz"))&&
   Q.includes(compact("rcases hRows with h4 | h5 | h6 | h70 | h79 | h71 | h8 | h9"))&&
   P.includes(compact("by simpa only [hv1, Nat.reduceDiv] using hv2"))&&
   P.includes(compact("by simpa only [hr1, Nat.reduceDiv] using hr2"))&&
   P.includes(compact("hu1, hv1, hr1, hx, hy, hz, hu2"));
 });
 check("Whole three-stage text construction and uninvoked checker correction preserve the author history",()=>{
  const V=JSON.parse(B.construction.body),H=JSON.parse(B.author_history.body),C=JSON.parse(B.author_checks.body),X=JSON.parse(B.author_correction.body);
  const all=[V.empty,V.draft1,V.selected_source,V.selected_audit],pool=new Map(all.map(w=>[w.computed_git_blob,w.body]));
  const stages=V.stages.every(s=>{const a=pool.get(s.before.computed_git_blob),b=pool.get(s.after.computed_git_blob),x=s.span,k=x.offset;
   return typeof a==="string"&&typeof b==="string"&&a.slice(k,k+x.deleted.length)===x.deleted&&b.slice(k,k+x.inserted.length)===x.inserted&&a.slice(0,k)+x.inserted+a.slice(k+x.deleted.length)===b&&b.slice(0,k)+x.deleted+b.slice(k+x.inserted.length)===a;});
  return same(V.counts,{files:2,stages:3,positions:3,whole_distinct_bodies:4})&&all.every(w=>id({body:w.body,record:w}))&&stages&&V.selected_source.body===S&&V.selected_audit.body===A&&V.post_first_source_changes===0&&
   C.status==="PASS_SOURCE_ONLY"&&C.total===10&&C.passed===10&&C.failed.length===0&&
   X.comparison_invocations===0&&X.source_changed===false&&H.preparation_checker_correction.original_invocations===0&&H.same_source_after_first===true;
 });
 check("Explicit imports, full audit queries and preserved computational-only provenance",()=>{
  return same(S.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"])&&
   same(A.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.Earlier000SecondColumn"])&&
   !/\b(sorry|admit|axiom|native_decide|norm_num|interval_cases|by_contra)\b/.test(S)&&
   M.public.every(q=>A.includes("#print axioms P196.Direct196Nongrowth.Earlier000SecondColumn."+q.name))&&
   ["SecondEquations","SecondProfiles",...M.public.map(q=>q.name)].every(n=>S.includes("#print axioms "+n))&&
   I.manual.helper_count===37&&I.manual.topic_count===17&&I.manual.concrete_defects.length===0&&Object.values(I.limits).every(x=>x===0)&&
   B.root_scalar_script.record.computed_git_blob==="f39308604b1b7a37b738519d50bbd480055c47bf"&&
   B.root_scalar_result.record.computed_git_blob==="3d3f4ce1ec6722aacdd41e7457daf8cee59bed37";
 });
 return{schema:"P196.Earlier000Second.Independent436.Checks.v1",status:observations.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_OBSERVATION",total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),observations,new_source_comparison_invocations:1,selected_changes:0,author_replay:0,provider_replay:0,model_evaluation:0,saved_row_evaluation:0,mathematical_inverse_rank:0,native:0,qualification:"Source/API observations and frozen universal manual review only. Text construction reversal is custody checking, not predecessor inverse computation. No saved scalar assignments are evaluated."};
}
