function reviewFifteenTwoZero(I,U){
 const observations=[],norm=s=>s.replace(/\s+/g,"");
 const require=(ok,message)=>{if(!ok)throw Error(message);};
 const group=(id,topic,fn)=>{try{fn();observations.push({id,topic,pass:true});}catch(e){observations.push({id,topic,pass:false,error:String(e.message||e)});}};
 const A=JSON.parse(I.original_author_input.body),R=JSON.parse(I.repair.body);
 const get=role=>{const v=A.bodies.find(x=>x.record.computed_git_blob===I.bindings[role]);require(!!v,"missing role "+role);return v.body;};
 const original=get("original_source"),s=R.selected_source,a=get("audit"),donor=get("donor");
 const decl=(text,name)=>{const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(text);require(!!m,"missing declaration "+name);const rest=text.slice(m.index+m[0].length),n=rest.search(/\n(?:private theorem|theorem|#print|end)\b/);return text.slice(m.index,n<0?text.length:m.index+m[0].length+n).trim();};
 const contract=(text,marker)=>{const p=text.indexOf(marker);require(p>=0,"marker "+marker);const b=text.indexOf(":=",p);require(b>=0,"proof delimiter");const x=text.slice(p+marker.length,b).trim();let depth=0,c=-1;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))depth++;else if(")]}".includes(x[i]))depth--;else if(x[i]===":"&&depth===0){c=i;break;}}require(c>=0,"result delimiter");return{header:x.slice(0,c).trim(),result:x.slice(c+1).trim(),proof:text.slice(b)};};
 const n0="no_output_fifteen_two_zero",n1="numeric_after_one_no_fifteen_two_zero",d0=decl(s,n0),d1=decl(s,n1),p0=contract(d0,"theorem "+n0),p1=contract(d1,"theorem "+n1);
 group("01","Complete selected, original and primary-evidence byte custody",()=>{
   for(const key of["original_author_input","original_author_index","original_author_review","current_author_index","repair","utility"]){const x=I[key];U.assertIdentity(U.rawIdentity(U.utf8Encode(x.body,33554432)),x.record,key);}
   require(A.bodies.length===I.expected.author_whole_bodies,"author body count");
   for(const x of A.bodies)U.assertIdentity(U.rawIdentity(U.utf8Encode(x.body,33554432)),x.record,x.key);
   for(const [body,record,label]of[[R.original_source,R.original,"repair original"],[s,R.selected,"repair selected"],[R.audit_source,R.audit,"repair audit"],[R.primary_observation.body,R.primary_observation.record,"primary stdout"]])U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),record,label);
   require(R.original_source===original&&R.audit_source===a,"original/audit binding");
   require(R.selected.computed_git_blob===I.selected.source.computed_git_blob&&R.audit.computed_git_blob===I.selected.audit.computed_git_blob,"selection");
   const index=JSON.parse(I.current_author_index.body);require(index.selected.source.computed_git_blob===I.selected.source.computed_git_blob&&index.selected.audit.computed_git_blob===I.selected.audit.computed_git_blob,"current index");
 });
 group("02","Single private tactic replacement and unchanged public proof history",()=>{
   require(original.split(R.before).length===2&&s.split(R.after).length===2,"one exact replacement");
   require(original.replace(R.before,R.after)===s&&s.replace(R.after,R.before)===original,"two text inverse directions");
   require(R.public_type_and_proof_change===false&&R.native_execution===0,"repair status");
   require(R.before.includes("by_contra hNot")&&R.after.includes("by_cases hZero : carry q N = 0")&&R.after.includes("exact False.elim (scalar_growing_fifteen"),"exact tactic change");
   require(!/\bby_contra\b/.test(s),"old tactic remains");
   for(const name of[n0,n1])require(decl(original,name)===decl(s,name),"public declaration changed");
   const first=JSON.parse(get("first"));require(first.source.computed_git_blob===I.bindings.original_source&&first.audit.computed_git_blob===I.bindings.audit,"FirstComplete binding");
   for(const e of first.endpoints)require(decl(original,e.name)===e.declaration.trim(),"first public body");
   require(R.primary_observation.body.includes("error: unknown tactic"),"primary observation");
 });
 group("03","Exact full7/full8 contracts, audits and literal donor interfaces",()=>{
   require(norm(p0.header)===norm(I.expected.no_output_header)&&norm(p0.result)===norm(I.expected.no_output_result),"full7 type");
   require(norm(p1.header)===norm(I.expected.numeric_header)&&norm(p1.result)===norm(I.expected.numeric_result),"full8 type");
   const ex=[...a.matchAll(/^example\b/gm)];require(ex.length===2,"audit example count");
   for(let i=0;i<2;i++){const end=i+1<ex.length?ex[i+1].index:a.indexOf("#print",ex[i].index);const p=contract(a.slice(ex[i].index,end),"example"),d=i===0?p0:p1;require(norm(p.header)===norm(d.header)&&norm(p.result)===norm(d.result),"complete audit "+i);}
   require(norm(a).includes(norm("exact no_output_fifteen_two_zero q N hq hWidth h0 h1 h2")),"full7 audit operands");
   require(norm(a).includes(norm("exact numeric_after_one_no_fifteen_two_zero n t hn ht d L hd hL")),"full8 audit operands");
   for(const name of I.expected.copied_names)require(decl(s,name)===decl(donor,name),"literal donor "+name);
   require(s.startsWith("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n"),"selected import");
   require((s.match(/^import /gm)||[]).length===1,"extra import");
   require(get("provider").includes("theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)"),"canonical agreement API");
   require(get("foundation").includes("theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat)"),"representation API");
 });
 group("04","Exact scalar hypotheses and all current/reflected carry joins",()=>{
   const signatures=[
    "private theorem scalar_growing_fifteen (x c : Nat) (hc : c = x / 10) (he : 15 + 10 * c = x + 1) : False",
    "private theorem scalar_fifteen_outer (x c b : Nat) (hb : b ≤ 1) (hc : c = x / 10) (hr : 0 = (x + b) / 10) (he : 15 + 10 * c = 2 * x + b) : x = 7 ∧ c = 0 ∧ b = 1",
    "private theorem scalar_two_after_seven (x c b : Nat) (hb : b ≤ 1) (hc : c = x / 10) (hr : 1 = (x + b) / 10) (he : 2 + 10 * (c + 1) = 2 * x + b) : x = 11 ∧ c = 1 ∧ b = 0",
    "private theorem scalar_zero_after_eleven (x c b : Nat) (hb : b ≤ 1) (hc : c = (x + 1) / 10) (hr : 0 = (x + b) / 10) (he : 10 * c = 2 * x + 1 + b) : False"];
   for(const sig of signatures){const name=/private theorem (\w+)/.exec(sig)[1];require(norm(decl(s,name).split(":=")[0])===norm(sig),"scalar contract "+name);}
   const z=norm(s);
   for(const text of[
    "carry_bounded q N hq.2.2.1 N (Nat.le_refl N)",
    "next_column_overflow_outer q N hq.1 hGrow",
    "carry_bounded q N hq.2.2.1 (N - i) (Nat.sub_le N i)",
    "scalar_fifteen_outer (q 0) (carry q 1) (backCarry q N 1) (hBit 1) hDiv0 hStep0 hEq0'",
    "scalar_two_after_seven (q 1) (carry q 2) (backCarry q N 2) (hBit 2) hDiv1 hStep1 hEq1'",
    "have hDiv2 : carry q 3 = (q 2 + 1) / 10 := by rw [carry,hLow2]",
    "scalar_zero_after_eleven (q 2) (carry q 3) (backCarry q N 3) (hBit 3) hDiv2 hStep2 hEq2'"
   ])require(z.includes(norm(text)),"carry inlet "+text);
 });
 group("05","Boundary-safe width and SAME canonical predecessor application",()=>{
   const z=norm(s);
   for(const text of[
    "have hN : 3 ≤ N := by simpa only [nextWidth,hZero,if_pos] using hWidth",
    "have hI0 : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 3) hN",
    "have hI1 : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 3) hN",
    "have hI2 : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 3) hN",
    "private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) : (t - 1) + 1 = t := by omega",
    "canonical_exists (orbit n (t - 1)) (orbit_positive n hn (t - 1))",
    "canonical_next_map n (t - 1) b d K L hb hdNext",
    "NormalizationBridge.canonical_admissible (orbit n (t - 1)) b K hb",
    "exact no_output_fifteen_two_zero (columnSum b K) K hbA hW"
   ])require(z.includes(norm(text)),"domain/ancestry "+text);
   for(const i of[0,1,2])require(z.includes(norm("((hMap "+i+" (Nat.lt_of_lt_of_le (by decide : "+i+" < 3) hL)).trans h"+i+")")),"same target map "+i);
   require(norm(get("foundation")).includes(norm("def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1")),"width provider");
 });
 group("06","Complete disclosure, limited execution and preserved qualifications",()=>{
   const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
   require(!/\b(?:sorry|admit|native_decide|unsafe|by_contra)\b/.test(code),"unsupported/new proof token");
   require(!/^\s*(?:axiom|constant)\b/m.test(code),"new axiom");
   require(!/\bomega\b/.test(p0.proof)&&!/\bomega\b/.test(p1.proof),"public solver");
   require((code.match(/^private theorem /gm)||[]).length===10,"private declarations");
   require((code.match(/^theorem /gm)||[]).length===2,"public declarations");
   for(const name of[n0,n1])require(a.includes("#print axioms "+name),"audit axiom query");
   require(JSON.parse(I.original_author_review.body).author_comparison_runs===0,"author history");
   require(I.history.independent_comparison_runs_before_intent===0&&I.history.selected_triple_native_runs===0,"prior operations");
   require(I.manual.scalar_assessments.length===5&&I.manual.topics.length===12,"manual coverage");
 });
 return{schema:"p196.fifteen-two-zero-independent-observations.v1",status:observations.every(o=>o.pass)?"PASS_SOURCE_API_ONLY":"SOURCE_OBSERVATION_FAILURES",selected:I.selected,observations,summary:{total:observations.length,passed:observations.filter(o=>o.pass).length,failed:observations.filter(o=>!o.pass).length},operations:{new_static_source_comparison:1,author_replay:0,ancestor_replay:0,lean:0,native:0,rank:0,inverse_algorithm:0,finite_search:0},qualification:"One bounded source/API and text-repair comparison. Mathematical scalar assessment is manual; this does not invoke Lean or evaluate saved rows."};
}