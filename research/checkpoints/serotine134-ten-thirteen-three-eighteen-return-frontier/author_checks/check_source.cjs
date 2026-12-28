function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);const end=t.search(/\n(?:end |#print axioms )/);if(end>=0)t=t.slice(0,end);const doc=t.lastIndexOf("\n/--");if(doc>=0)t=t.slice(0,doc);out[m[3]]={name:m[3],private:!!m[1],body:t.trimEnd()};}return out;}
function rawType(d){const end=d.body.indexOf(":= by");if(end<0)throw Error(d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,end);}
function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{const t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined).split("\n#print ")[0],p=t.indexOf(":= by");return{raw:t.slice(7,p),call:t.slice(p+5).trim().replace(/^exact\s+/,"")};});}


function checkAuthor(I,H){
  const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(name,ok)=>{checks.push({name,pass:!!ok});};
  const M=Object.fromEntries(I.references.map(r=>[r.alias,r]));
  const body=n=>{if(!M[n])throw Error("Missing complete input "+n);return M[n].text;};
  const j=n=>JSON.parse(body(n));
  for(const r of I.references){
    ck("complete UTF8 pin "+r.alias,eq(H(r.text),r.pin));
    ck("actual reference address "+r.alias,typeof r.url==="string"&&r.url.length>0&&(!r.commit||(typeof r.path==="string"&&r.url.includes(r.commit)&&r.url.includes(r.path))));
  }
  ck("unique reference aliases",Object.keys(M).length===I.references.length);
  ck("fixed current role",I.role==="source-author");
  ck("no scalar or native execution",I.scalar_programs_executed_by_reproducer===0&&I.native_processes===0&&I.old_proof_suite_executions===0);
  const s=body("core/sources/TenThirteenThreeEighteenReturnFrontier.lean.txt"),a=body("core/sources/ImportedAudit.lean.txt");
  const D=declarations(s),P=j("core/PUBLIC_TYPES.json"),A=j("bound/API_BINDINGS.json"),B=j("bound/binding/ACTUAL_SOURCE_BINDING.json");
  const E=I.expected_endpoints.map(n=>I.module+"."+n),examples=auditExamples(a);
  ck("46 whole source declarations",Object.keys(D).length===46);
  ck("three public source declarations",eq(Object.values(D).filter(d=>!d.private).map(d=>d.name),I.expected_endpoints));
  ck("three complete imported audits",examples.length===3);
  ck("only exact two source imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  ck("only current audit import",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[I.module]));
  ck("no unproved or unavailable tactic",!/\b(?:sorry|admit|axiom|unsafe|by_contra|native_decide)\b/.test(s.replace(/^#print axioms .+$/gm,"")));
  for(const name of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
    ck("strict source option "+name,s.includes("set_option "+name));
    ck("strict audit option "+name,a.includes("set_option "+name));
  }
  for(const [name,obj]of [["draft",P],["bound",A],["identity",B.api_fields]]){
    ck(name+" exact endpoints",eq(obj.endpoints,E));
    ck(name+" numeric imported3",obj.explicit_imported_types===3&&obj.full_type_count===3&&obj.full_endpoint_count===3);
    ck(name+" standard maps",obj.source_review_representation==="standard-endpoint-maps-trimmed"&&obj.explicit_imported_types_representation==="numeric-count");
    for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","audit_callers"])ck(name+" full map domain "+k,eq(Object.keys(obj[k]),E));
  }
  const rawBytes=[226,714,3513],callerCounts=[8,9,9];
  I.expected_endpoints.forEach((n,i)=>{
    const q=E[i],raw=rawType(D[n]),args=explicitArgs(raw),call=q+" "+args.join(" ");
    ck("complete raw byte count "+n,H(raw).bytes===rawBytes[i]);
    ck("explicit argument count "+n,args.length===callerCounts[i]);
    ck("audit literal raw type "+n,examples[i].raw===raw);
    ck("audit exact full caller "+n,examples[i].call===call);
    for(const [label,obj]of [["draft",P],["bound",A],["identity",B.api_fields]]){
      for(const k of ["full_public_types","full_expanded_types"])ck(label+" "+k+" "+n,obj[k][q]===raw.trim());
      for(const k of ["raw_public_types","raw_expanded_types"])ck(label+" "+k+" "+n,obj[k][q]===raw);
      ck(label+" argument order "+n,eq(obj.argument_order[q],args));
      ck(label+" argument count "+n,obj.explicit_argument_counts[q]===args.length);
      ck(label+" exact caller "+n,label==="draft"?obj.audit_callers[q]===call:eq(obj.audit_callers[q],{name:q,args}));
    }
    ck("source current print "+n,s.split("#print axioms "+q).length===2);
    ck("audit current print "+n,a.split("#print axioms "+q).length===2);
  });
  for(const k of ["reviewed_commit","source_commit","source_origin_commit","source_origin","audit_origin_commit","audit_commit","audit_origin"])ck("strict actual origin "+k,A[k]===I.source_core&&typeof A[k]==="string");
  for(const [kind,text,path]of [["source",s,"sources/TenThirteenThreeEighteenReturnFrontier.lean.txt"],["audit",a,"sources/ImportedAudit.lean.txt"]]){
    const pin=H(text),loc=I.prefix+"/"+path;
    ck(kind+" full current identity",A[kind].commit===I.source_core&&A[kind].path===loc&&A[kind].bytes===pin.bytes&&A[kind].sha256===pin.sha256&&A[kind].git_blob===pin.git_blob);
    ck(kind+" direct path aliases",A[kind+"_path"]===loc&&A[kind+"_origin_path"]===loc);
    ck(kind+" hash aliases",A[kind+"_sha256"]===pin.sha256&&A[kind+"_git_blob"]===pin.git_blob);
    ck(kind+" binding identity",eq(B[kind],A[kind]));
  }
  ck("bound pending status",A.status==="SOURCE_API_BOUND_NATIVE_PENDING"&&A.native_acceptance===false&&A.source_genuine_review_pending===true);
  ck("actual source identity pending",B.status==="ACTUAL_SOURCE_API_BOUND_NATIVE_PENDING"&&B.source_core===I.source_core&&B.source_tree===I.source_tree&&eq(B.source_parents,[I.source_parent]));
  const cm=j("metadata/core-meta"),cd=j("metadata/core-diff"),bm=j("metadata/bound-meta"),bd=j("metadata/bound-diff");
  ck("actual core commit",cm.sha===I.source_core&&cm.tree.sha===I.source_tree&&eq(cm.parents.map(x=>x.sha),[I.source_parent]));
  ck("actual binding child",bm.sha===I.binding&&bm.tree.sha===I.binding_tree&&eq(bm.parents.map(x=>x.sha),[I.source_core]));
  ck("exact9 core ADD",cd.files.length===I.core_paths.length&&cd.files.every(x=>x.status==="added")&&eq(cd.files.map(x=>x.filename).sort(),I.core_paths.map(x=>I.prefix+"/"+x).sort()));
  ck("exact2 documentary ADD",bd.files.length===I.binding_paths.length&&bd.files.every(x=>x.status==="added")&&eq(bd.files.map(x=>x.filename).sort(),I.binding_paths.map(x=>I.prefix+"/"+x).sort()));
  const leaves=[...j("metadata/core-dir"),...j("metadata/source-dir")];
  for(const path of I.core_paths){
    const whole=M["core/"+path],leaf=leaves.find(x=>x.path===I.prefix+"/"+path),bound=B.actual_git_leaves.find(x=>x.path===I.prefix+"/"+path);
    ck("actual core leaf "+path,leaf&&leaf.type==="file"&&leaf.sha===whole.pin.git_blob&&leaf.size===whole.pin.bytes);
    ck("bound whole leaf "+path,bound&&bound.git_blob===whole.pin.git_blob&&bound.bytes===whole.pin.bytes&&eq(bound.whole_read_pin,whole.pin));
  }
  const donors=j("core/DONOR_BINDINGS.json"),frames=j("core/CONSTRUCTION_FRAMES.json").frames;
  ck("28 complete literal donors",donors.declarations.length===28);
  for(const d of donors.declarations){
    const r=M["donor/"+d.role],origin=declarations(r.text)[d.name],cur=D[d.name];
    ck("whole donor body "+d.name,cur?.body===origin?.body);
    ck("donor declaration pin "+d.name,eq(H(cur.body),d.declaration_pin));
    ck("actual donor origin "+d.name,d.origin.commit===r.commit&&d.origin.path===r.path&&d.origin.git_blob===r.pin.git_blob&&d.origin.sha256===r.pin.sha256&&d.origin.bytes===r.pin.bytes);
  }
  const donorD=declarations(body("donor/b30f-reviewed"));
  ck("four complete adapted profiles",frames.length===4);
  for(const f of frames){
    ck("exact old profile "+f.donor,donorD[f.donor].body===f.before);
    const nd=Object.values(declarations(f.after))[0];
    ck("exact new profile "+f.donor,D[nd.name]?.body===f.after);
    ck("reversible complete profile "+f.donor,f.after.replace(f.after,f.before)===f.before&&f.before.replace(f.before,f.after)===f.after);
  }
  ck("genuine donor scope",j("b30f-genuine").status==="SOURCE_API_PASS_NATIVE_PENDING"&&body("b30f-genuine").includes("b30f67d84b8745f0c375d73d4712bcfabd19094e"));
  ck("author-only donor is qualified",donors.whole_origin_status["lane158-author-only"].includes("pending"));

  const main=D.actual196_ten_thirteen_three_eighteen_four_predecessors.body,mraw=rawType(D.actual196_ten_thirteen_three_eighteen_four_predecessors);
  const has=(decl,text)=>D[decl].body.includes(text);
  ck("original width hypothesis remains5",mraw.includes("(hW : 5 ≤ W)"));
  ck("result width11 clock17",mraw.includes("11 ≤ W ∧ 17 ≤ k"));
  ck("four SAME actual witnesses",mraw.includes("∃ p q r s : Nat → Nat, ∃ L a b c t u v : Nat,"));
  for(const [w,n,width]of [["p",1,"W"],["q",2,"W"],["r",3,"W"],["s",4,"L"]]){
    ck("canonical same clock "+w,mraw.includes("Canonical (orbit 196 (k-"+n+")) "+w+" "+width));
    ck("admissible same witness "+w,mraw.includes("Admissible "+width+" (columnSum "+w+" "+width+")"));
  }
  for(const [w,target,width]of [["p","d","W"],["q","p","W"],["r","q","W"],["s","r","L"]]){
    ck("full same join "+w,mraw.includes("nextColumns (columnSum "+w+" "+width+") "+width+" i = columnSum "+target+" W i"));
    ck("retained nextWidth "+w,mraw.includes("nextWidth (columnSum "+w+" "+width+") "+width+" = W"));
  }
  for(const r of I.expected_main_fields){
    const col="["+Array.from({length:5},(_,i)=>"columnSum "+r.w+" "+r.width+" "+i).join(",")+"] = "+r.cols;
    const low="["+Array.from({length:6},(_,i)=>"carry (columnSum "+r.w+" "+r.width+") "+i).join(",")+"] = "+r.lo;
    const high="["+Array.from({length:6},(_,i)=>"carry (columnSum "+r.w+" "+r.width+") "+(i===0?r.width:"("+r.width+"-"+i+")")).join(",")+"] = "+r.hi;
    ck("complete five-column row "+r.w,mraw.includes(col));
    ck("complete low carry vector "+r.w,mraw.includes(low));
    ck("complete reflected carry vector "+r.w,mraw.includes(high));
  }
  ck("same original fifth retains both bits",mraw.includes("v ≤ 1")&&mraw.includes("columnSum d W 4 = 17+v"));
  ck("same source width decrement",mraw.includes("10 ≤ L ∧ L+1 = W ∧ L = W-1"));
  ck("terminal boundary at L10",mraw.includes("(L = 10 → u = t)"));
  ck("all four predecessor extractions",main.match(/:=\n    actual_predecessor /g)?.length===4);
  ck("fifth index fits original width",main.includes("have h4W : 4 < W := by omega"));
  for(const x of ["P","Q","R","S"])ck("same fifth join "+x,main.includes("hjoin"+x+" 4 h4W"));
  ck("no old fourth9 obstruction applied",!main.includes("actual196_ten_thirteen_three_nine_impossible"));
  ck("five-six growing exclusion correct18",has("five_six_eleven_eighteen_forces_nongrowing","(h3 : nextColumns p L 3 = 18)")&&has("five_six_eleven_eighteen_forces_nongrowing","five_six_eleven_third_scalar")&&has("five_six_eleven_eighteen_forces_nongrowing","have hm := Nat.mod_lt (p 3)"));
  ck("all three no-growth proofs used",has("incoming_ten_thirteen_three_eighteen_profile","ten_thirteen_forces_nongrowing")&&has("incoming_five_six_eleven_eighteen_profile","five_six_eleven_eighteen_forces_nongrowing")&&has("incoming_two_thirteen_five_nine_profile","two_thirteen_forces_nongrowing"));
  ck("new growing fourth14 exact scalar",has("one_six_twelve_fourteen_fourth_scalar","(_hemit : 14 = (x+b)%10+(7+9*b+c)%10)")&&has("one_six_twelve_fourteen_fourth_scalar","x = 7+9*c ∧ (x+b)/10 = c"));
  ck("new fourth scalar splits free parameters",has("one_six_twelve_fourteen_fourth_scalar","rcases hb01 with rfl | rfl <;> rcases hc01 with rfl | rfl"));

  ck("growing fifth lower retains t",has("seven_reflected_lower","6 ≤ (7+9*c+t)%10"));
  ck("six bound uses SAME fourth carry",has("admissible_one_six_twelve_fourteen_fifth_ge_six","rw [hpre.2.2.2,hlo.2.2.2.2,hhi.2.2.2.2] at he4"));
  ck("Q fifth cap uses reflected carry0",main.includes("rw [hhighQ.2.2.2.2] at hbackQ4")&&main.includes("column_le_nine_of_zero_high"));
  ck("exceptional9 exact NgCell selection",has("ng_one_zero_large_fifth","(h : NgCell x 1 0 y a b)")&&has("ng_one_zero_large_fifth","(_hy : y ≤ 9) (_hmin : 6 ≤ x)")&&has("ng_one_zero_large_fifth","x = 9 ∧ y = 9 ∧ a = 1 ∧ b = 0"));
  ck("SAME lower and cap used at R",main.includes("(hjoinR 4 h4W)) hQ4cap hmin"));
  ck("Q selected9 gives P18",has("ng_nine_zero_zero","(h : NgCell 9 0 0 y a b)")&&has("ng_nine_zero_zero","y = 18 ∧ a = 0 ∧ b = 0"));
  ck("P18 gives original17+v",has("ng_eighteen_one_one","(h : NgCell 18 1 1 y a b)")&&has("ng_eighteen_one_one","a = 1 ∧ y = 17+b"));
  ck("v is SAME actual high fifth",main.includes("let v := carry (columnSum p W) (W-5)"));
  ck("S selected fifth uses exact generic scalar",has("admissible_one_six_twelve_fourteen_nine_incoming","one_five_eleven_nine_fourth_scalar\n    (p 4) c t u"));
  ck("physical source excludes L4 L5",has("one_six_twelve_fourteen_growing_profile","L = 4 ∨ L = 5"));
  ck("physical selected source excludes L6 L7 L8",has("admissible_one_six_twelve_fourteen_nine_incoming","L = 6 ∨ L = 7 ∨ L = 8"));
  ck("physical L9 central parity",has("admissible_one_six_twelve_fourteen_nine_incoming","ha.2.2.2.2 4")&&has("admissible_one_six_twelve_fourteen_nine_incoming","L = 9 → t = 0 ∧ u = c"));
  ck("let-bound bit uses named equality rewrite",has("admissible_one_six_twelve_fourteen_nine_incoming","rcases ht01 with hzero | hone")&&has("admissible_one_six_twelve_fourteen_nine_incoming","rw [hone] at hpar"));
  ck("actual W10 contradiction same carry5",has("fifth_width_eleven","(hlo : carry p 5 = 1) (hhi : carry p (W-5) = 0)")&&has("fifth_width_eleven","rw [hi,hlo] at hhi"));
  ck("actual W11 proved on SAME r",main.includes("fifth_width_eleven (columnSum r W) W hW10 hRl5 hRh5"));
  ck("isolated final width helper",main.includes("predecessor_width_ten L W hW11 hLW"));
  ck("isolated final clock helper",main.includes("fourth_clock_seventeen k L hL10 hclockS")&&main.includes("canonical_clock_width_upper (k-4) L s hcanS"));
  ck("all clock steps retained",mraw.includes("k-4 < k-3")&&main.includes("fourth_clock_steps k hkR"));
  const C=j("core/DIAGNOSTIC_CUSTODY.json"),R=j("root-diagnostic/LOCAL_DIAGNOSTIC.json"),F=j("root-diagnostic/FIFTH_SCALAR.json");
  ck("saved8 diagnostics only",C.saved_prefix_evaluations===8&&R.input_prefixes_evaluated_once===8&&C.diagnostic_reruns===0&&C.new_enumerations===0);
  for(const f of C.files){
    const rr=M["root-diagnostic/"+f.path.split("/").pop()];
    ck("saved diagnostic full identity "+f.path,rr&&f.git_blob===rr.pin.git_blob&&f.sha256===rr.pin.sha256&&f.bytes===rr.pin.bytes);
  }
  ck("saved exceptional row retained",eq(F.with_x_ge_six,[{x:9,a:1,b:0,y:9}]));
  const roots=R.stages.slice(0,3).map(stage=>stage[0]);
  const expected=[
    {prefix:[10,13,3,18],columns:[5,6,11,18],low:[0,0,0,1,1],high:[0,0,1,1,1]},
    {prefix:[5,6,11,18],columns:[2,13,5,9],low:[0,0,1,0,0],high:[0,1,0,0,0]},
    {prefix:[2,13,5,9],columns:[1,6,12,14],low:[0,0,0,1,1],high:[0,0,1,1,0]}
  ];
  expected.forEach((x,i)=>ck("saved original row "+i,eq(roots[i].prefix,x.prefix)&&roots[i].growing.length===0&&eq(roots[i].nongrowing,[{columns:x.columns,low:x.low,high:x.high}])));
  ck("source status preserved",j("core/CHECKPOINT.json").status==="SOURCE_ONLY_NATIVE_PENDING");
  ck("whole math qualification retained",body("core/MATHEMATICS.md").includes("No whole-row exclusion follows"));
  ck("independent and native remain pending",A.source_genuine_review_pending===true&&B.source_genuine_review_pending===true&&A.native_acceptance===false);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-ten-thirteen-three-eighteen-author-checks-v1",status:failed.length?"FAIL":"AUTHOR_SOURCE_API_PASS_NATIVE_PENDING",source_core:I.source_core,binding:I.binding,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,reference_count:I.references.length,reference_bytes:I.references.reduce((n,r)=>n+r.pin.bytes,0),source_pin:H(s),audit_pin:H(a),native_processes:0,scalar_diagnostic_reexecutions:0,new_scalar_enumerations:0,old_proof_suite_executions:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0,workflow_mutations:0};
}
