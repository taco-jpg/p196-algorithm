function checkReview(I,B,H) {
  const rows=[];
  function check(id,ok,evidence){rows.push({id,passed:!!ok,...(evidence===undefined?{}:{evidence})});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), norm=s=>s.replace(/\s+/g,"");
  const count=(s,t)=>s.split(t).length-1;
  const pin=(id,body,p)=>{const h=H(body);for(const k of ["bytes","sha256","git_blob"])check(id+"/"+k,h[k]===p[k]);};
  function decl(s,name){
    const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"(?=\\s|\\()","m").exec(s);
    if(!m)throw Error("Missing declaration "+name);
    const tail=s.slice(m.index),next=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(tail);
    let block=next?tail.slice(0,next.index):tail;const doc=block.lastIndexOf("\n/--");
    if(doc>=0)block=block.slice(0,doc);return block.trimEnd();
  }
  function raw(s,name){const d=decl(s,name),start=d.indexOf(name)+name.length,end=d.indexOf(":= by");if(end<start)throw Error("Theorem raw type");return d.slice(start,end);}
  function args(t){
    const out=[];let i=0;
    while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;
      if(t[i]!=="(")throw Error("Unexpected explicit binder "+t.slice(i,i+40));
      let j=i+1,depth=1;while(j<t.length&&depth){if(t[j]==="(")depth++;if(t[j]===")")depth--;j++;}
      if(depth)throw Error("Unclosed binder");const b=t.slice(i+1,j-1),colon=b.indexOf(":");
      if(colon<0)throw Error("Untyped binder");out.push(...b.slice(0,colon).trim().split(/\s+/));i=j;
    }return out;
  }
  function examples(s){
    const starts=[...s.matchAll(/^example(?=\s)/gm)];
    return starts.map((m,i)=>{
      let block=s.slice(m.index,i+1<starts.length?starts[i+1].index:s.length);
      const print=block.indexOf("\n#print ");if(print>=0)block=block.slice(0,print);
      const end=block.indexOf(":= by");if(end<7)throw Error("Example type separator");
      const call=/^exact\s+(\S+)\s+([\s\S]+)$/.exec(block.slice(end+5).trim());
      if(!call)throw Error("Example exact caller");
      return{type:block.slice(7,end),endpoint:call[1],args:call[2].trim().split(/\s+/)};
    });
  }
  for(const [k,r] of Object.entries(I.references)){check("input/"+k+"/ordinary",!/\.(?:olean|tar|zip|trace)(?:\.|$)|(?:^|\/)ORIGINAL_LOG\.txt$/.test(r.path));pin("input/"+k,B[k],r);}
  for(const [k,r] of Object.entries(I.actual_metadata))pin("actual-metadata/"+k,r.body,r.pin);
  const M=Object.fromEntries(Object.entries(I.actual_metadata).map(([k,r])=>[k,JSON.parse(r.body)]));
  const S=B.source,U=B.audit,A=JSON.parse(B.api),D=JSON.parse(B.delta),Dep=JSON.parse(B.dependencies);
  const AI=JSON.parse(B["author-inputs"]),AR=JSON.parse(B["author-report"]),St=JSON.parse(B.status);
  const R44=JSON.parse(B["task44-review"]),R52=JSON.parse(B["task52-review"]),RC=JSON.parse(B["lowcut-review"]);
  const ds=B.donor44,eps=A.endpoints,ns=I.subject;
  check("subject/module",A.module===ns);
  check("source/core",M["core-meta"].sha===I.source_core);
  check("source/tree",M["core-meta"].tree.sha===I.source_tree);
  check("source/two-parent-custody",eq(M["core-meta"].parents.map(x=>x.sha),["ff96db672967e865c7ab4fda6a1735abd5a16268","3e454bebce087517343c31e01c3d400000c3d2c8"]));
  check("author/sole-core-parent",eq(M["author-diff"].parents.map(x=>x.sha),[I.source_core]));
  check("final/sole-author-parent",eq(M["final-meta"].parents.map(x=>x.sha),[I.author_commit]));
  check("final/identity-tree",M["final-meta"].sha===I.author_final&&M["final-meta"].tree.sha===I.author_final_tree);
  const coreFiles=M["core-diff"].files,subjectFiles=coreFiles.filter(x=>x.filename.startsWith(I.source_prefix+"/"));
  check("core/eight-subject-additions",subjectFiles.length===8&&subjectFiles.every(x=>x.status==="added"));
  check("core/separate-existing-review-graft",coreFiles.length===24&&coreFiles.filter(x=>!x.filename.startsWith(I.source_prefix+"/")).every(x=>x.status==="added"&&x.filename.startsWith("research/checkpoints/serotine134-ten-thirteen-six-low-fourth-independent-review/")));
  for(const k of ["source","audit","api","status","dependencies","delta","math","scalar-evidence"]){const r=I.references[k],f=subjectFiles.find(x=>x.filename===r.path);check("core-leaf/"+k,!!f&&f.sha===H(B[k]).git_blob);}
  check("author/six-documentary-additions",M["author-diff"].files.length===6&&M["author-diff"].files.every(x=>x.status==="added"&&x.filename.startsWith(I.source_prefix+"/")));
  check("final/one-receipt-addition",M["final-diff"].files.length===1&&M["final-diff"].files[0].status==="added"&&M["final-diff"].files[0].filename===I.source_prefix+"/PUBLICATION_READBACK.json"&&M["final-diff"].files[0].sha===H(B.receipt).git_blob);
  check("author/report-core-tree",AR.source_core===I.source_core&&AR.source_tree===I.source_tree);
  pin("author/source-record",S,AR.source);pin("author/audit-record",U,AR.audit);
  pin("author/input-record",B["author-inputs"],AR.inputs);
  check("author/75-attributed-only",AR.checks.total===75&&AR.checks.failed===0&&AR.native_processes===0);
  const embed={source:"source",audit:"audit",donor_source:"donor44",task52_source:"task52-source",lowfourth_source:"lowcut-source"};
  for(const [field,k] of Object.entries(embed))check("author-complete-input/"+field,AI[field]===B[k]);
  for(const [field,k] of Object.entries({api:"api",status:"status",dependencies:"dependencies",delta:"delta",scalar_evidence:"scalar-evidence"}))check("author-json-input/"+field,eq(AI[field],JSON.parse(B[k])));
  check("accepted-metadata/unchanged",eq(AI.accepted_donor_dependencies,Dep.accepted_dependencies));
  check("subject/imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenFourSixFifteenReturnFrontier","P196.Actual196NongrowthAdjacency.TenThirteenSixLowFourthCut"]));
  check("audit/sole-import",eq([...U.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[ns]));
  for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("options/"+line,S.includes(line)&&U.includes(line));
  check("source/no-admitted-declaration",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^axiom /m.test(S));
  check("source/no-by-contra",!/\bby_contra\b/.test(S));
  const decls=[...S.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];
  check("declarations/28",decls.length===28);
  check("declarations/private26",decls.filter(m=>m[1]).length===26);
  check("declarations/public2",eq(decls.filter(m=>!m[1]).map(m=>ns+"."+m[3]),eps));
  check("donors/exact20",D.literal_helpers.length===20);
  for(const name of D.literal_helpers)check("literal-whole-declaration/"+name,decl(S,name)===decl(ds,name));
  check("donor/current-origin",D.donor.commit===I.references.donor44.commit&&D.donor.path===I.references.donor44.path&&D.donor.git_blob===H(ds).git_blob);
  check("donor/genuine-source-byte-identity",R44.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R44.source.git_blob===H(ds).git_blob&&R44.native_acceptance===false);
  check("changed-declarations/three",D.changed_declarations.length===3);
  for(const f of D.changed_declarations){
    const an=/^(?:private )?theorem (\w+)/.exec(f.after)[1];
    check("declaration-before/"+f.before_name,decl(ds,f.before_name)===f.before.trimEnd());
    check("declaration-after/"+an,decl(S,an)===f.after.trimEnd());
    check("declaration-forward-inverse/"+an,count(S,f.after.trimEnd())===1&&S.replace(f.after.trimEnd(),f.before.trimEnd()).replace(f.before.trimEnd(),f.after.trimEnd())===S);
  }
  check("new-scalars/whole-block",S.includes(D.new_scalar_and_width_declarations));
  check("new-frontier/whole-declaration",decl(S,"actual196_ten_four_six_five_seven_nongrowing_frontier")===D.new_frontier_declaration.trimEnd());
  check("api/numeric-two",A.explicit_imported_types===2&&typeof A.explicit_imported_types==="number");
  check("api/two-endpoints",eps.length===2&&new Set(eps).size===2);
  for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("api/complete-keyset/"+f,eq(Object.keys(A[f]).sort(),eps.slice().sort()));
  const ex=examples(U);check("audit/two-complete-examples",ex.length===2);
  for(let i=0;i<eps.length;i++){
    const ep=eps[i],name=ep.split(".").pop(),t=raw(S,name),a=args(t),u=ex[i];
    check("api/raw-public/"+name,A.raw_public_types[ep]===t);
    check("api/raw-expanded/"+name,A.raw_expanded_types[ep]===u.type);
    check("api/full-public/"+name,A.full_public_types[ep]===t.trim());
    check("api/full-expanded/"+name,A.full_expanded_types[ep]===u.type.trim());
    check("api/full-audit-byte-equality/"+name,t===u.type);
    check("api/audit-caller/"+name,u.endpoint===ep&&eq(u.args,a));
    check("api/caller-order/"+name,eq(A.argument_order[ep],a));
    check("api/caller-count/"+name,A.explicit_argument_counts[ep]===a.length&&a.length===[9,11][i]);
    check("api/raw-byte-count/"+name,H(t).bytes===[1218,4529][i]);
    check("api/trimmed-byte-count/"+name,H(t.trim()).bytes===[1212,4523][i]);
    check("source/print/"+name,count(S,"#print axioms "+ep)===1);
    check("audit/print/"+name,count(U,"#print axioms "+ep)===1);
  }
  const E52="P196.Actual196NongrowthAdjacency.TenFourSixFifteenReturnFrontier.";
  for(const n of ["actual196_ten_four_six_fifteen_incoming","actual196_ten_four_six_fifteen_width_lower"]){
    const t=raw(B["task52-source"],n),ep=E52+n;
    check("task52/consumed-whole-type/"+n,R52.raw_public_types[ep]===t&&R52.raw_expanded_types[ep]===t);
    check("task52/consumed-caller/"+n,eq(args(t),R52.argument_order[ep])&&args(t).length===15);
    check("task52/full-imported-example/"+n,examples(B["task52-audit"]).some(x=>x.endpoint===ep&&x.type===t));
    check("task52/full-imported-caller/"+n,examples(B["task52-audit"]).some(x=>x.endpoint===ep&&eq(x.args,args(t))));
  }
  const cut="actual196_ten_thirteen_six_low_fourth_impossible",cutep="P196.Actual196NongrowthAdjacency.TenThirteenSixLowFourthCut."+cut,cutType=raw(B["lowcut-source"],cut);
  check("lowcut/whole-type",RC.raw_public_types[cutep]===cutType&&RC.raw_expanded_types[cutep]===cutType);
  check("lowcut/whole-audit",examples(B["lowcut-audit"]).some(x=>x.endpoint===cutep&&x.type===cutType&&x.args.length===13));
  for(const [label,r,k] of [["task52",R52,"task52-source"],["lowcut",RC,"lowcut-source"]]){
    check(label+"/genuine-status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false);
    check(label+"/source-authority",r.source_origin_commit===I.references[k].commit&&r.source_origin_path===I.references[k].path&&r.source.git_blob===H(B[k]).git_blob);
    check(label+"/audit-authority",r.audit.git_blob===H(B[label+"-audit"]).git_blob);
    const d=Dep.pending_dependencies.find(x=>x.module===r.module);
    check(label+"/documentary-dependency",!!d&&d.source.git_blob===r.source.git_blob&&d.native_acceptance===false);
  }
  check("dependency/no-native-promotion",Dep.status==="TWO_ACCEPTED_IMPORTS_AND_TWO_SOURCE_ONLY_PENDING_IMPORTS"&&Dep.accepted_dependencies.length===2&&Dep.pending_dependencies.length===2&&Dep.native_processes===0);
  const t0=raw(S,"actual196_one_five_ten_ten_incoming"),tf=raw(S,"actual196_ten_four_six_five_seven_nongrowing_frontier");
  let parent=R52.raw_public_types[E52+"actual196_ten_four_six_fifteen_incoming"];
  parent=parent.slice(parent.indexOf("0 < k ∧")).replace(/\bb\b/g,"0").replace(/\bc\b/g,"0").replaceAll("3+4*0","3").replaceAll("2+10*0+e+5*0","2+e").replaceAll("1-0","1").replace(" ∧ 0 = 0 ∧ 0 = 0","");
  let retained=tf.slice(tf.indexOf("0 < k ∧"));retained=retained.slice(0,retained.indexOf(" ∧\n        (carry"));
  check("parent/complete-specialized-two-arm-conclusion",norm(parent)===norm(retained));
  const terminal=t0.slice(t0.indexOf("6 ≤ W ∧")).replace(/\bk\b/g,"(((k-1)-1)-1)").replace(/\bp\b/g,"s").replace(/\bd\b/g,"r");
  check("terminal/complete-standalone-payload-at-same-r",norm(tf).includes(norm(terminal)));
  const f=decl(S,"actual196_ten_four_six_five_seven_nongrowing_frontier"),p=decl(S,"actual196_one_five_ten_ten_incoming");
  const must=[
    ["scalar/e-preserved","ng_zero_zero_two_three","x = 1 ∧ a = 0 ∧ b = e"],
    ["scalar/ng111","ng_one_one_one","NgCell x 1 1 1 a b"],
    ["scalar/ng111-result","ng_one_one_one","x = 10 ∧ a = 1 ∧ b = 0"],
    ["scalar/fourth-quotient","one_five_ten_ten_fourth_scalar","c = (x+t)/10"],
    ["scalar/fourth-emission","one_five_ten_ten_fourth_scalar","10 = (x+b)%10+(6+9*b+c)%10"],
    ["scalar/fourth-result","one_five_ten_ten_fourth_scalar","x = 4+9*c"],
    ["scalar/abstract-binary-cases","one_five_ten_ten_fourth_scalar","rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;> omega"],
    ["width/reflection-L4","one_five_ten_ten_source_width_five","have hind : L-1-0 = 3 := by omega"],
    ["profile-q/leading-growth-exclusion","incoming_five_two_three_two_three_profile","five_two_forces_nongrowing p L ha _hL h0 h1"],
    ["profile-q/fourth-e","incoming_five_two_three_two_three_profile","[0,1,0,0,e]"],
    ["profile-q/row","incoming_five_two_three_two_three_profile","[2,11,1,1]"],
    ["profile-q/low","incoming_five_two_three_two_three_profile","[0,0,1,0,0]"],
    ["profile-r/third1-growth-exclusion","incoming_two_eleven_one_one_profile","two_eleven_small_third_forces_nongrowing p L 1 ha _hL (by decide) h0 h1 h2"],
    ["profile-r/row","incoming_two_eleven_one_one_profile","[1,5,10,10]"],
    ["profile-r/low","incoming_two_eleven_one_one_profile","[0,0,0,1,1]"],
    ["profile-r/high","incoming_two_eleven_one_one_profile","[0,0,1,1,0]"]
  ];
  for(const [id,n,t] of must)check(id,decl(S,n).includes(t));
  for(const [id,t] of [
    ["same-actual-predecessor","actual_predecessor k W d hk hcanon hW"],
    ["growing-outer1","no_overflow_outer_ge_two"],
    ["width-L-equals-Wminus1","have hLW : L = W-1 := by omega"],
    ["fourth-quotient-port","change c = (q 3+t)/10 at hback3"],
    ["fourth-scalar-port","one_five_ten_ten_fourth_scalar (q 3) b c t hx3 hbb hcb htb hback3 he3"],
    ["source-width-five","one_five_ten_ten_source_width_five q (W-1) c ha hL hcb"],
    ["cut-same-actual-p","(k-1) (W-1) p b c hbb hcb hcanP hL5"],
    ["let-bit-safe-case","by_cases hz : a = 0"],
    ["width6-reflection","have hsym := ha.2.2.2.1 1 (by omega)"],
    ["width6-parity","have hcentral := ha.2.2.2.2 2 (by omega) (by omega)"],
    ["same-row-low","[0,1,0,b,c]"],
    ["same-row-high","[1,0,b,c,t]"]
  ])check("standalone/"+id,p.includes(t));
  for(const [id,t] of [
    ["b0-c0-input-coupled-e","k W d 0 e 0 (by decide) he (by decide) hcanon hW h0 h1"],
    ["conditional-same-p","intro hngP"],
    ["conditional-L-equals-W","simpa only [nextWidth,if_pos hngP] using hnextP"],
    ["positive-p-clock","actual_positive_clock (k-1) W p hcanP hW"],
    ["same-q-predecessor","actual_predecessor (k-1) W p hkP hcanP hW"],
    ["q-profile-original-e","incoming_five_two_three_two_three_profile (columnSum q J) J e haQ hJ he"],
    ["q-width-W","simpa only [nextWidth,if_pos hngQ] using hnextQ"],
    ["positive-q-clock","actual_positive_clock ((k-1)-1) W q hcanQ hW"],
    ["same-r-predecessor","actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"],
    ["r-width-W","simpa only [nextWidth,if_pos hngR] using hnextR"],
    ["same-r-incoming","(((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"],
    ["all-q-r-joins","hcanQ,haQ,hngQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ,hkQ"],
    ["all-r-terminal-joins","hcanR,haR,hngR,hnextR,hjoinR,hpreR,hlowR,hhighR,hterminal"]
  ])check("frontier/"+id,f.includes(t));
  check("frontier/original-e-never-rebound",!/\blet e\b|\b∃ e\b/.test(f));
  check("frontier/no-unconditional-NG-claim",tf.includes("(carry (columnSum p L) L = 0 →")&&tf.includes("L+1 = W ∧ carry (columnSum p L) L = 1"));
  check("frontier/strict-clock-all-stages",["(k-1) < k","((k-1)-1) < (k-1)","(((k-1)-1)-1) < ((k-1)-1)","((((k-1)-1)-1)-1) < (((k-1)-1)-1)"].every(x=>tf.includes(x)));
  check("status/current-source-only",St.status.includes("SOURCE_ONLY")&&St.compile_attempted===false&&St.native_acceptance===false);
  check("review/no-suite-or-native-actions",I.scalar_suite_execution===false&&I.native_execution===false);
  return {schema:"p196-r134-current-source-api-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,qualification:"Independent whole-source, current API, literal-donor, actual-custody and complete-statement checks. Mathematical findings are separately documented. No Lean/native/old scalar or author suite was executed."};
}
