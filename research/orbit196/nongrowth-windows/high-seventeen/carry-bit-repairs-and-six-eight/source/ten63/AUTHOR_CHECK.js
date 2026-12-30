"use strict";
function check(A){
 const I=A.build_input,O=A.outputs,P=new Function(I.parser+";return{decl,compact};")(),H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
 const checks=[],findings=[];
 const ok=(name,test,details)=>{if(!test)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const same=(raw,p)=>{const q=pin(raw);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 for(const[k,v]of Object.entries(O))ok("whole-output-"+k,same(v.raw,v.pin));
 for(const[k,v]of Object.entries({source:I.source,audit:I.audit,failure:I.native_failure,old_reproduction:I.old_complete_reproduction,old_peer_reproduction:I.old_independent_reproduction}))ok("whole-input-"+k,same(v.raw,v.pin));
 let source=I.source.raw;for(const d of I.delta){ok("unique-forward-span-"+d.name,source.split(d.old).length===2);source=source.replace(d.old,d.new);}
 ok("exact-three-span-forward",source===O.source.raw);
 let inverse=O.source.raw;for(const d of [...I.delta].reverse()){ok("unique-inverse-span-"+d.name,inverse.split(d.new).length===2);inverse=inverse.replace(d.new,d.old);}
 ok("exact-whole-source-inverse",inverse===I.source.raw);
 ok("audit-byte-identical",O.audit.raw===I.audit.raw&&O.audit.pin.git_blob==="66d3a02e650a1fd9984a89c8bd2e17bec13d05ac");
 const publics=[];
 for(const e of I.public_endpoints){
  const before=P.decl(I.source.raw,"theorem "+e.name),after=P.decl(O.source.raw,"theorem "+e.name);
  ok("complete-public-header-"+e.name,before.header===after.header);
  ok("full-public-arity-"+e.name,after.names.length===e.arity,{arity:after.names.length,arguments:after.names});
  let expected=before.body;if(e.name==="reflected_fifteen_small_guard_impossible")for(const d of I.delta.slice(1))expected=expected.replace(d.old,d.new);
  ok("only-requested-public-proof-leaves-"+e.name,expected===after.body);
  ok("source-axioms-"+e.name,O.source.raw.includes("#print axioms "+e.name));
  ok("full-imported-audit-"+e.name,O.audit.raw.includes(I.module+"."+e.name));
  publics.push({name:e.name,arity:e.arity,complete_type:"∀ "+after.domain+", "+after.result});
 }
 const blocks=raw=>{
  const m=[...raw.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];
  return Object.fromEntries(m.filter(x=>x[1]).map(x=>{
   const next=m.find(z=>z.index>x.index),end=next?next.index:raw.length;
   return[x[2],raw.slice(x.index,end)];
  }));
 };
 const oldBlocks=blocks(I.source.raw),newBlocks=blocks(O.source.raw);
 ok("private-name-inventory",JSON.stringify(Object.keys(oldBlocks))===JSON.stringify(Object.keys(newBlocks)));
 for(const[n,b]of Object.entries(oldBlocks)){
  if(n==="narrow_three_ten_profiles"){
   ok("changed-private-exact-span",b.replace(I.delta[0].old,I.delta[0].new)===newBlocks[n]);
   ok("private-full-header-unchanged",P.decl(I.source.raw,"private theorem "+n).header===P.decl(O.source.raw,"private theorem "+n).header);
  }else ok("literal-other-private-"+n,b===newBlocks[n]);
 }
 const target=P.decl(O.source.raw,"private theorem narrow_three_ten_profiles");
 ok("en-bound-from-exact-EC",target.domain.includes("_hEC : en≤1")&&newBlocks.narrow_three_ten_profiles.includes("have hEnBound := _hEC.1"));
 ok("fn-bound-from-exact-FC",target.domain.includes("_hFC : fn≤1")&&newBlocks.narrow_three_ten_profiles.includes("have hFnBound := _hFC.1"));
 ok("en-partition-before-E-values",newBlocks.narrow_three_ten_profiles.includes("rcases hEBit with hEnZero | hEnOne <;> omega"));
 ok("fn-partition-in-all-four-rows",newBlocks.narrow_three_ten_profiles.includes("rcases hEValues with hThree | hTen | hEleven | hTwelve <;>\n    rcases hFBit with hFnZero | hFnOne <;> omega"));
 ok("strict-seven-simp",O.source.raw.includes("exact hResidue.1 (by simp [hSeven])"));
 ok("strict-eight-simp",O.source.raw.includes("exact hResidue.2 (by simp [hEight])"));
 ok("no-linter-suppression",!O.source.raw.includes("linter.unnecessarySimpa false"));
 ok("no-unchecked-proof-command",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(O.source.raw));
 const rp=P.decl(O.source.raw,"theorem reflected_fifteen_small_guard_impossible");
 ok("both-residue-guards-retained",P.compact(rp.domain).includes("(hResidue:si%5≠2∧si%5≠3)"));
 const F=JSON.parse(I.native_failure.raw);
 ok("failed-original-source-bound",F.source.git_blob===I.source.pin.git_blob&&F.audit.git_blob===I.audit.pin.git_blob);
 ok("native-failure-preserved",F.status==="FAILED_OR_INCOMPLETE"&&F.native_calls===1);
 const stdout=F.results[0].stdout;
 ok("both-private-native-failures-recorded",stdout.includes(":107:49: error: omega")&&stdout.includes(":108:61: error: omega"));
 ok("both-linter-native-failures-recorded",stdout.includes(":258:25: error: try 'simp'")&&stdout.includes(":259:25: error: try 'simp'"));
 ok("unchanged-native-budget",I.budget.charged_active_seconds===5.848873016999278&&I.budget.charged_cleanup_seconds===0.00040638199789100327&&I.budget.remaining_active_seconds===174.15112698300072&&I.budget.remaining_cleanup_seconds===4.999593618002109&&!I.budget.reset);
 const states=[],dStates=[],branchCounts={en0:0,en1:0,"e3/fn0":0,"e3/fn1":0,"e10/fn0":0,"e10/fn1":0,"e11/fn0":0,"e11/fn1":0,"e12/fn0":0,"e12/fn1":0};
 for(let f=0;f<=11;f++)for(let fbn=0;fbn<=1;fbn++){
  const fn=Math.floor((f+1)/10),fb=Math.floor((f+fbn)/10);
  if(fn>1||fb>1)continue;
  const a=f+1+fb-10*fn;if(a<0)continue;
  for(let abn=0;abn<=1;abn++){
   const an=Math.floor(a/10),ab=Math.floor((a+abn)/10);if(an>1||ab>1)continue;
   const e=a+3+ab-10*an;if(e<0)continue;
   for(let ebn=0;ebn<=1;ebn++){
    const en=Math.floor((e+1)/10),eb=Math.floor((e+ebn)/10);if(en>1||eb>1)continue;
    const d=e+1+eb-10*en;if(d<0)continue;
    const z={f,a,e,d,fn,fb,fbn,an,ab,abn,en,eb,ebn};states.push(z);
    ok("new-private-unconditional-"+states.length,a<=9&&e<=13&&d<=9&&an===0);
    if(d<2||d>4)continue;dStates.push(z);
    const enKey="en"+en;branchCounts[enKey]=(branchCounts[enKey]||0)+1;
    const key="e"+e+"/fn"+fn;branchCounts[key]=(branchCounts[key]||0)+1;
    ok("en-split-E-values-"+dStates.length,[3,10,11,12].includes(e));
    const row=(f===6&&a===7&&e===10&&d===2&&fn===0&&en===1&&eb===1)||
      (f===7&&a===8&&e===11&&d===3&&fn===0&&en===1&&eb===1)||
      (f===8&&a===9&&e===12&&d===4&&fn===0&&en===1&&eb===1)||
      (f===9&&a===0&&e===3&&d===4&&fn===1&&en===0&&eb===0);
    ok("fn-split-complete-row-"+dStates.length,fb===0&&ab===0&&row);
   }
  }
 }
 ok("new-local-contract-nonvacuous",states.length>0&&dStates.length>0,{states:states.length,conditional:dStates.length});
 for(const en of [0,1])ok("en-partition-complete-"+en,en<=1&&(en===0||en===1));
 for(const fn of [0,1])ok("fn-partition-complete-"+fn,fn<=1&&(fn===0||fn===1));
 ok("seven-residue-literal",7%5===2);ok("eight-residue-literal",8%5===3);
 findings.push(
 {id:"R1",text:"The actual native failures are preserved exactly; the empty prior assumptions are not treated as a mathematical counterexample."},
 {id:"R2",text:"Only the private narrow_three_ten_profiles final case analysis and the two requested residue proof leaves changed."},
 {id:"R3",text:"The en partition is explicitly obtained from _hEC.1, and the fn partition from _hFC.1; all branches are covered."},
 {id:"R4",text:"All three public21/27/15 headers and the entire imported audit66d3 remain byte-identical."},
 {id:"R5",text:"Both residue exclusions remain separate and literal; no residue-two inference is added to the low-zero mode."},
 {id:"R6",text:"Every other private declaration, all source options/imports, and the axiom commands remain literal under the exact inverse."},
 {id:"R7",text:"The new computation checks only the changed private scalar contract and eight split leaves; no previous author/peer suite or old census is replayed."},
 {id:"R8",text:"The strict linter's suggested simp leaves are used directly; no lint or axiom check is suppressed."},
 {id:"R9",text:"The existing180+5 native reservation retains its exact active and cleanup charges; this agent made no native call."},
 {id:"R10",text:"Author checking and two exact source builds do not establish native success, elaboration time, or independent acceptance."}
 );
 return{schema:"p196-ten-future63-native-proof-repair-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_NATIVE_RETRY_PENDING",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,publics,local_delta_cases:{complete:true,states:states.length,conditional_states:dStates.length,branch_counts:branchCounts,records:states},native_failure:I.native_failure.pin,old_independent_reused:I.old_independent_scope,budget:I.budget,native:0};
}
