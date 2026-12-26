"use strict";
function verifySame21134(input) {
  const U = new Function(input.utility + "\nreturn P196RawDataBytes;")();
  const ident = s=>U.rawIdentity(U.utf8Encode(s)), git=s=>ident(s).computed_git_blob;
  const checks=[],details={};
  function ok(name,b){if(!b)throw Error(name);checks.push({check:name,status:"PASS"});}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,p)=>s.split(p).length-1;
  const src=input.selected_source.source,old=input.original_source.source,audit=input.full_audit.source,supplier=input.accepted_supplier.source;
  const index=JSON.parse(input.original_author_index.source),author=JSON.parse(input.original_author_checks.source);
  ok("Selected exact7184-byte source",git(src)==="15e214da28e9a557f919cde2f104b6cb99f9d033"&&ident(src).bytes===7184);
  ok("Original exact7162-byte history retained",git(old)==="d5a0e178153c9e55047ff9c001b326dd11546c72"&&ident(old).bytes===7162);
  ok("Frozen full13 audit unchanged",git(audit)==="f3b3c7ec1b192fcbfec119e178e35eed3b4f7e8a"&&ident(audit).bytes===1447);
  ok("Original author index and17 structural checks retained",git(input.original_author_index.source)==="5e9255282826e332acd8a96a100fd735645490fd"&&git(input.original_author_checks.source)==="2e06a27cb65f249f07b964723292e5c935dde2e3"&&author.passed===17&&Object.values(author.checks).every(Boolean));
  ok("Accepted5207 supplier exact",git(supplier)==="5207a3b59edc247497c92b80195729de356335ed");
  ok("Accepted Foundation exact8a865",git(input.foundation_source)==="8a865176625283648a8a20dd2411ed77670eb0a2");
  const oldBlock="  obtain ⟨hV4, hQ5, hwidth, hvG, hqNG, hq0, hq1,\n    hql1, hql2, hqr1, hqr2, hv0, hvl1, hvc⟩ := hbase\n";
  const newBlock="  have hcuts := hbase\n"+oldBlock.replace(":= hbase",":= hcuts");
  ok("Single complete correction span forward",count(old,oldBlock)===1&&old.replace(oldBlock,newBlock)===src);
  ok("Single complete correction span inverse",count(src,newBlock)===1&&src.replace(newBlock,oldBlock)===old);
  const header=index.statement,example=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  ok("Entire public full13 header preserved",count(src,header+" := by")===1&&count(old,header+" := by")===1);
  ok("Entire imported full13 example preserved",count(audit,example+" := by")===1&&count(audit,"\nexample\n")===1);
  ok("Exact qualified full13 audit application",audit.includes("  exact "+index.module+"."+index.theorem+"\n    v q V Q hv hq hVQ hvq hW h0 h1 h2 h3"));
  ok("One public endpoint and complete axiom print",[...src.matchAll(/^theorem /gm)].length===1&&src.includes("#print axioms "+index.theorem)&&audit.includes("#print axioms "+index.module+"."+index.theorem));
  function arity(h){let n=0,p=h.indexOf("\n");while(p<h.length){if(h[p]===":")break;if(h[p]!=="("){p++;continue;}let d=1,j=p+1;for(;j<h.length&&d;j++){if(h[j]==="(")d++;if(h[j]===")")d--;}const m=h.slice(p+1,j-1).match(/^([A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*)\s*:/);if(!m)throw Error("binder");n+=m[1].split(/\s+/).length;p=j;}return n;}
  ok("Thirteen complete explicit binders",arity(header)===13&&index.explicit_arguments===13);
  const imports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  ok("Single exact public-clock import",same(imports(src),["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]));
  ok("Audit imports only selected source",same(imports(audit),[index.module]));
  ok("Two-edge width and full finite column joins literal",header.includes("(hVQ : nextWidth v V = Q)")&&header.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
  ok("Target-only width premise unchanged",header.includes("(hW : 4 ≤ nextWidth q Q)")&&!header.includes("4 ≤ V")&&!header.includes("5 ≤ Q"));
  ok("Supplied rows and admissibility unchanged",header.includes("(v q : Nat → Nat) (V Q : Nat)")&&header.includes("(hv : Admissible V v) (hq : Admissible Q q)"));
  ok("Accepted clock applied exactly once",count(src,"  have hbase := two_incoming_two_eleven_clock\n    v q V Q hv hq hVQ hvq hW h0 h1")===1);
  ok("Complete inherited clock conclusion retained",header.includes("TwoElevenIncomingClockProfile v q V Q ∧")&&src.includes("refine ⟨hbase, hq2, hq3, hql3, hql4, hqr3, hqr4,"));
  ok("Separate proof copy is destructed",src.includes("have hcuts := hbase")&&src.includes("hqr1, hqr2, hv0, hvl1, hvc⟩ := hcuts")&&!src.includes("hqr1, hqr2, hv0, hvl1, hvc⟩ := hbase"));
  function decl(s,n){const start=s.indexOf("private theorem "+n+"\n");if(start<0)throw Error("missing "+n);const tail=s.slice(start),end=/\n(?:private theorem|theorem|def|#print|end)\s/.exec(tail);return tail.slice(0,end?end.index:tail.length).trimEnd()+"\n";}
  const copies={};
  for(const name of ["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission"]){const a=decl(src,name),b=decl(supplier,name);ok("Literal accepted helper body "+name,a===b);copies[name]=ident(a);}
  ok("Exactly seven private helpers",[...src.matchAll(/^private theorem /gm)].length===7);
  ok("No custom axiom/unsafe/native-decision/proof placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src.replace(/#print axioms[^\n]*/g,""))&&!src.includes("set_option maxRecDepth 0"));
  ok("Resource options exactly inherited",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"].every(p=>src.includes(p)&&supplier.includes(p)));
  ok("Low q2 is normalized before column2 scalar",src.includes("rw [hql2, Nat.add_zero, h2] at heq2"));
  ok("Low q3 is normalized before column3 scalar",src.includes("rw [hql3, h3] at heq3"));
  ok("Both reflected q indices normalized",src.includes("have hi2 : Q-1-2 = Q-3 := by omega")&&src.includes("have hi3 : Q-1-3 = Q-4 := by omega"));
  ok("Actual q3/q4 recurrences use known coefficients",src.includes("change (q 2 + carry q 2)/10 = 1\n    rw [hq2, hql2]")&&src.includes("change (q 3 + carry q 3)/10 = 1\n    rw [hq3, hql3]"));
  ok("All four witnesses are exact actual carries",["let a := carry v 2","let b := carry v (V-2)","let c := carry v (V-3)","let h := carry v (V-4)"].every(x=>src.includes(x)));
  ok("All four actual carry witnesses have bounded proofs",count(src,"have ha : a ≤ 1 := carry_bounded")===1&&count(src,"have hb : b ≤ 1 := carry_bounded")===1&&count(src,"have hc : c ≤ 1 := carry_bounded")===1&&count(src,"have hh : h ≤ 1 := carry_bounded")===1);
  ok("Growing delayed index2 normalized literally",src.includes("change nextColumns v V 2 =\n    (v 2 + carry v 2)%10 + (v 1 + carry v (V-2))%10 at heg2"));
  ok("Growing delayed index3 normalized literally",src.includes("change nextColumns v V 3 =\n    (v 3 + carry v 3)%10 + (v 2 + carry v (V-3))%10 at heg3"));
  ok("SAME q2/q3 values feed SAME growing joins",src.includes("(hvq 2 (by omega)).trans hq2")&&src.includes("(hvq 3 (by omega)).trans hq3"));
  ok("No free replacement for reflected upper ports",src.includes("have ht2 : b = (v 2+c)/10")&&src.includes("have ht3 : c = (v 3+h)/10")&&src.includes("using htv2.symm")&&src.includes("using htv3.symm"));
  ok("Oldest low3/low4 come from actual recursion",src.includes("have hl2 : carry v 3 = (v 2+a)/10 := rfl")&&src.includes("change (v 3 + carry v 3)/10 = (v 3+b)/10")&&src.includes("rw [hvl3]"));
  ok("All three complete actual-value lists retained",header.includes("[v 0, v 1, v 2, v 3] = [10, 4+9*a, 7+9*b, 4+9*c]")&&header.includes("[carry v 0, carry v 1, carry v 2, carry v 3, carry v 4]")&&header.includes("carry v (V-3), carry v (V-4)] = [1, a, b, c, h]"));
  const minimum={V:4,Q:5};
  ok("Minimum source boundary gives every active column",2<minimum.V&&3<minimum.V&&2<minimum.Q&&3<minimum.Q);
  ok("Minimum source boundary gives every carry cut",[0,1,2,3,4,minimum.V,minimum.V-1,minimum.V-2,minimum.V-3,minimum.V-4].every(x=>x>=0&&x<=minimum.V));
  ok("Both growing helper source-width inequalities hold at minimum",1+1<minimum.V&&2+1<minimum.V);
  const rows={ng03:[],ng14:[],grow2:[],grow3:[]};let positions=0;
  for(let x=0;x<=18;x++)for(let r=0;r<=1;r++){
    positions+=2;
    if(Math.floor((x+r)/10)===1&&x%10+(x+r)%10===3){if(x!==11||r!==1)throw Error("NG03 counterexample");rows.ng03.push({x,r});}
    if(Math.floor((x+r)/10)===1&&(x+1)%10+(x+r)%10===4){if(x!==11||r!==1)throw Error("NG14 counterexample");rows.ng14.push({x,r});}
    for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
      positions+=2;const l=Math.floor((x+a)/10);if(b!==Math.floor((x+r)/10))continue;
      if((x+a)%10+(4+9*a+b)%10===11){if(x!==7+9*b||l!==b)throw Error("G2 counterexample");rows.grow2.push({x,a,b,r,l});}
      if((x+a)%10+(7+9*a+b)%10===11){if(x!==4+9*b||l!==b)throw Error("G3 counterexample");rows.grow3.push({x,a,b,r,l});}
    }
  }
  const counts=Object.fromEntries(Object.entries(rows).map(([k,v])=>[k,v.length]));
  ok("Exactly380 fixed new-helper assignments",positions===380);
  ok("Four new helper implications have no counterexample",same(counts,{ng03:1,ng14:1,grow2:8,grow3:8}));
  ok("Independent results match original bounded scalar diagnostic",same(counts,JSON.parse(input.original_scalar_diagnostic.source).matching_assignments));
  const report=JSON.parse(input.actual239_canonical_raw),imported=JSON.parse(input.actual239_full_imported_raw);
  const supplierModule="P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock";
  const endpoint=supplierModule+".two_incoming_two_eleven_clock";
  const audits=Object.values(report.endpoint_audits).find(r=>r.requested.includes(endpoint));
  ok("Actual239 raw canonical report is exact saved original",git(input.actual239_canonical_raw)==="a30724860f17b056743485e02943c2986f4a894a"&&report.status==="passed"&&report.source_commit==="c556a4e6b998547d83bde0213ac4786c4f48f85e");
  ok("Accepted5207 source SHA and replay key recorded",report.source_modules_sha256[supplierModule]===ident(supplier).sha256&&/^[0-9a-f]{64}$/.test(report.phases.kernel_replay.accepted_module_keys[supplierModule]));
  ok("Accepted exact public supplier has standard source axiom audit",audits&&audits.observed_axioms[endpoint].every(x=>["propext","Quot.sound","Classical.choice"].includes(x)));
  const importedRow=imported.inputs.find(x=>x.module===supplierModule);
  ok("Actual239 full imported supplier header retained",git(input.actual239_full_imported_raw)==="f39eb381bcf1eb797dac5371f6213021b762a499"&&importedRow.endpoints.includes(endpoint)&&importedRow.explicit_arguments[importedRow.endpoints.indexOf(endpoint)]===11);
  ok("Held R134 supplier source exact and scoped distinctly",git(input.R134_supplier.source)==="3f2d1a5bcb983d41515878edcabbe8a6255d7e7d"&&input.R134_supplier.source.includes("theorem actual196_five_two_seven_incoming_profile")&&!input.R134_supplier.source.includes("two_incoming_two_eleven_three_four_profile"));
  ok("Pinned Lean419 obtain/cases semantics retained",git(input.lean419.rcases.content)===input.lean419.rcases.sha&&input.lean419.rcases.content.includes("generalizeExceptFVar")&&input.lean419.rcases.content.includes("g.cases e.fvarId!")&&git(input.lean419.cases.content)===input.lean419.cases.sha);
  ok("Native and accepted-counter claims remain zero",input.mathematical_review.operations.Lean===0&&input.mathematical_review.operations.native===0&&input.mathematical_review.operations.archive_intake===0&&input.mathematical_review.operations.ref_mutation===0);
  details.selected_source=ident(src);details.old_source=ident(old);details.audit=ident(audit);
  details.exact_correction={old:oldBlock,new:newBlock,position:old.indexOf(oldBlock),inverse_position:src.indexOf(newBlock)};
  details.full_header=header;details.explicit_arguments=13;details.helper_copies=copies;
  details.new_scalar_regression={positions,counts,matching_assignments:rows,counterexamples:[],accepted_clock_reexecuted:false};
  details.accepted_supplier_key=report.phases.kernel_replay.accepted_module_keys[supplierModule];
  details.qualification={status:"SOURCE_ONLY_UNCOMPILED",new_Lean_runs:0,original_archive_acquisitions:0,ref_writes:0,ownership_reply_pending:true};
  return {schema:"p196-same21134-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_AFTER_EXACT_RETENTION_FIX",checks:checks.length,results:checks,details};
}
