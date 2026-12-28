function checkReview(I,H){
 const B=I.bodies,out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>out.push({id,passed:!!p}),count=(s,t)=>s.split(t).length-1;
 function pin(id,s,p){const q=H(s);for(const k of["bytes","sha256","git_blob"])check(id+"/"+k,q[k]===p[k]);}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const x=d.lastIndexOf("\n/--");if(x>=0)d=d.slice(0,x);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n);return d.slice(d.indexOf(n)+n.length,d.indexOf(":= by"));}
 function args(t){let i=0;const r=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,d=1;while(j<t.length&&d){if(t[j]==="(")d++;if(t[j]===")")d--;j++;}const b=t.slice(i+1,j-1);r.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return r;}
 function examples(s){return[...s.matchAll(/^example(?=\s)/gm)].map((m,i,a)=>{let d=s.slice(m.index,i+1<a.length?a[i+1].index:undefined);d=d.split("\n#print ")[0];const p=d.indexOf(":= by");return{type:d.slice(7,p),call:d.slice(p+5).trim().replace(/^exact\s+/,"").split(/\s+/)};});}
 for(const[k,r]of Object.entries(I.references)){check("ordinary-input/"+k,typeof B[k]==="string");pin("whole-pin/"+k,B[k],r);check("immutable-locator/"+k,/^[0-9a-f]{40}$/.test(r.commit)&&typeof r.path==="string");}
 const s=B.source,b=B.before,a=B.audit,A=JSON.parse(B.api),D=JSON.parse(B.repair),P=JSON.parse(B.prior_review),W=JSON.parse(B.prior_whole_review),dep=JSON.parse(B.dependency),R=JSON.parse(B.result),state=JSON.parse(B.state);
 check("actual-current-core",I.actual_core.sha===I.source_commit&&I.actual_core.tree.sha===I.source_tree);
 check("actual-sole-formal-result-parent",I.actual_core.parents.length===1&&I.actual_core.parents[0].sha===I.formal_result_commit);
 check("exact-seven-source-additions",I.actual_delta.length===7&&I.actual_delta.every(x=>x.status==="added"&&x.path.startsWith(I.source_prefix+"/")));
 for(const k of["source","audit_copy","api","repair","dependency","status","readme"]){const r=I.references[k];check("actual-core-leaf/"+k,I.actual_delta.find(x=>x.path===r.path)?.sha===r.git_blob);}
 check("before-authority",D.before_origin.commit===I.before_commit&&eq(D.before_origin,I.references.before));
 pin("repair-after-pin",s,D.after_pin);
 check("four-frames-five-sites",D.frames.length===4&&eq(D.frames.map(x=>x.occurrences),[2,1,1,1]));
 let forward=b;for(const f of D.frames){check("forward-occurrences/"+f.label,count(forward,f.before)===f.occurrences);forward=forward.split(f.before).join(f.after);}
 let inverse=s;for(const f of[...D.frames].reverse()){check("inverse-occurrences/"+f.label,count(inverse,f.after)===f.occurrences);inverse=inverse.split(f.after).join(f.before);}
 check("whole-forward",forward===s);check("whole-inverse",inverse===b);check("exact-598-byte-delta",H(s).bytes-H(b).bytes===598);
 const names=[...s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]),beforeNames=[...b.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]);
 check("complete-fifty-declarations",names.length===50&&eq(names,beforeNames)&&new Set(names).size===50);
 const changed=[];for(const n of names){const x=decl(s,n),y=decl(b,n);check("literal-header/"+n,x.slice(0,x.indexOf(":="))===y.slice(0,y.indexOf(":=")));if(x!==y)changed.push(n);else check("literal-whole-body/"+n,true);}
 check("exact-five-changed-bodies",eq(changed,D.changed_declarations));
 const pub=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 check("eight-public-endpoints",pub.length===8&&eq(A.endpoints,pub.map(n=>I.module+"."+n)));
 check("two-public-three-private-body-changes",changed.filter(n=>pub.includes(n)).length===2&&changed.filter(n=>!pub.includes(n)).length===3);
 check("exact-original-audit-copy",B.audit_copy===a&&dep.audit_origin.commit===I.audit_commit&&dep.audit_origin.path===I.references.audit.path);
 pin("original-audit-authority",a,dep.audit_origin);
 const ex=examples(a),rawBytes=[198,212,181,197,222,223,1073,3981],callers=[7,8,7,8,9,9,9,9];
 check("eight-whole-audit-examples",ex.length===8);
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("complete-map/"+k,eq(Object.keys(A[k]).sort(),[...A.endpoints].sort()));
 pub.forEach((n,i)=>{const ep=I.module+"."+n,t=raw(s,n),at=args(t);
  check("literal-public-type/"+n,t===raw(b,n));check("raw-type-size/"+n,H(t).bytes===rawBytes[i]);
  check("caller-count/"+n,at.length===callers[i]&&A.explicit_argument_counts[ep]===callers[i]);check("caller-order/"+n,eq(A.argument_order[ep],at));
  check("complete-audit-type/"+n,ex[i].type===t);check("exact-audit-call/"+n,eq(ex[i].call,[ep,...at]));
  check("raw-public-map/"+n,A.raw_public_types[ep]===t);check("raw-expanded-map/"+n,A.raw_expanded_types[ep]===t);
  check("public-map/"+n,A.full_public_types[ep]===t.trim());check("expanded-map/"+n,A.full_expanded_types[ep]===t.trim());
  check("immediate-genuine-public-map/"+n,P.raw_public_types[ep]===t&&P.raw_expanded_types[ep]===t);
  check("whole-genuine-public-map/"+n,W.raw_public_types[ep]===t&&W.raw_expanded_types[ep]===t);
  check("source-print/"+n,count(s,"#print axioms "+ep)===1);check("audit-print/"+n,count(a,"#print axioms "+ep)===1);
 });
 check("literal-source-imports",eq(s.match(/^import .+$/gm),b.match(/^import .+$/gm)));
 check("exact-three-direct-imports",eq((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),dep.source_imports));
 check("literal-options",eq(s.match(/^set_option .+$/gm),b.match(/^set_option .+$/gm)));
 check("literal-eight-prints",eq(s.match(/^#print axioms .+$/gm),b.match(/^#print axioms .+$/gm))&&count(s,"#print axioms ")===8);
 check("no-forbidden-shortcuts",!/\b(?:sorry|admit|native_decide|by_contra|axiom)\b/.test(s));
 check("immediate-prior-genuine-status",P.status==="SOURCE_API_PASS_NATIVE_PENDING"&&P.source_origin===I.before_commit&&P.audit_origin===I.audit_commit);
 check("whole-prior-genuine-status",W.status==="SOURCE_API_PASS_NATIVE_PENDING"&&W.source_origin_commit==="1b0d188edbf6a724f2689e5874ebd00dd5b2b655"&&W.audit_origin_commit===I.audit_commit);
 check("prior-genuine-pins",dep.prior_current_genuine.git_blob===I.references.prior_review.git_blob&&P.prior_whole_module_review.git_blob===I.references.prior_whole_review.git_blob);
 for(const n of["incoming_ten_four_eighteen_nine_profile","incoming_ten_four_thirteen_eighteen_prefix"]){
  const x=decl(s,n);check("same-binary-premise/"+n,x.includes("(hab : a ≤ 1)"));
  check("same-modulo-fact/"+n,x.includes("⟨hp1div,hl2,hh2mod⟩ := ng_zero_zero _ (4+9*a)"));
  check("explicit-parity-cases/"+n,x.includes("rcases haCases with ha0 | ha1"));
  check("parity-zero-rewrite/"+n,x.includes("simpa only [ha0,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hh2mod"));
  check("parity-one-rewrite/"+n,x.includes("simpa only [ha1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hh2mod"));
 }
 const u=decl(s,"admissible_one_five_ten_fourth_le_sixteen");
 check("bound-b-is-actual-let-carry",u.includes("let b := carry p (L-2)")&&u.includes("let c := carry p (L-3)"));
 check("upper-uses-existing-bit-bounds",u.includes("have hbb : b ≤ 1")&&u.includes("have hcb : c ≤ 1"));
 check("upper-named-b-equalities",u.includes("rcases hb01 with hb0 | hb1")&&u.includes("rw [hb0]")&&u.includes("rw [hb1]"));
 check("upper-unchanged-sixteen-composition",u.includes("(6+9*b+c)%10 ≤ 7")&&u.includes("Nat.mod_lt (p 3+carry p 3)")&&u.includes("nextColumns p L 3 ≤ 16"));
 const l=decl(s,"ten_four_nine_zero_forces_nongrowing");
 check("lower-a-is-actual-let-carry",l.includes("let a := carry p (L-2)")&&l.includes("let b := carry p (L-3)"));
 check("lower-existing-bit-bounds",l.includes("have hab : a ≤ 1")&&l.includes("have hbb : b ≤ 1"));
 check("lower-named-a-equalities",l.includes("with ha0 | ha1")&&l.includes("rw [ha0]")&&l.includes("rw [ha1]")&&!l.includes("subst a"));
 check("lower-same-third-fourth-constraints",l.includes("3 ≤ (4+9*a+b)%10")&&l.includes("(h3 : nextColumns p L 3 = 0)")&&l.includes("rw [h3,hp2,hl3] at he3"));
 const q=decl(s,"actual196_one_five_thirteen_nine_incoming");
 check("q-exact-local-column-map",q.includes("let q := columnSum p (W-1)"));
 check("hg-same-source-after-width-substitution",q.includes("have hg : carry (columnSum p L) L = 1")&&q.includes("subst L"));
 check("typed-growing-alias",q.includes("have hgq : carry q (W-1) = 1 := hg"));
 check("exact-final-high-map",q.includes("change [carry q (W-1),a,b,c,t] = [1,0,1,1,1]")&&q.includes("simp only [hgq,ha0,hb1,hc1,ht1]"));
 check("final-return-composition-body-literal",decl(s,"actual196_one_five_thirteen_nine_return_frontier")===decl(b,"actual196_one_five_thirteen_nine_return_frontier"));
 for(const n of names){
  const x=decl(s,n),lets=[...x.matchAll(/\blet (\w+)\b/g)].map(m=>m[1]);
  for(const v of lets)check("no-let-subst/"+n+"/"+v,!new RegExp("\\bsubst\\s+"+v+"\\b").test(x));
 }
 check("formal-result-authority",D.formal_result_commit===I.formal_result_commit&&dep.accepted_dependency_result===I.formal_result_commit);
 check("formal-partial-result",R.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&R.transcript_valid&&R.checks_passed===284&&R.checks_failed===0);
 check("two-dependencies-six-endpoints",R.accepted_module_count===2&&R.accepted_endpoint_count===6&&R.native_stage_count===7);
 check("Task42-remains-failed",eq(R.partition.failed,[I.module])&&!R.partition.accepted.includes(I.module));
 check("exact-accepted-dependency-modules",eq(R.partition.accepted,["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"]));
 check("portable-custody-pending",dep.portable_custody_pending===true);
 check("original-parser-closed",state.original_channel==="CLOSED"&&state.parser_channel==="CLOSED"&&state.original_requests===1&&state.actual_parser_invocations===1);
 check("metadata-only-evidence-boundary",I.execution.original_requests===0&&I.execution.original_log_reads===0&&I.execution.parser_invocations===0&&I.execution.archive_requests===0&&I.execution.opaque_body_reads===0&&I.execution.native_processes===0&&I.execution.old_suite_executions===0);
 return{schema:"p196-task42-measured-elaboration-independent-checks-v1",source_commit:I.source_commit,checks_passed:out.filter(x=>x.passed).length,checks_failed:out.filter(x=>!x.passed).length,checks:out};
}
